module

public import Basic
public import Defs4
public import LinAlg
public import Sparse
public import SparseRatios
public import VanishingSums
public import GammaFacts

/-!
# BlockBound: Lemma 4.7 (the bound on block products)

**Lemma 4.7.** Let `A ∈ T` be steady with distinct eigenvalues `λ_1, …, λ_q` and eigenprojections
`Π_1, …, Π_q`.  For all `ℓ` and `B_1, …, B_ℓ ∈ T`, at most `r^3` index tuples
`(i_0, …, i_ℓ)` have `Π_{i_0} B_1 Π_{i_1} ⋯ B_ℓ Π_{i_ℓ} ≠ 0` (`r = dim U`).

Proof: fix `κ` with `θ(i) = tr(X(i) C_κ) ≠ 0` (trace form); for `n ∈ ℤ_{≥1}^{ℓ+1}` the element
`Y(n) = A^{n_0} B_1 A^{n_1} ⋯ B_ℓ A^{n_ℓ} C_κ ∈ T` has trace `∑_i θ(i) λ(i)^n = ∑_u γ_u(n)` with
`γ_u(n) ∈ Γ` (4.2).  For a good `n` (no non-degenerate vanishing subsum containing two indices
`i`), splitting (4.2) into non-degenerate blocks gives `|I| ≤ r`.  Good `n` exist by Lemma 4.2
(`sparse_ratios`) applied to each possible block, a homomorphism `π : Γ → ℤ` detecting the
infinite-order ratio `λ_{i_t}/λ_{j_t}` (`Subgroup.FG.exists_hom_ne_one`), and Lemma 4.3
(`exists_pos_avoid`).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]

/-- The word `M₀ B₁ M₁ ⋯ B_ℓ M_ℓ`. -/
private def wordProd {ℓ : ℕ} (M : Fin (ℓ + 1) → Module.End Ω U) (B : Fin ℓ → Module.End Ω U) :
    Module.End Ω U :=
  M 0 * (List.ofFn fun t : Fin ℓ => B t * M t.succ).prod

private lemma wordProd_zero (M : Fin 1 → Module.End Ω U) (B : Fin 0 → Module.End Ω U) :
    wordProd M B = M 0 := by
  simp [wordProd]

private lemma wordProd_succ {ℓ : ℕ} (M : Fin (ℓ + 2) → Module.End Ω U)
    (B : Fin (ℓ + 1) → Module.End Ω U) :
    wordProd M B = M 0 * B 0 * wordProd (fun t => M t.succ) (fun t => B t.succ) := by
  simp [wordProd, List.ofFn_succ, mul_assoc]

private lemma wordProd_mem {T : Set (Module.End Ω U)} (hmul : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T)
    {ℓ : ℕ} (M : Fin (ℓ + 1) → Module.End Ω U) (B : Fin ℓ → Module.End Ω U)
    (hM : ∀ t, M t ∈ T) (hB : ∀ t, B t ∈ T) : wordProd M B ∈ T := by
  induction ℓ with
  | zero => rw [wordProd_zero]; exact hM 0
  | succ ℓ ih =>
    rw [wordProd_succ]
    exact hmul _ (hmul _ (hM 0) _ (hB 0)) _ (ih _ _ (fun t => hM _) (fun t => hB _))

/-- Multilinear expansion of a word whose letters `M_t` are combinations of projections. -/
private lemma wordProd_expand {q : ℕ} (P : Fin q → Module.End Ω U) {ℓ : ℕ}
    (f : Fin (ℓ + 1) → Fin q → Ω) (B : Fin ℓ → Module.End Ω U) :
    wordProd (fun t => ∑ a, f t a • P a) B =
      ∑ i : Fin (ℓ + 1) → Fin q, (∏ t, f t (i t)) • blockProd P B i := by
  induction ℓ with
  | zero =>
    rw [wordProd_zero]
    rw [← (Equiv.funUnique (Fin 1) (Fin q)).symm.sum_comp]
    simp [blockProd]
  | succ ℓ ih =>
    rw [wordProd_succ, ih]
    rw [← (Fin.consEquiv (fun _ : Fin (ℓ + 2) => Fin q)).sum_comp]
    rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [blockProd, Fin.prod_univ_succ, List.ofFn_succ, mul_assoc, smul_smul, mul_comm]

/-- Positive powers of an element of `T` lie in `T`. -/
private lemma pow_mem_of_mul_mem {T : Set (Module.End Ω U)} (hmul : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T)
    {A : Module.End Ω U} (hA : A ∈ T) : ∀ n : ℕ, 1 ≤ n → A ^ n ∈ T := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simpa using hA
    · rw [pow_succ]; exact hmul _ (ih hpos) _ hA

/-- The trace of `A^{n_0} B_1 A^{n_1} ⋯ B_ℓ A^{n_ℓ} c` expands as
`∑_i θ(i) ∏_t λ_{i_t}^{n_t}` with `θ(i) = tr(Π_{i_0} B_1 ⋯ Π_{i_ℓ} c)`. -/
private lemma trace_wordProd_pow {A : Module.End Ω U} (sd : SpectralData A) {ℓ : ℕ}
    (B : Fin ℓ → Module.End Ω U) (c : Module.End Ω U) (n : Fin (ℓ + 1) → ℕ) :
    LinearMap.trace Ω U (wordProd (fun t => A ^ n t) B * c) =
      ∑ i : Fin (ℓ + 1) → Fin sd.q, LinearMap.trace Ω U (blockProd sd.proj B i * c) *
        ∏ t, sd.eig (i t) ^ n t := by
  have : (fun t => A ^ n t) = fun t => ∑ a, sd.eig a ^ n t • sd.proj a := by
    funext t; exact sd.pow_eq _
  rw [this, wordProd_expand, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]

/-- The additive homomorphism `n ↦ ∑_t n_t c_t` on `ℤ^{ℓ+1}`. -/
private def linFun {k : ℕ} (c : Fin k → ℤ) : (Fin k → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun n => ∑ t, n t * c t) (by
    intro x y; simp [add_mul, Finset.sum_add_distrib])

private lemma linFun_ne_zero {k : ℕ} (c : Fin k → ℤ) (t₀ : Fin k) (h : c t₀ ≠ 0) :
    linFun c ≠ 0 := by
  intro h0
  have := congrArg (fun φ : (Fin k → ℤ) →+ ℤ => φ (Pi.single t₀ 1)) h0
  simp [linFun, Pi.single_apply] at this
  exact h this

/-- A sub-family indexed by a block `S` that has vanishing sum and no vanishing nonempty proper
subsum is a non-degenerate solution (with coefficients and unknowns restricted to `S`). -/
private lemma isNondegSol_of_block {ι : Type} [DecidableEq ι] (Λ : Subgroup Ωˣ) (a x : ι → Ωˣ)
    (hx : ∀ l, x l ∈ Λ) (S : Finset ι) (hS0 : ∑ l ∈ S, (a l : Ω) * (x l : Ω) = 0)
    (hS : ∀ J ⊆ S, J.Nonempty → J ≠ S → ∑ l ∈ J, (a l : Ω) * (x l : Ω) ≠ 0) :
    IsNondegSol Λ (fun l : S => a l.1) (fun l : S => x l.1) := by
  refine ⟨fun l => hx _, ?_, ?_⟩
  · rw [Finset.sum_coe_sort S (fun l => (a l : Ω) * (x l : Ω))]; exact hS0
  · intro J hJ hJu
    have hsum : ∑ l ∈ J, (a l.1 : Ω) * (x l.1 : Ω) =
        ∑ l ∈ J.map (Function.Embedding.subtype _), (a l : Ω) * (x l : Ω) := by
      rw [Finset.sum_map]; rfl
    rw [hsum]
    refine hS _ ?_ (hJ.map) ?_
    · intro l hl
      obtain ⟨l', _, rfl⟩ := Finset.mem_map.1 hl
      exact l'.2
    · intro hEq
      apply hJu
      ext l
      simp only [Finset.mem_univ, iff_true]
      have : l.1 ∈ J.map (Function.Embedding.subtype _) := by rw [hEq]; exact l.2
      obtain ⟨l', hl', he⟩ := Finset.mem_map.1 this
      have : l' = l := Subtype.ext he
      exact this ▸ hl'

/-- Step (3) of Lemma 4.7: if a vanishing sum of nonzero terms indexed by `I ⊕ Fin r` is split
into vanishing blocks each containing at most one index from `I`, then `|I| ≤ r`. -/
private lemma card_le_of_good {ι₁ : Type} [Fintype ι₁] [DecidableEq ι₁] {r : ℕ}
    (t : ι₁ ⊕ Fin r → Ω) (ht : ∀ l, t l ≠ 0)
    (P : Finpartition (Finset.univ : Finset (ι₁ ⊕ Fin r)))
    (hP : ∀ S ∈ P.parts, ∑ l ∈ S, t l = 0)
    (hgood : ∀ S ∈ P.parts, ∀ i j, Sum.inl i ∈ S → Sum.inl j ∈ S → i = j) :
    Fintype.card ι₁ ≤ r := by
  have hex : ∀ i : ι₁, ∃ u : Fin r, Sum.inr u ∈ P.part (Sum.inl i) := by
    intro i
    by_contra hcon
    push Not at hcon
    have hmem : P.part (Sum.inl i) ∈ P.parts := (P.part_mem).2 (Finset.mem_univ _)
    have hsing : P.part (Sum.inl i) = {Sum.inl i} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      refine ⟨P.mem_part (Finset.mem_univ _), ?_⟩
      intro l hl
      rcases l with j | u
      · rw [hgood _ hmem j i hl (P.mem_part (Finset.mem_univ _))]
      · exact absurd hl (hcon u)
    have := hP _ hmem
    rw [hsing, Finset.sum_singleton] at this
    exact ht _ this
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    have hmi : P.part (Sum.inl i) ∈ P.parts := (P.part_mem).2 (Finset.mem_univ _)
    have heq : P.part (Sum.inr (f i)) = P.part (Sum.inl i) := P.part_eq_of_mem hmi (hf i)
    have hmj : P.part (Sum.inl j) ∈ P.parts := (P.part_mem).2 (Finset.mem_univ _)
    have heq' : P.part (Sum.inr (f j)) = P.part (Sum.inl j) := P.part_eq_of_mem hmj (hf j)
    rw [hij] at heq
    have hj : Sum.inl j ∈ P.part (Sum.inl i) := by
      rw [← heq, heq']; exact P.mem_part (Finset.mem_univ _)
    exact hgood _ hmi i j (P.mem_part (Finset.mem_univ _)) hj
  simpa using Fintype.card_le_of_injective f hinj

variable {Γ : Subgroup Ωˣ} {T : Set (Module.End Ω U)}

/-- Steps (2)–(4) of Lemma 4.7: for fixed `c ∈ T`, at most `r = dim U` index tuples have
`θ(i) = tr(Π_{i_0} B_1 Π_{i_1} ⋯ B_ℓ Π_{i_ℓ} c) ≠ 0`. -/
private lemma card_theta_le (hUE : UnitEquationChar0) (hDM : DerksenMasserCharP)
    (hRad : RadicalFG) [IsAlgClosed Ω] [FiniteDimensional Ω U]
    (hT : CornerSetting Γ T) {A : Module.End Ω U} (hA : A ∈ T) (hAs : IsSteady A)
    (sd : SpectralData A) {ℓ : ℕ} (B : Fin ℓ → Module.End Ω U) (hB : ∀ t, B t ∈ T)
    {c : Module.End Ω U} (hc : c ∈ T) :
    Nat.card {i : Fin (ℓ + 1) → Fin sd.q //
      LinearMap.trace Ω U (blockProd sd.proj B i * c) ≠ 0} ≤ Module.finrank Ω U := by
  classical
  set r := Module.finrank Ω U
  set θ : (Fin (ℓ + 1) → Fin sd.q) → Ω :=
    fun i => LinearMap.trace Ω U (blockProd sd.proj B i * c) with hθ
  -- the eigenvalues of `A` as elements of `Γ`
  have hL : ∀ a, ∃ g : Γ, ((g : Ωˣ) : Ω) = sd.eig a := fun a => by
    obtain ⟨γ, hγ, he⟩ := hT.eig_mem A hA (sd.eig a) ((sd.hasEigenvalue_iff _).2 ⟨a, rfl⟩)
    exact ⟨⟨γ, hγ⟩, he⟩
  choose L hL using hL
  let ι₁ := {i // θ i ≠ 0}
  let aU : ι₁ ⊕ Fin r → Ωˣ := fun l => Sum.elim (fun i => Units.mk0 (θ i.1) i.2) (fun _ => -1) l
  let X : (Fin (ℓ + 1) → ℕ) → (Fin (ℓ + 1) → Fin sd.q) → Γ := fun n i => ∏ t, L (i t) ^ n t
  let xU : (Fin (ℓ + 1) → ℕ) → (Fin r → Ωˣ) → ι₁ ⊕ Fin r → Ωˣ :=
    fun n γ l => Sum.elim (fun i => ((X n i.1 : Γ) : Ωˣ)) γ l
  let Q := {p : Finset (ι₁ ⊕ Fin r) × ι₁ × ι₁ //
    p.2.1 ≠ p.2.2 ∧ Sum.inl p.2.1 ∈ p.1 ∧ Sum.inl p.2.2 ∈ p.1}
  -- step (4): a homomorphism `Γ → ℤ` detecting an infinite-order eigenvalue ratio
  have hpi : ∀ p : Q, ∃ π : Γ →* Multiplicative ℤ, ∃ t₀ : Fin (ℓ + 1),
      Multiplicative.toAdd (π (L (p.1.2.1.1 t₀) / L (p.1.2.2.1 t₀))) ≠ 0 := by
    intro p
    have hne : p.1.2.1.1 ≠ p.1.2.2.1 := fun h => p.2.1 (Subtype.ext h)
    obtain ⟨t₀, ht₀⟩ : ∃ t, p.1.2.1.1 t ≠ p.1.2.2.1 t := by
      by_contra h; push Not at h; exact hne (funext h)
    set g : Γ := L (p.1.2.1.1 t₀) / L (p.1.2.2.1 t₀) with hg
    have hinf : ¬ IsOfFinOrder (g : Ωˣ) := by
      rw [isOfFinOrder_iff_pow_eq_one]
      rintro ⟨m, hm, hgm⟩
      apply hAs.2 (sd.eig (p.1.2.1.1 t₀)) (sd.eig (p.1.2.2.1 t₀))
        ((sd.hasEigenvalue_iff _).2 ⟨_, rfl⟩) ((sd.hasEigenvalue_iff _).2 ⟨_, rfl⟩)
        (fun h => ht₀ (sd.eig_injective h)) m hm
      have := congrArg (fun u : Ωˣ => (u : Ω)) hgm
      simpa [g, hL, div_pow] using this
    obtain ⟨π, hπ⟩ := Subgroup.FG.exists_hom_ne_one hT.fg g.2 hinf
    refine ⟨π, t₀, ?_⟩
    intro h0
    have h1 : π g = Multiplicative.ofAdd 0 := by rw [← h0]; rfl
    exact hπ (by rw [Subtype.coe_eta]; exact h1.trans ofAdd_zero)
  choose π t₀ hπ using hpi
  let φ : Q → (Fin (ℓ + 1) → ℤ) →+ ℤ := fun p =>
    linFun (fun t => Multiplicative.toAdd (π p (L (p.1.2.1.1 t) / L (p.1.2.2.1 t))))
  let F : Q → Set ℤ := fun p => {z : ℤ | ∃ x : p.1.1 → Ωˣ,
    ∃ hx : IsNondegSol Γ (fun l : p.1.1 => aU l.1) x,
      Multiplicative.toAdd (π p ⟨x ⟨Sum.inl p.1.2.1, p.2.2.1⟩ / x ⟨Sum.inl p.1.2.2, p.2.2.2⟩,
        Γ.div_mem (hx.1 _) (hx.1 _)⟩) = z}
  have hF : ∀ p, Sparse (F p) := fun p => sparse_ratios hUE hDM hRad Γ hT.fg _ (π p) _ _
  let e := (Fintype.equivFin Q).symm
  obtain ⟨n, hn1, hav⟩ := exists_pos_avoid (fun u => φ (e u))
    (fun u => linFun_ne_zero _ (t₀ (e u)) (hπ (e u))) (fun u => F (e u)) (fun u => hF _)
  let nN : Fin (ℓ + 1) → ℕ := fun t => (n t).toNat
  have hnN : ∀ t, 1 ≤ nN t := fun t => by have := hn1 t; simp only [nN]; omega
  -- step (2): the trace identity (4.2)
  have hY : wordProd (fun t => A ^ nN t) B * c ∈ T :=
    hT.mul_mem _ (wordProd_mem hT.mul_mem _ _
      (fun t => pow_mem_of_mul_mem hT.mul_mem hA _ (hnN t)) hB) _ hc
  obtain ⟨γ, hγ, htr⟩ := hT.trace_eq_sum hY
  rw [trace_wordProd_pow] at htr
  let tn : ι₁ ⊕ Fin r → Ω := fun l => (aU l : Ω) * (xU nN γ l : Ω)
  have htn_inl : ∀ i : ι₁, tn (Sum.inl i) = θ i.1 * ∏ t, sd.eig (i.1 t) ^ nN t := by
    intro i; simp [tn, aU, xU, X, hL]
  have htn_inr : ∀ u, tn (Sum.inr u) = -(γ u : Ω) := by
    intro u; simp [tn, aU, xU]
  have hne : ∀ l, tn l ≠ 0 := fun l => mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hsum : ∑ l, tn l = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [htn_inl, htn_inr, Finset.sum_neg_distrib]
    have hs : ∑ i : ι₁, θ i.1 * ∏ t, sd.eig (i.1 t) ^ nN t =
        ∑ i, θ i * ∏ t, sd.eig (i t) ^ nN t := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun i => θ i ≠ 0)) (by simp)
        (fun i => θ i * ∏ t, sd.eig (i t) ^ nN t)]
      exact Finset.sum_filter_of_ne (fun i _ h => left_ne_zero_of_mul h)
    rw [hs, htr, add_neg_cancel]
  obtain ⟨P, hP⟩ := exists_nondeg_partition tn hne hsum
  -- step (4) continued: `n` is good
  have hgood : ∀ S ∈ P.parts, ∀ i j : ι₁, Sum.inl i ∈ S → Sum.inl j ∈ S → i = j := by
    intro S hS i j hi hj
    by_contra hij
    let p : Q := ⟨(S, i, j), hij, hi, hj⟩
    apply hav (e.symm p)
    rw [e.apply_symm_apply]
    refine ⟨fun l => xU nN γ l.1, isNondegSol_of_block Γ aU (xU nN γ) ?_ S
      (hP S hS).1 (hP S hS).2, ?_⟩
    · intro l
      rcases l with i | u
      · exact (X nN i.1).2
      · exact hγ u
    · show Multiplicative.toAdd (π p (X nN i.1 / X nN j.1)) = ∑ t, n t * _
      simp only [X, ← Finset.prod_div_distrib, ← div_pow, map_prod, map_pow, toAdd_prod,
        toAdd_pow, nsmul_eq_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h0 : (0 : ℤ) ≤ n t := by linarith [hn1 t]
      simp only [nN, Int.toNat_of_nonneg h0]; rfl
  -- step (3)
  rw [Nat.card_eq_fintype_card]
  exact card_le_of_good tn hne P (fun S hS => (hP S hS).1) hgood

/-- **Lemma 4.7.** -/
theorem CornerSetting.ncard_blockProd_ne_zero_le (hUE : UnitEquationChar0)
    (hDM : DerksenMasserCharP) (hRad : RadicalFG) [IsAlgClosed Ω] [FiniteDimensional Ω U]
    (hT : CornerSetting Γ T) {A : Module.End Ω U} (hA : A ∈ T) (hAs : IsSteady A)
    (sd : SpectralData A) {ℓ : ℕ} (B : Fin ℓ → Module.End Ω U) (hB : ∀ t, B t ∈ T) :
    {i : Fin (ℓ + 1) → Fin sd.q | blockProd sd.proj B i ≠ 0}.ncard ≤
      Module.finrank Ω U ^ 3 := by
  classical
  -- step (1): a basis `x_1, …, x_{r²}` of `End U` inside `T`, and the trace form
  obtain ⟨m, x, hxT, hli, hsp⟩ := exists_basis_subset hT.span_eq_top
  have hm : m = Module.finrank Ω U * Module.finrank Ω U := by
    have h := finrank_span_eq_card hli
    rw [hsp, finrank_top, Fintype.card_fin] at h
    rw [← h]
    exact Module.finrank_linearMap Ω Ω U U
  calc {i : Fin (ℓ + 1) → Fin sd.q | blockProd sd.proj B i ≠ 0}.ncard
      ≤ (Finset.univ.biUnion fun κ : Fin m => Finset.univ.filter fun i =>
          LinearMap.trace Ω U (blockProd sd.proj B i * x κ) ≠ 0).card := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
        intro i hi
        simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true,
          Finset.coe_filter, Set.mem_iUnion, Set.mem_ofPred_eq]
        by_contra h
        push Not at h
        exact hi (eq_zero_of_forall_trace_mul_eq_zero (C := Set.range x) hsp
          (by rintro _ ⟨κ, rfl⟩; exact h κ (Finset.mem_univ _)))
    _ ≤ ∑ κ : Fin m, (Finset.univ.filter fun i =>
          LinearMap.trace Ω U (blockProd sd.proj B i * x κ) ≠ 0).card := Finset.card_biUnion_le
    _ ≤ ∑ _κ : Fin m, Module.finrank Ω U := Finset.sum_le_sum fun κ _ => by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact card_theta_le hUE hDM hRad hT hA hAs sd B hB (hxT κ)
    _ = Module.finrank Ω U ^ 3 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hm]
        ring

end MazowieckiPuchSmertnig2502
