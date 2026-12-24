module

public import Refinement
public import SteadyP1
public import Steady
public import GammaFacts
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Separating: Lemma 4.10 (a separating steady element)

Fix a steady `A* ∈ T` with the maximal number `s` of distinct eigenvalues among steady elements
of `T` (`≤ dim U`; steady elements exist by Lemma 4.6(a)), with eigenspaces `V_1, …, V_s`.

* **(P1)** every steady `B ∈ T` acts on each `V_j` as a scalar: otherwise some
  `A*^k B^{k'}` (`k, k' ≥ 1` avoiding finitely many lines through `0` in `ℤ²`, found among
  `(1, 1), (1, 2), …`) would be steady with `≥ s + 1` distinct eigenvalues;
* **(P2)** every `B ∈ T` permutes `V_1, …, V_s`: by Lemma 4.8 for `(A*, B)`, and (P1) applied to
  `(B^{ω-1} A* B)^ω` which would otherwise have two different scalars on one `V_j`.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]
  {Γ : Subgroup Ωˣ} {T : Set (Module.End Ω U)}


private theorem numEig_le_finrank [FiniteDimensional Ω U] (g : Module.End Ω U) :
    numEig g ≤ Module.finrank Ω U := by
  classical
  unfold numEig
  calc {μ | g.HasEigenvalue μ}.ncard
      ≤ (↑(g.charpoly.roots.toFinset) : Set Ω).ncard := by
        apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
        intro μ hμ
        have := (Module.End.hasEigenvalue_iff_isRoot_charpoly g μ).1 hμ
        simp only [Finset.mem_coe, Multiset.mem_toFinset]
        exact (Polynomial.mem_roots (Polynomial.Monic.ne_zero (LinearMap.charpoly_monic g))).2 this
    _ = g.charpoly.roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ g.charpoly.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.charpoly.natDegree := Polynomial.card_roots' _
    _ = Module.finrank Ω U := LinearMap.charpoly_natDegree g

private theorem pow_mem (hT : CornerSetting Γ T) {A : Module.End Ω U} (hA : A ∈ T) :
    ∀ n : ℕ, A ^ (n + 1) ∈ T
  | 0 => by simpa using hA
  | n + 1 => by rw [pow_succ]; exact hT.mul_mem _ (pow_mem hT hA n) _ hA

private theorem exists_steady_mem [Nontrivial U] [FiniteDimensional Ω U]
    (hT : CornerSetting Γ T) {ω : ℕ} (hω : 2 ≤ ω) (hωT : ∀ A ∈ T, IsSteady (A ^ ω)) :
    ∃ A ∈ T, IsSteady A := by
  have hne : T.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := hT.span_eq_top
    rw [h, Submodule.span_empty] at this
    exact bot_ne_top this
  obtain ⟨A, hA⟩ := hne
  obtain ⟨n, rfl⟩ : ∃ n, ω = n + 1 := ⟨ω - 1, by omega⟩
  exact ⟨A ^ (n + 1), pow_mem hT hA n, hωT A hA⟩

private theorem exists_max_steady [Nontrivial U] [FiniteDimensional Ω U]
    (hT : CornerSetting Γ T) {ω : ℕ} (hω : 2 ≤ ω) (hωT : ∀ A ∈ T, IsSteady (A ^ ω)) :
    ∃ A ∈ T, IsSteady A ∧ ∀ B ∈ T, IsSteady B → numEig B ≤ numEig A := by
  classical
  let P : ℕ → Prop := fun n => ∃ A ∈ T, IsSteady A ∧ numEig A = n
  obtain ⟨A₀, hA₀, hA₀s⟩ := exists_steady_mem hT hω hωT
  have hex : P (numEig A₀) := ⟨A₀, hA₀, hA₀s, rfl⟩
  have hb : ∀ n, P n → n ≤ Module.finrank Ω U := by
    rintro n ⟨A, -, -, rfl⟩; exact numEig_le_finrank A
  obtain ⟨A, hA, hAs, hAn⟩ := Nat.findGreatest_spec (hb _ hex) hex
  refine ⟨A, hA, hAs, fun B hB hBs => ?_⟩
  rw [hAn]
  exact Nat.le_findGreatest (numEig_le_finrank B) ⟨B, hB, hBs, rfl⟩



private theorem perm_of_map_le [FiniteDimensional Ω U] {q : ℕ} (V : Fin q → Submodule Ω U)
    (hind : iSupIndep V) (htop : ⨆ j, V j = ⊤) (hne : ∀ j, V j ≠ ⊥) {B : Module.End Ω U}
    (hB : IsUnit B) (ϑ : Fin q → Fin q) (h : ∀ j, (V j).map B ≤ V (ϑ j)) :
    ∃ σ : Equiv.Perm (Fin q), ∀ j, (V j).map B = V (σ j) := by
  classical
  have hBb : Function.Bijective B := (Module.End.isUnit_iff B).1 hB
  have hsurj : Function.Surjective ϑ := by
    intro k
    by_contra hk
    push Not at hk
    apply hne k
    have hle : (⊤ : Submodule Ω U) ≤ ⨆ (i) (_ : i ≠ k), V i := by
      calc (⊤ : Submodule Ω U) = (⊤ : Submodule Ω U).map B := by
            rw [Submodule.map_top, LinearMap.range_eq_top.2 hBb.2]
        _ = ⨆ j, (V j).map B := by rw [← htop, Submodule.map_iSup]
        _ ≤ ⨆ (i) (_ : i ≠ k), V i := iSup_le fun j =>
            (h j).trans (le_iSup₂_of_le (f := fun i (_ : i ≠ k) => V i) (ϑ j) (hk j) le_rfl)
    exact (hind k).eq_bot_of_le (le_top.trans hle)
  have hbij : Function.Bijective ϑ := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  let σ := Equiv.ofBijective ϑ hbij
  refine ⟨σ, ?_⟩
  have hdim : ∀ j, Module.finrank Ω ((V j).map B) = Module.finrank Ω (V j) := fun j =>
    (Submodule.equivMapOfInjective B hBb.1 (V j)).finrank_eq.symm
  have hle : ∀ j ∈ Finset.univ, Module.finrank Ω (V j) ≤ Module.finrank Ω (V (σ j)) := by
    intro j _
    rw [← hdim j]; exact Submodule.finrank_mono (h j)
  have hsum : ∑ j, Module.finrank Ω (V j) = ∑ j, Module.finrank Ω (V (σ j)) :=
    (Equiv.sum_comp σ (fun j => Module.finrank Ω (V j))).symm
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
  intro j
  exact Submodule.eq_of_le_of_finrank_eq (h j) ((hdim j).trans (heq j (Finset.mem_univ _)))


private theorem SpectralData.proj_apply_of_mem {g : Module.End Ω U} (sd : SpectralData g)
    {a : Fin sd.q} {v : U} (hv : v ∈ Module.End.eigenspace g (sd.eig a)) (k : Fin sd.q) :
    sd.proj k v = if a = k then v else 0 := by
  rw [← sd.range_proj a] at hv
  obtain ⟨w, rfl⟩ := hv
  rw [← Module.End.mul_apply, sd.proj_mul k a]
  by_cases hak : a = k
  · subst hak; simp
  · simp [hak, Ne.symm hak]

/-- Combinatorial core of (P2): if `B` maps each refinement piece `Y_c ⊆ V_{j(c)}` onto
`Y_{σ(c)}` and `j(σ c)` only depends on `j(c)`, then `B` maps every `V_k` into one `V_{ϑ k}`. -/
private theorem exists_map_le {g : Module.End Ω U} (sd : SpectralData g) {m : ℕ}
    (Y : Fin m → Submodule Ω U) (σ : Equiv.Perm (Fin m)) (hYtop : ⨆ c, Y c = ⊤)
    (j : Fin m → Fin sd.q) (hYj : ∀ c, Y c ≤ Module.End.eigenspace g (sd.eig (j c)))
    {B : Module.End Ω U} (hBY : ∀ c, (Y c).map B = Y (σ c))
    (hdep : ∀ c c', j c = j c' → j (σ c) = j (σ c')) :
    ∃ ϑ : Fin sd.q → Fin sd.q, ∀ k,
      (Module.End.eigenspace g (sd.eig k)).map B ≤ Module.End.eigenspace g (sd.eig (ϑ k)) := by
  classical
  let ϑ : Fin sd.q → Fin sd.q := fun k =>
    if h : ∃ c, j c = k then j (σ h.choose) else k
  refine ⟨ϑ, fun k => ?_⟩
  have key : ∀ v : U, B (sd.proj k v) ∈ Module.End.eigenspace g (sd.eig (ϑ k)) := by
    intro v
    have hv : v ∈ ⨆ c, Y c := hYtop ▸ Submodule.mem_top
    induction hv using Submodule.iSup_induction' with
    | mem c y hy =>
      rw [sd.proj_apply_of_mem (hYj c hy) k]
      by_cases hc : j c = k
      · rw [if_pos hc]
        have hex : ∃ c, j c = k := ⟨c, hc⟩
        have hϑ : ϑ k = j (σ c) := by
          simp only [ϑ, dif_pos hex]
          exact hdep _ _ (hex.choose_spec.trans hc.symm)
        rw [hϑ]
        apply hYj (σ c)
        rw [← hBY c]
        exact Submodule.mem_map_of_mem hy
      · rw [if_neg hc, map_zero]; exact Submodule.zero_mem _
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  rintro _ ⟨v, hv, rfl⟩
  have : sd.proj k v = v := by simpa using sd.proj_apply_of_mem hv k
  rw [← this]
  exact key v


private theorem spectral_iSup_eq_top {g : Module.End Ω U} (hg : IsDiag g) (sd : SpectralData g) :
    ⨆ j, Module.End.eigenspace g (sd.eig j) = ⊤ := by
  rw [eq_top_iff, ← hg]
  refine iSup_le fun μ => ?_
  by_cases hμ : Module.End.eigenspace g μ = ⊥
  · rw [hμ]; exact bot_le
  · obtain ⟨a, rfl⟩ := (sd.hasEigenvalue_iff μ).1 (Module.End.hasEigenvalue_iff.2 hμ)
    exact le_iSup (fun j => Module.End.eigenspace g (sd.eig j)) a

private theorem spectral_ne_bot {g : Module.End Ω U} (sd : SpectralData g) (j : Fin sd.q) :
    Module.End.eigenspace g (sd.eig j) ≠ ⊥ := by
  rw [← sd.range_proj j]
  exact fun h => sd.proj_ne_zero j (LinearMap.range_eq_bot.1 h)

private theorem pow_apply_of_eq_smul {f : Module.End Ω U} {v : U} {x : Ω} (h : f v = x • v) :
    ∀ m : ℕ, (f ^ m) v = x ^ m • v
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, Module.End.mul_apply, h, map_smul, pow_apply_of_eq_smul h m, smul_smul,
      pow_succ, mul_comm]

/-- Key step of (P2): with `B' = B^{ω-1} A* B`, the scalars of `(B')^ω` on the pieces `Y_c` force
`j(σ c)` to depend only on `j(c)`. -/
private theorem dep_of_P1 (hT : CornerSetting Γ T) {ω : ℕ} (hω : 2 ≤ ω)
    (hωT : ∀ A ∈ T, IsSteady (A ^ ω)) {A : Module.End Ω U} (hA : A ∈ T) (hAs : IsSteady A)
    (hP1 : ∀ B ∈ T, IsSteady B → ∀ μ, ∃ c : Ω, ∀ v ∈ Module.End.eigenspace A μ, B v = c • v)
    (sd : SpectralData A) {B : Module.End Ω U} (hB : B ∈ T) {m : ℕ}
    (Y : Fin m → Submodule Ω U) (σ : Equiv.Perm (Fin m)) (hYne : ∀ c, Y c ≠ ⊥)
    (j : Fin m → Fin sd.q) (hYj : ∀ c, Y c ≤ Module.End.eigenspace A (sd.eig (j c)))
    (hBY : ∀ c, (Y c).map B = Y (σ c)) :
    ∀ c c', j c = j c' → j (σ c) = j (σ c') := by
  classical
  intro c c' hcc'
  obtain ⟨n, rfl⟩ : ∃ n, ω = n + 2 := ⟨ω - 2, by omega⟩
  have hBω : B ^ (n + 2) ∈ T := pow_mem hT hB (n + 1)
  obtain ⟨δ, hδ⟩ := hP1 _ hBω (hωT B hB) (sd.eig (j c))
  have hB' : B ^ (n + 1) * A * B ∈ T :=
    hT.mul_mem _ (hT.mul_mem _ (pow_mem hT hB n) _ hA) _ hB
  have hB'ω : (B ^ (n + 1) * A * B) ^ (n + 2) ∈ T := pow_mem hT hB' (n + 1)
  obtain ⟨e, he⟩ := hP1 _ hB'ω (hωT _ hB') (sd.eig (j c))
  have hBinj : Function.Injective B := ((Module.End.isUnit_iff B).1 (hT.isUnit B hB)).1
  have hAinj : Function.Injective A := ((Module.End.isUnit_iff A).1 (hT.isUnit A hA)).1
  have hBωinj : Function.Injective (B ^ (n + 2)) :=
    ((Module.End.isUnit_iff _).1 (hT.isUnit _ hBω)).1
  -- for a nonzero `v ∈ Y d` with `j d = j c`, `(αδ)^ω = e` where `α = λ_{j(σ d)}`
  have key : ∀ d, j d = j c → ∃ α : Ω, α ≠ 0 ∧ δ ≠ 0 ∧ α = sd.eig (j (σ d)) ∧
      (α * δ) ^ (n + 2) = e := by
    intro d hd
    obtain ⟨v, hvY, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hYne d)
    have hvV : v ∈ Module.End.eigenspace A (sd.eig (j c)) := hd ▸ hYj d hvY
    have hBvY : B v ∈ Y (σ d) := hBY d ▸ Submodule.mem_map_of_mem hvY
    have hABv : A (B v) = sd.eig (j (σ d)) • B v :=
      Module.End.mem_eigenspace_iff.1 (hYj (σ d) hBvY)
    have hδv : (B ^ (n + 2)) v = δ • v := hδ v hvV
    have hB'v : (B ^ (n + 1) * A * B) v = (sd.eig (j (σ d)) * δ) • v := by
      rw [Module.End.mul_apply, Module.End.mul_apply, hABv, map_smul, ← Module.End.mul_apply,
        ← pow_succ, hδv, smul_smul]
    have h1 := pow_apply_of_eq_smul hB'v (n + 2)
    rw [he v hvV] at h1
    refine ⟨_, ?_, ?_, rfl, (smul_left_injective Ω hv0 h1).symm⟩
    · intro h0
      rw [h0, zero_smul] at hABv
      exact hv0 (hBinj (by rw [map_zero]; exact hAinj (by rw [map_zero]; exact hABv)))
    · intro h0
      rw [h0, zero_smul] at hδv
      exact hv0 (hBωinj (by rw [map_zero]; exact hδv))
  obtain ⟨α, hα0, hδ0, rfl, hαe⟩ := key c rfl
  obtain ⟨α', hα'0, -, hα', hα'e⟩ := key c' hcc'.symm
  apply sd.eig_injective
  rw [← hα']
  by_contra hne
  refine hAs.2 _ _ ((sd.hasEigenvalue_iff _).2 ⟨_, rfl⟩) ((sd.hasEigenvalue_iff _).2 ⟨_, hα'.symm⟩)
    hne (n + 2) (by omega) ?_
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ hα'0)]
  have : (sd.eig (j (σ c)) * δ) ^ (n + 2) = (α' * δ) ^ (n + 2) := hαe.trans hα'e.symm
  rw [mul_pow, mul_pow] at this
  exact mul_right_cancel₀ (pow_ne_zero _ hδ0) this

/-- (P1) for a steady `A ∈ T` with the maximal number of eigenvalues. -/
private theorem P1 (hUE : UnitEquationChar0)
    (hDM : DerksenMasserCharP) (hRad : RadicalFG) [IsAlgClosed Ω] [FiniteDimensional Ω U]
    (hT : CornerSetting Γ T) {A : Module.End Ω U} (hA : A ∈ T) (hAs : IsSteady A)
    (hmax : ∀ B ∈ T, IsSteady B → numEig B ≤ numEig A)
    {B : Module.End Ω U} (hB : B ∈ T) (hBs : IsSteady B) (μ : Ω) :
    ∃ c : Ω, ∀ v ∈ Module.End.eigenspace A μ, B v = c • v :=
  hT.steady_scalar_of_max hUE hDM hRad hA hAs hmax hB hBs μ

/-- (P2) for a steady `A ∈ T` with the maximal number of eigenvalues. -/
private theorem P2 (hUE : UnitEquationChar0)
    (hDM : DerksenMasserCharP) (hRad : RadicalFG) [IsAlgClosed Ω] [FiniteDimensional Ω U]
    (hT : CornerSetting Γ T) {ω : ℕ} (hω : 2 ≤ ω)
    (hωT : ∀ A ∈ T, IsSteady (A ^ ω)) {A : Module.End Ω U} (hA : A ∈ T) (hAs : IsSteady A)
    (hP1 : ∀ B ∈ T, IsSteady B → ∀ μ, ∃ c : Ω, ∀ v ∈ Module.End.eigenspace A μ, B v = c • v)
    (sd : SpectralData A)
    {B : Module.End Ω U} (hB : B ∈ T) :
    ∃ σ : Equiv.Perm (Fin sd.q), ∀ j,
      (Module.End.eigenspace A (sd.eig j)).map B = Module.End.eigenspace A (sd.eig (σ j)) := by
  classical
  obtain ⟨m, Y, σ, hYint, hYne, hYeig, hBY⟩ :=
    hT.exists_permuted_refinement hUE hDM hRad hA hAs hB
  have hj : ∀ c, ∃ a, Y c ≤ Module.End.eigenspace A (sd.eig a) := by
    intro c
    obtain ⟨μ, hμ, hle⟩ := hYeig c
    obtain ⟨a, rfl⟩ := (sd.hasEigenvalue_iff μ).1 hμ
    exact ⟨a, hle⟩
  choose j hYj using hj
  obtain ⟨ϑ, hϑ⟩ := exists_map_le sd Y σ hYint.submodule_iSup_eq_top j hYj hBY
    (dep_of_P1 hT hω hωT hA hAs hP1 sd hB Y σ hYne j hYj hBY)
  exact perm_of_map_le (fun k => Module.End.eigenspace A (sd.eig k))
    ((Module.End.eigenspaces_iSupIndep A).comp sd.eig_injective)
    (spectral_iSup_eq_top hAs.1 sd) (spectral_ne_bot sd) (hT.isUnit B hB) ϑ hϑ

/-- **Lemma 4.10.** -/
theorem CornerSetting.exists_separating_decomposition (hUE : UnitEquationChar0)
    (hDM : DerksenMasserCharP) (hRad : RadicalFG) [IsAlgClosed Ω] [FiniteDimensional Ω U]
    [Nontrivial U] (hT : CornerSetting Γ T) {ω : ℕ} (hω : 2 ≤ ω)
    (hωT : ∀ A ∈ T, IsSteady (A ^ ω)) :
    ∃ (s : ℕ) (V : Fin s → Submodule Ω U), DirectSum.IsInternal V ∧ (∀ j, V j ≠ ⊥) ∧
      (∀ B ∈ T, IsSteady B → ∀ j, ∃ c : Ω, ∀ v ∈ V j, B v = c • v) ∧
      (∀ B ∈ T, ∃ σ : Equiv.Perm (Fin s), ∀ j, (V j).map B = V (σ j)) := by
  classical
  obtain ⟨A, hA, hAs, hmax⟩ := exists_max_steady hT hω hωT
  obtain ⟨sd⟩ := IsDiag.nonempty_spectralData hAs.1
  refine ⟨sd.q, fun j => Module.End.eigenspace A (sd.eig j), ?_, ?_, ?_, ?_⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨(Module.End.eigenspaces_iSupIndep A).comp sd.eig_injective,
      spectral_iSup_eq_top hAs.1 sd⟩
  · exact spectral_ne_bot sd
  · intro B hB hBs j
    exact P1 hUE hDM hRad hT hA hAs hmax hB hBs (sd.eig j)
  · intro B hB
    exact P2 hUE hDM hRad hT hω hωT hA hAs
      (fun B hB hBs μ => P1 hUE hDM hRad hT hA hAs hmax hB hBs μ) sd hB

end MazowieckiPuchSmertnig2502
