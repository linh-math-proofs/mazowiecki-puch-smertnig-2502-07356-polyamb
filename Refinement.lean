module

public import BlockBound
public import RefineSeq
public import RefineSpan
public import Steady
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Refinement: Lemma 4.8 and Corollary 4.9 (refinements permuted by an element of `T`)

**Lemma 4.8** (`CornerSetting.exists_permuted_refinement`). Let `A ∈ T` be steady with
eigenspaces `W_1, …, W_q`, and `B ∈ T`.  Then `U = ⊕_c Y_c` into finitely many nonzero subspaces,
each inside some `W_a`, permuted by `B`: `B Y_c = Y_{σ(c)}`.  Take
`W(m) = {v : B^t v ∈ W_{m_t} ∀ t}` for sequences `m ∈ [q]^ℕ`; the sum is direct (minimal
relation argument), and the `W(m)` span `U` because the number of nonzero
`B(i) = Π_{i_ℓ} B Π_{i_{ℓ-1}} ⋯ B Π_{i_0}` is bounded by Lemma 4.7
(`CornerSetting.ncard_blockProd_ne_zero_le`) and nondecreasing in `ℓ`, hence eventually constant,
giving unique extensions.

**Corollary 4.9.** If `A, B ∈ T` are both steady, `B` maps every eigenspace of `A` onto itself
(`CornerSetting.map_eigenspace_of_steady`; apply Lemma 4.8 and Lemma 4.6(b) with `k` the order
of `σ`), and `A B = B A` (`CornerSetting.commute_of_steady`).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]
  {Γ : Subgroup Ωˣ} {T : Set (Module.End Ω U)}

/-! ## Lemma 4.8: a generic permutation argument -/

/-- An independent spanning family of nonzero subspaces, with `B W_j ⊆ W_{ϑ j}` for an
invertible `B`, is permuted by `B`: `ϑ` is a bijection and `B W_j = W_{ϑ j}` (dimension count). -/
private theorem perm_of_map_le' [FiniteDimensional Ω U] {q : ℕ} (V : Fin q → Submodule Ω U)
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

/-- Lemma 4.8, steps (iii)–(iv) in abstract form: an independent spanning family `W_i` (any index
type) with `B W_i ⊆ W_{s i}` for invertible `B` has finitely many nonzero members, and these are
permuted by `B`. -/
private theorem exists_perm_of_family [FiniteDimensional Ω U] {ι : Type} (W : ι → Submodule Ω U)
    (hind : iSupIndep W) (htop : ⨆ i, W i = ⊤) {B : Module.End Ω U} (hB : IsUnit B)
    (s : ι → ι) (h : ∀ i, (W i).map B ≤ W (s i)) :
    ∃ (m : ℕ) (e : Fin m → ι) (σ : Equiv.Perm (Fin m)),
      iSupIndep (W ∘ e) ∧ ⨆ c, W (e c) = ⊤ ∧ (∀ c, W (e c) ≠ ⊥) ∧
      ∀ c, (W (e c)).map B = W (e (σ c)) := by
  classical
  have hBb : Function.Bijective B := (Module.End.isUnit_iff B).1 hB
  have hfin : {i | W i ≠ ⊥}.Finite := Submodule.finite_ne_bot_of_iSupIndep hind
  let C := hfin.toFinset
  have hC : ∀ i, i ∈ C ↔ W i ≠ ⊥ := fun i => by simp [C]
  let eq : C ≃ Fin C.card := C.equivFin
  let e : Fin C.card → ι := fun k => (eq.symm k).1
  have he : Function.Injective e := Subtype.val_injective.comp eq.symm.injective
  have hmemC : ∀ k, W (e k) ≠ ⊥ := fun k => (hC _).1 (eq.symm k).2
  have hsC : ∀ i, W i ≠ ⊥ → W (s i) ≠ ⊥ := by
    intro i hi hs
    apply hi
    have h0 : (W i).map B = (⊥ : Submodule Ω U).map B := by
      rw [Submodule.map_bot]; exact le_bot_iff.1 (hs ▸ h i)
    exact Submodule.map_injective_of_injective hBb.1 h0
  let ϑ : Fin C.card → Fin C.card := fun k => eq ⟨s (e k), (hC _).2 (hsC _ (hmemC k))⟩
  have hϑ : ∀ k, e (ϑ k) = s (e k) := by intro k; simp [ϑ, e]
  have hind' : iSupIndep (W ∘ e) := hind.comp he
  have htop' : ⨆ k, W (e k) = ⊤ := by
    rw [eq_top_iff, ← htop]
    refine iSup_le fun i => ?_
    by_cases hi : W i = ⊥
    · simp [hi]
    · have hiC : i ∈ C := (hC i).2 hi
      have hei : e (eq ⟨i, hiC⟩) = i := by simp [e]
      exact le_iSup_of_le (f := fun k => W (e k)) (eq ⟨i, hiC⟩) (by rw [hei])
  obtain ⟨σ, hσ⟩ := perm_of_map_le' (W ∘ e) hind' htop' hmemC hB ϑ
    (fun k => by simpa [Function.comp, hϑ] using h (e k))
  exact ⟨_, e, σ, hind', htop', hmemC, hσ⟩

/-- **Lemma 4.8.** -/
theorem CornerSetting.exists_permuted_refinement (hUE : UnitEquationChar0)
    (hDM : DerksenMasserCharP) (hRad : RadicalFG) [IsAlgClosed Ω] [FiniteDimensional Ω U]
    (hT : CornerSetting Γ T) {A : Module.End Ω U} (hA : A ∈ T) (hAs : IsSteady A)
    {B : Module.End Ω U} (hB : B ∈ T) :
    ∃ (m : ℕ) (Y : Fin m → Submodule Ω U) (σ : Equiv.Perm (Fin m)),
      DirectSum.IsInternal Y ∧ (∀ c, Y c ≠ ⊥) ∧
      (∀ c, ∃ μ : Ω, A.HasEigenvalue μ ∧ Y c ≤ Module.End.eigenspace A μ) ∧
      ∀ c, (Y c).map B = Y (σ c) := by
  classical
  obtain ⟨sd⟩ := IsDiag.nonempty_spectralData hAs.1
  let E : Fin sd.q → Submodule Ω U := fun a => Module.End.eigenspace A (sd.eig a)
  have hE : iSupIndep E := (Module.End.eigenspaces_iSupIndep A).comp sd.eig_injective
  have hBu := hT.isUnit B hB
  have hBinj : Function.Injective B := ((Module.End.isUnit_iff B).1 hBu).1
  obtain ⟨m, e, σ, hind, htop, hne, hmap⟩ := exists_perm_of_family (seqSpace E B)
    (iSupIndep_seqSpace E hE hBinj) (hT.iSup_seqSpace_eq_top hUE hDM hRad hA hAs sd hB) hBu
    (fun n t => n (t + 1)) (map_seqSpace_le E B)
  refine ⟨m, fun c => seqSpace E B (e c), σ, ?_, hne, ?_, hmap⟩
  · rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨hind, htop⟩
  · intro c
    have hle : seqSpace E B (e c) ≤ Module.End.eigenspace A (sd.eig (e c 0)) := seqSpace_le E B (e c)
    refine ⟨sd.eig (e c 0), Module.End.hasEigenvalue_iff.2 fun h0 => hne c ?_, hle⟩
    exact le_bot_iff.1 (h0 ▸ hle)

/-! ## Corollary 4.9: auxiliary lemmas -/

/-- If `B Y_c = Y_{σ c}` for all `c`, then `B^n Y_c = Y_{σ^n c}`. -/
private lemma map_pow_of_perm {m : ℕ} (Y : Fin m → Submodule Ω U) (σ : Equiv.Perm (Fin m))
    {B : Module.End Ω U} (h : ∀ c, (Y c).map B = Y (σ c)) (n : ℕ) (c : Fin m) :
    (Y c).map (B ^ n) = Y ((σ ^ n) c) := by
  induction n generalizing c with
  | zero => exact Submodule.map_id _
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Submodule.map_comp, h, ih,
      Equiv.Perm.mul_apply]

/-- A permuted family whose permuting map is steady consists of invariant subspaces
(order of `σ` plus Lemma 4.6(b)). -/
private lemma map_le_of_perm [FiniteDimensional Ω U] {m : ℕ} (Y : Fin m → Submodule Ω U)
    (σ : Equiv.Perm (Fin m)) {B : Module.End Ω U} (hBs : IsSteady B)
    (h : ∀ c, (Y c).map B = Y (σ c)) (c : Fin m) : (Y c).map B ≤ Y c := by
  have hk : 0 < orderOf σ := orderOf_pos σ
  refine hBs.map_le_of_pow (Y c) hk ?_
  rw [map_pow_of_perm Y σ h, pow_orderOf_eq_one]
  rfl

/-- If `A` is scalar on each `Y_c`, `B` preserves each `Y_c`, and the `Y_c` span `U`, then
`A` and `B` commute. -/
private lemma commute_of_invariant {m : ℕ} (Y : Fin m → Submodule Ω U) {A B : Module.End Ω U}
    (htop : ⨆ c, Y c = ⊤) (hA : ∀ c, ∃ μ : Ω, Y c ≤ Module.End.eigenspace A μ)
    (hB : ∀ c, (Y c).map B ≤ Y c) : Commute A B := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ c, Y c := htop ▸ Submodule.mem_top
  show A (B v) = B (A v)
  refine Submodule.iSup_induction Y (motive := fun v => A (B v) = B (A v)) hv ?_ ?_ ?_
  · intro c y hy
    obtain ⟨μ, hμ⟩ := hA c
    have hBy : B y ∈ Y c := hB c (Submodule.mem_map_of_mem hy)
    rw [Module.End.mem_eigenspace_iff.mp (hμ hBy), Module.End.mem_eigenspace_iff.mp (hμ hy),
      map_smul]
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]

private lemma commute_of_steady_aux (hUE : UnitEquationChar0)
    (hDM : DerksenMasserCharP) (hRad : RadicalFG) [IsAlgClosed Ω] [FiniteDimensional Ω U]
    (hT : CornerSetting Γ T) {A B : Module.End Ω U} (hA : A ∈ T) (hB : B ∈ T)
    (hAs : IsSteady A) (hBs : IsSteady B) : Commute A B := by
  obtain ⟨m, Y, σ, hint, -, heig, hmap⟩ :=
    CornerSetting.exists_permuted_refinement hUE hDM hRad hT hA hAs hB
  exact commute_of_invariant Y hint.submodule_iSup_eq_top
    (fun c => (heig c).imp fun _ h => h.2) (map_le_of_perm Y σ hBs hmap)

/-- **Corollary 4.9**, first part. -/
theorem CornerSetting.map_eigenspace_of_steady (hUE : UnitEquationChar0)
    (hDM : DerksenMasserCharP) (hRad : RadicalFG) [IsAlgClosed Ω] [FiniteDimensional Ω U]
    (hT : CornerSetting Γ T) {A B : Module.End Ω U} (hA : A ∈ T) (hB : B ∈ T)
    (hAs : IsSteady A) (hBs : IsSteady B) (μ : Ω) :
    (Module.End.eigenspace A μ).map B = Module.End.eigenspace A μ := by
  have hc := commute_of_steady_aux hUE hDM hRad hT hA hB hAs hBs
  have hinj : Function.Injective B :=
    (Module.End.isUnit_iff B |>.mp (hT.isUnit B hB)).injective
  have hle : (Module.End.eigenspace A μ).map B ≤ Module.End.eigenspace A μ := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' := Module.End.mem_eigenspace_iff.mp hv
    refine Module.End.mem_eigenspace_iff.mpr ?_
    change (A * B) v = μ • B v
    rw [hc.eq, mul_apply_eq_comp, hv', map_smul]
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  exact (Submodule.equivMapOfInjective B hinj _).finrank_eq.symm

/-- **Corollary 4.9**, second part. -/
theorem CornerSetting.commute_of_steady (hUE : UnitEquationChar0)
    (hDM : DerksenMasserCharP) (hRad : RadicalFG) [IsAlgClosed Ω] [FiniteDimensional Ω U]
    (hT : CornerSetting Γ T) {A B : Module.End Ω U} (hA : A ∈ T) (hB : B ∈ T)
    (hAs : IsSteady A) (hBs : IsSteady B) : Commute A B :=
  commute_of_steady_aux hUE hDM hRad hT hA hB hAs hBs

end MazowieckiPuchSmertnig2502
