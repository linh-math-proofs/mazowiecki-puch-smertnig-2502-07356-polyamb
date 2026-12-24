module

public import Refinement
public import JointSteady
public import LineAvoid

/-!
# SteadyP1: Lemma 4.10 (P1)

Let `A* ∈ T` be steady with the maximal number of distinct eigenvalues among steady elements of
`T`, and `B ∈ T` steady.  By Corollary 4.9 `A*` and `B` commute, and `U` is the sum of the joint
eigenspaces `Y_{j,b}`.  If `B` were not a scalar on some eigenspace of `A*`, there would be at
least `s + 1` nonzero `Y_{j,b}`; choosing `n ≥ 1` off finitely many torsion lines (`LineAvoid`),
`A* B^n ∈ T` acts on `Y_{j,b}` by `α_j β_b^n`, hence is steady with `≥ s + 1` distinct
eigenvalues (`JointSteady`), contradicting maximality.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]
  {Γ : Subgroup Ωˣ} {T : Set (Module.End Ω U)}

/-! ## Auxiliary lemmas -/

/-- Positive powers of an element of a multiplicatively closed `T` stay in `T`. -/
private lemma pow_mem_of_mul_mem (hmul : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T) {B : Module.End Ω U}
    (hB : B ∈ T) : ∀ n : ℕ, 1 ≤ n → B ^ n ∈ T
  | 0, h => absurd h (by omega)
  | 1, _ => by simpa using hB
  | k + 2, _ => by
    rw [pow_succ]
    exact hmul _ (pow_mem_of_mul_mem hmul hB (k + 1) (by omega)) _ hB

/-- `B ^ n` acts on the `β`-eigenspace of `B` as `β ^ n`. -/
private lemma pow_apply_eigen {B : Module.End Ω U} {β : Ω} {v : U}
    (hv : v ∈ Module.End.eigenspace B β) : ∀ n : ℕ, (B ^ n) v = β ^ n • v
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', mul_apply_eq_comp, pow_apply_eigen hv n, map_smul,
      Module.End.mem_eigenspace_iff.mp hv, smul_smul, pow_succ]

/-- Eigenvalues of an invertible endomorphism on a nonzero joint eigenspace are nonzero. -/
private lemma ne_zero_of_isUnit {g : Module.End Ω U} (hg : IsUnit g) {μ : Ω}
    {W : Submodule Ω U} (hW : W ≤ Module.End.eigenspace g μ) (hne : W ≠ ⊥) : μ ≠ 0 := by
  rintro rfl
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h1 : g v = 0 := by simpa using Module.End.mem_eigenspace_iff.mp (hW hvW)
  exact hv0 ((Module.End.isUnit_iff g).mp hg |>.1 (by rw [h1, map_zero]))

open Classical in
/-- A unit lifting a field element (equal to it when nonzero). -/
private noncomputable def toUnit (a : Ω) : Ωˣ := if h : a = 0 then 1 else Units.mk0 a h

private lemma toUnit_val {a : Ω} (h : a ≠ 0) : ((toUnit a : Ωˣ) : Ω) = a := by
  simp [toUnit, h]

/-! ## Lemma 4.10 (P1) -/

/-- **Lemma 4.10 (P1).** A steady element of `T` acts as a scalar on every eigenspace of a
steady `A ∈ T` with the maximal number of distinct eigenvalues. -/
theorem CornerSetting.steady_scalar_of_max (hUE : UnitEquationChar0)
    (hDM : DerksenMasserCharP) (hRad : RadicalFG) [IsAlgClosed Ω] [FiniteDimensional Ω U]
    (hT : CornerSetting Γ T) {A : Module.End Ω U} (hA : A ∈ T) (hAs : IsSteady A)
    (hmax : ∀ B ∈ T, IsSteady B → numEig B ≤ numEig A)
    {B : Module.End Ω U} (hB : B ∈ T) (hBs : IsSteady B) (μ : Ω) :
    ∃ c : Ω, ∀ v ∈ Module.End.eigenspace A μ, B v = c • v := by
  classical
  by_contra hns
  have hAB : Commute A B := hT.commute_of_steady hUE hDM hRad hA hB hAs hBs
  set S : Set (Ω × Ω) := {p | jointEigenspace A B p ≠ ⊥} with hS
  have hSfin : S.Finite := finite_jointEigenspace_ne_bot A B
  have hlt : numEig A < S.ncard := numEig_lt_ncard_jointEigenspace hAB hAs.1 hBs.1 hns
  have h1 : ∀ p ∈ S, p.1 ≠ 0 := fun p hp =>
    ne_zero_of_isUnit (hT.isUnit A hA) (W := jointEigenspace A B p) inf_le_left hp
  have h2 : ∀ p ∈ S, p.2 ≠ 0 := fun p hp =>
    ne_zero_of_isUnit (hT.isUnit B hB) (W := jointEigenspace A B p) inf_le_right hp
  have hEA : ∀ p ∈ S, A.HasEigenvalue p.1 := fun p hp =>
    Module.End.hasEigenvalue_iff.mpr (ne_bot_of_le_ne_bot hp inf_le_left)
  have hEB : ∀ p ∈ S, B.HasEigenvalue p.2 := fun p hp =>
    Module.End.hasEigenvalue_iff.mpr (ne_bot_of_le_ne_bot hp inf_le_right)
  let x : (Ω × Ω) × (Ω × Ω) → Ωˣ := fun q => toUnit q.1.1 / toUnit q.2.1
  let y : (Ω × Ω) × (Ω × Ω) → Ωˣ := fun q => toUnit q.1.2 / toUnit q.2.2
  let s : Finset ((Ω × Ω) × (Ω × Ω)) :=
    (hSfin.toFinset ×ˢ hSfin.toFinset).filter fun q => q.1 ≠ q.2
  have hmem : ∀ q ∈ s, q.1 ∈ S ∧ q.2 ∈ S ∧ q.1 ≠ q.2 := by
    intro q hq
    simp only [s, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2⟩
  have hxval : ∀ q ∈ s, ((x q : Ωˣ) : Ω) = q.1.1 / q.2.1 := by
    intro q hq
    obtain ⟨ha, hb, -⟩ := hmem q hq
    simp [x, Units.val_div_eq_div_val, toUnit_val (h1 _ ha), toUnit_val (h1 _ hb)]
  have hyval : ∀ q ∈ s, ((y q : Ωˣ) : Ω) = q.1.2 / q.2.2 := by
    intro q hq
    obtain ⟨ha, hb, -⟩ := hmem q hq
    simp [y, Units.val_div_eq_div_val, toUnit_val (h2 _ ha), toUnit_val (h2 _ hb)]
  have hnf : ∀ q ∈ s, ¬ (IsOfFinOrder (x q) ∧ IsOfFinOrder (y q)) := by
    rintro q hq ⟨hx, hy⟩
    obtain ⟨ha, hb, hne⟩ := hmem q hq
    by_cases h11 : q.1.1 = q.2.1
    · have h22 : q.1.2 ≠ q.2.2 := fun h => hne (Prod.ext h11 h)
      obtain ⟨m, hm, hym⟩ := isOfFinOrder_iff_pow_eq_one.mp hy
      apply hBs.2 _ _ (hEB _ ha) (hEB _ hb) h22 m hm
      rw [← hyval q hq, ← Units.val_pow_eq_pow_val, hym, Units.val_one]
    · obtain ⟨m, hm, hxm⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
      apply hAs.2 _ _ (hEA _ ha) (hEA _ hb) h11 m hm
      rw [← hxval q hq, ← Units.val_pow_eq_pow_val, hxm, Units.val_one]
  obtain ⟨n, hn, hgood⟩ := exists_pos_forall_not_isOfFinOrder s x y hnf
  have hCT : A * B ^ n ∈ T := hT.mul_mem _ hA _ (pow_mem_of_mul_mem hT.mul_mem hB n hn)
  have hC : ∀ p : Ω × Ω, ∀ v ∈ jointEigenspace A B p,
      (A * B ^ n) v = (p.1 * p.2 ^ n) • v := by
    intro p v hv
    rw [mul_apply_eq_comp, pow_apply_eigen (Submodule.mem_inf.mp hv).2, map_smul,
      Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp hv).1, smul_smul, mul_comm]
  have hf0 : ∀ p, jointEigenspace A B p ≠ ⊥ → p.1 * p.2 ^ n ≠ 0 := fun p hp =>
    mul_ne_zero (h1 p hp) (pow_ne_zero _ (h2 p hp))
  have hsep : ∀ p p', jointEigenspace A B p ≠ ⊥ → jointEigenspace A B p' ≠ ⊥ → p ≠ p' →
      ∀ m : ℕ, 0 < m → ((p.1 * p.2 ^ n) / (p'.1 * p'.2 ^ n)) ^ m ≠ 1 := by
    intro p p' hp hp' hne m hm heq
    have hq : (p, p') ∈ s := by
      simp only [s, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
      exact ⟨⟨hp, hp'⟩, hne⟩
    apply hgood _ hq
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_pow_eq_pow_val, hxval _ hq,
      hyval _ hq, Units.val_one, ← heq]
    congr 1
    have := h1 p' hp'; have := h2 p' hp'
    rw [div_pow, mul_div_mul_comm]
  obtain ⟨hCs, hnum⟩ := isSteady_of_jointEigenspace hAB hAs.1 hBs.1 _ hC hf0 hsep
  have := hmax _ hCT hCs
  have h' : S.ncard ≤ numEig A := hnum ▸ this
  omega

end MazowieckiPuchSmertnig2502
