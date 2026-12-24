module

public import Basic
public import Defs4
public import LinAlg
public import NoLinearGrowth

/-!
# Diag0: Lemma 4.5 (diagonalisability in characteristic `0`)

**Lemma 4.5.** If `char Ω = 0`, every `A ∈ T` is diagonalisable.  Otherwise a Jordan block gives
vectors with `A e₁ = λ e₁`, `A e₂ = λ e₂ + e₁`, and the functional `ψ = ` "coefficient of `e₁` in
`X e₂`" satisfies `ψ(A^n) = n λ^{n-1}`; writing `ψ = ∑ c_κ tr(· C_κ)` (`exists_trace_repr`) and
using (4.1) for `A^n C_κ ∈ T` (`CornerSetting.trace_eq_sum`), every `n ≥ 1` becomes a fixed
linear combination of elements of `Γ`, contradicting Lemma 4.4 (`exists_nat_not_sum`).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]

/-- A non-diagonalisable endomorphism of a finite-dimensional space over an algebraically closed
field has a Jordan chain of length two: `A e₁ = μ e₁`, `A e₂ = μ e₂ + e₁`, `e₁ ≠ 0`. -/
private lemma exists_jordan_pair [IsAlgClosed Ω] [FiniteDimensional Ω U] {A : Module.End Ω U}
    (hA : ¬ IsDiag A) : ∃ (μ : Ω) (e₁ e₂ : U), e₁ ≠ 0 ∧ A e₁ = μ • e₁ ∧ A e₂ = μ • e₂ + e₁ := by
  have hex : ∃ μ, ∃ v ∈ A.maxGenEigenspace μ, v ∉ A.eigenspace μ := by
    by_contra h
    push Not at h
    apply hA
    rw [IsDiag, eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top A]
    exact iSup_mono fun μ v hv => h μ v hv
  obtain ⟨μ, v, hv, hnv⟩ := hex
  rw [Module.End.mem_maxGenEigenspace] at hv
  classical
  set N := A - μ • (1 : Module.End Ω U) with hN
  have hk := Nat.find_spec hv
  have hmin : ∀ j < Nat.find hv, (N ^ j) v ≠ 0 := fun j hj => Nat.find_min hv hj
  have heig : ∀ w : U, N w = 0 → A w = μ • w := by
    intro w hw
    simpa [hN, sub_eq_zero] using hw
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hv = j + 2 := by
    rcases h : Nat.find hv with _ | _ | j
    · rw [h] at hk; simp at hk; exact absurd (by simp [hk]) hnv
    · rw [h] at hk
      exact absurd (Module.End.mem_eigenspace_iff.mpr (heig v (by simpa using hk))) hnv
    · exact ⟨j, rfl⟩
  refine ⟨μ, (N ^ (j + 1)) v, (N ^ j) v, hmin _ (by omega), heig _ ?_, ?_⟩
  · rw [← mul_apply_eq_comp, ← pow_succ']; rw [hj] at hk; exact hk
  · have : N ((N ^ j) v) = (N ^ (j + 1)) v := by rw [pow_succ', mul_apply_eq_comp]
    rw [← this, hN]; simp

/-- The Jordan pair is linearly independent, so some functional sees `e₁` but not `e₂`. -/
private lemma exists_dual_pair {A : Module.End Ω U} {μ : Ω} {e₁ e₂ : U} (he₁ : e₁ ≠ 0)
    (h₁ : A e₁ = μ • e₁) (h₂ : A e₂ = μ • e₂ + e₁) :
    ∃ φ : Module.Dual Ω U, φ e₁ = 1 ∧ φ e₂ = 0 := by
  have hnot : e₁ ∉ Submodule.span Ω {e₂} := by
    intro h
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp h
    have : A (t • e₂) = μ • (t • e₂) := h₁
    rw [map_smul, h₂, smul_add] at this
    have ht : t • t • e₂ = 0 := by
      rw [smul_comm t μ] at this
      exact add_eq_left.mp this
    apply he₁
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · exact (smul_eq_zero.mp ht).resolve_left ht0
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  refine ⟨(f e₁)⁻¹ • f, by simp [hf], ?_⟩
  have : f e₂ = 0 := by
    have : f e₂ ∈ (Submodule.span Ω {e₂}).map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self e₂)
    simpa [hmap] using this
  simp [this]

/-- `A^(n+1) e₂ = μ^(n+1) e₂ + (n+1) μ^n e₁` along a Jordan pair. -/
private lemma pow_apply_jordan {A : Module.End Ω U} {μ : Ω} {e₁ e₂ : U}
    (h₁ : A e₁ = μ • e₁) (h₂ : A e₂ = μ • e₂ + e₁) (n : ℕ) :
    (A ^ (n + 1)) e₂ = μ ^ (n + 1) • e₂ + (((n : Ω) + 1) * μ ^ n) • e₁ := by
  induction n with
  | zero => simp [h₂]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_add, map_smul, map_smul, h₂, h₁]
    simp only [smul_add, smul_smul]
    push_cast
    rw [add_assoc, ← add_smul]
    congr 2 <;> ring

private lemma pow_mem {Γ : Subgroup Ωˣ} {T : Set (Module.End Ω U)} (hT : CornerSetting Γ T)
    {A : Module.End Ω U} (hA : A ∈ T) (n : ℕ) : A ^ (n + 1) ∈ T := by
  induction n with
  | zero => simpa using hA
  | succ n ih => rw [pow_succ]; exact hT.mul_mem _ ih _ hA

variable {Γ : Subgroup Ωˣ} {T : Set (Module.End Ω U)}

/-- **Lemma 4.5.** -/
theorem CornerSetting.isDiag_of_charZero (hUE : UnitEquationChar0) [CharZero Ω] [IsAlgClosed Ω]
    [FiniteDimensional Ω U] (hT : CornerSetting Γ T) {A : Module.End Ω U} (hA : A ∈ T) :
    IsDiag A := by
  classical
  by_contra hnd
  obtain ⟨μ, e₁, e₂, he₁, h₁, h₂⟩ := exists_jordan_pair hnd
  obtain ⟨φ, hφ₁, hφ₂⟩ := exists_dual_pair he₁ h₁ h₂
  have hμ : A.HasEigenvalue μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr h₁, he₁⟩
  obtain ⟨g, hgΓ, hgμ⟩ := hT.eig_mem A hA μ hμ
  let ψ : Module.End Ω U →ₗ[Ω] Ω := φ.comp (LinearMap.applyₗ e₂)
  have hψ : ∀ n : ℕ, ψ (A ^ (n + 1)) = ((n : Ω) + 1) * μ ^ n := by
    intro n
    simp [ψ, pow_apply_jordan h₁ h₂ n, hφ₁, hφ₂]
  obtain ⟨m, c, x, hx, hrepr⟩ := exists_trace_repr hT.span_eq_top ψ
  set r := Module.finrank Ω U
  let e : Fin m × Fin r ≃ Fin (m * r) := finProdFinEquiv
  let a : Fin (m * r) → Ωˣ := fun v =>
    if h : c (e.symm v).1 = 0 then 1 else Units.mk0 _ h
  obtain ⟨N, hN1, hN⟩ := exists_nat_not_sum hUE Γ hT.fg a
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hmem : ∀ κ, A ^ (n + 1) * x κ ∈ T := fun κ => hT.mul_mem _ (pow_mem hT hA n) _ (hx κ)
  choose γ hγΓ hγ using fun κ => hT.trace_eq_sum (hmem κ)
  let y : Fin (m * r) → Ω := fun v =>
    if c (e.symm v).1 = 0 then 0 else (((g ^ n)⁻¹ * γ (e.symm v).1 (e.symm v).2 : Ωˣ) : Ω)
  apply hN y
  · intro v
    by_cases hc : c (e.symm v).1 = 0
    · left; simp [y, hc]
    · right
      exact ⟨(g ^ n)⁻¹ * γ (e.symm v).1 (e.symm v).2,
        Γ.mul_mem (Γ.inv_mem (Γ.pow_mem hgΓ n)) (hγΓ _ _), by simp [y, hc]⟩
  · have hay : ∀ v, (a v : Ω) * y v =
        c (e.symm v).1 * ((μ ^ n)⁻¹ * (γ (e.symm v).1 (e.symm v).2 : Ω)) := by
      intro v
      by_cases hc : c (e.symm v).1 = 0
      · simp [a, y, hc]
      · simp [a, y, hc, hgμ]
    simp_rw [hay]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have hμ0 : μ ≠ 0 := by rw [← hgμ]; exact g.ne_zero
    have key := hψ n
    rw [hrepr] at key
    simp_rw [hγ] at key
    simp_rw [← Finset.mul_sum, mul_left_comm (c _), ← Finset.mul_sum]
    rw [key, mul_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hμ0), mul_one]
    push_cast; ring

end MazowieckiPuchSmertnig2502
