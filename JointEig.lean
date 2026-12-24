module

public import Defs4
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Order.CompactlyGenerated.Basic

/-!
# JointEig: joint eigenspaces of two commuting diagonalisable maps

For commuting diagonalisable `A, B` on a finite-dimensional space, `U` is the sum of the joint
eigenspaces `E_{(μ, β)} = ker (A - μ) ∩ ker (B - β)`; only finitely many of them are nonzero;
and if `B` is not a scalar on some eigenspace of `A`, then there are strictly more nonzero joint
eigenspaces than distinct eigenvalues of `A` (proof of Lemma 4.10 (P1), via Corollary 4.9).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]

/-- The number of distinct eigenvalues of `g`. -/
noncomputable def numEig (g : Module.End Ω U) : ℕ := {μ | g.HasEigenvalue μ}.ncard

/-- The joint eigenspace `ker (A - μ) ∩ ker (B - β)` for `p = (μ, β)`. -/
def jointEigenspace (A B : Module.End Ω U) (p : Ω × Ω) : Submodule Ω U :=
  Module.End.eigenspace A p.1 ⊓ Module.End.eigenspace B p.2

/-- Joint eigenspaces of commuting diagonalisable maps span `U`. -/
theorem iSup_jointEigenspace_eq_top [FiniteDimensional Ω U] {A B : Module.End Ω U}
    (hAB : Commute A B) (hA : IsDiag A) (hB : IsDiag B) :
    ⨆ p : Ω × Ω, jointEigenspace A B p = ⊤ := by
  rw [iSup_prod]
  simp only [jointEigenspace]
  rw [← hA]
  refine iSup_congr fun μ => ?_
  exact (Submodule.eq_iSup_inf_genEigenspace (p := Module.End.eigenspace A μ) (f := B) 1
    (fun x hx => Module.End.mapsTo_genEigenspace_of_comm hAB μ 1 hx) hB).symm

/-- Joint eigenspaces are independent. -/
theorem iSupIndep_jointEigenspace (A B : Module.End Ω U) :
    iSupIndep (jointEigenspace A B) := by
  have h := iSupIndep.iInf (κ := fun _ : Bool => Ω)
    (fun b => if b then Module.End.eigenspace A else Module.End.eigenspace B)
    (fun b => by cases b <;> exact Module.End.eigenspaces_iSupIndep _)
  have hinj : Function.Injective (fun p : Ω × Ω => fun b : Bool => if b then p.1 else p.2) := by
    intro p q hpq
    have h1 := congrFun hpq true
    have h2 := congrFun hpq false
    simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
    exact Prod.ext h1 h2
  have := h.comp hinj
  convert this using 1
  funext p
  simp [jointEigenspace, iInf_bool_eq]

/-- Only finitely many joint eigenspaces are nonzero. -/
theorem finite_jointEigenspace_ne_bot [FiniteDimensional Ω U] (A B : Module.End Ω U) :
    {p : Ω × Ω | jointEigenspace A B p ≠ ⊥}.Finite := by
  refine (A.finite_hasEigenvalue.prod B.finite_hasEigenvalue).subset ?_
  intro p hp
  simp only [Set.mem_ofPred_eq] at hp
  refine ⟨?_, ?_⟩ <;> simp only [Set.mem_ofPred_eq] <;> rw [Module.End.hasEigenvalue_iff] <;>
    intro h <;> apply hp <;> simp [jointEigenspace, h]

/-- If `B` is not a scalar on the eigenspace `ker (A - μ)`, there are more nonzero joint
eigenspaces than distinct eigenvalues of `A`. -/
theorem numEig_lt_ncard_jointEigenspace [FiniteDimensional Ω U] {A B : Module.End Ω U}
    (hAB : Commute A B) (hA : IsDiag A) (hB : IsDiag B) {μ : Ω}
    (hns : ¬ ∃ c : Ω, ∀ v ∈ Module.End.eigenspace A μ, B v = c • v) :
    numEig A < {p : Ω × Ω | jointEigenspace A B p ≠ ⊥}.ncard := by
  classical
  set S := {p : Ω × Ω | jointEigenspace A B p ≠ ⊥} with hS
  have hSfin : S.Finite := finite_jointEigenspace_ne_bot A B
  -- each eigenspace of `A` is the sum of the joint eigenspaces above it
  have hdec : ∀ μ' : Ω, Module.End.eigenspace A μ' = ⨆ β, jointEigenspace A B (μ', β) :=
    fun μ' => Submodule.eq_iSup_inf_genEigenspace (p := Module.End.eigenspace A μ') (f := B) 1
      (fun x hx => Module.End.mapsTo_genEigenspace_of_comm hAB μ' 1 hx) hB
  -- two distinct `β` occur above `μ`
  obtain ⟨β₁, β₂, hne, h₁, h₂⟩ : ∃ β₁ β₂ : Ω, β₁ ≠ β₂ ∧ jointEigenspace A B (μ, β₁) ≠ ⊥ ∧
      jointEigenspace A B (μ, β₂) ≠ ⊥ := by
    by_contra hcon
    push Not at hcon
    apply hns
    by_cases hex : ∃ β₀, jointEigenspace A B (μ, β₀) ≠ ⊥
    · obtain ⟨β₀, hβ₀⟩ := hex
      refine ⟨β₀, fun v hv => ?_⟩
      have hle : Module.End.eigenspace A μ ≤ Module.End.eigenspace B β₀ := by
        rw [hdec μ]
        refine iSup_le fun β => ?_
        by_cases hβ : β = β₀
        · subst hβ; exact inf_le_right
        · by_cases hz : jointEigenspace A B (μ, β) = ⊥
          · rw [hz]; exact bot_le
          · exact absurd (hcon β β₀ hβ hz) hβ₀
      exact Module.End.mem_eigenspace_iff.mp (hle hv)
    · push Not at hex
      refine ⟨0, fun v hv => ?_⟩
      have : Module.End.eigenspace A μ = ⊥ := by
        rw [hdec μ]; simp [hex]
      rw [this, Submodule.mem_bot] at hv
      simp [hv]
  have hmem : ((μ, β₂) : Ω × Ω) ∈ S := h₂
  -- the first projection maps `S \ {(μ, β₂)}` onto the eigenvalues of `A`
  have himg : {μ' | A.HasEigenvalue μ'} ⊆ Prod.fst '' (S \ {(μ, β₂)}) := by
    intro μ' hμ'
    simp only [Set.mem_ofPred_eq] at hμ'
    by_cases hμμ : μ' = μ
    · subst hμμ
      refine ⟨(μ', β₁), ⟨h₁, ?_⟩, rfl⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq, true_and]
      exact hne
    · rw [Module.End.hasEigenvalue_iff, hdec μ'] at hμ'
      obtain ⟨β, hβ⟩ : ∃ β, jointEigenspace A B (μ', β) ≠ ⊥ := by
        by_contra hc; push Not at hc; exact hμ' (by simp [hc])
      refine ⟨(μ', β), ⟨hβ, ?_⟩, rfl⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq, not_and]
      exact fun h => absurd h hμμ
  calc numEig A ≤ (Prod.fst '' (S \ {(μ, β₂)})).ncard :=
        Set.ncard_le_ncard himg ((hSfin.sdiff).image _)
    _ ≤ (S \ {(μ, β₂)}).ncard := Set.ncard_image_le hSfin.sdiff
    _ < S.ncard := Set.ncard_sdiff_singleton_lt_of_mem hmem hSfin

end MazowieckiPuchSmertnig2502
