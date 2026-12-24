module

public import Defs4
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Projection

/-!
# LinAlg: trace form, spectral data, and traces as sums of eigenvalues

Linear algebra used throughout §4 of the proof.

* (1.1) **Trace form.** If `C` spans `End(U)`, then `X = 0` iff `tr(X c) = 0` for all `c ∈ C`
  (`eq_zero_of_forall_trace_mul_eq_zero`), and every linear functional on `End(U)` is a finite
  combination `X ↦ ∑ c_κ tr(X x_κ)` with `x_κ ∈ C` (`exists_trace_repr`).
* **Spectral data.** A diagonalisable endomorphism has spectral data
  (`IsDiag.nonempty_spectralData`), and `g^n = ∑ λ_a^n Π_a` (`SpectralData.pow_eq`).
* **Traces.** Over an algebraically closed field, `tr(g)` is the sum of `dim U` eigenvalues of `g`
  counted with multiplicity (`trace_eq_sum_eigenvalues`); under `CornerSetting`, every element of
  `T` has trace `γ_1 + ⋯ + γ_r` with `γ_i ∈ Γ` (`CornerSetting.trace_eq_sum`, equation (4.1)).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]

/-- (1.1) The trace form detects zero against any spanning set. -/
theorem eq_zero_of_forall_trace_mul_eq_zero [FiniteDimensional Ω U] {C : Set (Module.End Ω U)}
    (hC : Submodule.span Ω C = ⊤) {X : Module.End Ω U}
    (h : ∀ c ∈ C, LinearMap.trace Ω U (X * c) = 0) : X = 0 := by
  have hall : ∀ Y : Module.End Ω U, LinearMap.trace Ω U (X * Y) = 0 := by
    intro Y
    have hY : Y ∈ Submodule.span Ω C := hC ▸ Submodule.mem_top
    induction hY using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simp
    | add y z _ _ hy hz => simp [mul_add, hy, hz]
    | smul a y _ hy => simp [hy]
  let b := Module.finBasis Ω U
  have hM : LinearMap.toMatrix b b X = 0 := by
    refine Matrix.ext_iff_trace_mul_right.mpr fun x => ?_
    obtain ⟨Y, rfl⟩ := (LinearMap.toMatrix b b).surjective x
    rw [← LinearMap.toMatrix_mul, ← LinearMap.trace_eq_matrix_trace, hall]
    simp
  simpa using congrArg (LinearMap.toMatrix b b).symm hM

/-- The trace pairing `Y ↦ (X ↦ tr(X Y))`. -/
private noncomputable def traceDual : Module.End Ω U →ₗ[Ω] Module.Dual Ω (Module.End Ω U) :=
  ((LinearMap.mul Ω (Module.End Ω U)).compr₂ (LinearMap.trace Ω U)).flip

private theorem traceDual_apply (Y X : Module.End Ω U) :
    traceDual Y X = LinearMap.trace Ω U (X * Y) := rfl

/-- (1.1) Every linear functional on `End(U)` is a combination of trace functionals
`X ↦ tr(X x)` with `x` in a spanning set. -/
theorem exists_trace_repr [FiniteDimensional Ω U] {C : Set (Module.End Ω U)}
    (hC : Submodule.span Ω C = ⊤) (ψ : Module.End Ω U →ₗ[Ω] Ω) :
    ∃ (m : ℕ) (c : Fin m → Ω) (x : Fin m → Module.End Ω U), (∀ i, x i ∈ C) ∧
      ∀ X, ψ X = ∑ i, c i * LinearMap.trace Ω U (X * x i) := by
  have hinj : Function.Injective (traceDual (Ω := Ω) (U := U)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Y hY
    have h1 : ∀ X : Module.End Ω U, LinearMap.trace Ω U (Y * X) = 0 := by
      intro X
      rw [LinearMap.trace_mul_comm]
      exact LinearMap.congr_fun hY X
    exact eq_zero_of_forall_trace_mul_eq_zero (C := Set.univ) (by simp) (fun c _ => h1 c)
  have hsurj : Function.Surjective (traceDual (Ω := Ω) (U := U)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hinj
  obtain ⟨Y, hY⟩ := hsurj ψ
  have hYC : Y ∈ Submodule.span Ω C := hC ▸ Submodule.mem_top
  obtain ⟨m, c, x, hx⟩ := Submodule.mem_span_set'.mp hYC
  refine ⟨m, c, fun i => x i, fun i => (x i).2, fun X => ?_⟩
  rw [← hY, traceDual_apply, ← hx, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, map_smul, smul_eq_mul]

/-- A spanning set contains a basis. -/
theorem exists_basis_subset [FiniteDimensional Ω U] {C : Set (Module.End Ω U)}
    (hC : Submodule.span Ω C = ⊤) :
    ∃ (m : ℕ) (x : Fin m → Module.End Ω U), (∀ i, x i ∈ C) ∧ LinearIndependent Ω x ∧
      Submodule.span Ω (Set.range x) = ⊤ := by
  obtain ⟨b, hbC, hspan, hli⟩ := exists_linearIndependent Ω C
  have hfin : b.Finite := hli.setFinite
  have : Fintype b := hfin.fintype
  let e := Fintype.equivFin b
  refine ⟨Fintype.card b, fun i => (e.symm i : Module.End Ω U), fun i => hbC (e.symm i).2,
    hli.comp _ e.symm.injective, ?_⟩
  have hr : Set.range (fun i => (e.symm i : Module.End Ω U)) = b := by
    ext v; constructor
    · rintro ⟨i, rfl⟩; exact (e.symm i).2
    · intro hv; exact ⟨e ⟨v, hv⟩, by simp⟩
  rw [hr, hspan, hC]


/-- `g^n = ∑_a λ_a^n Π_a`. -/
theorem SpectralData.pow_eq {g : Module.End Ω U} (sd : SpectralData g) (n : ℕ) :
    g ^ n = ∑ a, sd.eig a ^ n • sd.proj a := by
  induction n with
  | zero => simp [sd.proj_sum]
  | succ n ih =>
    rw [pow_succ, ih]
    refine (congrArg (fun h => (∑ a, sd.eig a ^ n • sd.proj a) * h) sd.eq_sum).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    simp_rw [smul_mul_smul, sd.proj_mul]
    simp [pow_succ]

/-- `Π_a g = λ_a Π_a`. -/
private theorem SpectralData.proj_mul_self_g {g : Module.End Ω U} (sd : SpectralData g) (a) :
    sd.proj a * g = sd.eig a • sd.proj a := by
  refine (congrArg (fun h => sd.proj a * h) sd.eq_sum).trans ?_
  rw [Finset.mul_sum]
  simp_rw [mul_smul_comm, sd.proj_mul]
  simp

/-- The eigenvalues of `g` are exactly the `λ_a`. -/
theorem SpectralData.hasEigenvalue_iff {g : Module.End Ω U} (sd : SpectralData g) (μ : Ω) :
    g.HasEigenvalue μ ↔ ∃ a, sd.eig a = μ := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv0 := hv.2
    have hgv : g v = μ • v := Module.End.mem_eigenspace_iff.mp hv.1
    by_contra hne
    push Not at hne
    apply hv0
    have hsum : v = ∑ a, sd.proj a v := by
      conv_lhs => rw [← one_apply_eq_self (F := Module.End Ω U) v, ← sd.proj_sum]
      simp
    rw [hsum]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h1 : (sd.proj a * g) v = sd.eig a • sd.proj a v := by
      rw [proj_mul_self_g]; rfl
    rw [mul_apply_eq_comp, hgv, map_smul] at h1
    have h2 : (μ - sd.eig a) • sd.proj a v = 0 := by rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (hne a).symm)
  · rintro ⟨a, rfl⟩
    rw [Module.End.hasEigenvalue_iff, ← sd.range_proj a]
    intro h
    exact sd.proj_ne_zero a (LinearMap.range_eq_bot.mp h)

/-- Endomorphisms agreeing on each member of a family of submodules spanning `U` are equal. -/
private theorem ext_of_iSup_eq_top {ι : Type*} {V : ι → Submodule Ω U} (hV : ⨆ i, V i = ⊤)
    {f₁ f₂ : Module.End Ω U} (h : ∀ i, ∀ v ∈ V i, f₁ v = f₂ v) : f₁ = f₂ := by
  ext v
  have hv : v ∈ ⨆ i, V i := hV ▸ Submodule.mem_top
  refine Submodule.iSup_induction V (motive := fun x => f₁ x = f₂ x) hv (fun i x hx => h i x hx)
    (by simp) (fun x y hx hy => by simp [map_add, hx, hy])

/-- A diagonalisable endomorphism has spectral data. -/
theorem IsDiag.nonempty_spectralData [FiniteDimensional Ω U] {g : Module.End Ω U}
    (hg : IsDiag g) : Nonempty (SpectralData g) := by
  classical
  let S : Finset Ω := g.finite_hasEigenvalue.toFinset
  let e : Fin S.card ≃ S := S.equivFin.symm
  let eig : Fin S.card → Ω := fun a => (e a : Ω)
  have eig_inj : Function.Injective eig := fun a b h => e.injective (Subtype.ext h)
  have eig_has : ∀ a, g.HasEigenvalue (eig a) := fun a => by
    exact (Set.Finite.mem_toFinset _).mp (e a).2
  let V : Fin S.card → Submodule Ω U := fun a => g.eigenspace (eig a)
  have hind : iSupIndep V := (Module.End.eigenspaces_iSupIndep g).comp eig_inj
  have htop : ⨆ a, V a = ⊤ := by
    refine eq_top_iff.mpr (hg ▸ iSup_le fun μ => ?_)
    by_cases hμ : g.HasEigenvalue μ
    · have hμS : μ ∈ S := by simpa [S] using hμ
      have : eig (e.symm ⟨μ, hμS⟩) = μ := by simp [eig]
      rw [← this]
      exact le_iSup V _
    · rw [Module.End.hasEigenvalue_iff, not_not] at hμ
      rw [hμ]; exact bot_le
  have hcompl : ∀ a, IsCompl (V a) (⨆ (b) (_ : b ≠ a), V b) := fun a =>
    ⟨hind a, codisjoint_iff.mpr (by rw [← iSup_split_single V a, htop])⟩
  let P : Fin S.card → Module.End Ω U := fun a =>
    (V a).subtype ∘ₗ Submodule.projectionOnto (V a) _ (hcompl a)
  have hP : ∀ a b, ∀ v ∈ V b, P a v = if a = b then v else 0 := by
    intro a b v hv
    split_ifs with hab
    · subst hab
      simp [P, Submodule.projectionOnto_apply_left (hcompl a) ⟨v, hv⟩]
    · have hv' : v ∈ ⨆ (c) (_ : c ≠ a), V c :=
        (le_iSup₂ (f := fun c (_ : c ≠ a) => V c) b (Ne.symm hab)) hv
      simp [P, Submodule.projectionOnto_apply_of_mem_right (hcompl a) hv']
  have hVne : ∀ a, ∃ v ∈ V a, v ≠ 0 := fun a =>
    Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp (eig_has a))
  refine ⟨SpectralData.mk S.card eig eig_inj P ?_ ?_ ?_ ?_ ?_⟩
  · refine ext_of_iSup_eq_top htop fun b v hv => ?_
    simp [LinearMap.sum_apply, hP _ b v hv]
  · intro a b
    refine ext_of_iSup_eq_top htop fun c v hv => ?_
    rw [mul_apply_eq_comp, hP b c v hv]
    by_cases hbc : b = c
    · subst hbc
      by_cases hab : a = b
      · subst hab; simp [hP a a v hv]
      · simp [hab, hP a b v hv]
    · by_cases hab : a = b
      · subst hab; simp [hbc, hP a c v hv]
      · simp [hab, hbc]
  · intro a h
    obtain ⟨v, hv, hv0⟩ := hVne a
    have := hP a a v hv
    rw [h] at this
    simp at this
    exact hv0 this.symm
  · refine ext_of_iSup_eq_top htop fun c v hv => ?_
    have hgv : g v = eig c • v := Module.End.mem_eigenspace_iff.mp hv
    simp [LinearMap.sum_apply, hP _ c v hv, hgv]
  · intro a
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact (Submodule.projectionOnto (V a) _ (hcompl a) v).2
    · intro v hv
      exact ⟨v, by simpa using hP a a v hv⟩


/-- Over an algebraically closed field the trace is the sum of the eigenvalues counted with
multiplicity. -/
theorem trace_eq_sum_eigenvalues [IsAlgClosed Ω] [FiniteDimensional Ω U] (g : Module.End Ω U) :
    ∃ γ : Fin (Module.finrank Ω U) → Ω, (∀ i, g.HasEigenvalue (γ i)) ∧
      LinearMap.trace Ω U g = ∑ i, γ i := by
  classical
  let b := Module.finBasis Ω U
  have htr : LinearMap.trace Ω U g = g.charpoly.roots.sum := by
    rw [LinearMap.trace_eq_matrix_trace Ω b, Matrix.trace_eq_sum_roots_charpoly,
      LinearMap.charpoly_toMatrix]
  have hcard : g.charpoly.roots.card = Module.finrank Ω U := by
    rw [← LinearMap.charpoly_natDegree g]
    exact (IsAlgClosed.card_roots_eq_natDegree)
  let l := g.charpoly.roots.toList
  have hl : l.length = Module.finrank Ω U := by simp [l, hcard]
  refine ⟨fun i => l.get (i.cast hl.symm), fun i => ?_, ?_⟩
  · rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
    have hmem : l.get (i.cast hl.symm) ∈ g.charpoly.roots :=
      Multiset.mem_toList.mp (List.get_mem _ _)
    exact (Polynomial.mem_roots (g.charpoly_monic.ne_zero)).mp hmem
  · rw [htr, ← Multiset.sum_toList]
    change l.sum = _
    calc l.sum = ∑ j : Fin l.length, l.get j := by rw [← List.sum_ofFn, List.ofFn_get]
      _ = _ := Fintype.sum_equiv (finCongr hl) _ _ (fun j => rfl)

/-- (4.1) Under the standing assumptions, `tr(Y) = γ_1 + ⋯ + γ_r` with `γ_i ∈ Γ`. -/
theorem CornerSetting.trace_eq_sum [IsAlgClosed Ω] [FiniteDimensional Ω U] {Γ : Subgroup Ωˣ}
    {T : Set (Module.End Ω U)} (hT : CornerSetting Γ T) {Y : Module.End Ω U} (hY : Y ∈ T) :
    ∃ γ : Fin (Module.finrank Ω U) → Ωˣ, (∀ i, γ i ∈ Γ) ∧
      LinearMap.trace Ω U Y = ∑ i, (γ i : Ω) := by
  obtain ⟨γ, hγ, htr⟩ := trace_eq_sum_eigenvalues Y
  choose u hu hue using fun i => hT.eig_mem Y hY (γ i) (hγ i)
  exact ⟨u, hu, by rw [htr]; exact Finset.sum_congr rfl fun i _ => (hue i).symm⟩

end MazowieckiPuchSmertnig2502
