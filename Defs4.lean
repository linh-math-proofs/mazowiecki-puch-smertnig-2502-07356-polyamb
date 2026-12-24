module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Finiteness

/-!
# Defs4: definitions for §4 of the proof (semigroups of invertible maps with f.g. spectrum)

* `CornerSetting Γ T` — the standing assumptions of Theorem 4.1: `Γ ≤ Ωˣ` finitely generated,
  `T ⊆ GL(U)` a subsemigroup spanning `End(U)` (T1) all of whose eigenvalues lie in `Γ` (T2).
* `IsDiag g` — `g` is diagonalisable (its eigenspaces span `U`).
* `IsSteady g` — `g` is diagonalisable and no quotient of two distinct eigenvalues is a root of
  unity (§4.2, Definition).
* `SpectralData g` — distinct eigenvalues and eigenprojections of a diagonalisable `g`.
* `blockProd P B i = P(i₀) B₁ P(i₁) B₂ ⋯ B_ℓ P(i_ℓ)` — the block products of Lemma 4.7.
* `Sparse F` — `F ⊆ ℤ` with `|F ∩ [-R, R]| = o(R)` (§4.1).
* `IsNondegSol Λ a x` — `x` is a non-degenerate solution in `Λ` of `∑ a_l x_l = 0` (§1.4),
  indexed by an arbitrary finite type.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

section Linear

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]

/-- **Standing assumptions of Theorem 4.1**: `Γ ≤ Ωˣ` is finitely generated, `T` is a
multiplicatively closed set of invertible endomorphisms of `U` which spans `End(U)` (T1), and
every eigenvalue of every element of `T` lies in `Γ` (T2). -/
structure CornerSetting (Γ : Subgroup Ωˣ) (T : Set (Module.End Ω U)) : Prop where
  fg : Γ.FG
  mul_mem : ∀ x ∈ T, ∀ y ∈ T, x * y ∈ T
  isUnit : ∀ x ∈ T, IsUnit x
  span_eq_top : Submodule.span Ω T = ⊤
  eig_mem : ∀ x ∈ T, ∀ α : Ω, x.HasEigenvalue α → ∃ γ ∈ Γ, (γ : Ω) = α

/-- `g` is diagonalisable: its eigenspaces span `U`. -/
def IsDiag (g : Module.End Ω U) : Prop :=
  ⨆ μ : Ω, Module.End.eigenspace g μ = ⊤

/-- `g` is **steady** (§4.2): diagonalisable, and no quotient of two distinct eigenvalues is a
root of unity. -/
def IsSteady (g : Module.End Ω U) : Prop :=
  IsDiag g ∧ ∀ μ ν : Ω, g.HasEigenvalue μ → g.HasEigenvalue ν → μ ≠ ν →
    ∀ m : ℕ, 0 < m → (μ / ν) ^ m ≠ 1

/-- Spectral data of a diagonalisable endomorphism `g`: its `q` distinct eigenvalues `eig a`
and the corresponding eigenprojections `proj a` (`g = ∑ eig a • proj a`). -/
structure SpectralData (g : Module.End Ω U) where
  /-- The number of distinct eigenvalues. -/
  q : ℕ
  /-- The distinct eigenvalues. -/
  eig : Fin q → Ω
  eig_injective : Function.Injective eig
  /-- The eigenprojections. -/
  proj : Fin q → Module.End Ω U
  proj_sum : ∑ a, proj a = 1
  proj_mul : ∀ a b, proj a * proj b = if a = b then proj a else 0
  proj_ne_zero : ∀ a, proj a ≠ 0
  eq_sum : g = ∑ a, eig a • proj a
  range_proj : ∀ a, LinearMap.range (proj a) = Module.End.eigenspace g (eig a)

/-- The block product `P(i₀) B₁ P(i₁) B₂ ⋯ B_ℓ P(i_ℓ)` of Lemma 4.7. -/
def blockProd {q : ℕ} (P : Fin q → Module.End Ω U) {ℓ : ℕ} (B : Fin ℓ → Module.End Ω U)
    (i : Fin (ℓ + 1) → Fin q) : Module.End Ω U :=
  P (i 0) * (List.ofFn fun t : Fin ℓ => B t * P (i t.succ)).prod

end Linear

/-- `F ⊆ ℤ` is **sparse**: `|F ∩ [-R, R]| = o(R)` as `R → ∞`. -/
def Sparse (F : Set ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
    ((F ∩ Set.Icc (-(R : ℤ)) R).ncard : ℝ) ≤ ε * R

/-- `x` is a **non-degenerate solution** in `Λ` of the unit equation `∑_l a_l x_l = 0`: all
`x_l ∈ Λ`, the sum vanishes, and no nonempty proper subsum vanishes. -/
def IsNondegSol {F : Type} [Field F] {ι : Type} [Fintype ι] (Λ : Subgroup Fˣ) (a x : ι → Fˣ) :
    Prop :=
  (∀ l, x l ∈ Λ) ∧ (∑ l, (a l : F) * (x l : F)) = 0 ∧
    ∀ J : Finset ι, J.Nonempty → J ≠ Finset.univ → (∑ l ∈ J, (a l : F) * (x l : F)) ≠ 0

end MazowieckiPuchSmertnig2502
