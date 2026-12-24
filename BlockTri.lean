module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection

/-!
# BlockTri: block upper-triangular form from an invariant subspace

Lemma 2.1 of the proof, one step at a time: if `0 < W < Ω^d` is invariant under every matrix in
`S`, then in a basis adapted to `W` (first a basis of `W`, then a complement) every `x ∈ S` is
block upper triangular: there are `d₁, d₂ ≥ 1`, an invertible `Q` and an equivalence
`e : Fin d ≃ Fin d₁ ⊕ Fin d₂` such that the lower-left block of `Q⁻¹ x Q` (reindexed by `e`)
vanishes (`exists_blockTriangular`).

Characteristic polynomials: conjugation and reindexing preserve the characteristic polynomial
(`charpoly_reindex_conj`), and for a block upper-triangular matrix every root of the
characteristic polynomial of a diagonal block is a root of the characteristic polynomial of the
whole matrix (`isRoot_charpoly_of_toBlocks₁₁`, `isRoot_charpoly_of_toBlocks₂₂`), since
`det(X - M) = det(X - M₁₁) det(X - M₂₂)`.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

open Matrix

variable {Ω : Type} [Field Ω]

/-- **Adapted basis.** An invariant subspace `0 < W < Ω^d` makes all of `S` block upper
triangular after a change of basis. -/
theorem exists_blockTriangular {d : ℕ} (S : Set (Matrix (Fin d) (Fin d) Ω))
    (W : Submodule Ω (Fin d → Ω)) (hW0 : W ≠ ⊥) (hWt : W ≠ ⊤)
    (hS : ∀ x ∈ S, ∀ v ∈ W, x *ᵥ v ∈ W) :
    ∃ (d₁ d₂ : ℕ) (e : Fin d ≃ Fin d₁ ⊕ Fin d₂) (Q : Matrix (Fin d) (Fin d) Ω),
      IsUnit Q ∧ 0 < d₁ ∧ 0 < d₂ ∧
        ∀ x ∈ S, (Matrix.reindex e e (Q⁻¹ * x * Q)).toBlocks₂₁ = 0 := by
  obtain ⟨W', hc⟩ := Submodule.exists_isCompl W
  set d₁ := Module.finrank Ω W
  set d₂ := Module.finrank Ω W'
  have hd : d = d₁ + d₂ := by
    rw [Submodule.finrank_add_eq_of_isCompl hc]; simp
  have h1 : 0 < d₁ := Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hW0)
  have h2 : 0 < d₂ := by
    refine Nat.pos_of_ne_zero fun h => hWt ?_
    rw [Submodule.finrank_eq_zero] at h
    simpa [h] using hc.sup_eq_top
  let b₁ : Module.Basis (Fin d₁) Ω W := Module.finBasisOfFinrankEq Ω W rfl
  let b₂ : Module.Basis (Fin d₂) Ω W' := Module.finBasisOfFinrankEq Ω W' rfl
  let b : Module.Basis (Fin d₁ ⊕ Fin d₂) Ω (Fin d → Ω) :=
    (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl W W' hc)
  let e : Fin d ≃ Fin d₁ ⊕ Fin d₂ := (finCongr hd).trans finSumFinEquiv.symm
  let b' := b.reindex e.symm
  let std := Pi.basisFun Ω (Fin d)
  let Q := std.toMatrix b'
  have hQ : b'.toMatrix std * Q = 1 := Module.Basis.toMatrix_mul_toMatrix_flip _ _
  have hQi : Q⁻¹ = b'.toMatrix std := Matrix.inv_eq_left_inv hQ
  refine ⟨d₁, d₂, e, Q, ?_, h1, h2, ?_⟩
  · exact (Matrix.isUnit_iff_isUnit_det Q).mpr (Matrix.isUnit_det_of_left_inverse hQ)
  intro x hx
  have key : Q⁻¹ * x * Q = LinearMap.toMatrix b' b' (Matrix.toLin' x) := by
    rw [hQi, ← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' std b' std,
      LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  ext i j
  rw [key]
  simp only [toBlocks₂₁, reindex_apply, of_apply, submatrix_apply, LinearMap.toMatrix_apply,
    Matrix.toLin'_apply]
  rw [Matrix.zero_apply]
  simp only [b', Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
    Equiv.apply_symm_apply]
  have hmem : x *ᵥ b (Sum.inl j) ∈ W := by
    apply hS x hx
    simp [b]
  generalize x *ᵥ b (Sum.inl j) = v at hmem ⊢
  simp only [b, Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.prod_repr_inr]
  rw [(Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero W W' hc).mpr hmem]
  simp

/-- Conjugation by an invertible matrix and reindexing preserve the characteristic polynomial. -/
theorem charpoly_reindex_conj {d d₁ d₂ : ℕ} (e : Fin d ≃ Fin d₁ ⊕ Fin d₂)
    (Q x : Matrix (Fin d) (Fin d) Ω) (hQ : IsUnit Q) :
    (Matrix.reindex e e (Q⁻¹ * x * Q)).charpoly = x.charpoly := by
  rw [Matrix.charpoly_reindex]
  obtain ⟨u, rfl⟩ := hQ
  exact Matrix.charpoly_units_conj' u x

/-- For a block upper-triangular matrix, `χ_M = χ_{M₁₁} χ_{M₂₂}`. -/
private theorem charpoly_eq_mul {d₁ d₂ : ℕ} (M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω)
    (hM : M.toBlocks₂₁ = 0) :
    M.charpoly = M.toBlocks₁₁.charpoly * M.toBlocks₂₂.charpoly := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, hM]
  exact Matrix.charpoly_fromBlocks_zero₂₁ _ _ _

/-- Roots of the characteristic polynomial of the upper-left diagonal block of a block upper
triangular matrix are roots of the characteristic polynomial of the matrix. -/
theorem isRoot_charpoly_of_toBlocks₁₁ {d₁ d₂ : ℕ} (M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω)
    (hM : M.toBlocks₂₁ = 0) {α : Ω} (hα : M.toBlocks₁₁.charpoly.IsRoot α) :
    M.charpoly.IsRoot α := by
  rw [charpoly_eq_mul M hM]
  exact Polynomial.root_mul_right_of_isRoot _ hα

/-- Roots of the characteristic polynomial of the lower-right diagonal block of a block upper
triangular matrix are roots of the characteristic polynomial of the matrix. -/
theorem isRoot_charpoly_of_toBlocks₂₂ {d₁ d₂ : ℕ} (M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) Ω)
    (hM : M.toBlocks₂₁ = 0) {α : Ω} (hα : M.toBlocks₂₂.charpoly.IsRoot α) :
    M.charpoly.IsRoot α := by
  rw [charpoly_eq_mul M hM]
  exact Polynomial.root_mul_left_of_isRoot _ hα

end MazowieckiPuchSmertnig2502
