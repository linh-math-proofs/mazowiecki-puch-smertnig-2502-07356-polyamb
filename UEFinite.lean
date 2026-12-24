module

public import Basic
public import Defs4

/-!
# UEFinite: finiteness of ratios of non-degenerate solutions in characteristic `0`

Reformulation of the cited theorem `UnitEquationChar0` ([UE]: Evertse; van der
Poorten–Schlickewei 1991; Bell–Smertnig 2021, Prop. 4.1) for unit equations indexed by an
arbitrary finite type `ι`: for every pair of indices `i, j`, the ratios `x_i / x_j` of the
non-degenerate solutions `x ∈ Λ^ι` of `∑ a_l x_l = 0` form a finite set.  (Transport along
`ι ≃ Fin (k + 1)` and write `x_i / x_j = (x_i / x_0) / (x_j / x_0)`.)
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

/-- Transport of a non-degenerate solution along an equivalence `ι ≃ Fin (k + 1)`. -/
private lemma isNondegSolution_of_equiv {F : Type} [Field F] (Λ : Subgroup Fˣ) {ι : Type}
    [Fintype ι] {k : ℕ} (e : ι ≃ Fin (k + 1)) {a x : ι → Fˣ} (hx : IsNondegSol Λ a x) :
    IsNondegSolution Λ (a ∘ e.symm) (x ∘ e.symm) := by
  obtain ⟨hmem, hsum, hsub⟩ := hx
  refine ⟨fun l => hmem _, ?_, ?_⟩
  · simp only [Function.comp_apply]
    rw [Equiv.sum_comp e.symm (fun l => (a l : F) * (x l : F))]
    exact hsum
  · intro J hJ hJu
    have h := hsub (J.map e.symm.toEmbedding) (hJ.map) (by
      intro hu
      apply hJu
      ext l
      simp only [Finset.mem_univ, iff_true]
      have : e.symm l ∈ J.map e.symm.toEmbedding := hu ▸ Finset.mem_univ _
      simpa using this)
    rwa [Finset.sum_map] at h

/-- [UE] for an arbitrary finite index type: finitely many ratios `x_i / x_j`. -/
theorem finite_ratios_of_charZero (hUE : UnitEquationChar0) {F : Type} [Field F] [CharZero F]
    (Λ : Subgroup Fˣ) (hΛ : Λ.FG) {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → Fˣ)
    (i j : ι) : {r : Fˣ | ∃ x, IsNondegSol Λ a x ∧ r = x i / x j}.Finite := by
  by_cases hc : Fintype.card ι ≤ 1
  · have hij : i = j := Fintype.card_le_one_iff.mp hc i j
    subst hij
    refine (Set.finite_singleton (1 : Fˣ)).subset ?_
    rintro r ⟨x, -, rfl⟩
    simp
  · obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = k + 1 := ⟨Fintype.card ι - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    let e : ι ≃ Fin (k + 1) := (Fintype.equivFin ι).trans (finCongr hk)
    have hS := (hUE F Λ hΛ k hk1 (a ∘ e.symm)).image
      (fun v : Fin (k + 1) → F => v (e i) / v (e j))
    refine Set.Finite.of_finite_image (f := Units.val) (hS.subset ?_)
      (Units.val_injective.injOn)
    rintro _ ⟨r, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨_, ⟨x ∘ e.symm, isNondegSolution_of_equiv Λ e hx, rfl⟩, ?_⟩
    have h0 : ((x (e.symm 0) : Fˣ) : F) ≠ 0 := Units.ne_zero _
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Units.val_div_eq_div_val]
    field_simp

end MazowieckiPuchSmertnig2502
