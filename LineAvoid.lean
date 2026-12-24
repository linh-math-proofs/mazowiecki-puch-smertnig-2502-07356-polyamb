module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Set.Finite.Basic

/-!
# LineAvoid: avoiding finitely many torsion lines (proof of Lemma 4.10 (P1))

If `x, y` in a commutative group are not both of finite order, then `x * y ^ n` has finite order
for at most one `n : ℕ` (two such `n < n'` would make `y ^ (n' - n)`, hence `y`, and then `x`,
of finite order).  Hence for finitely many such pairs some `n ≥ 1` makes every `x_i * y_i ^ n`
of infinite order: this is the choice of a point `(1, n)` avoiding finitely many lines through
the origin in the proof of Lemma 4.10 (P1).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

/-- If `x * y ^ n` and `x * y ^ n'` have finite order with `n < n'`, then `x` and `y` do. -/
private lemma finOrder_both_of_lt {G : Type*} [CommGroup G] {x y : G} {n n' : ℕ} (hlt : n < n')
    (ha : IsOfFinOrder (x * y ^ n)) (hb : IsOfFinOrder (x * y ^ n')) :
    IsOfFinOrder x ∧ IsOfFinOrder y := by
  have hpow : IsOfFinOrder (y ^ (n' - n)) := by
    have : y ^ (n' - n) = (x * y ^ n') * (x * y ^ n)⁻¹ := by
      conv_rhs => rw [show n' = n + (n' - n) by omega, pow_add]
      rw [eq_mul_inv_iff_mul_eq, mul_comm (y ^ n), ← mul_assoc, mul_comm x, mul_right_comm]
    rw [this]; exact hb.mul ha.inv
  have hy : IsOfFinOrder y := hpow.of_pow (by omega)
  refine ⟨?_, hy⟩
  have : x = (x * y ^ n) * (y ^ n)⁻¹ := (mul_inv_cancel_right x (y ^ n)).symm
  rw [this]; exact ha.mul (hy.pow).inv

/-- For `x, y` not both of finite order, `x * y ^ n` has finite order for at most one `n`. -/
theorem subsingleton_isOfFinOrder_mul_pow {G : Type*} [CommGroup G] {x y : G}
    (h : ¬ (IsOfFinOrder x ∧ IsOfFinOrder y)) :
    {n : ℕ | IsOfFinOrder (x * y ^ n)}.Subsingleton := by
  intro n hn n' hn'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h (finOrder_both_of_lt hlt hn hn')
  · exact h (finOrder_both_of_lt hlt hn' hn)

/-- **Line avoidance.** For finitely many pairs `(x_i, y_i)`, none consisting of two elements of
finite order, some `n ≥ 1` makes every `x_i * y_i ^ n` of infinite order. -/
theorem exists_pos_forall_not_isOfFinOrder {G : Type*} [CommGroup G] {ι : Type*}
    (s : Finset ι) (x y : ι → G) (h : ∀ i ∈ s, ¬ (IsOfFinOrder (x i) ∧ IsOfFinOrder (y i))) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ i ∈ s, ¬ IsOfFinOrder (x i * y i ^ n) := by
  classical
  set B : Set ℕ := ⋃ i ∈ (s : Set ι), {n : ℕ | IsOfFinOrder (x i * y i ^ n)} with hB
  have hfin : B.Finite :=
    s.finite_toSet.biUnion fun i hi => (subsingleton_isOfFinOrder_mul_pow (h i hi)).finite
  obtain ⟨m, hm⟩ := hfin.bddAbove
  refine ⟨m + 1, by omega, fun i hi hfo => ?_⟩
  have hmem : m + 1 ∈ B := Set.mem_biUnion (x := i) hi hfo
  have := hm hmem
  omega

end MazowieckiPuchSmertnig2502
