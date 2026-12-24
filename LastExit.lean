module

public import Series
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

/-!
# LastExit: the off-diagonal block of a block upper-triangular representation

If `w ↦ [[A(w), B(w)], [0, D(w)]]` is multiplicative, the off-diagonal block satisfies
`B(ε) = 0` and `B(a w) = A(a) B(w) + B(a) D(w)`, and hence
`B(w) = ∑_{w = u a v} A(u) B(a) D(v)` (the expansion of the block-triangular product used in §6
of the proof, proof of Theorem 1).  In terms of entries this expresses the entries of `B` as
linear combinations of Cauchy products `cauchyLetter`.

The statements are over an arbitrary commutative semiring `R`, so that they apply both to the
weights (over a field) and to run counts (over `ℕ`).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

open Matrix

variable {R : Type} [CommSemiring R] {Sig : Type} {m n : Type} [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- **Last-exit expansion (position form).** -/
theorem lastExit_pos (A : List Sig → Matrix m m R) (B : List Sig → Matrix m n R)
    (D : List Sig → Matrix n n R) (hA1 : A [] = 1) (hAcons : ∀ a w, A (a :: w) = A [a] * A w)
    (hB0 : B [] = 0) (hBcons : ∀ a w, B (a :: w) = A [a] * B w + B [a] * D w) (w : List Sig) :
    B w = ∑ t : Fin w.length, A (w.take t) * B [w.get t] * D (w.drop (t + 1)) := by
  induction w with
  | nil => simp [hB0]
  | cons a w ih =>
    rw [hBcons, ih, Matrix.mul_sum]
    symm
    refine (Fin.sum_univ_succ (n := w.length) (fun t : Fin (w.length + 1) =>
      A (List.take t (a :: w)) * B [(a :: w).get t] * D (List.drop (t + 1) (a :: w)))).trans ?_
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Fin.val_succ, List.take_succ_cons, List.get_eq_getElem,
        List.getElem_cons_succ, List.drop_succ_cons]
      rw [hAcons a (w.take s), Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    · simp [hA1]

/-- **Last-exit expansion (Cauchy-product form)**, for a finite alphabet. -/
theorem lastExit_cauchy [Fintype Sig] (A : List Sig → Matrix m m R) (B : List Sig → Matrix m n R)
    (D : List Sig → Matrix n n R) (hA1 : A [] = 1) (hAcons : ∀ a w, A (a :: w) = A [a] * A w)
    (hB0 : B [] = 0) (hBcons : ∀ a w, B (a :: w) = A [a] * B w + B [a] * D w)
    (w : List Sig) (i : m) (j : n) :
    B w i j = ∑ a : Sig, ∑ p : m, ∑ q : n,
      B [a] p q * cauchyLetter (fun u => A u i p) (fun v => D v q j) a w := by
  classical
  rw [lastExit_pos A B D hA1 hAcons hB0 hBcons w]
  simp only [cauchyLetter, Matrix.sum_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_ite, mul_zero]
  calc (∑ t : Fin w.length, ∑ q : n, ∑ p : m,
          A (w.take t) i p * B [w.get t] p q * D (w.drop (t + 1)) q j)
      = ∑ t : Fin w.length, ∑ p : m, ∑ q : n,
          A (w.take t) i p * B [w.get t] p q * D (w.drop (t + 1)) q j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p : m, ∑ t : Fin w.length, ∑ q : n,
          A (w.take t) i p * B [w.get t] p q * D (w.drop (t + 1)) q j := Finset.sum_comm
    _ = ∑ p : m, ∑ q : n, ∑ t : Fin w.length,
          A (w.take t) i p * B [w.get t] p q * D (w.drop (t + 1)) q j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p : m, ∑ q : n, ∑ t : Fin w.length, ∑ x : Sig,
          if w.get t = x then B [x] p q * (A (w.take t) i p * D (w.drop (t + 1)) q j) else 0 := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_ite_eq Finset.univ (w.get t)]
        simp only [Finset.mem_univ, ite_true]
        ring
    _ = ∑ p : m, ∑ q : n, ∑ x : Sig, ∑ t : Fin w.length,
          if w.get t = x then B [x] p q * (A (w.take t) i p * D (w.drop (t + 1)) q j) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p : m, ∑ x : Sig, ∑ q : n, ∑ t : Fin w.length,
          if w.get t = x then B [x] p q * (A (w.take t) i p * D (w.drop (t + 1)) q j) else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

end MazowieckiPuchSmertnig2502
