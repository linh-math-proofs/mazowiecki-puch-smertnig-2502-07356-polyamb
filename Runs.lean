module

public import Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Runs: counting accepting runs by a matrix product over `ℕ`

For a weighted automaton `A = (d, I, M, F)` over a field `K`, the number of accepting runs of the
underlying automaton on `w = x₁ ⋯ x_n` (`arXiv:2502.07356`, §2.1; §1.1 of the proof) equals
`𝟙_I · N(x₁) ⋯ N(x_n) · 𝟙_F`, where `N(a)` is the `0/1` support matrix of `M(a)` and `𝟙_I`,
`𝟙_F` are the support vectors of `I` and `F`, all computed over the semiring `ℕ`.

* `supp x` — `0` if `x = 0`, else `1`.
* `numAcceptingRuns_eq` — the run-count formula.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

open Matrix

variable {K : Type} [Field K] {Sig : Type}

/-- The `0/1` support indicator of an element of a field. -/
noncomputable def supp (x : K) : ℕ := by
  classical
  exact if x = 0 then 0 else 1

/-- `supp x = 0` exactly when `x = 0`. -/
theorem supp_eq_zero_iff (x : K) : supp x = 0 ↔ x = 0 := by
  classical
  unfold supp; split_ifs with h <;> simp [h]

/-- `supp x = 1` exactly when `x ≠ 0`. -/
theorem supp_eq_one_iff (x : K) : supp x = 1 ↔ x ≠ 0 := by
  classical
  unfold supp; split_ifs with h <;> simp [h]

/-- The support indicator is multiplicative (a field has no zero divisors). -/
theorem supp_mul (x y : K) : supp (x * y) = supp x * supp y := by
  classical
  unfold supp
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]

/-- A product of support indicators is the indicator that all factors are nonzero. -/
private theorem prod_supp {ι : Type} [Fintype ι] (v : ι → K) [Decidable (∀ i, v i ≠ 0)] :
    ∏ i, supp (v i) = if ∀ i, v i ≠ 0 then 1 else 0 := by
  classical
  split_ifs with h
  · exact Finset.prod_eq_one fun i _ => (supp_eq_one_iff _).2 (h i)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((supp_eq_zero_iff _).2 hi)

/-- **Path-sum identity.** For `ℕ`-matrices `N(a)` and vectors `f, g`, summing the weight
`f(q₀) · ∏ᵢ N(xᵢ)_{qᵢ₋₁,qᵢ} · g(q_n)` over all state sequences `q` gives
`f · N(x₁) ⋯ N(x_n) · g`. -/
theorem sum_paths_eq {d : ℕ} (N : Sig → Matrix (Fin d) (Fin d) ℕ) (w : List Sig)
    (f g : Fin d → ℕ) :
    ∑ q : Fin (w.length + 1) → Fin d,
        f (q 0) * (∏ i : Fin w.length, N (w.get i) (q i.castSucc) (q i.succ)) *
          g (q (Fin.last w.length)) =
      f ⬝ᵥ ((w.map N).prod *ᵥ g) := by
  induction w generalizing f with
  | nil =>
    simp only [List.length_nil, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      List.map_nil, List.prod_nil, Matrix.one_mulVec, dotProduct]
    exact (Equiv.funUnique (Fin 1) (Fin d)).sum_comp (fun p => f p * g p)
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← ih]
    have key := (Fin.consEquiv fun _ : Fin (w.length + 2) => Fin d).sum_comp
      (fun q => f (q 0) * (∏ i : Fin (w.length + 1), N ((a :: w).get i) (q i.castSucc) (q i.succ)) *
        g (q (Fin.last (w.length + 1))))
    refine key.symm.trans ?_
    simp only [Fin.consEquiv_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.succ_zero_eq_one, List.get_cons_zero]
    have h1 : (Fin.cons p r : Fin (w.length + 2) → Fin d) 1 = r 0 := rfl
    rw [h1, ← Fin.succ_last, Fin.cons_succ]
    have h2 : ∀ x : Fin w.length, (a :: w).get x.succ = w.get x := fun _ => rfl
    simp only [← Fin.succ_castSucc, Fin.cons_succ, h2]
    ring

namespace WeightedAutomaton

/-- **Run-count formula.** The number of accepting runs of `A` on `w` is
`𝟙_I · N(x₁) ⋯ N(x_n) · 𝟙_F` over `ℕ`, with `N(a) = (supp (M(a)_{p,q}))_{p,q}`. -/
theorem numAcceptingRuns_eq (A : WeightedAutomaton K Sig) (w : List Sig) :
    A.numAcceptingRuns w =
      (fun p => supp (A.I p)) ⬝ᵥ
        ((w.map fun a => (A.M a).map supp).prod *ᵥ fun q => supp (A.F q)) := by
  classical
  rw [← sum_paths_eq, numAcceptingRuns, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Matrix.map_apply]
  have hp := prod_supp (fun i : Fin w.length => A.M (w.get i) (q i.castSucc) (q i.succ))
  rw [hp]
  by_cases hI : A.I (q 0) = 0
  · rw [(supp_eq_zero_iff _).2 hI]; simp [hI]
  by_cases hF : A.F (q (Fin.last w.length)) = 0
  · rw [(supp_eq_zero_iff _).2 hF]; simp [hF]
  rw [(supp_eq_one_iff _).2 hI, (supp_eq_one_iff _).2 hF]
  split_ifs <;> simp_all

end WeightedAutomaton

end MazowieckiPuchSmertnig2502
