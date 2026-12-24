module

public import Series
public import Runs
public import LastExit

/-!
# AutCauchy: Cauchy products with a letter preserve polynomial ambiguity

Lemma 6.1 of the proof (generalised from unambiguous to polynomially ambiguous factors): if
`g₁, g₂ : Sig^* → K` are recognised by polynomially ambiguous weighted automata, then so is the
Cauchy product `g₁ a g₂`.  The automaton has state set `Q₁ ⊔ Q₂`, initial weights `I₁` on `Q₁`,
final weights `F₂` on `Q₂`, the transitions of both automata, and an `a`-labelled transition
`p → p'` of weight `F₁[p] I₂[p']` for `p ∈ Q₁`, `p' ∈ Q₂`.  Its recognised series and its run
counts are both computed by the last-exit expansion (`lastExit_pos`), over `K` and over `ℕ`
respectively (`numAcceptingRuns_eq`); the run count on `w` is at most `|w| · P₁(|w|) · P₂(|w|)`.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

open Matrix

/-! ## Block-triangular products and their recognised series -/

section Generic
variable {R : Type} [CommSemiring R] {Sig : Type} {m n : Type} [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

/-- Products of block upper-triangular matrices with a letter-dependent corner: the corner of
the product is the last-exit sum `∑_t M₁(w_{<t}) C(w_t) M₂(w_{>t})`. -/
private lemma prod_fromBlocks (M₁ : Sig → Matrix m m R) (C : Sig → Matrix m n R)
    (M₂ : Sig → Matrix n n R) (w : List Sig) :
    (w.map fun b => fromBlocks (M₁ b) (C b) 0 (M₂ b)).prod =
      fromBlocks (w.map M₁).prod
        (∑ t : Fin w.length, (((w.take t).map M₁).prod * C (w.get t) *
          ((w.drop (t + 1)).map M₂).prod)) 0 (w.map M₂).prod := by
  set P : List Sig → Matrix (m ⊕ n) (m ⊕ n) R :=
    fun w => (w.map fun b => fromBlocks (M₁ b) (C b) 0 (M₂ b)).prod with hP
  have hblk : ∀ w, P w = fromBlocks (w.map M₁).prod (P w).toBlocks₁₂ 0 (w.map M₂).prod := by
    intro w
    induction w with
    | nil => simp [hP, ← fromBlocks_one]
    | cons b w ih =>
      have : P (b :: w) = fromBlocks (M₁ b) (C b) 0 (M₂ b) * P w := by simp [hP]
      rw [this, ih, fromBlocks_multiply]
      simp
  have key := lastExit_pos (fun u => (u.map M₁).prod) (fun u => (P u).toBlocks₁₂)
    (fun u => (u.map M₂).prod) (by simp) (by intro a w; simp) (by ext i j; simp [hP, toBlocks₁₂])
    (by
      intro a w
      have : P (a :: w) = fromBlocks (M₁ a) (C a) 0 (M₂ a) * P w := by simp [hP]
      rw [this, hblk w, fromBlocks_multiply]
      simp [hP])
    w
  change P w = _
  rw [hblk w, key]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [hP]

/-- The series recognised by the Cauchy block construction is the Cauchy product
`g₁ a g₂` of the series recognised by the two blocks. -/
private lemma eval_fromBlocks [DecidableEq Sig] (I₁ F₁ : m → R) (I₂ F₂ : n → R)
    (M₁ : Sig → Matrix m m R) (M₂ : Sig → Matrix n n R) (a : Sig) (w : List Sig) :
    Sum.elim I₁ 0 ⬝ᵥ ((w.map fun b => fromBlocks (M₁ b)
        (if b = a then vecMulVec F₁ I₂ else 0) 0 (M₂ b)).prod *ᵥ Sum.elim 0 F₂) =
      cauchyLetter (fun u => I₁ ⬝ᵥ ((u.map M₁).prod *ᵥ F₁))
        (fun v => I₂ ⬝ᵥ ((v.map M₂).prod *ᵥ F₂)) a w := by
  rw [prod_fromBlocks, fromBlocks_mulVec]
  simp only [cauchyLetter]
  rw [sumElim_dotProduct_sumElim, zero_dotProduct, add_zero]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]
  rw [show (fun _ : m => (0 : R)) = 0 from rfl, mulVec_zero, zero_add, sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs with h
  · rw [← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec]
    simp [dotProduct_mulVec, mulVec_smul, dotProduct_smul, mul_comm]
  · simp
end Generic

/-! ## Reindexing `Q₁ ⊔ Q₂` by `Fin (d₁ + d₂)` -/

section Reindex
variable {R : Type} [CommSemiring R] {Sig : Type} {α β : Type} [Fintype α] [Fintype β]

private lemma prod_submatrix [DecidableEq α] [DecidableEq β] (blk : Sig → Matrix α α R)
    (e : α ≃ β) (w : List Sig) :
    (w.map fun b => (blk b).submatrix e.symm e.symm).prod =
      (w.map blk).prod.submatrix e.symm e.symm := by
  induction w with
  | nil => simp [submatrix_one_equiv]
  | cons b w ih => simp [ih, submatrix_mul_equiv]

private lemma dot_submatrix (u v : α → R) (P : Matrix α α R) (e : α ≃ β) :
    (u ∘ e.symm) ⬝ᵥ (P.submatrix e.symm e.symm *ᵥ (v ∘ e.symm)) = u ⬝ᵥ (P *ᵥ v) := by
  rw [submatrix_mulVec_equiv, comp_equiv_dotProduct_comp_equiv]
  congr 2
  funext x; simp
end Reindex

/-! ## Support indicators and polynomial bounds -/

private lemma ac_supp_zero {K : Type} [Field K] : supp (0 : K) = 0 := by simp [supp]

private lemma ac_supp_mul {K : Type} [Field K] (x y : K) : supp (x * y) = supp x * supp y := by
  by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [supp, hx, hy]

private lemma poly_eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

private lemma cauchyLetter_le {Sig : Type} (g₁ g₂ : List Sig → ℕ) (P₁ P₂ : Polynomial ℕ)
    (h₁ : ∀ u, g₁ u ≤ P₁.eval u.length) (h₂ : ∀ v, g₂ v ≤ P₂.eval v.length) (a : Sig)
    (w : List Sig) :
    cauchyLetter g₁ g₂ a w ≤ (Polynomial.X * P₁ * P₂).eval w.length := by
  classical
  simp only [cauchyLetter, Polynomial.eval_mul, Polynomial.eval_X]
  calc _ ≤ ∑ _t : Fin w.length, P₁.eval w.length * P₂.eval w.length := by
        refine Finset.sum_le_sum fun t _ => ?_
        split_ifs
        · exact Nat.mul_le_mul
            ((h₁ _).trans (poly_eval_mono _ (by simp)))
            ((h₂ _).trans (poly_eval_mono _ (by simp)))
        · exact Nat.zero_le _
    _ = _ := by simp [mul_assoc]

variable {K : Type} [Field K] {Sig : Type}

open Classical in
/-- The automaton recognising `g₁ a g₂`: states `Q₁ ⊔ Q₂` (reindexed by `Fin (d₁ + d₂)`). -/
private noncomputable def cauchyAut (B₁ B₂ : WeightedAutomaton K Sig) (a : Sig) :
    WeightedAutomaton K Sig where
  d := B₁.d + B₂.d
  I := Sum.elim B₁.I 0 ∘ finSumFinEquiv.symm
  M b := (fromBlocks (B₁.M b) (if b = a then vecMulVec B₁.F B₂.I else 0) 0 (B₂.M b)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm
  F := Sum.elim 0 B₂.F ∘ finSumFinEquiv.symm

open Classical in
private lemma cauchyAut_eval (B₁ B₂ : WeightedAutomaton K Sig) (a : Sig) (w : List Sig) :
    (cauchyAut B₁ B₂ a).eval w = cauchyLetter B₁.eval B₂.eval a w := by
  show (Sum.elim B₁.I 0 ∘ finSumFinEquiv.symm) ⬝ᵥ ((w.map fun b =>
      (fromBlocks (B₁.M b) (if b = a then vecMulVec B₁.F B₂.I else 0) 0 (B₂.M b)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).prod *ᵥ (Sum.elim 0 B₂.F ∘ finSumFinEquiv.symm)) = _
  rw [prod_submatrix (fun b => fromBlocks (B₁.M b) (if b = a then vecMulVec B₁.F B₂.I else 0) 0
    (B₂.M b)), dot_submatrix]
  exact eval_fromBlocks B₁.I B₁.F B₂.I B₂.F B₁.M B₂.M a w

open Classical in
private lemma cauchyAut_runs (B₁ B₂ : WeightedAutomaton K Sig) (a : Sig) (w : List Sig) :
    (cauchyAut B₁ B₂ a).numAcceptingRuns w =
      cauchyLetter B₁.numAcceptingRuns B₂.numAcceptingRuns a w := by
  rw [WeightedAutomaton.numAcceptingRuns_eq]
  show (fun p => supp ((Sum.elim B₁.I 0 ∘ finSumFinEquiv.symm) p)) ⬝ᵥ ((w.map fun b =>
      ((fromBlocks (B₁.M b) (if b = a then vecMulVec B₁.F B₂.I else 0) 0 (B₂.M b)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).map supp).prod *ᵥ
      (fun p => supp ((Sum.elim (0 : Fin B₁.d → K) B₂.F ∘ finSumFinEquiv.symm) p))) = _
  have hI : (fun p => supp ((Sum.elim B₁.I 0 ∘ finSumFinEquiv.symm) p)) =
      Sum.elim (fun p => supp (B₁.I p)) 0 ∘ (finSumFinEquiv (m := B₁.d) (n := B₂.d)).symm := by
    funext i
    simp only [Function.comp_apply]
    cases finSumFinEquiv.symm i <;> simp [ac_supp_zero]
  have hF : (fun p => supp ((Sum.elim (0 : Fin B₁.d → K) B₂.F ∘ finSumFinEquiv.symm) p)) =
      Sum.elim (0 : Fin B₁.d → ℕ) (fun p => supp (B₂.F p)) ∘ (finSumFinEquiv (m := B₁.d) (n := B₂.d)).symm := by
    funext i
    simp only [Function.comp_apply]
    cases finSumFinEquiv.symm i <;> simp [ac_supp_zero]
  have hM : (fun b => ((fromBlocks (B₁.M b) (if b = a then vecMulVec B₁.F B₂.I else 0) 0
      (B₂.M b)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm).map supp) = fun b =>
      (fromBlocks ((B₁.M b).map supp)
        (if b = a then vecMulVec (fun p => supp (B₁.F p)) (fun p => supp (B₂.I p)) else 0) 0
        ((B₂.M b).map supp)).submatrix (finSumFinEquiv (m := B₁.d) (n := B₂.d)).symm
          finSumFinEquiv.symm := by
    funext b
    rw [← submatrix_map, fromBlocks_map]
    congr 2
    · split_ifs
      · ext i j; simp [vecMulVec, ac_supp_mul]
      · ext i j; simp [ac_supp_zero]
    · ext i j; simp [ac_supp_zero]
  rw [hI, hF, hM, prod_submatrix (fun b => fromBlocks ((B₁.M b).map supp)
        (if b = a then vecMulVec (fun p => supp (B₁.F p)) (fun p => supp (B₂.I p)) else 0) 0
        ((B₂.M b).map supp)), dot_submatrix, eval_fromBlocks]
  congr 1
  · funext u; rw [WeightedAutomaton.numAcceptingRuns_eq]
  · funext v; rw [WeightedAutomaton.numAcceptingRuns_eq]

/-- **Lemma 6.1.** Cauchy products with a letter of polynomially ambiguous series are
polynomially ambiguous. -/
theorem IsPolyAmb.cauchyLetter {g₁ g₂ : List Sig → K} (h₁ : IsPolyAmb K g₁)
    (h₂ : IsPolyAmb K g₂) (a : Sig) : IsPolyAmb K (cauchyLetter g₁ g₂ a) := by
  obtain ⟨B₁, ⟨P₁, hP₁⟩, hB₁⟩ := h₁
  obtain ⟨B₂, ⟨P₂, hP₂⟩, hB₂⟩ := h₂
  refine ⟨cauchyAut B₁ B₂ a, ⟨Polynomial.X * P₁ * P₂, fun w => ?_⟩, fun w => ?_⟩
  · rw [cauchyAut_runs]; exact cauchyLetter_le _ _ _ _ hP₁ hP₂ a w
  · rw [cauchyAut_eval]
    have e₁ : B₁.eval = g₁ := funext hB₁
    have e₂ : B₂.eval = g₂ := funext hB₂
    rw [e₁, e₂]

end MazowieckiPuchSmertnig2502
