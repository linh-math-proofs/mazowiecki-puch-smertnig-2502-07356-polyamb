module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Group.Subsemigroup.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.CharP.Defs

/-!
# Eigenvalue-semigroup characterisation of polynomially ambiguous weighted automata

Source: F. Mazowiecki, A. Puch, D. Smertnig, *Pumping-Like Results for Copyless Cost Register
Automata and Polynomially Ambiguous Weighted Automata* (`arXiv:2502.07356`, STACS 2026),
Section 4, Conjecture `c:inverse-global` (shown in the paper to be equivalent to
Conjecture `c:inverse-pumping`). The converse direction is the paper's Theorem `t:poly_fin_gen`.

The conjecture was open in the source paper, so its truth value is encoded by `answer : Bool`.

## Notation dictionary (paper → Lean)
* field `K`, algebraic closure `\overline{K}` → `K`, `AlgebraicClosure K`;
* finite alphabet `Σ`, words `Σ^*` → `Sig` with `[Fintype Sig]`, `List Sig`;
* weighted automaton `𝒜 = (d, Σ, (M(a))_{a ∈ Σ}, I, F)` → `WeightedAutomaton K Sig`
  (states `Fin d`, `I F : Fin d → K`, `M a : Matrix (Fin d) (Fin d) K`);
* `M(w) = M(w₁) ⋯ M(wₙ)`, `M(ε) = 1` → `WeightedAutomaton.mat`;
* `𝒜(w) = Iᵀ · M(w) · F` → `WeightedAutomaton.eval`;
* accepting runs of the underlying (unweighted) automaton, where nonzero entries are the
  transitions / initial / final states → `WeightedAutomaton.numAcceptingRuns`;
* polynomially ambiguous: the number of accepting runs on `w` is `≤ p(|w|)` for a polynomial
  `p : ℕ → ℕ` → `WeightedAutomaton.IsPolynomiallyAmbiguous`;
* eigenvalue `α ∈ \overline{K}` of `M(w)`: a root of the characteristic polynomial of `M(w)`;
* finitely generated multiplicative subsemigroup `G ⊆ \overline{K}` → `Subsemigroup.closure S`
  for a `Finset S`;
* `α^N ∈ K` → `α ^ N ∈ Set.range (algebraMap K (AlgebraicClosure K))`.

## Conditional form (explicit external hypotheses)
`main_target` takes four cited published theorems, absent from Mathlib, as explicit `Prop`
hypotheses (no custom axioms); its conclusion is unchanged:
* `UnitEquationChar0` — Evertse; van der Poorten–Schlickewei (J. Austral. Math. Soc. Ser. A 51
  (1991) 154–170), as stated in Bell–Smertnig, Selecta Math. 27 (2021) Paper 34, Prop. 4.1;
* `DerksenMasserCharP` — Derksen–Masser, Proc. London Math. Soc. (3) 104 (2012) 1045–1083,
  Theorem 3(1), in the form used in Bell–Smertnig 2021, proof of Lemma 4.4;
* `BellSmertnigPolya` — Bell–Smertnig, Selecta Math. 27 (2021) Paper 34, Theorem 1.2 (a)⇒(b)
  (rational Pólya series are recognised by unambiguous weighted automata);
* `RadicalFG` — Bell–Smertnig 2021, Lemma 4.3 (radicals of finitely generated subgroups of
  fields finitely generated over `𝔽_p` are finitely generated).

The hypothesis "`f` is recognised by a weighted automaton `(d, I, M, F)` whose matrices `M(w)`
satisfy the eigenvalue condition" is stated with an existential over recognising automata.
This is equivalent to imposing the condition on the minimal automaton of `f` (the minimal
automaton is a subquotient of every recognising automaton, so its eigenvalues form a subset).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

/-- A weighted automaton over a field `K` with alphabet `Sig` (`arXiv:2502.07356`, Section 2.1):
dimension `d`, initial vector `I`, final vector `F`, and transition matrices `M a`. -/
structure WeightedAutomaton (K : Type) (Sig : Type) where
  /-- The dimension (number of states). -/
  d : ℕ
  /-- The initial vector `I ∈ K^d`. -/
  I : Fin d → K
  /-- The transition matrices `M(a) ∈ K^{d×d}`. -/
  M : Sig → Matrix (Fin d) (Fin d) K
  /-- The final vector `F ∈ K^d`. -/
  F : Fin d → K

namespace WeightedAutomaton

variable {K : Type} [Field K] {Sig : Type}

/-- `M(w) = M(w₁) ⋯ M(wₙ)`, with `M(ε)` the identity matrix. -/
noncomputable def mat (A : WeightedAutomaton K Sig) (w : List Sig) :
    Matrix (Fin A.d) (Fin A.d) K :=
  (w.map A.M).prod

/-- The function recognised by `A`: `A(w) = Iᵀ · M(w) · F`. -/
noncomputable def eval (A : WeightedAutomaton K Sig) (w : List Sig) : K :=
  dotProduct A.I (Matrix.mulVec (A.mat w) A.F)

/-- `A` recognises `f : Sig^* → K`. -/
def Recognizes (A : WeightedAutomaton K Sig) (f : List Sig → K) : Prop :=
  ∀ w : List Sig, A.eval w = f w

/-- The number of accepting runs of the underlying automaton of `A` on the word `w`:
state sequences `q₀, …, q_n` (with `n = |w|`) such that `I[q₀] ≠ 0`, `F[q_n] ≠ 0`, and
`M(w_i)[q_{i-1}, q_i] ≠ 0` for every `1 ≤ i ≤ n` (transitions of weight `0` are ignored). -/
noncomputable def numAcceptingRuns (A : WeightedAutomaton K Sig) (w : List Sig) : ℕ :=
  Nat.card {q : Fin (w.length + 1) → Fin A.d //
    A.I (q 0) ≠ 0 ∧ A.F (q (Fin.last w.length)) ≠ 0 ∧
      ∀ i : Fin w.length, A.M (w.get i) (q i.castSucc) (q i.succ) ≠ 0}

/-- `A` is polynomially ambiguous: there is a polynomial `p` with natural coefficients such
that every word `w` has at most `p(|w|)` accepting runs. -/
def IsPolynomiallyAmbiguous (A : WeightedAutomaton K Sig) : Prop :=
  ∃ p : Polynomial ℕ, ∀ w : List Sig, A.numAcceptingRuns w ≤ p.eval w.length

/-- `α ∈ \overline{K}` is an eigenvalue of `M(w)`: a root of the characteristic polynomial. -/
def IsEigenvalueOf (A : WeightedAutomaton K Sig) (w : List Sig)
    (α : AlgebraicClosure K) : Prop :=
  Polynomial.aeval α (A.mat w).charpoly = 0

end WeightedAutomaton

open WeightedAutomaton

/-- The eigenvalue-semigroup hypothesis of Conjecture `c:inverse-global`: there are a
finitely generated multiplicative subsemigroup `G = ⟨S⟩ ⊆ \overline{K}` and `N ≥ 1` such that
all eigenvalues of all `M(w)`, `w ∈ Sig^*`, lie in `G`, and `α^N ∈ K` for all `α ∈ G`. -/
def EigenvalueSemigroupCondition {K : Type} [Field K] {Sig : Type}
    (A : WeightedAutomaton K Sig) : Prop :=
  ∃ (S : Finset (AlgebraicClosure K)) (N : ℕ), 1 ≤ N ∧
    (∀ (w : List Sig) (α : AlgebraicClosure K), A.IsEigenvalueOf w α →
      α ∈ Subsemigroup.closure (S : Set (AlgebraicClosure K))) ∧
    (∀ α ∈ Subsemigroup.closure (S : Set (AlgebraicClosure K)),
      α ^ N ∈ Set.range (algebraMap K (AlgebraicClosure K)))

/-- The statement of Conjecture `c:inverse-global` (`arXiv:2502.07356`, Section 4): if
`f : Sig^* → K` is recognised by a weighted automaton satisfying the eigenvalue-semigroup
condition, then `f` is recognised by a polynomially ambiguous weighted automaton. -/
def InverseGlobalConjecture : Prop :=
  ∀ (K : Type) [Field K] (Sig : Type) [Fintype Sig] (f : List Sig → K),
    (∃ A : WeightedAutomaton K Sig, A.Recognizes f ∧ EigenvalueSemigroupCondition A) →
    ∃ B : WeightedAutomaton K Sig, B.IsPolynomiallyAmbiguous ∧ B.Recognizes f

/-! ## Cited external theorems (explicit hypotheses of `main_target`) -/

/-- `x = (x_0, …, x_k)` is a non-degenerate solution with coordinates in `Λ` of the unit
equation `a_0 x_0 + ⋯ + a_k x_k = 0`: all `x_i ∈ Λ`, the full sum vanishes, and no non-empty
proper subsum `∑_{i ∈ J} a_i x_i` vanishes. -/
def IsNondegSolution {F : Type} [Field F] {k : ℕ} (Λ : Subgroup Fˣ)
    (a x : Fin (k + 1) → Fˣ) : Prop :=
  (∀ i, x i ∈ Λ) ∧ (∑ i, (a i : F) * (x i : F)) = 0 ∧
    ∀ J : Finset (Fin (k + 1)), J.Nonempty → J ≠ Finset.univ →
      (∑ i ∈ J, (a i : F) * (x i : F)) ≠ 0

/-- The radical `√Λ = {x ∈ Fˣ : x^n ∈ Λ for some n ≥ 1}` of a subgroup `Λ ≤ Fˣ`. -/
def radicalSet {F : Type} [Field F] (Λ : Subgroup Fˣ) : Set Fˣ :=
  {x : Fˣ | ∃ n : ℕ, 1 ≤ n ∧ x ^ n ∈ Λ}

/-- The map `ψ⁻¹ ∘ φ_q^e ∘ ψ` on `(Fˣ)^{k+1}`, where `ψ(y)_i = β_i y_i` and
`φ_q(y)_i = y_i^q`; explicitly `y ↦ (β_i⁻¹ (β_i y_i)^{q^e})_i`. -/
def frobTwist {F : Type} [Field F] {k : ℕ} (q : ℕ) (β : Fin (k + 1) → Fˣ) (e : ℕ)
    (y : Fin (k + 1) → Fˣ) : Fin (k + 1) → Fˣ :=
  fun i => (β i)⁻¹ * (β i * y i) ^ (q ^ e)

/-- The point `(ψ_1⁻¹ φ_q^{e_1} ψ_1) ∘ ⋯ ∘ (ψ_h⁻¹ φ_q^{e_h} ψ_h)(τ)` of the Frobenius orbit
`[ψ_1, …, ψ_h]_q(τ)` (Derksen–Masser 2012; Bell–Smertnig 2021, proof of Lemma 4.4), where
`ψ_j(y)_i = β j i · y_i`. -/
def frobOrbitPoint {F : Type} [Field F] {k : ℕ} (q : ℕ) {h : ℕ}
    (β : Fin h → Fin (k + 1) → Fˣ) (es : Fin h → ℕ) (τ : Fin (k + 1) → Fˣ) :
    Fin (k + 1) → Fˣ :=
  (List.ofFn fun j => frobTwist q (β j) (es j)).foldr (· ∘ ·) id τ

/-- **[UE] Unit equations in characteristic 0** (Evertse; van der Poorten–Schlickewei,
*Additive relations in fields*, J. Austral. Math. Soc. Ser. A 51 (1991) 154–170; stated as
Bell–Smertnig, Selecta Math. 27 (2021) Paper 34, Proposition 4.1; see also Evertse–Győry,
*Unit Equations in Diophantine Number Theory*, Ch. 6, and Bombieri–Gubler Thm. 7.4.1).
For a field `F` of characteristic `0`, a finitely generated subgroup `Λ ≤ Fˣ`, `k ≥ 1` and
`a_0, …, a_k ∈ Fˣ`, the non-degenerate solutions of `a_0 x_0 + ⋯ + a_k x_k = 0` with
coordinates in `Λ` form finitely many projective points (normalised by `x_0`). -/
def UnitEquationChar0 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (Λ : Subgroup Fˣ), Λ.FG →
    ∀ (k : ℕ), 1 ≤ k → ∀ (a : Fin (k + 1) → Fˣ),
      ((fun x : Fin (k + 1) → Fˣ => fun i => (x i : F) / (x 0 : F)) ''
        {x | IsNondegSolution Λ a x}).Finite

/-- **[DM] Unit equations in characteristic `p`** (H. Derksen, D. Masser, *Linear equations
over multiplicative groups, recurrences, and mixing I*, Proc. London Math. Soc. (3) 104
(2012) 1045–1083, Theorem 3(1); in the form used by Bell–Smertnig 2021, proof of Lemma 4.4).
Let `F` have characteristic `p > 0`, let `Λ ≤ Fˣ` have finitely generated radical `√Λ`,
`k ≥ 2`, and `a_0, …, a_k ∈ Fˣ`. Then for some `q = p^e` (`e ≥ 1`) there are finitely many
data `(τ_t, β_t)` (`t < m`), with `β_t` a family of `h_t` vectors in `(√Λ)^{k+1}`, such that
every non-degenerate solution in `Λ` is projectively equal to a point of some Frobenius orbit
`[ψ_{t,1}, …, ψ_{t,h_t}]_q(τ_t)`. -/
def DerksenMasserCharP : Prop :=
  ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
    ∀ (Λ : Subgroup Fˣ),
      (∃ T : Finset Fˣ, (Subgroup.closure (T : Set Fˣ) : Set Fˣ) = radicalSet Λ) →
      ∀ (k : ℕ), 2 ≤ k → ∀ (a : Fin (k + 1) → Fˣ),
        ∃ e : ℕ, 1 ≤ e ∧
          ∃ (m : ℕ) (τ : Fin m → Fin (k + 1) → Fˣ) (h : Fin m → ℕ)
            (β : (t : Fin m) → Fin (h t) → Fin (k + 1) → Fˣ),
            (∀ t j i, β t j i ∈ radicalSet Λ) ∧
            ∀ x : Fin (k + 1) → Fˣ, IsNondegSolution Λ a x →
              ∃ (t : Fin m) (es : Fin (h t) → ℕ) (c : Fˣ),
                ∀ i, x i = c * frobOrbitPoint (p ^ e) (β t) es (τ t) i

/-- **[BS] Rational Pólya series are unambiguous** (J. P. Bell, D. Smertnig, *Noncommutative
rational Pólya series*, Selecta Math. (N.S.) 27 (2021) Paper 34, Theorem 1.2 (a)⇒(b), case
`R = K` a field). If `f : Sig^* → k` is recognised by a weighted automaton and all nonzero
values of `f` lie in a finitely generated subgroup `Λ ≤ kˣ`, then `f` is recognised by an
unambiguous weighted automaton (at most one accepting run on every word). -/
def BellSmertnigPolya : Prop :=
  ∀ (k : Type) [Field k] (Sig : Type) [Fintype Sig] [Nonempty Sig] (f : List Sig → k),
    (∃ A : WeightedAutomaton k Sig, A.Recognizes f) →
    (∃ Λ : Subgroup kˣ, Λ.FG ∧ ∀ w, f w = 0 ∨ ∃ u ∈ Λ, (u : k) = f w) →
    ∃ B : WeightedAutomaton k Sig, B.Recognizes f ∧ ∀ w, B.numAcceptingRuns w ≤ 1

/-- **[Rad] Radicals in finitely generated fields of characteristic `p`** (Bell–Smertnig,
Selecta Math. 27 (2021) Paper 34, Lemma 4.3; via finiteness of integral closure and
finite generation of unit groups of affine domains, Lang, *Fundamentals of Diophantine
Geometry*, Prop. 2.4.1 and Cor. 2.7.3). If `F` has characteristic `p > 0` and is finitely
generated as a field (over its prime field), and `Λ ≤ Fˣ` is finitely generated, then
`√Λ` is a finitely generated subgroup. -/
def RadicalFG : Prop :=
  ∀ (F : Type) [Field F] (p : ℕ) [CharP F p], p.Prime →
    (∃ S : Finset F, Subfield.closure (S : Set F) = ⊤) →
    ∀ (Λ : Subgroup Fˣ), Λ.FG →
      ∃ T : Finset Fˣ, (Subgroup.closure (T : Set Fˣ) : Set Fˣ) = radicalSet Λ

/-- The truth value of Conjecture `c:inverse-global` (open in the source paper). -/
def answer : Bool := sorry

/-- Main target (conditional on the cited theorems `UnitEquationChar0`, `DerksenMasserCharP`,
`BellSmertnigPolya`, `RadicalFG`): Conjecture `c:inverse-global` holds iff `answer = true`. -/
theorem main_target (hUE : UnitEquationChar0) (hDM : DerksenMasserCharP)
    (hBS : BellSmertnigPolya) (hRad : RadicalFG) :
    if answer then InverseGlobalConjecture else ¬ InverseGlobalConjecture := by
  sorry

end MazowieckiPuchSmertnig2502
