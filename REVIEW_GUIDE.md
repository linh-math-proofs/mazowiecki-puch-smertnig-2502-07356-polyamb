# Review guide: Polynomially Ambiguous Weighted Automata over Fields: A Proof of the Mazowiecki–Puch–Smertnig Eigenvalue Conjectures

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-24-000277](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000277&version=1)
- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.25543466](https://doi.org/10.5281/zenodo.25543466)
- **Source problem:** [arXiv:2502.07356](https://arxiv.org/abs/2502.07356)
- **Pinned toolchain:** `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577fe`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check the proof modules.** The checked theorem is an implication: `MazowieckiPuchSmertnig2502.main_target` takes the explicit hypotheses [`UnitEquationChar0`](Challenge.lean#L166), [`DerksenMasserCharP`](Challenge.lean#L180), [`BellSmertnigPolya`](Challenge.lean#L198), and [`RadicalFG`](Challenge.lean#L210) as `Prop` arguments, and Lean's kernel checks only that they imply the conclusion. Reading it as an unconditional result additionally requires establishing, as a mathematical obligation outside Lean, that these exact Lean formulations are true (for example, that each follows from the cited published theorem it restates); Lean, Comparator, and the anti-cheating scan do not check this.

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 226 | `46f9d4fb38b854b29c3b91de51256482d2503ae92ad4846113f976374a555a05` |
| [`comparator.json`](comparator.json) | 15 | `2962fdb2b5d0900cdc698154260ff3a85a0a334bbe21746e680bc792e4ff3495` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `MazowieckiPuchSmertnig2502.main_target`
- **Exported answer/definition(s):** `MazowieckiPuchSmertnig2502.answer`
- **Explicit hypotheses (assumed, not proved):** [`UnitEquationChar0`](Challenge.lean#L166), [`DerksenMasserCharP`](Challenge.lean#L180), [`BellSmertnigPolya`](Challenge.lean#L198), [`RadicalFG`](Challenge.lean#L210)
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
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
```

## 2. Dictionary to the paper and mechanization boundary

| Lean | Paper |
|---|---|
| `MazowieckiPuchSmertnig2502.main_target` | Theorem A (polynomial ambiguity) / Conjecture 34 of [MPS] |
| `MazowieckiPuchSmertnig2502.inverseGlobalConjecture_holds` | Theorem A, polynomial-ambiguity conclusion |
| `MazowieckiPuchSmertnig2502.InverseGlobalConjecture` | Conjecture 34 of [MPS] for an arbitrary recognising automaton (Corollary B, (4)⇒(1)) |
| `MazowieckiPuchSmertnig2502.EigenvalueSemigroupCondition` | hypotheses (H1) and (H2) |
| `MazowieckiPuchSmertnig2502.WeightedAutomaton.IsPolynomiallyAmbiguous` | polynomial ambiguity (accepting runs bounded by a polynomial in |w|) |
| `MazowieckiPuchSmertnig2502.UnitEquationChar0` | unit equations in characteristic 0 (Evertse; van der Poorten–Schlickewei) |
| `MazowieckiPuchSmertnig2502.DerksenMasserCharP` | unit equations in characteristic p (Derksen–Masser, Theorem 3(1)) |
| `MazowieckiPuchSmertnig2502.BellSmertnigPolya` | rational Pólya series are unambiguous [BS21, Theorem 1.2] |
| `MazowieckiPuchSmertnig2502.RadicalFG` | finite generation of radicals in finitely generated fields of characteristic p [BS21, Lemma 4.3] |
| `MazowieckiPuchSmertnig2502.exists_corner` | Lemma 4.1 (the invertible corner T ⊆ GL(U)) |
| `MazowieckiPuchSmertnig2502.exists_sandwich` | Lemma 4.2, sandwich identity (4.1) |
| `MazowieckiPuchSmertnig2502.sparse_ratios` | Lemma 5.2 (sparse ratios) |
| `MazowieckiPuchSmertnig2502.exists_pos_avoid` | Lemma 5.3 (positive box) |
| `MazowieckiPuchSmertnig2502.exists_nat_not_sum` | Lemma 5.4 (no linear growth) |
| `MazowieckiPuchSmertnig2502.CornerSetting.isDiag_of_charZero` | Lemma 5.5 (diagonalisability in characteristic 0) |
| `MazowieckiPuchSmertnig2502.CornerSetting.ncard_blockProd_ne_zero_le` | Lemma 5.8 (at most r^3 nonzero block products) |
| `MazowieckiPuchSmertnig2502.CornerSetting.exists_permuted_refinement` | Lemma 5.9 (refinements permuted by B) |
| `MazowieckiPuchSmertnig2502.CornerSetting.exists_separating_decomposition` | Lemma 5.11, (P1) and (P2) |
| `MazowieckiPuchSmertnig2502.finite_mod_scalars` | Lemma 5.12 (Burnside finiteness modulo scalars) |
| `MazowieckiPuchSmertnig2502.CornerSetting.structure` | Theorem 5.1 (finitely many cosets A_τΔ with scalars in Γ) |
| `MazowieckiPuchSmertnig2502.irreducible_entries_mem_polyaSpan` | Proposition 6.1 (block entries in the Pólya span) |
| `MazowieckiPuchSmertnig2502.entries_mem_paSpan` | Lemma 3.1 and expansion (7.1), via two-block induction |
| `MazowieckiPuchSmertnig2502.isPolyAmb_of_mem_paSpan` | descent from L to K and assembly of Theorem A(b) |

- **Formalized scope:** main_target proves InverseGlobalConjecture (answer = true): for every field K and finite alphabet Σ, if f: Σ* → K is recognised by a weighted automaton all of whose eigenvalues of all M(w) lie in a finitely generated subsemigroup G of the algebraic closure of K with α^N ∈ K for all α ∈ G, then f is recognised by a polynomially ambiguous weighted automaton over K. This is the qualitative conclusion of Theorem A for an arbitrary (not necessarily minimal) recognising automaton, i.e. Conjecture 34 of the source paper. It is conditional on four cited theorems stated as explicit hypotheses: UnitEquationChar0 (Evertse; van der Poorten–Schlickewei), DerksenMasserCharP (Derksen–Masser, Theorem 3(1)), BellSmertnigPolya (Bell–Smertnig, Theorem 1.2) and RadicalFG (Bell–Smertnig, Lemma 4.3).
- **Mechanization boundary:** The polynomial-ambiguity conclusion of Theorem A is Lean-verified with the standard axioms only, conditional on four imported theorems taken as explicit hypotheses: unit equations in characteristic 0 (Evertse; van der Poorten–Schlickewei) and in characteristic p (Derksen–Masser, Theorem 3(1)), the Bell–Smertnig theorem that rational Pólya series are unambiguous (Selecta Math. 2021, Theorem 1.2), and finite generation of radicals in finitely generated fields of positive characteristic (Bell–Smertnig, Lemma 4.3). Prose only: the Cauchy-product normal form of Theorem A(a), the explicit exponent m−1 in Theorem A(b), and Corollary B, whose implications (1)⇒(2) and (2)⇒(3) are Theorem 28 and Lemma 35 of the source paper. Exact-arithmetic sanity checks (rank-2 singular irreducible semigroups over Q and F_3(t), a descent example from Q(√2) to Q, and a 4×4 mixed example) are not load-bearing.
- **Statement divergences from source paper:** The Lean hypothesis asks that all eigenvalues (including 0) of all M(w) lie in G, while (H1) of Theorem A concerns only nonzero eigenvalues; the two are equivalent after replacing G by G ∪ {0}. Lean proves only polynomial ambiguity: the Cauchy-product normal form of Theorem A(a), the run bound C(|w|+1)^{m−1} with m the composition length, and the equivalences of Corollary B (which also use Theorem 28 and Lemma 35 of the source paper) are not formalised. The formal proof works over the algebraic closure Ω of K instead of a finite extension L of a finitely generated subfield K1 (finiteness of μ_∞(L) is replaced by finiteness of the torsion of Γ, and restriction of scalars by projecting the Ω-span of K-rational series with K-linear functionals), derives the block-triangular expansion by induction on two blocks via a last-exit identity rather than an m-block composition series, and generalises the Cauchy-product lemma to polynomially ambiguous factors.

## 3. Proof architecture and module map

Reduce to a finitely generated field K1 ⊆ K and a block upper triangular representation over a finite extension L whose diagonal blocks span full matrix algebras, with all nonzero eigenvalues in a finitely generated group Γ ≤ L^× and Γ^N ⊆ K1. In each block μ choose E = μ(w0) of minimal nonzero rank r with rank E² = r; the nonzero corners Eμ(z)E restrict to a semigroup T of invertible maps of U = im E spanning End(U), and simplicity of the matrix ring gives a sandwich identity expressing μ(w) through finitely many shifted corners E μ(y' w y) E. A structure theorem for semigroups of invertible matrices with finitely generated spectrum, proved without finite generation and in all characteristics (unit equations with positive exponents only, a density argument for Derksen–Masser Frobenius orbits as in Puch–Smertnig, steady elements, eigenspace permutation, Burnside's projective finiteness), places T in finitely many cosets of a block-scalar group with scalars in Γ. Hence every K1-coordinate of every corner entry is a rational Pólya series over K1, unambiguous by Bell–Smertnig, and expanding the block-triangular product yields a K-linear combination of Cauchy products of at most m Pólya series, recognised with O(|w|^{m−1}) accepting runs.

Total Lean source: **41 modules** (**6,862 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`AutCauchy.lean`](AutCauchy.lean) | 203 | AutCauchy: Cauchy products with a letter preserve polynomial ambiguity — `IsPolyAmb.cauchyLetter` (L192) |
| [`AutClosure.lean`](AutClosure.lean) | 338 | AutClosure: closure properties of rational and polynomially ambiguous series — `isRational_zero` (L239), `IsRational.add` (L242), `IsRational.smul` (L248), `IsRational.sum` (L253), `isRational_matrixCoeff` (L264), `isRational_mat_entry` (L269), +8 more |
| [`Basic.lean`](Basic.lean) | 186 | Basic: the problem's definitions (verbatim from the challenge statement) — `WeightedAutomaton` (L31), `mat` (L46), `eval` (L51), `Recognizes` (L55), `numAcceptingRuns` (L61), `IsPolynomiallyAmbiguous` (L68), +11 more |
| [`BlockBound.lean`](BlockBound.lean) | 315 | BlockBound: Lemma 4.7 (the bound on block products) — `CornerSetting.ncard_blockProd_ne_zero_le` (L280) |
| [`BlockTri.lean`](BlockTri.lean) | 115 | BlockTri: block upper-triangular form from an invariant subspace — `exists_blockTriangular` (L37), `charpoly_reindex_conj` (L85), `isRoot_charpoly_of_toBlocks` (L101), `isRoot_charpoly_of_toBlocks` (L109) |
| [`Burnside.lean`](Burnside.lean) | 374 | Burnside: invariant subspaces of proper matrix semigroups over algebraically closed fields — `exists_invariant_of_span_ne_top` (L350) |
| [`BurnsideFinite.lean`](BurnsideFinite.lean) | 121 | BurnsideFinite: Lemma 4.11 (Burnside's finiteness theorem) — `finite_mod_scalars` (L48) |
| [`Challenge.lean`](Challenge.lean) | 226 | Eigenvalue-semigroup characterisation of polynomially ambiguous weighted automata — `WeightedAutomaton` (L62), `mat` (L77), `eval` (L82), `Recognizes` (L86), `numAcceptingRuns` (L92), `IsPolynomiallyAmbiguous` (L99), +13 more |
| [`Corner.lean`](Corner.lean) | 267 | Corner: Lemma 3.1 (the invertible corner of an irreducible block) — `cornerSpace` (L37), `mulVec_mem_cornerSpace` (L40), `cornerRestrict` (L46), `cornerSemigroup` (L51), `cornerRestrict_hasEigenvalue` (L56), `exists_corner` (L157) |
| [`Defs4.lean`](Defs4.lean) | 89 | Defs4: definitions for §4 of the proof (semigroups of invertible maps with f.g. spectrum) — `CornerSetting` (L37), `IsDiag` (L45), `IsSteady` (L50), `SpectralData` (L56), `blockProd` (L71), `Sparse` (L78), +1 more |
| [`Diag0.lean`](Diag0.lean) | 149 | Diag0: Lemma 4.5 (diagonalisability in characteristic `0`) — `CornerSetting.isDiag_of_charZero` (L100) |
| [`EntryDecomp.lean`](EntryDecomp.lean) | 198 | EntryDecomp: Proposition 5.1 (irreducible blocks are spanned by Pólya series) — `irreducible_entries_mem_polyaSpan` (L54) |
| [`FrobOrbit.lean`](FrobOrbit.lean) | 93 | FrobOrbit: ratio values along Frobenius orbits (proof of Lemma 4.2) — `frobTwist_div` (L22), `frobOrbitPoint_succ` (L38), `polyLog_frobOrbit` (L56) |
| [`GammaFacts.lean`](GammaFacts.lean) | 148 | GammaFacts: finitely generated abelian groups — `Subgroup.FG.of_le` (L46), `Subgroup.FG.comap_of_injective` (L56), `Subgroup.FG.exists_torsion_exp` (L66), `Subgroup.FG.exists_finite_reps` (L87), `Subgroup.FG.exists_hom_ne_one` (L116) |
| [`JointEig.lean`](JointEig.lean) | 129 | JointEig: joint eigenspaces of two commuting diagonalisable maps — `numEig` (L28), `jointEigenspace` (L31), `iSup_jointEigenspace_eq_top` (L35), `iSupIndep_jointEigenspace` (L46), `finite_jointEigenspace_ne_bot` (L63), `numEig_lt_ncard_jointEigenspace` (L73) |
| [`JointSteady.lean`](JointSteady.lean) | 76 | JointSteady: maps acting by scalars on joint eigenspaces — `isSteady_of_jointEigenspace` (L23) |
| [`LastExit.lean`](LastExit.lean) | 85 | LastExit: the off-diagonal block of a block upper-triangular representation — `lastExit_pos` (L30), `lastExit_cauchy` (L50) |
| [`LinAlg.lean`](LinAlg.lean) | 260 | LinAlg: trace form, spectral data, and traces as sums of eigenvalues — `eq_zero_of_forall_trace_mul_eq_zero` (L35), `exists_trace_repr` (L63), `exists_basis_subset` (L87), `SpectralData.pow_eq` (L105), `SpectralData.hasEigenvalue_iff` (L127), `IsDiag.nonempty_spectralData` (L161), +2 more |
| [`LineAvoid.lean`](LineAvoid.lean) | 59 | LineAvoid: avoiding finitely many torsion lines (proof of Lemma 4.10 (P1)) — `subsingleton_isOfFinOrder_mul_pow` (L35), `exists_pos_forall_not_isOfFinOrder` (L46) |
| [`Main.lean`](Main.lean) | 102 | Main: Theorem 1 of the proof — Conjecture `c:inverse-global` holds — `inverseGlobalConjecture_holds` (L37) |
| [`NoLinearGrowth.lean`](NoLinearGrowth.lean) | 223 | NoLinearGrowth: Lemma 4.4 — `exists_nat_not_sum` (L125) |
| [`PolyLog.lean`](PolyLog.lean) | 137 | PolyLog: sets of integers of polylogarithmic growth (proof of Lemma 4.2) — `PolyLog` (L22), `PolyLog.subset` (L28), `polyLog_of_subsingleton` (L33), `PolyLog.sparse` (L55), `PolyLog.frob` (L85) |
| [`PolyaProj.lean`](PolyaProj.lean) | 116 | PolyaProj: projecting series with finitely many value-cosets to Pólya series — `mem_polyaSpan_of_values` (L32) |
| [`Reduction.lean`](Reduction.lean) | 169 | Reduction: from arbitrary to irreducible representations (§2 and §6 of the proof) — `entries_mem_paSpan` (L54) |
| [`RefineSeq.lean`](RefineSeq.lean) | 148 | RefineSeq: the subspaces `W(m)` of Lemma 4.8 and their independence — `seqSpace` (L25), `seqSpace_le` (L29), `map_seqSpace_le` (L36), `iSupIndep_seqSpace` (L133) |
| [`RefineSpan.lean`](RefineSpan.lean) | 220 | RefineSpan: the subspaces `W(m)` span `U` (Lemma 4.8, step (ii)) — `CornerSetting.iSup_seqSpace_eq_top` (L180) |
| [`Refinement.lean`](Refinement.lean) | 209 | Refinement: Lemma 4.8 and Corollary 4.9 (refinements permuted by an element of `T`) — `CornerSetting.exists_permuted_refinement` (L110), `CornerSetting.map_eigenspace_of_steady` (L185), `CornerSetting.commute_of_steady` (L203) |
| [`Runs.lean`](Runs.lean) | 116 | Runs: counting accepting runs by a matrix product over `ℕ` — `supp` (L28), `supp_eq_zero_iff` (L33), `supp_eq_one_iff` (L38), `supp_mul` (L43), `sum_paths_eq` (L61), `numAcceptingRuns_eq` (L96) |
| [`Sandwich.lean`](Sandwich.lean) | 84 | Sandwich: Lemma 3.2 (the sandwich identity) — `exists_sandwich` (L54) |
| [`Separating.lean`](Separating.lean) | 296 | Separating: Lemma 4.10 (a separating steady element) — `CornerSetting.exists_separating_decomposition` (L275) |
| [`Series.lean`](Series.lean) | 97 | Series: rational, polynomially ambiguous and Pólya series; Cauchy products with a letter — `mat_nil` (L36), `mat_append` (L40), `mat_cons` (L45), `IsRational` (L56), `IsPolyAmb` (L60), `IsPolyaSeries` (L65), +4 more |
| [`Solution.lean`](Solution.lean) | 41 | Solution: Conjecture `c:inverse-global` of Mazowiecki–Puch–Smertnig holds — `answer` (L32), `main_target` (L36) |
| [`SpanLemmas.lean`](SpanLemmas.lean) | 151 | SpanLemmas: the spans `ratSpan`, `paSpan`, `polyaSpan` of `Ω`-valued series — `mat_entry_mem_ratSpan` (L31), `polyaSpan_le_paSpan` (L35), `cauchyLetter_mem_paSpan` (L105), `isPolyAmb_of_mem_paSpan` (L142) |
| [`Sparse.lean`](Sparse.lean) | 213 | Sparse: sparse subsets of `ℤ` and the positive-box lemma (Lemma 4.3) — `sparse_of_finite` (L27), `Sparse.subset` (L36), `Sparse.union` (L42), `sparse_biUnion` (L55), `Sparse.of_mul` (L65), `exists_pos_avoid` (L206) |
| [`SparseRatios.lean`](SparseRatios.lean) | 192 | SparseRatios: Lemma 4.2 (sparse ratios) in every characteristic — `sparse_ratios` (L178) |
| [`SparseRatiosFG.lean`](SparseRatiosFG.lean) | 138 | SparseRatiosFG: Lemma 4.2 in characteristic `p` over a finitely generated field — `sparse_ratios_charP_fg` (L72) |
| [`Steady.lean`](Steady.lean) | 163 | Steady: Lemma 4.6 (steady powers and invariant subspaces) — `CornerSetting.exists_steady_exponent` (L74), `IsSteady.map_le_of_pow` (L121) |
| [`SteadyP1.lean`](SteadyP1.lean) | 137 | SteadyP1: Lemma 4.10 (P1) — `CornerSetting.steady_scalar_of_max` (L63) |
| [`Thm41.lean`](Thm41.lean) | 353 | Thm41: Theorem 4.1 (the structure of the corner semigroup) — `CornerSetting.structure` (L280) |
| [`UEFinite.lean`](UEFinite.lean) | 62 | UEFinite: finiteness of ratios of non-degenerate solutions in characteristic `0` — `finite_ratios_of_charZero` (L40) |
| [`VanishingSums.lean`](VanishingSums.lean) | 64 | VanishingSums: splitting a vanishing sum into non-degenerate vanishing subsums — `exists_nondeg_partition` (L58) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=41 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **Palomar Registry:** Independently verified and registered as [`PALOMAR-2026-12-24-000277`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000277&version=1).
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`fc4f59e577`), `plausible` (`054b228ce0`), `LeanSearchClient` (`4fb58e749e`), `importGraph` (`8370c640af`), `proofwidgets` (`2f0f3520da`), `aesop` (`66ff77cf0c`), `Qq` (`ff055a2fcc`), `batteries` (`b4b25a3886`), `Cli` (`50810f72af`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.36.0` kernel.
- Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.
- For an unconditional reading only: the truth of the explicit hypotheses [`UnitEquationChar0`](Challenge.lean#L166), [`DerksenMasserCharP`](Challenge.lean#L180), [`BellSmertnigPolya`](Challenge.lean#L198), [`RadicalFG`](Challenge.lean#L210) as formulated in [`Challenge.lean`](Challenge.lean).

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms MazowieckiPuchSmertnig2502.main_target'
```
