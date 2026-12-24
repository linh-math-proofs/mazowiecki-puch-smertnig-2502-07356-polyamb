module

public import Basic
public import Main

/-!
# Solution: Conjecture `c:inverse-global` of Mazowiecki–Puch–Smertnig holds

Source: F. Mazowiecki, A. Puch, D. Smertnig, *Pumping-Like Results for Copyless Cost Register
Automata and Polynomially Ambiguous Weighted Automata* (`arXiv:2502.07356`, STACS 2026), §4,
Conjecture `c:inverse-global`.  Answer: **true** (conditionally on the four cited theorems
`UnitEquationChar0`, `DerksenMasserCharP`, `BellSmertnigPolya`, `RadicalFG`).

Module map:
* `Basic` — the challenge definitions; `Series` — rational / polynomially ambiguous / Pólya
  series, Cauchy products, and their `Ω`-spans.
* `Runs`, `AutClosure`, `AutCauchy`, `LastExit`, `SpanLemmas`, `PolyaProj` — automaton
  constructions (§1.2, Lemma 6.1, descent of scalars).
* `Burnside`, `BlockTri`, `Reduction` — Lemma 2.1 and the block-triangular expansion (§2, §6).
* `Corner`, `Sandwich` — Lemmas 3.1 and 3.2; `EntryDecomp` — Proposition 5.1.
* `Defs4`, `LinAlg`, `GammaFacts`, `Sparse`, `VanishingSums`, `UEFinite`, `SparseRatios`,
  `NoLinearGrowth`, `Diag0`, `Steady`, `BlockBound`, `Refinement`, `Separating`,
  `BurnsideFinite`, `Thm41` — §4 (Lemmas 4.2–4.11, Theorem 4.1).
* `Main` — Theorem 1.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

/-- The truth value of Conjecture `c:inverse-global` (open in the source paper). -/
def answer : Bool := true

/-- Main target (conditional on the cited theorems `UnitEquationChar0`, `DerksenMasserCharP`,
`BellSmertnigPolya`, `RadicalFG`): Conjecture `c:inverse-global` holds iff `answer = true`. -/
theorem main_target (hUE : UnitEquationChar0) (hDM : DerksenMasserCharP)
    (hBS : BellSmertnigPolya) (hRad : RadicalFG) :
    if answer then InverseGlobalConjecture else ¬ InverseGlobalConjecture := by
  simpa [answer] using inverseGlobalConjecture_holds hUE hDM hBS hRad

end MazowieckiPuchSmertnig2502
