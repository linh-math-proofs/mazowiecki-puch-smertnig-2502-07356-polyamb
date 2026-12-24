module

public import Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Series: rational, polynomially ambiguous and Pólya series; Cauchy products with a letter

Shared definitions for the proof of Conjecture `c:inverse-global` of Mazowiecki–Puch–Smertnig
(`arXiv:2502.07356`, §4).

* `IsRational K f` — `f : Sig^* → K` is recognised by a weighted automaton over `K` (§1.2).
* `IsPolyAmb K f` — `f` is recognised by a polynomially ambiguous weighted automaton over `K`.
* `IsPolyaSeries K f` — `f` is rational and its nonzero values lie in a finitely generated
  subgroup `Λ ≤ Kˣ` (§1.2, rational Pólya series).
* `cauchyLetter g₁ g₂ a` — the Cauchy product `g₁ a g₂`,
  `(g₁ a g₂)(w) = ∑_{w = u a v} g₁(u) g₂(v)` (§0, Theorem 1(a)).
* `ratSpan K Ω Sig`, `paSpan K Ω Sig`, `polyaSpan K Ω Sig` — for a field extension `Ω / K`,
  the `Ω`-linear spans (inside the `Ω`-module of `Ω`-valued series) of the images of the
  rational, polynomially ambiguous, and Pólya series over `K`.

The basic matrix identities `mat_nil`, `mat_append`, `mat_cons` are also proved here.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

namespace WeightedAutomaton

variable {K : Type} [Field K] {Sig : Type}

/-- `M(ε) = 1`. -/
theorem mat_nil (A : WeightedAutomaton K Sig) : A.mat [] = 1 := by
  simp [mat]

/-- `M(uv) = M(u) M(v)`. -/
theorem mat_append (A : WeightedAutomaton K Sig) (u v : List Sig) :
    A.mat (u ++ v) = A.mat u * A.mat v := by
  simp [mat, List.prod_append]

/-- `M(a w) = M(a) M(w)`. -/
theorem mat_cons (A : WeightedAutomaton K Sig) (a : Sig) (w : List Sig) :
    A.mat (a :: w) = A.M a * A.mat w := by
  simp [mat]

end WeightedAutomaton

section Predicates

variable (K : Type) [Field K] {Sig : Type}

/-- `f` is a rational series over `K`: it is recognised by a weighted automaton over `K`. -/
def IsRational (f : List Sig → K) : Prop :=
  ∃ A : WeightedAutomaton K Sig, A.Recognizes f

/-- `f` is recognised by a polynomially ambiguous weighted automaton over `K`. -/
def IsPolyAmb (f : List Sig → K) : Prop :=
  ∃ B : WeightedAutomaton K Sig, B.IsPolynomiallyAmbiguous ∧ B.Recognizes f

/-- `f` is a rational Pólya series over `K`: rational, with all nonzero values in a finitely
generated subgroup of `Kˣ`. -/
def IsPolyaSeries (f : List Sig → K) : Prop :=
  IsRational K f ∧ ∃ Λ : Subgroup Kˣ, Λ.FG ∧ ∀ w, f w = 0 ∨ ∃ u ∈ Λ, (u : K) = f w

end Predicates

/-- The Cauchy product with a marked letter, `(g₁ a g₂)(w) = ∑_{w = u a v} g₁(u) g₂(v)`, written
as a sum over the positions `t` of `w` carrying the letter `a`. -/
noncomputable def cauchyLetter {Sig : Type} {R : Type} [Semiring R] (g₁ g₂ : List Sig → R) (a : Sig)
    (w : List Sig) : R := by
  classical
  exact ∑ t : Fin w.length,
    if w.get t = a then g₁ (w.take t) * g₂ (w.drop (t + 1)) else 0

section Spans

variable (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] (Sig : Type)

/-- The `Ω`-span of the images in `Ω` of the rational series over `K`. -/
def ratSpan : Submodule Ω (List Sig → Ω) :=
  Submodule.span Ω {h | ∃ g : List Sig → K, IsRational K g ∧ h = fun w => algebraMap K Ω (g w)}

/-- The `Ω`-span of the images in `Ω` of the series over `K` recognised by polynomially
ambiguous weighted automata over `K`. -/
def paSpan : Submodule Ω (List Sig → Ω) :=
  Submodule.span Ω {h | ∃ g : List Sig → K, IsPolyAmb K g ∧ h = fun w => algebraMap K Ω (g w)}

/-- The `Ω`-span of the images in `Ω` of the rational Pólya series over `K`. -/
def polyaSpan : Submodule Ω (List Sig → Ω) :=
  Submodule.span Ω {h | ∃ g : List Sig → K, IsPolyaSeries K g ∧ h = fun w => algebraMap K Ω (g w)}

end Spans

end MazowieckiPuchSmertnig2502
