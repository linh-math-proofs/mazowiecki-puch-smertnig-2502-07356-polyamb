module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Corner: Lemma 3.1 (the invertible corner of an irreducible block)

Let `μ : Sig^* → M_n(Ω)` be multiplicative with `span μ(Sig^*) = M_n(Ω)`, `n ≥ 1`.  For
`E = μ(w₀)` put `U = im E` (`cornerSpace E`) and, for `X ∈ M_n(Ω)`, let `cornerRestrict E X`
be the restriction of `E X E` to `U`.

**Lemma 3.1** (`exists_corner`): there is `w₀` with `E = μ(w₀) ≠ 0` and
`rank E = rank E² = r :=` the minimal nonzero rank in `μ(Sig^*)` (pick `A` of rank `r` and `B` with
`tr(AB) ≠ 0`, `E = AB`), so that `im E² = im E`; then for every `z` either `E μ(z) E = 0` or
`cornerRestrict E (μ z)` is invertible; the set `T` of these invertible restrictions
(`cornerSemigroup μ w₀`) is multiplicatively closed (`Z(z₁) Z(z₂) = Z(z₁ w₀ w₀ z₂)`) and spans
`End(U)`.  The eigenvalues of `cornerRestrict E X` are roots of the characteristic polynomial of
`E X E` (`cornerRestrict_hasEigenvalue`).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

open Matrix

variable {Ω : Type} [Field Ω] {n : ℕ}

/-- `U = im E`. -/
noncomputable def cornerSpace (E : Matrix (Fin n) (Fin n) Ω) : Submodule Ω (Fin n → Ω) :=
  LinearMap.range (Matrix.toLin' E)

theorem mulVec_mem_cornerSpace (E X : Matrix (Fin n) (Fin n) Ω) (v : Fin n → Ω) :
    Matrix.toLin' (E * X * E) v ∈ cornerSpace E := by
  refine ⟨(X * E) *ᵥ v, ?_⟩
  simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The restriction of `E X E` to `U = im E`. -/
noncomputable def cornerRestrict (E X : Matrix (Fin n) (Fin n) Ω) :
    Module.End Ω (cornerSpace E) :=
  (Matrix.toLin' (E * X * E)).restrict (fun v _ => mulVec_mem_cornerSpace E X v)

/-- The corner semigroup `T = {Z(z)|_U : Z(z) = E μ(z) E ≠ 0}` with `E = μ(w₀)`. -/
def cornerSemigroup {Sig : Type} (μ : List Sig → Matrix (Fin n) (Fin n) Ω) (w₀ : List Sig) :
    Set (Module.End Ω (cornerSpace (μ w₀))) :=
  {φ | ∃ z, μ w₀ * μ z * μ w₀ ≠ 0 ∧ φ = cornerRestrict (μ w₀) (μ z)}

/-- Eigenvalues of `cornerRestrict E X` are roots of `charpoly (E X E)`. -/
theorem cornerRestrict_hasEigenvalue (E X : Matrix (Fin n) (Fin n) Ω) {α : Ω}
    (h : (cornerRestrict E X).HasEigenvalue α) : (E * X * E).charpoly.IsRoot α := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := (v : Fin n → Ω)) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hv.1)
    simpa [cornerRestrict] using this
  · exact fun h0 => hv.2 (Subtype.ext h0)

/-! ## Auxiliary facts about corner restrictions -/

private theorem rank_eq_finrank (M : Matrix (Fin n) (Fin n) Ω) :
    M.rank = Module.finrank Ω (LinearMap.range (Matrix.toLin' M)) := rfl

private theorem cornerRestrict_mul (E X Y : Matrix (Fin n) (Fin n) Ω) :
    cornerRestrict E X * cornerRestrict E Y = cornerRestrict E (X * E * E * Y) := by
  ext v
  simp [cornerRestrict, LinearMap.restrict_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

private theorem cornerRestrict_zero (E X : Matrix (Fin n) (Fin n) Ω) (h : E * X * E = 0) :
    cornerRestrict E X = 0 := by
  ext v
  simp [cornerRestrict, LinearMap.restrict_apply, h]

private noncomputable def cornerLin (E : Matrix (Fin n) (Fin n) Ω) :
    Matrix (Fin n) (Fin n) Ω →ₗ[Ω] Module.End Ω (cornerSpace E) where
  toFun X := cornerRestrict E X
  map_add' X Y := by
    ext v
    simp [cornerRestrict, LinearMap.restrict_apply, Matrix.toLin'_apply, Matrix.mul_add,
      Matrix.add_mul]
  map_smul' c X := by
    ext v
    simp [cornerRestrict, LinearMap.restrict_apply, Matrix.toLin'_apply]

private theorem range_mul_of_range_sq (E M : Matrix (Fin n) (Fin n) Ω)
    (hEE : LinearMap.range (Matrix.toLin' (E * E)) = cornerSpace E) :
    LinearMap.range (Matrix.toLin' (M * (E * E))) = LinearMap.range (Matrix.toLin' (M * E)) := by
  rw [Matrix.toLin'_mul M (E * E), LinearMap.range_comp, hEE, Matrix.toLin'_mul M E,
    LinearMap.range_comp]
  rfl

private theorem finrank_range_cornerRestrict (E X : Matrix (Fin n) (Fin n) Ω)
    (hEE : LinearMap.range (Matrix.toLin' (E * E)) = cornerSpace E) :
    Module.finrank Ω (LinearMap.range (cornerRestrict E X)) = (E * X * E).rank := by
  have h1 : (LinearMap.range (cornerRestrict E X)).map (cornerSpace E).subtype =
      LinearMap.range (Matrix.toLin' (E * X * E)) := by
    rw [← LinearMap.range_comp, cornerRestrict, LinearMap.subtype_comp_restrict,
      LinearMap.range_domRestrict, cornerSpace, ← LinearMap.range_comp,
      ← Matrix.toLin'_mul, show E * X * E * E = E * X * (E * E) by simp [Matrix.mul_assoc]]
    exact range_mul_of_range_sq E (E * X) hEE
  rw [rank_eq_finrank, ← h1, Submodule.finrank_map_subtype_eq]

private theorem isUnit_cornerRestrict (E X : Matrix (Fin n) (Fin n) Ω)
    (hEE : LinearMap.range (Matrix.toLin' (E * E)) = cornerSpace E)
    (hr : E.rank ≤ (E * X * E).rank) : IsUnit (cornerRestrict E X) := by
  rw [LinearMap.isUnit_iff_range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [finrank_range_cornerRestrict E X hEE]
  exact hr

/-- `E` restricted to `U = im E`. -/
private noncomputable def cornerSelf (E : Matrix (Fin n) (Fin n) Ω) : Module.End Ω (cornerSpace E) :=
  (Matrix.toLin' E).restrict (fun v _ => LinearMap.mem_range_self _ v)

private theorem isUnit_cornerSelf (E : Matrix (Fin n) (Fin n) Ω)
    (hEE : LinearMap.range (Matrix.toLin' (E * E)) = cornerSpace E) :
    IsUnit (cornerSelf E) := by
  rw [LinearMap.isUnit_iff_range_eq_top, eq_top_iff]
  rintro ⟨u, hu⟩ -
  rw [← hEE] at hu
  obtain ⟨x, rfl⟩ := hu
  refine ⟨⟨Matrix.toLin' E x, LinearMap.mem_range_self _ x⟩, ?_⟩
  apply Subtype.ext
  change Matrix.toLin' E (Matrix.toLin' E x) = Matrix.toLin' (E * E) x
  rw [Matrix.toLin'_mul]
  rfl

/-- For `ψ ∈ End U` and a retraction `P` onto `U`, the corner of the extension of `ψ` is
`E|_U ∘ ψ ∘ E|_U`. -/
private theorem cornerRestrict_extend (E : Matrix (Fin n) (Fin n) Ω)
    (P : (Fin n → Ω) →ₗ[Ω] cornerSpace E) (hP : P ∘ₗ (cornerSpace E).subtype = LinearMap.id)
    (ψ : Module.End Ω (cornerSpace E)) :
    cornerRestrict E (LinearMap.toMatrix' ((cornerSpace E).subtype ∘ₗ ψ ∘ₗ P)) =
      cornerSelf E * ψ * cornerSelf E := by
  ext v
  have key : ∀ w : cornerSpace E, P (w : Fin n → Ω) = w := fun w => LinearMap.congr_fun hP w
  have := key (cornerSelf E v)
  simp only [cornerRestrict, cornerSelf, LinearMap.restrict_apply, mul_apply_eq_comp] at this ⊢
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
  simp only [LinearMap.comp_apply, Submodule.coe_subtype]
  have h2 : P (Matrix.toLin' E (v : Fin n → Ω)) = cornerSelf E v := key (cornerSelf E v)
  rw [h2]
  rfl

/-! ## Lemma 3.1 -/

/-- **Lemma 3.1 (the corner).** -/
theorem exists_corner {Sig : Type} (μ : List Sig → Matrix (Fin n) (Fin n) Ω) (h1 : μ [] = 1)
    (hmul : ∀ u v, μ (u ++ v) = μ u * μ v) (hspan : Submodule.span Ω (Set.range μ) = ⊤)
    (hn : 0 < n) :
    ∃ w₀ : List Sig, μ w₀ ≠ 0 ∧
      LinearMap.range (Matrix.toLin' (μ w₀ * μ w₀)) = cornerSpace (μ w₀) ∧
      (∀ z, μ w₀ * μ z * μ w₀ ≠ 0 → IsUnit (cornerRestrict (μ w₀) (μ z))) ∧
      (∀ x ∈ cornerSemigroup μ w₀, ∀ y ∈ cornerSemigroup μ w₀, x * y ∈ cornerSemigroup μ w₀) ∧
      Submodule.span Ω (cornerSemigroup μ w₀) = ⊤ := by
  classical
  have hex : ∃ k, ∃ w, μ w ≠ 0 ∧ (μ w).rank = k := by
    refine ⟨_, [], ?_, rfl⟩
    rw [h1]
    have : NeZero n := ⟨hn.ne'⟩
    exact one_ne_zero
  have hmin : ∀ w, μ w ≠ 0 → Nat.find hex ≤ (μ w).rank := fun w hw =>
    Nat.find_min' hex ⟨w, hw, rfl⟩
  obtain ⟨wA, hA0, hAr⟩ := Nat.find_spec hex
  -- some `B = μ wB` with `tr(A B) ≠ 0`
  have htr : ∃ wB, (μ wA * μ wB).trace ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ X ∈ Submodule.span Ω (Set.range μ), (μ wA * X).trace = 0 := by
      intro X hX
      induction hX using Submodule.span_induction with
      | mem x hx => obtain ⟨w, rfl⟩ := hx; exact hcon w
      | zero => simp
      | add x y _ _ hx hy => simp [Matrix.mul_add, Matrix.trace_add, hx, hy]
      | smul c x _ hx => simp [Matrix.trace_smul, hx]
    apply hA0
    ext i j
    have := hall (Matrix.single j i 1) (by rw [hspan]; trivial)
    rw [Matrix.trace_mul_single] at this
    simpa using this
  obtain ⟨wB, hB⟩ := htr
  refine ⟨wA ++ wB, ?_⟩
  set E := μ (wA ++ wB) with hEdef
  have hE : E = μ wA * μ wB := hmul _ _
  have hEE0 : E * E ≠ 0 := by
    intro h0
    apply hB
    rw [← hE]
    exact (Matrix.isNilpotent_trace_of_isNilpotent ⟨2, by rw [pow_two]; exact h0⟩).eq_zero
  have hE0 : E ≠ 0 := by intro h; apply hEE0; rw [h, zero_mul]
  have hrE : E.rank = Nat.find hex := by
    apply le_antisymm _ (hmin _ hE0)
    rw [hmul, ← hAr]
    exact Matrix.rank_mul_le_left _ _
  have hrEE : (E * E).rank = E.rank := by
    apply le_antisymm (Matrix.rank_mul_le_left _ _)
    rw [hrE, ← hmul]
    exact hmin _ (by rw [hmul]; exact hEE0)
  have hEE : LinearMap.range (Matrix.toLin' (E * E)) = cornerSpace E := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Matrix.toLin'_mul]
      exact LinearMap.range_comp_le_range _ _
    · exact hrEE
  have hunit : ∀ z, E * μ z * E ≠ 0 → IsUnit (cornerRestrict E (μ z)) := by
    intro z hz
    apply isUnit_cornerRestrict E _ hEE
    rw [hrE]
    have : E * μ z * E = μ (wA ++ wB ++ z ++ (wA ++ wB)) := by simp only [hmul, hEdef]
    rw [this] at hz ⊢
    exact hmin _ hz
  have : Nontrivial (cornerSpace E) := by
    rw [Submodule.nontrivial_iff_ne_bot]
    intro hbot
    apply hE0
    have : Matrix.toLin' E = 0 := LinearMap.range_eq_bot.1 hbot
    exact Matrix.toLin'.map_eq_zero_iff.1 this
  refine ⟨hE0, hEE, hunit, ?_, ?_⟩
  · rintro x ⟨z₁, hz₁, rfl⟩ y ⟨z₂, hz₂, rfl⟩
    have hprod : cornerRestrict E (μ z₁) * cornerRestrict E (μ z₂) =
        cornerRestrict E (μ (z₁ ++ (wA ++ wB) ++ (wA ++ wB) ++ z₂)) := by
      rw [cornerRestrict_mul]
      simp only [hmul, hEdef]
    refine ⟨z₁ ++ (wA ++ wB) ++ (wA ++ wB) ++ z₂, ?_, hprod⟩
    intro h0
    have hu := (hunit z₁ hz₁).mul (hunit z₂ hz₂)
    rw [hprod, cornerRestrict_zero E _ h0] at hu
    exact not_isUnit_zero hu
  · rw [eq_top_iff]
    intro φ _
    have hsub : ∀ X ∈ Submodule.span Ω (Set.range μ),
        cornerRestrict E X ∈ Submodule.span Ω (cornerSemigroup μ (wA ++ wB)) := by
      intro X hX
      induction hX using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z, rfl⟩ := hx
        by_cases hz : E * μ z * E = 0
        · rw [cornerRestrict_zero E _ hz]; exact Submodule.zero_mem _
        · exact Submodule.subset_span ⟨z, hz, rfl⟩
      | zero =>
        change cornerLin E 0 ∈ _
        rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy =>
        change cornerLin E (x + y) ∈ _
        rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        change cornerLin E (c • x) ∈ _
        rw [map_smul]; exact Submodule.smul_mem _ c hx
    obtain ⟨P, hP⟩ := (cornerSpace E).subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
    obtain ⟨g, hg⟩ := isUnit_cornerSelf E hEE
    set ψ : Module.End Ω (cornerSpace E) := ↑g⁻¹ * φ * ↑g⁻¹
    have hφ : φ = cornerSelf E * ψ * cornerSelf E := by
      rw [← hg]; simp only [ψ, ← mul_assoc, Units.mul_inv, one_mul]
      rw [mul_assoc, Units.inv_mul, mul_one]
    rw [hφ, ← cornerRestrict_extend E P hP ψ]
    exact hsub _ (by rw [hspan]; trivial)

end MazowieckiPuchSmertnig2502
