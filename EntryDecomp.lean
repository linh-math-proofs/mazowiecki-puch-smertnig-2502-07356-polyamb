module

public import Series
public import Corner
public import Sandwich
public import Thm41
public import PolyaProj
public import GammaFacts

/-!
# EntryDecomp: Proposition 5.1 (irreducible blocks are spanned by Pólya series)

**Proposition 5.1.** Let `Ω ⊇ K` be algebraically closed, `μ : Sig^* → M_n(Ω)` multiplicative
with `span μ(Sig^*) = M_n(Ω)`, all entry series in `ratSpan K Ω Sig`, and all nonzero eigenvalues
of all `μ(w)` in a finitely generated `Γ ≤ Ωˣ` with `γ^N ∈ K` for `γ ∈ Γ`.  Then every entry
series `w ↦ μ(w)_{p,q}` lies in `polyaSpan K Ω Sig`.

Proof.  If `n = 0` there is nothing to prove.  Otherwise take the corner `E = μ(w₀)`,
`U = im E` and `T = cornerSemigroup μ w₀` from Lemma 3.1 (`exists_corner`); `T` satisfies
`CornerSetting Γ T` (eigenvalues via `cornerRestrict_hasEigenvalue`, nonzero as elements of `T`
are invertible).  Theorem 4.1 (`CornerSetting.structure`) gives `U = ⊕ V_j` and `A_1, …, A_t`.
By the sandwich identity (`exists_sandwich`), each entry of `μ(w)` is a finite combination of
series `w ↦ r · E μ(y' w y) E · c`; writing `E c` as `E u` with `u ∈ U` (`im E² = im E`) and
decomposing `u = ∑_j v_j`, `v_j ∈ V_j`, each such series is a sum of series
`h(w) = r · E μ(y' w y) E · v_j`, which lie in `ratSpan` (combinations of entries of `μ`) and take
values `0` or `δ_j · (r · A_τ v_j)` with `δ_j ∈ Γ`.  Splitting `Γ` into finitely many cosets of
`Γ₁ = Γ ∩ K` (`Subgroup.FG.exists_finite_reps`, using `γ^N ∈ K`), every nonzero value is
`c · γ₁` with `c` in a finite set and `γ₁ ∈ Γ₁`, so `h ∈ polyaSpan` by `mem_polyaSpan_of_values`.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

open Matrix

variable {K : Type} [Field K] {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] {Sig : Type}

omit [IsAlgClosed Ω] in
/-- Entries of a constant two-sided sandwich `M · Z(w) · N` of a matrix-valued series `Z` are
`Ω`-linear combinations of the entries of `Z`. -/
private lemma sandwich_entry_mem {n : ℕ} (S : Submodule Ω (List Sig → Ω))
    (Z : List Sig → Matrix (Fin n) (Fin n) Ω) (hZ : ∀ i l, (fun w => Z w i l) ∈ S)
    (M N : Matrix (Fin n) (Fin n) Ω) (p q : Fin n) :
    (fun w => (M * Z w * N) p q) ∈ S := by
  have e : (fun w => (M * Z w * N) p q) = ∑ l, ∑ i, (M p i * N l q) • (fun w => Z w i l) := by
    funext w
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact Submodule.sum_mem _ fun l _ => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hZ i l)

/-- **Proposition 5.1.** -/
theorem irreducible_entries_mem_polyaSpan (hUE : UnitEquationChar0) (hDM : DerksenMasserCharP)
    (hRad : RadicalFG) (Γ : Subgroup Ωˣ) (hΓ : Γ.FG) (N : ℕ) (hN : 1 ≤ N)
    (hΓK : ∀ γ ∈ Γ, (γ : Ω) ^ N ∈ Set.range (algebraMap K Ω)) {n : ℕ}
    (μ : List Sig → Matrix (Fin n) (Fin n) Ω) (h1 : μ [] = 1)
    (hmul : ∀ u v, μ (u ++ v) = μ u * μ v) (hspan : Submodule.span Ω (Set.range μ) = ⊤)
    (hK : ∀ p q, (fun w => μ w p q) ∈ ratSpan K Ω Sig)
    (heig : ∀ w α, α ≠ 0 → (μ w).charpoly.IsRoot α → ∃ γ ∈ Γ, (γ : Ω) = α) :
    ∀ p q, (fun w => μ w p q) ∈ polyaSpan K Ω Sig := by
  intro p q
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact p.elim0
  classical
  -- Lemma 3.1: the corner `E = μ(w₀)`, `U = im E`, `T = cornerSemigroup μ w₀`.
  obtain ⟨w₀, hE0, hrange, hunit, hmulT, hspanT⟩ := exists_corner μ h1 hmul hspan hn
  have hT : CornerSetting Γ (cornerSemigroup μ w₀) := by
    refine ⟨hΓ, hmulT, ?_, hspanT, ?_⟩
    · rintro x ⟨z, hz, rfl⟩
      exact hunit z hz
    · rintro x ⟨z, hz, rfl⟩ α hα
      have hroot := cornerRestrict_hasEigenvalue _ _ hα
      have hα0 : α ≠ 0 := by
        rintro rfl
        obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
        have h0 : cornerRestrict (μ w₀) (μ z) v = 0 := by
          simpa using hv.apply_eq_smul
        exact hv.2 (((Module.End.isUnit_iff _).1 (hunit z hz)).1 (h0.trans (map_zero _).symm))
      have e : μ w₀ * μ z * μ w₀ = μ (w₀ ++ z ++ w₀) := by rw [hmul, hmul]
      exact heig _ α hα0 (e ▸ hroot)
  have : Nontrivial (cornerSpace (μ w₀)) := by
    rw [Submodule.nontrivial_iff_ne_bot, cornerSpace, Ne, LinearMap.range_eq_bot]
    intro h
    exact hE0 (Matrix.toLin'.injective (h.trans (map_zero _).symm))
  -- Theorem 4.1: `U = ⊕ V_k`, representatives `A`, scalars `δ_k ∈ Γ`.
  obtain ⟨s, V, hV, -, A, -, hX⟩ := hT.structure hUE hDM hRad
  -- `Γ₁ = Γ ∩ K` and finitely many coset representatives `R`.
  let f : Kˣ →* Ωˣ := Units.map (algebraMap K Ω : K →* Ω)
  have hf : Function.Injective f :=
    Units.map_injective (f := (algebraMap K Ω : K →* Ω)) (algebraMap K Ω).injective
  have hfv : ∀ u : Kˣ, ((f u : Ωˣ) : Ω) = algebraMap K Ω (u : K) := fun u => rfl
  let Γ₁ : Subgroup Kˣ := Γ.comap f
  have hΓ₁ : Γ₁.FG := Subgroup.FG.comap_of_injective f hf hΓ
  obtain ⟨R, -, hRcov⟩ := Subgroup.FG.exists_finite_reps hΓ (Γ₁ := Γ₁.map f) hN (by
    intro γ hγ
    obtain ⟨k, hk⟩ := hΓK γ hγ
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact (pow_ne_zero N γ.ne_zero) (by simpa using hk.symm)
    have e : f (Units.mk0 k hk0) = γ ^ N := Units.ext (by rw [hfv]; simpa using hk)
    refine ⟨Units.mk0 k hk0, ?_, e⟩
    show f (Units.mk0 k hk0) ∈ Γ
    rw [e]
    exact Γ.pow_mem hγ N)
  have hdec : ∀ δ ∈ Γ, ∃ g ∈ R, ∃ u ∈ Γ₁, (δ : Ω) = (g : Ω) * algebraMap K Ω (u : K) := by
    intro δ hδ
    obtain ⟨g, hg, γ₁, ⟨u, hu, rfl⟩, he⟩ := hRcov δ hδ
    exact ⟨g, hg, u, hu, by rw [he, Units.val_mul, hfv]⟩
  -- Entries of the corner series are in `ratSpan`.
  have hrat : ∀ (a b : List Sig) (i l : Fin n),
      (fun w => (μ a * μ w * μ b) i l) ∈ ratSpan K Ω Sig :=
    fun a b i l => sandwich_entry_mem _ μ hK _ _ i l
  -- The series `h(w) = (E μ(y₁ w y₂) E v)_i` for `v ∈ V_k` is a Pólya combination.
  have hcore : ∀ (k : Fin s) (v : cornerSpace (μ w₀)), v ∈ V k → ∀ (i : Fin n) (y1 y2 : List Sig),
      (fun w => ((cornerRestrict (μ w₀) (μ (y1 ++ w ++ y2)) v : cornerSpace (μ w₀)) :
        Fin n → Ω) i) ∈ polyaSpan K Ω Sig := by
    intro k v hv i y1 y2
    refine mem_polyaSpan_of_values _ ?_
      ((A ×ˢ R).image fun ag => ((ag.1 v : cornerSpace (μ w₀)) : Fin n → Ω) i * (ag.2 : Ω))
      Γ₁ hΓ₁ ?_
    · have e : (fun w => ((cornerRestrict (μ w₀) (μ (y1 ++ w ++ y2)) v : cornerSpace (μ w₀)) :
          Fin n → Ω) i) =
          ∑ l, (v : Fin n → Ω) l • fun w => (μ (w₀ ++ y1) * μ w * μ (y2 ++ w₀)) i l := by
        funext w
        have e' : μ w₀ * μ (y1 ++ w ++ y2) * μ w₀ = μ (w₀ ++ y1) * μ w * μ (y2 ++ w₀) := by
          simp only [hmul, Matrix.mul_assoc]
        simp only [cornerRestrict, LinearMap.restrict_apply, Matrix.toLin'_apply, e',
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      rw [e]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hrat _ _ i l)
    · intro w
      by_cases hz : μ w₀ * μ (y1 ++ w ++ y2) * μ w₀ = 0
      · left
        simp only [cornerRestrict, LinearMap.restrict_apply, Matrix.toLin'_apply, hz,
          Matrix.zero_mulVec, Pi.zero_apply]
      · right
        obtain ⟨a, ha, δ, hδ, hXv⟩ := hX _ ⟨_, hz, rfl⟩
        obtain ⟨g, hg, u, hu, hδu⟩ := hdec _ (hδ k)
        refine ⟨((a v : cornerSpace (μ w₀)) : Fin n → Ω) i * (g : Ω),
          Finset.mem_image.2 ⟨(a, g), Finset.mem_product.2 ⟨ha, hg⟩, rfl⟩, u, hu, ?_⟩
        rw [hXv k v hv, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hδu]
        ring
  -- Entries of `E μ(y₁ w y₂) E` are Pólya combinations.
  have hentry : ∀ (i j : Fin n) (y1 y2 : List Sig),
      (fun w => (μ w₀ * μ (y1 ++ w ++ y2) * μ w₀) i j) ∈ polyaSpan K Ω Sig := by
    intro i j y1 y2
    have hmemj : μ w₀ *ᵥ Pi.single j 1 ∈ LinearMap.range (Matrix.toLin' (μ w₀ * μ w₀)) := by
      rw [hrange]
      exact ⟨_, Matrix.toLin'_apply _ _⟩
    obtain ⟨x, hx⟩ := hmemj
    rw [Matrix.toLin'_apply] at hx
    let u : cornerSpace (μ w₀) := ⟨μ w₀ *ᵥ x, ⟨x, Matrix.toLin'_apply _ _⟩⟩
    have hu : u ∈ ⨆ k, V k := by
      rw [hV.submodule_iSup_eq_top]
      trivial
    have key : (fun w => (μ w₀ * μ (y1 ++ w ++ y2) * μ w₀) i j) = fun w =>
        ((cornerRestrict (μ w₀) (μ (y1 ++ w ++ y2)) u : cornerSpace (μ w₀)) : Fin n → Ω) i := by
      funext w
      simp only [cornerRestrict, LinearMap.restrict_apply, Matrix.toLin'_apply, u]
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (μ w₀ * _), ← Matrix.mulVec_mulVec, hx,
        Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [key]
    refine Submodule.iSup_induction V (motive := fun x => (fun w =>
      ((cornerRestrict (μ w₀) (μ (y1 ++ w ++ y2)) x : cornerSpace (μ w₀)) : Fin n → Ω) i) ∈
        polyaSpan K Ω Sig) hu (fun k v hv => hcore k v hv i y1 y2) ?_ ?_
    · simp only [map_zero, ZeroMemClass.coe_zero, Pi.zero_apply]
      exact (polyaSpan K Ω Sig).zero_mem
    · intro x y hx hy
      simp only [map_add, Submodule.coe_add, Pi.add_apply]
      exact Submodule.add_mem _ hx hy
  -- Lemma 3.2: the sandwich expansion of `μ(w)`.
  obtain ⟨m, c, y, y', hsum⟩ := exists_sandwich μ h1 hmul hspan w₀ hE0
  have hexp : ∀ w, μ w = ∑ a, ∑ b, (c a * c b) •
      (μ (y a) * (μ w₀ * μ (y' a ++ w ++ y b) * μ w₀) * μ (y' b)) := by
    intro w
    calc μ w = 1 * μ w * 1 := by rw [one_mul, mul_one]
      _ = (∑ a, c a • (μ (y a) * μ w₀ * μ (y' a))) * μ w *
          (∑ b, c b • (μ (y b) * μ w₀ * μ (y' b))) := by rw [hsum]
      _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hmul,
          Matrix.mul_assoc, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [mul_comm (c b)]
  have hfun : (fun w => μ w p q) = ∑ a, ∑ b, (c a * c b) •
      (fun w => (μ (y a) * (μ w₀ * μ (y' a ++ w ++ y b) * μ w₀) * μ (y' b)) p q) := by
    funext w
    rw [hexp w]
    simp only [Matrix.sum_apply, Finset.sum_apply, Matrix.smul_apply, Pi.smul_apply]
  rw [hfun]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
    (sandwich_entry_mem _ (fun w => μ w₀ * μ (y' a ++ w ++ y b) * μ w₀)
      (fun i l => hentry i l (y' a) (y b)) _ _ p q)

end MazowieckiPuchSmertnig2502
