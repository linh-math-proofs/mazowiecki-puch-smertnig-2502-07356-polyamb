module

public import LinAlg

/-!
# BurnsideFinite: Lemma 4.11 (Burnside's finiteness theorem)

**Lemma 4.11.** Let `V` be finite-dimensional of dimension `n ≥ 1` over an algebraically closed
field `k`, `H ≤ GL(V)` a subgroup spanning `End(V)`, and `e ≥ 1` with `h^e` scalar for every
`h ∈ H`.  Then `H` is finite modulo scalars: finitely many `f` such that every `h ∈ H` is a
scalar multiple of some `f`.

Proof: `Ĥ = {β h : det(β h) = 1}` spans `End(V)`, and each `x ∈ Ĥ` has `x^{en} = 1`, so its
eigenvalues are `(en)`-th roots of unity and `tr(x)` takes at most `(en)^n` values; with a basis
`x_κ ∈ Ĥ`, `x ↦ (tr(x x_κ))_κ` is injective on `Ĥ` (trace form), so `|Ĥ| ≤ (en)^{n^3}`.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

/-- Traces of endomorphisms with `x^N = 1` lie in a fixed finite set (sums of `dim V`
`N`-th roots of unity). -/
private theorem finite_traces_of_pow_eq_one {k : Type} [Field k] [IsAlgClosed k] {V : Type}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {N : ℕ} (hN : 0 < N) :
    {t : k | ∃ x : Module.End k V, x ^ N = 1 ∧ LinearMap.trace k V x = t}.Finite := by
  classical
  let R : Finset k := (Polynomial.nthRoots N (1 : k)).toFinset
  let f : (Fin (Module.finrank k V) → R) → k := fun γ => ∑ i, (γ i : k)
  refine (Set.finite_range f).subset ?_
  rintro t ⟨x, hx, rfl⟩
  obtain ⟨γ, hγ, htr⟩ := trace_eq_sum_eigenvalues x
  have hmem : ∀ i, γ i ∈ R := by
    intro i
    obtain ⟨v, hv⟩ := (hγ i).exists_hasEigenvector
    have h1 := hv.pow_apply N
    rw [hx, one_apply_eq_self] at h1
    have hv0 : v ≠ 0 := hv.2
    have : γ i ^ N = 1 := by
      by_contra hne
      apply hv0
      have h2 : (1 - γ i ^ N) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact (smul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
    simpa [R, Multiset.mem_toFinset, Polynomial.mem_nthRoots hN] using this
  exact ⟨fun i => ⟨γ i, hmem i⟩, by simp [f, htr]⟩

/-- **Lemma 4.11 (Burnside).** -/
theorem finite_mod_scalars {k : Type} [Field k] [IsAlgClosed k] {V : Type} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [Nontrivial V] (H : Subgroup (Module.End k V)ˣ)
    (hspan : Submodule.span k {x | ∃ h ∈ H, (h : Module.End k V) = x} = ⊤) {e : ℕ}
    (he : 1 ≤ e) (hpow : ∀ h ∈ H, ∃ c : k, (h : Module.End k V) ^ e = c • 1) :
    ∃ F : Finset (Module.End k V), ∀ h ∈ H, ∃ f ∈ F, ∃ c : k, (h : Module.End k V) = c • f := by
  classical
  set n := Module.finrank k V with hn_def
  have hn : 0 < n := Module.finrank_pos
  -- `Ĥ`: determinant-one scalar multiples of elements of `H`.
  let S : Set (Module.End k V) :=
    {x | (∃ h ∈ H, ∃ β : k, β ≠ 0 ∧ x = β • (h : Module.End k V)) ∧ LinearMap.det x = 1}
  -- every `h ∈ H` has a determinant-one multiple
  have hnorm : ∀ h ∈ H, ∃ β : k, β ≠ 0 ∧ β • (h : Module.End k V) ∈ S := by
    intro h hh
    have hdet : LinearMap.det (h : Module.End k V) ≠ 0 :=
      (h.isUnit.map LinearMap.det).ne_zero
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (LinearMap.det (h : Module.End k V))⁻¹ hn
    have hβ0 : β ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hβ
      exact inv_ne_zero hdet hβ.symm
    refine ⟨β, hβ0, ⟨h, hh, β, hβ0, rfl⟩, ?_⟩
    rw [LinearMap.det_smul, ← hn_def, hβ, inv_mul_cancel₀ hdet]
  -- `Ĥ` is closed under multiplication
  have hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S := by
    rintro x ⟨⟨h, hh, β, hβ, rfl⟩, hx⟩ y ⟨⟨h', hh', β', hβ', rfl⟩, hy⟩
    refine ⟨⟨h * h', H.mul_mem hh hh', β * β', mul_ne_zero hβ hβ', ?_⟩, ?_⟩
    · rw [Units.val_mul, smul_mul_smul_comm]
    · rw [map_mul, hx, hy, one_mul]
  -- every `x ∈ Ĥ` satisfies `x^{en} = 1`
  have hord : ∀ x ∈ S, x ^ (e * n) = 1 := by
    rintro x ⟨⟨h, hh, β, hβ, rfl⟩, hx⟩
    obtain ⟨c, hc⟩ := hpow h hh
    have hxe : (β • (h : Module.End k V)) ^ e = (β ^ e * c) • 1 := by
      rw [smul_pow, hc, smul_smul]
    have hcn : (β ^ e * c) ^ n = 1 := by
      have := congrArg LinearMap.det hxe
      rw [map_pow, hx, one_pow, LinearMap.det_smul, ← hn_def, map_one, mul_one] at this
      exact this.symm
    rw [pow_mul, hxe, smul_pow, one_pow, hcn, one_smul]
  -- `Ĥ` spans `End(V)`
  have hSspan : Submodule.span k S = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨h, hh, rfl⟩
    obtain ⟨β, hβ, hβS⟩ := hnorm h hh
    have : (h : Module.End k V) = β⁻¹ • (β • (h : Module.End k V)) := by
      rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]
    rw [SetLike.mem_coe, this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hβS)
  -- a basis inside `Ĥ` and the trace-coordinate embedding
  obtain ⟨m, xb, hxbS, -, hxbspan⟩ := exists_basis_subset hSspan
  have hT := finite_traces_of_pow_eq_one (V := V) (k := k) (Nat.mul_pos he hn)
  let φ : Module.End k V → (Fin m → k) := fun x κ => LinearMap.trace k V (x * xb κ)
  have himg : φ '' S ⊆ Set.univ.pi (fun _ => {t : k | ∃ x : Module.End k V,
      x ^ (e * n) = 1 ∧ LinearMap.trace k V x = t}) := by
    rintro _ ⟨x, hx, rfl⟩ κ -
    exact ⟨x * xb κ, hord _ (hmul _ hx _ (hxbS κ)), rfl⟩
  have hinj : Set.InjOn φ S := by
    intro x _ y _ hxy
    have : x - y = 0 := by
      refine eq_zero_of_forall_trace_mul_eq_zero hxbspan ?_
      rintro _ ⟨κ, rfl⟩
      have := congrFun hxy κ
      simp only [φ] at this
      rw [sub_mul, map_sub, this, sub_self]
    exact sub_eq_zero.mp this
  have hSfin : S.Finite :=
    Set.Finite.of_finite_image ((Set.Finite.pi (fun _ => hT)).subset himg) hinj
  refine ⟨hSfin.toFinset, fun h hh => ?_⟩
  obtain ⟨β, hβ, hβS⟩ := hnorm h hh
  refine ⟨β • (h : Module.End k V), hSfin.mem_toFinset.mpr hβS, β⁻¹, ?_⟩
  rw [smul_smul, inv_mul_cancel₀ hβ, one_smul]

end MazowieckiPuchSmertnig2502
