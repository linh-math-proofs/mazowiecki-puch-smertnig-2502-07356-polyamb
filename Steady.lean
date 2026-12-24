module

public import Diag0
public import GammaFacts
public import LinAlg
public import Mathlib.LinearAlgebra.JordanChevalley
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Steady: Lemma 4.6 (steady powers and invariant subspaces)

* **Lemma 4.6(a)** (`CornerSetting.exists_steady_exponent`): there is `ω ≥ 2` such that `A^ω` is
  steady for every `A ∈ T`.  Take `ω = 2 e` (characteristic `0`) or `ω = 2 e p^c` with `p^c ≥ dim U`
  (characteristic `p`), where `e` kills the torsion of `Γ` (`Subgroup.FG.exists_torsion_exp`):
  quotients of eigenvalues lie in `Γ`, so if `(λ/λ')^ω` is a root of unity then `(λ/λ')^ω = 1`;
  diagonalisability comes from Lemma 4.5 in characteristic `0`, and in characteristic `p` from
  `(s + n)^{p^c} = s^{p^c}` for the Jordan–Chevalley decomposition (`n^{dim U} = 0`).
* **Lemma 4.6(b)** (`IsSteady.map_le_of_pow`): if `g` is steady and `g^k W ⊆ W` (`k ≥ 1`), then
  `g W ⊆ W`: the `θ_a^k` are distinct, so each eigenprojection is a polynomial in `g^k`.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

variable {Ω : Type} [Field Ω] {U : Type} [AddCommGroup U] [Module Ω U]
  {Γ : Subgroup Ωˣ} {T : Set (Module.End Ω U)}

private lemma pow_apply_of_mem_eigenspace {g : Module.End Ω U} {μ : Ω} {v : U}
    (hv : g v = μ • v) (n : ℕ) : (g ^ n) v = μ ^ n • v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv, smul_smul, pow_succ]

private lemma isDiag_pow {g : Module.End Ω U} (hg : IsDiag g) (n : ℕ) : IsDiag (g ^ n) := by
  unfold IsDiag at *
  rw [eq_top_iff, ← hg]
  refine iSup_le fun μ => le_trans ?_ (le_iSup _ (μ ^ n))
  intro v hv
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  exact pow_apply_of_mem_eigenspace hv n

private lemma exists_eig_of_pow [IsAlgClosed Ω] [FiniteDimensional Ω U] {A : Module.End Ω U}
    {n : ℕ} (hn : 0 < n) {μ : Ω} (h : (A ^ n).HasEigenvalue μ) :
    ∃ l, A.HasEigenvalue l ∧ l ^ n = μ := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.map_pow_of_pos A hn] at h
  obtain ⟨l, hl, rfl⟩ := h
  exact ⟨l, Module.End.hasEigenvalue_iff_mem_spectrum.2 hl, rfl⟩

private lemma isDiag_pow_char [IsAlgClosed Ω] [FiniteDimensional Ω U] (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (A : Module.End Ω U) : IsDiag (A ^ p ^ Module.finrank Ω U) := by
  rcases subsingleton_or_nontrivial U with hU | hU
  · unfold IsDiag
    exact Subsingleton.elim _ _
  have : CharP (Module.End Ω U) p :=
    charP_of_injective_algebraMap (algebraMap Ω (Module.End Ω U)).injective p
  obtain ⟨n, hn, s, hs, hnil, hss, rfl⟩ := Module.End.exists_isNilpotent_isSemisimple (f := A)
  have hc : Commute n s :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hs
      (Algebra.commute_of_mem_adjoin_self hn).symm)
  have hn0 : n ^ Module.finrank Ω U = 0 := by
    have := LinearMap.aeval_self_charpoly n
    rw [hnil.charpoly_eq_X_pow_finrank] at this
    simpa using this
  have hle : Module.finrank Ω U ≤ p ^ Module.finrank Ω U :=
    (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  rw [add_pow_char_pow_of_commute p _ hc, pow_eq_zero_of_le hle hn0, zero_add]
  exact (hss.pow _).iSup_eigenspace_eq_top

/-- **Lemma 4.6(a).** -/
theorem CornerSetting.exists_steady_exponent (hUE : UnitEquationChar0) [IsAlgClosed Ω]
    [FiniteDimensional Ω U] (hT : CornerSetting Γ T) :
    ∃ ω : ℕ, 2 ≤ ω ∧ ∀ A ∈ T, IsSteady (A ^ ω) := by
  obtain ⟨e, he1, he⟩ := Subgroup.FG.exists_torsion_exp hT.fg
  obtain ⟨q, hq, hdiag⟩ : ∃ q : ℕ, 0 < q ∧ ∀ A ∈ T, IsDiag (A ^ q) := by
    rcases CharP.char_is_prime_or_zero Ω (ringChar Ω) with hp | hp
    · have := Fact.mk hp
      exact ⟨ringChar Ω ^ Module.finrank Ω U, pow_pos hp.pos _,
        fun A _ => isDiag_pow_char (ringChar Ω) A⟩
    · have : CharP Ω 0 := hp ▸ ringChar.charP Ω
      have : CharZero Ω := (CharP.charP_zero_iff_charZero Ω).1 this
      exact ⟨1, one_pos, fun A hA => by simpa using hT.isDiag_of_charZero hUE hA⟩
  have hω : 0 < 2 * e * q := by positivity
  refine ⟨2 * e * q, by nlinarith, fun A hA => ⟨?_, ?_⟩⟩
  · rw [show 2 * e * q = q * (2 * e) by ring, pow_mul]
    exact isDiag_pow (hdiag A hA) _
  · intro μ ν hμ hν hne m hm h
    obtain ⟨l, hl, rfl⟩ := exists_eig_of_pow hω hμ
    obtain ⟨l', hl', rfl⟩ := exists_eig_of_pow hω hν
    obtain ⟨γ, hγ, rfl⟩ := hT.eig_mem A hA l hl
    obtain ⟨γ', hγ', rfl⟩ := hT.eig_mem A hA l' hl'
    have hu : γ / γ' ∈ Γ := div_mem hγ hγ'
    have hpow : ((γ / γ') ^ (2 * e * q)) ^ m = 1 := by
      apply Units.ext
      simpa [div_pow] using h
    have hfin : IsOfFinOrder (γ / γ') := by
      rw [isOfFinOrder_iff_pow_eq_one]
      exact ⟨2 * e * q * m, by positivity, by rw [pow_mul]; exact hpow⟩
    have h1 : (γ / γ') ^ (2 * e * q) = 1 := by
      rw [show 2 * e * q = e * (2 * q) by ring, pow_mul, he _ hu hfin, one_pow]
    apply hne
    have := congrArg Units.val (div_eq_one.1 (by rw [← div_pow]; exact h1) :
      γ ^ (2 * e * q) = γ' ^ (2 * e * q))
    simpa using this

/-- Evaluation of a polynomial at `g^k` through the spectral decomposition. -/
private lemma aeval_pow_eq {g : Module.End Ω U} (sd : SpectralData g) (k : ℕ) (P : Polynomial Ω) :
    Polynomial.aeval (g ^ k) P = ∑ a, (P.eval (sd.eig a ^ k)) • sd.proj a := by
  rw [Polynomial.aeval_eq_sum_range]
  simp_rw [← pow_mul, sd.pow_eq, Finset.smul_sum, smul_smul, Polynomial.eval_eq_sum_range]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_mul]

/-- **Lemma 4.6(b).** -/
theorem IsSteady.map_le_of_pow [FiniteDimensional Ω U] {g : Module.End Ω U} (hg : IsSteady g)
    (W : Submodule Ω U) {k : ℕ} (hk : 0 < k) (hW : W.map (g ^ k) ≤ W) : W.map g ≤ W := by
  obtain ⟨sd⟩ := hg.1.nonempty_spectralData
  have heig : ∀ a, g.HasEigenvalue (sd.eig a) := fun a => (sd.hasEigenvalue_iff _).2 ⟨a, rfl⟩
  -- the `θ_a^k` are distinct
  have hinj : Set.InjOn (fun a => sd.eig a ^ k) (Finset.univ : Finset (Fin sd.q)) := by
    intro a _ b _ hab
    by_contra hne
    have hne' : sd.eig a ≠ sd.eig b := fun h => hne (sd.eig_injective h)
    by_cases hb : sd.eig b = 0
    · have : sd.eig a ^ k = 0 := by simpa [hb, zero_pow hk.ne'] using hab
      exact hne' (by rw [hb]; exact pow_eq_zero_iff hk.ne' |>.1 this)
    · refine hg.2 _ _ (heig a) (heig b) hne' k hk ?_
      simp only at hab
      rw [div_pow, hab, div_self (pow_ne_zero _ hb)]
  -- `W` is stable under every polynomial in `g^k`
  have hWk : ∀ v ∈ W, (g ^ k) v ∈ W := fun v hv => hW ⟨v, hv, rfl⟩
  have hWpow : ∀ n : ℕ, ∀ v ∈ W, ((g ^ k) ^ n) v ∈ W := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih => intro v hv; rw [pow_succ', mul_apply_eq_comp]; exact hWk _ (ih v hv)
  have hWpoly : ∀ P : Polynomial Ω, ∀ v ∈ W, (Polynomial.aeval (g ^ k) P) v ∈ W := by
    intro P v hv
    rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
    exact W.sum_mem fun i _ => by
      rw [LinearMap.smul_apply]; exact W.smul_mem _ (hWpow i v hv)
  -- each eigenprojection is a Lagrange polynomial in `g^k`
  have hproj : ∀ a, ∀ v ∈ W, sd.proj a v ∈ W := by
    intro a v hv
    have := hWpoly (Lagrange.basis Finset.univ (fun b => sd.eig b ^ k) a) v hv
    rw [aeval_pow_eq sd k] at this
    convert this using 1
    rw [LinearMap.sum_apply, Finset.sum_eq_single a]
    · rw [Lagrange.eval_basis_self (v := fun b => sd.eig b ^ k) hinj (Finset.mem_univ _), one_smul]
    · intro b _ hba
      rw [Lagrange.eval_basis_of_ne (v := fun b => sd.eig b ^ k) hba.symm (Finset.mem_univ _), zero_smul, LinearMap.zero_apply]
    · simp
  rintro _ ⟨v, hv, rfl⟩
  rw [sd.eq_sum, LinearMap.sum_apply]
  exact W.sum_mem fun a _ => by rw [LinearMap.smul_apply]; exact W.smul_mem _ (hproj a v hv)

end MazowieckiPuchSmertnig2502
