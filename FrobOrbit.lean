module

public import Basic
public import PolyLog

/-!
# FrobOrbit: ratio values along Frobenius orbits (proof of Lemma 4.2)

For `y = (ψ⁻¹ φ_q^e ψ)(y')` (`frobTwist`), `y_i / y_j = (β_i/β_j)^{q^e - 1} (y'_i/y'_j)^{q^e}`.
Given a root-closed subgroup `R ≤ Fˣ` (such as `√Λ`) containing all multipliers `β`, and a
homomorphism `φ : R → ℤ`, the value `φ(y_i/y_j)` is `q^e (u + c) - c` with `u = φ(y'_i/y'_j)` and
`c = φ(β_i/β_j)`; by induction on the orbit length `h` (peeling the outermost twist of
`frobOrbitPoint`) the values of `φ` on the ratios `y_i/y_j ∈ R` of orbit points have
polylogarithmic growth of degree `h` (`PolyLog.frob`).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

/-- Ratio formula for one Frobenius twist. -/
theorem frobTwist_div {F : Type} [Field F] {k : ℕ} {q : ℕ} (hq : 0 < q) (β : Fin (k + 1) → Fˣ)
    (e : ℕ) (y : Fin (k + 1) → Fˣ) (i j : Fin (k + 1)) :
    frobTwist q β e y i / frobTwist q β e y j =
      (β i / β j) ^ (q ^ e - 1) * (y i / y j) ^ (q ^ e) := by
  obtain ⟨n, hn⟩ : ∃ n, q ^ e = n + 1 := ⟨q ^ e - 1, by have := Nat.pow_pos (n := e) hq; omega⟩
  simp only [frobTwist, hn, Nat.add_sub_cancel, pow_succ, mul_pow, div_pow]
  ext
  simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val]
  have hi := (β i).ne_zero
  have hj := (β j).ne_zero
  have hyi := (y i).ne_zero
  have hyj := (y j).ne_zero
  field_simp

/-- Peeling the outermost twist of a Frobenius orbit point. -/
theorem frobOrbitPoint_succ {F : Type} [Field F] {k : ℕ} (q : ℕ) {h : ℕ}
    (β : Fin (h + 1) → Fin (k + 1) → Fˣ) (es : Fin (h + 1) → ℕ) (τ : Fin (k + 1) → Fˣ) :
    frobOrbitPoint q β es τ =
      frobTwist q (β 0) (es 0) (frobOrbitPoint q (fun t => β t.succ) (fun t => es t.succ) τ) := by
  simp only [frobOrbitPoint, List.ofFn_succ, List.foldr_cons]
  rfl

/-- `φ(a^m b^n) = m φ(a) + n φ(b)` (additively) for a homomorphism `φ : R → ℤ`. -/
private theorem toAdd_phi_mul_pow {F : Type} [Field F] (R : Subgroup Fˣ)
    (φ : R →* Multiplicative ℤ) (a b : Fˣ) (ha : a ∈ R) (hb : b ∈ R) (m n : ℕ)
    (hx : a ^ m * b ^ n ∈ R) :
    Multiplicative.toAdd (φ ⟨_, hx⟩) =
      (m : ℤ) * Multiplicative.toAdd (φ ⟨a, ha⟩) + (n : ℤ) * Multiplicative.toAdd (φ ⟨b, hb⟩) := by
  have : (⟨_, hx⟩ : R) = ⟨a, ha⟩ ^ m * ⟨b, hb⟩ ^ n := Subtype.ext (by simp)
  rw [this, map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow]
  simp

/-- **Polylogarithmic growth along a Frobenius orbit** (proof of Lemma 4.2). -/
theorem polyLog_frobOrbit {F : Type} [Field F] {k : ℕ} (R : Subgroup Fˣ)
    (hR : ∀ x : Fˣ, ∀ n : ℕ, 1 ≤ n → x ^ n ∈ R → x ∈ R)
    (φ : R →* Multiplicative ℤ) {q : ℕ} (hq : 2 ≤ q) {h : ℕ}
    (β : Fin h → Fin (k + 1) → Fˣ) (hβ : ∀ t i, β t i ∈ R) (τ : Fin (k + 1) → Fˣ)
    (i j : Fin (k + 1)) :
    PolyLog {z : ℤ | ∃ (es : Fin h → ℕ)
        (hz : frobOrbitPoint q β es τ i / frobOrbitPoint q β es τ j ∈ R),
        Multiplicative.toAdd (φ ⟨_, hz⟩) = z} h := by
  induction h with
  | zero =>
    apply polyLog_of_subsingleton
    rintro _ ⟨es, hz, rfl⟩ _ ⟨es', hz', rfl⟩
    obtain rfl : es = es' := Subsingleton.elim _ _
    rfl
  | succ h ih =>
    have hb : β 0 i / β 0 j ∈ R := R.div_mem (hβ 0 i) (hβ 0 j)
    refine (PolyLog.frob hq (Multiplicative.toAdd (φ ⟨_, hb⟩))
      (ih (fun t => β t.succ) (fun t i => hβ t.succ i))).subset ?_
    rintro _ ⟨es, hz, rfl⟩
    set y' := frobOrbitPoint q (fun t => β t.succ) (fun t => es t.succ) τ with hy'
    have hQ : 0 < q ^ es 0 := Nat.pow_pos (by omega)
    have key : frobOrbitPoint q β es τ i / frobOrbitPoint q β es τ j =
        (β 0 i / β 0 j) ^ (q ^ es 0 - 1) * (y' i / y' j) ^ (q ^ es 0) := by
      rw [frobOrbitPoint_succ, frobTwist_div (by omega)]
    have hpow : (y' i / y' j) ^ (q ^ es 0) ∈ R := by
      have h1 := hz
      rw [key] at h1
      have := R.mul_mem (R.inv_mem (R.pow_mem hb (q ^ es 0 - 1))) h1
      simpa using this
    have hu : y' i / y' j ∈ R := hR _ _ hQ hpow
    refine ⟨es 0, Multiplicative.toAdd (φ ⟨_, hu⟩), ⟨fun t => es t.succ, hu, rfl⟩, ?_⟩
    have hx : (β 0 i / β 0 j) ^ (q ^ es 0 - 1) * (y' i / y' j) ^ (q ^ es 0) ∈ R := key ▸ hz
    have e1 : (⟨_, hz⟩ : R) = ⟨_, hx⟩ := Subtype.ext key
    rw [e1, toAdd_phi_mul_pow R φ _ _ hb hu]
    push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hQ.ne')]
    ring

end MazowieckiPuchSmertnig2502
