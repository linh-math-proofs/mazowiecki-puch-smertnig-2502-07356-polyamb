module

public import Defs4
public import Sparse
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# PolyLog: sets of integers of polylogarithmic growth (proof of Lemma 4.2)

`PolyLog P ℓ`: `|P ∩ [-R, R]| ≤ C (log₂ R + 1)^ℓ`.  Such sets are sparse, subsingletons have
degree `0`, and the Frobenius expansion step of Lemma 4.2,
`P ↦ {q^e (u + c) - c : e ∈ ℕ, u ∈ P}`, raises the degree by one: if `|q^e (u + c) - c| ≤ R` then
either `u = -c` (one value) or `q^e ≤ R + |c|` and `|u| ≤ R + 2|c|`.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

/-- `P ⊆ ℤ` has polylogarithmic growth of degree `ℓ`. -/
def PolyLog (P : Set ℤ) (ℓ : ℕ) : Prop :=
  ∃ C : ℕ, ∀ R : ℕ, (P ∩ Set.Icc (-(R : ℤ)) R).ncard ≤ C * (Nat.log 2 R + 1) ^ ℓ

private lemma finIcc (P : Set ℤ) (a b : ℤ) : (P ∩ Set.Icc a b).Finite :=
  (Set.finite_Icc a b).subset Set.inter_subset_right

theorem PolyLog.subset {P Q : Set ℤ} {ℓ : ℕ} (hQ : PolyLog Q ℓ) (h : P ⊆ Q) : PolyLog P ℓ := by
  obtain ⟨C, hC⟩ := hQ
  exact ⟨C, fun R => (Set.ncard_le_ncard (Set.inter_subset_inter_left _ h) (finIcc _ _ _)).trans
    (hC R)⟩

theorem polyLog_of_subsingleton {P : Set ℤ} (h : P.Subsingleton) : PolyLog P 0 := by
  refine ⟨1, fun R => ?_⟩
  simp only [pow_zero, mul_one]
  exact (Set.ncard_le_one (finIcc _ _ _)).2 fun a ha b hb => h ha.1 hb.1

private lemma eventually_small (C ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k, K ≤ k → (C : ℝ) * ((k : ℝ) + 1) ^ ℓ ≤ ε * 2 ^ k := by
  have h1 := tendsto_pow_const_div_const_pow_of_one_lt ℓ (r := (2 : ℝ)) (by norm_num)
  have h2 := (h1.comp (Filter.tendsto_add_atTop_nat 1)).const_mul (2 * (C : ℝ))
  rw [mul_zero] at h2
  have h3 := h2.eventually (gt_mem_nhds hε)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 h3
  refine ⟨K, fun k hk => ?_⟩
  have := hK k hk
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ] at this
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  rw [show 2 * (C : ℝ) * (((k : ℝ) + 1) ^ ℓ / (2 ^ k * 2)) = C * ((k + 1) ^ ℓ) / 2 ^ k by
    field_simp] at this
  rw [div_lt_iff₀ hp] at this
  linarith

/-- Polylogarithmic growth implies sparseness. -/
theorem PolyLog.sparse {P : Set ℤ} {ℓ : ℕ} (h : PolyLog P ℓ) : Sparse P := by
  obtain ⟨C, hC⟩ := h
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_small C ℓ hε
  refine ⟨2 ^ K, fun R hR => ?_⟩
  have hR0 : R ≠ 0 := by have := Nat.one_le_two_pow (n := K); omega
  have hk : K ≤ Nat.log 2 R := Nat.le_log_of_pow_le (by norm_num) hR
  have hpow : ((2 ^ Nat.log 2 R : ℕ) : ℝ) ≤ R := by exact_mod_cast Nat.pow_log_le_self 2 hR0
  have e1 : ((P ∩ Set.Icc (-(R : ℤ)) R).ncard : ℝ) ≤ C * ((Nat.log 2 R : ℝ) + 1) ^ ℓ := by
    exact_mod_cast hC R
  have e2 := hK _ hk
  push_cast at hpow
  nlinarith

private lemma log_add_le (R K : ℕ) : Nat.log 2 (R + K) + 1 ≤ (Nat.log 2 R + 1) * (Nat.log 2 K + 2) := by
  have : Nat.log 2 (R + K) < Nat.log 2 R + Nat.log 2 K + 2 := by
    rcases Nat.eq_zero_or_pos (R + K) with h0 | h0
    · rw [h0]; simp
    apply Nat.log_lt_of_lt_pow (by omega)
    have a := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) R
    have b := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) K
    have c1 : 2 ^ (Nat.log 2 R).succ ≤ 2 ^ (Nat.log 2 R + Nat.log 2 K + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have c2 : 2 ^ (Nat.log 2 K).succ ≤ 2 ^ (Nat.log 2 R + Nat.log 2 K + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show Nat.log 2 R + Nat.log 2 K + 2 = (Nat.log 2 R + Nat.log 2 K + 1) + 1 by ring, pow_succ]
    omega
  nlinarith

/-- The Frobenius expansion step of Lemma 4.2. -/
theorem PolyLog.frob {q : ℕ} (hq : 2 ≤ q) (c : ℤ) {P : Set ℤ} {ℓ : ℕ} (hP : PolyLog P ℓ) :
    PolyLog {z | ∃ e : ℕ, ∃ u ∈ P, z = (q : ℤ) ^ e * (u + c) - c} (ℓ + 1) := by
  obtain ⟨C, hC⟩ := hP
  set a := c.natAbs
  refine ⟨1 + C * (Nat.log 2 (2 * a) + 2) ^ (ℓ + 1), fun R => ?_⟩
  set L := Nat.log 2 (R + 2 * a)
  let f : ℕ × ℤ → ℤ := fun p => (q : ℤ) ^ p.1 * (p.2 + c) - c
  let T : Set (ℕ × ℤ) := (Finset.range (L + 1) : Set ℕ) ×ˢ (P ∩ Set.Icc (-((R + 2 * a : ℕ) : ℤ)) (R + 2 * a : ℕ))
  have hsub : {z | ∃ e : ℕ, ∃ u ∈ P, z = (q : ℤ) ^ e * (u + c) - c} ∩ Set.Icc (-(R : ℤ)) R ⊆
      {-c} ∪ f '' T := by
    rintro z ⟨⟨e, u, hu, rfl⟩, hz1, hz2⟩
    by_cases h0 : u + c = 0
    · left; simp [h0]
    right
    have hac : (a : ℤ) = |c| := Int.natCast_natAbs c
    have habs : |(q : ℤ) ^ e * (u + c)| ≤ R + a := by
      rw [hac]; have := abs_le.2 ⟨hz1, hz2⟩
      calc |(q : ℤ) ^ e * (u + c)| = |((q : ℤ) ^ e * (u + c) - c) + c| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have hqe : (1 : ℤ) ≤ (q : ℤ) ^ e := one_le_pow₀ (by omega)
    have h1 : 1 ≤ |u + c| := Int.one_le_abs h0
    rw [abs_mul, abs_of_pos (by omega : (0 : ℤ) < (q : ℤ) ^ e)] at habs
    have hq1 : (q : ℤ) ^ e ≤ R + a := by nlinarith
    have hu1 : |u + c| ≤ R + a := by nlinarith
    refine ⟨(e, u), ⟨?_, hu, ?_⟩, rfl⟩
    · simp only [Finset.coe_range, Set.mem_Iio]
      apply Nat.lt_succ_of_le
      apply Nat.le_log_of_pow_le (by norm_num)
      have : (2 : ℤ) ^ e ≤ (q : ℤ) ^ e := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) e
      have : ((2 ^ e : ℕ) : ℤ) ≤ ((R + 2 * a : ℕ) : ℤ) := by push_cast; omega
      exact_mod_cast this
    · have hc := abs_le.1 (le_of_eq hac.symm)
      have := abs_le.1 hu1
      constructor <;> push_cast <;> omega
  have hTfin : T.Finite := (Finset.finite_toSet _).prod (finIcc _ _ _)
  have hcard : ({z | ∃ e : ℕ, ∃ u ∈ P, z = (q : ℤ) ^ e * (u + c) - c} ∩ Set.Icc (-(R : ℤ)) R).ncard
      ≤ 1 + (L + 1) * (C * (L + 1) ^ ℓ) := by
    refine (Set.ncard_le_ncard hsub ((Set.finite_singleton _).union (hTfin.image f))).trans ?_
    refine (Set.ncard_union_le _ _).trans ?_
    rw [Set.ncard_singleton]
    refine Nat.add_le_add_left ((Set.ncard_image_le hTfin).trans ?_) 1
    rw [Set.ncard_prod, Set.ncard_coe_finset, Finset.card_range]
    exact Nat.mul_le_mul_left _ (hC _)
  have hL := log_add_le R (2 * a)
  have hR1 : 1 ≤ (Nat.log 2 R + 1) ^ (ℓ + 1) := Nat.one_le_pow _ _ (by omega)
  calc _ ≤ 1 + (L + 1) * (C * (L + 1) ^ ℓ) := hcard
    _ = 1 + C * (L + 1) ^ (ℓ + 1) := by ring
    _ ≤ 1 + C * ((Nat.log 2 R + 1) * (Nat.log 2 (2 * a) + 2)) ^ (ℓ + 1) := by gcongr
    _ = 1 + C * (Nat.log 2 (2 * a) + 2) ^ (ℓ + 1) * (Nat.log 2 R + 1) ^ (ℓ + 1) := by
      rw [mul_pow]; ring
    _ ≤ _ := by nlinarith

end MazowieckiPuchSmertnig2502
