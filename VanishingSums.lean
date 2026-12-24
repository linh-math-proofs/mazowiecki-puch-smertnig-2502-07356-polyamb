module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Max

/-!
# VanishingSums: splitting a vanishing sum into non-degenerate vanishing subsums

§1.4 of the proof: every vanishing finite sum of nonzero elements of a field splits into
non-degenerate vanishing subsums (remove a minimal vanishing subsum and repeat).  Stated as the
existence of a partition of the index set into blocks, each with vanishing sum and no vanishing
nonempty proper subsum.
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

/-- Strong-induction form: every vanishing subsum over `s` splits into non-degenerate blocks. -/
private theorem exists_nondeg_partition_aux {F : Type} [Field F] {ι : Type} [DecidableEq ι]
    (t : ι → F) (s : Finset ι) (hs : ∑ i ∈ s, t i = 0) :
    ∃ P : Finpartition s, ∀ B ∈ P.parts,
      (∑ i ∈ B, t i = 0) ∧ ∀ J ⊆ B, J.Nonempty → J ≠ B → ∑ i ∈ J, t i ≠ 0 := by
  induction s using Finset.strongInduction with
  | H s ih =>
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Finpartition.empty _, by simp⟩
  -- choose a nonempty vanishing subset of minimal cardinality
  set S := s.powerset.filter (fun J => J.Nonempty ∧ ∑ i ∈ J, t i = 0) with hS
  have hsS : s ∈ S := by simp [hS, hne, hs]
  obtain ⟨B, hBS, hBmin⟩ := Finset.exists_min_image S Finset.card ⟨s, hsS⟩
  simp only [hS, Finset.mem_filter, Finset.mem_powerset] at hBS
  obtain ⟨hBs, hBne, hB0⟩ := hBS
  have hBnd : ∀ J ⊆ B, J.Nonempty → J ≠ B → ∑ i ∈ J, t i ≠ 0 := by
    intro J hJB hJne hJB' hJ0
    have hJS : J ∈ S := by
      simp only [hS, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hJB.trans hBs, hJne, hJ0⟩
    have h1 := hBmin J hJS
    have h2 : J.card < B.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hJB, hJB'⟩)
    omega
  have hlt : s \ B ⊂ s := Finset.sdiff_ssubset hBs hBne
  have hrest : ∑ i ∈ s \ B, t i = 0 := by
    rw [Finset.sum_sdiff_eq_sub hBs, hs, hB0, sub_zero]
  obtain ⟨P', hP'⟩ := ih (s \ B) hlt hrest
  refine ⟨P'.extend (b := B) (by simpa [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty] using hBne)
    Finset.sdiff_disjoint (Finset.sdiff_union_of_subset hBs), ?_⟩
  intro C hC
  rw [Finpartition.extend, Finset.mem_insert] at hC
  rcases hC with rfl | hC
  · exact ⟨hB0, hBnd⟩
  · exact hP' C hC

/-- **Non-degenerate splitting** of a vanishing sum of nonzero terms. -/
theorem exists_nondeg_partition {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → F) (ht : ∀ i, t i ≠ 0) (hs : ∑ i, t i = 0) :
    ∃ P : Finpartition (Finset.univ : Finset ι), ∀ B ∈ P.parts,
      (∑ i ∈ B, t i = 0) ∧ ∀ J ⊆ B, J.Nonempty → J ≠ B → ∑ i ∈ J, t i ≠ 0 :=
  exists_nondeg_partition_aux t _ hs

end MazowieckiPuchSmertnig2502
