module

public import Series
public import Runs

/-!
# AutClosure: closure properties of rational and polynomially ambiguous series

Over a field `K` (`arXiv:2502.07356`, §2.1; §1.2 and §6 of the proof):

* rational series form a `K`-vector space (`isRational_zero`, `IsRational.add`,
  `IsRational.smul`, `IsRational.sum`), and every matrix coefficient `w ↦ r · M(w) · c` of a
  weighted automaton is rational (`isRational_matrixCoeff`, `isRational_mat_entry`);
* series recognised by polynomially ambiguous automata form a `K`-vector space (disjoint union of
  automata; `isPolyAmb_zero`, `IsPolyAmb.add`, `IsPolyAmb.smul`, `IsPolyAmb.sum`);
* unambiguous series are polynomially ambiguous (`isPolyAmb_of_unamb`);
* by Bell–Smertnig (`BellSmertnigPolya`), rational Pólya series are unambiguous
  (`isPolyAmb_of_isPolyaSeries`);
* over the empty alphabet every series is polynomially ambiguous (`isPolyAmb_of_isEmpty`).
-/

@[expose] public section

namespace MazowieckiPuchSmertnig2502

open Matrix

variable {K : Type} [Field K] {Sig : Type}

/-! ## The zero automaton -/

/-- The automaton with no states; it recognises the zero series and has no runs. -/
private noncomputable def zeroAut : WeightedAutomaton K Sig :=
  ⟨0, fun _ => 0, fun _ => 0, fun _ => 0⟩

private theorem zeroAut_recognizes : (zeroAut : WeightedAutomaton K Sig).Recognizes 0 := by
  intro w
  simp [WeightedAutomaton.eval, zeroAut, dotProduct]

private theorem zeroAut_runs (w : List Sig) :
    (zeroAut : WeightedAutomaton K Sig).numAcceptingRuns w = 0 := by
  unfold WeightedAutomaton.numAcceptingRuns
  have : IsEmpty (Fin (w.length + 1) → Fin (zeroAut : WeightedAutomaton K Sig).d) := by
    refine ⟨fun q => ?_⟩
    exact (q 0).elim0
  exact Nat.card_of_isEmpty

/-! ## Disjoint union of two automata -/

/-- The block-diagonal matrix `diag(P, Q)` indexed by `Fin (m + n)`. -/
private noncomputable def blockM {m n : ℕ} (P : Matrix (Fin m) (Fin m) K)
    (Q : Matrix (Fin n) (Fin n) K) : Matrix (Fin (m + n)) (Fin (m + n)) K :=
  (Matrix.fromBlocks P 0 0 Q).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private theorem blockM_mul {m n : ℕ} (P P' : Matrix (Fin m) (Fin m) K)
    (Q Q' : Matrix (Fin n) (Fin n) K) :
    blockM P Q * blockM P' Q' = blockM (P * P') (Q * Q') := by
  simp only [blockM, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

private theorem blockM_one {m n : ℕ} :
    blockM (1 : Matrix (Fin m) (Fin m) K) (1 : Matrix (Fin n) (Fin n) K) = 1 := by
  simp [blockM, Matrix.fromBlocks_one]

@[simp] private theorem blockM_ll {m n : ℕ} (P : Matrix (Fin m) (Fin m) K)
    (Q : Matrix (Fin n) (Fin n) K) (i j : Fin m) :
    blockM P Q (Fin.castAdd n i) (Fin.castAdd n j) = P i j := by
  simp [blockM]

@[simp] private theorem blockM_lr {m n : ℕ} (P : Matrix (Fin m) (Fin m) K)
    (Q : Matrix (Fin n) (Fin n) K) (i : Fin m) (j : Fin n) :
    blockM P Q (Fin.castAdd n i) (Fin.natAdd m j) = 0 := by
  simp [blockM]

@[simp] private theorem blockM_rl {m n : ℕ} (P : Matrix (Fin m) (Fin m) K)
    (Q : Matrix (Fin n) (Fin n) K) (i : Fin n) (j : Fin m) :
    blockM P Q (Fin.natAdd m i) (Fin.castAdd n j) = 0 := by
  simp [blockM]

@[simp] private theorem blockM_rr {m n : ℕ} (P : Matrix (Fin m) (Fin m) K)
    (Q : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    blockM P Q (Fin.natAdd m i) (Fin.natAdd m j) = Q i j := by
  simp [blockM]

/-- The disjoint union `A ⊔ B` of two weighted automata (block-diagonal transition matrices). -/
private noncomputable def sumAut (A B : WeightedAutomaton K Sig) : WeightedAutomaton K Sig :=
  ⟨A.d + B.d, Fin.append A.I B.I, fun a => blockM (A.M a) (B.M a), Fin.append A.F B.F⟩

private theorem sumAut_mat (A B : WeightedAutomaton K Sig) (w : List Sig) :
    (sumAut A B).mat w = blockM (A.mat w) (B.mat w) := by
  induction w with
  | nil => simp only [WeightedAutomaton.mat_nil]; exact blockM_one.symm
  | cons a w ih =>
    rw [WeightedAutomaton.mat_cons, WeightedAutomaton.mat_cons, WeightedAutomaton.mat_cons, ih]
    exact blockM_mul _ _ _ _

private theorem sumAut_eval (A B : WeightedAutomaton K Sig) (w : List Sig) :
    (sumAut A B).eval w = A.eval w + B.eval w := by
  simp only [WeightedAutomaton.eval, sumAut_mat]
  change ∑ i : Fin (A.d + B.d), Fin.append A.I B.I i *
      ∑ j : Fin (A.d + B.d), blockM (A.mat w) (B.mat w) i j * Fin.append A.F B.F j = _
  simp [dotProduct, mulVec, Fin.sum_univ_add]

private theorem castAdd_val_eq {m n : ℕ} (x : Fin (m + n)) (h : (x : ℕ) < m) :
    Fin.castAdd n (⟨x, h⟩ : Fin m) = x := Fin.ext rfl

private theorem natAdd_val_eq {m n : ℕ} (x : Fin (m + n)) (h : m ≤ (x : ℕ)) :
    Fin.natAdd m (⟨x - m, by omega⟩ : Fin n) = x := Fin.ext (by simp; omega)

section SumLemmas

variable (A B : WeightedAutomaton K Sig)

private theorem sumAut_I_left (x : Fin (A.d + B.d)) (hx : (x : ℕ) < A.d) :
    (sumAut A B).I x = A.I ⟨x, hx⟩ := by
  obtain ⟨i, rfl⟩ : ∃ i, Fin.castAdd B.d i = x := ⟨_, castAdd_val_eq x hx⟩
  simp [sumAut]

private theorem sumAut_I_right (x : Fin (A.d + B.d)) (hx : A.d ≤ (x : ℕ)) :
    (sumAut A B).I x = B.I ⟨x - A.d, by omega⟩ := by
  obtain ⟨i, rfl⟩ : ∃ i, Fin.natAdd A.d i = x := ⟨_, natAdd_val_eq x hx⟩
  simp [sumAut]

private theorem sumAut_F_left (x : Fin (A.d + B.d)) (hx : (x : ℕ) < A.d) :
    (sumAut A B).F x = A.F ⟨x, hx⟩ := by
  obtain ⟨i, rfl⟩ : ∃ i, Fin.castAdd B.d i = x := ⟨_, castAdd_val_eq x hx⟩
  simp [sumAut]

private theorem sumAut_F_right (x : Fin (A.d + B.d)) (hx : A.d ≤ (x : ℕ)) :
    (sumAut A B).F x = B.F ⟨x - A.d, by omega⟩ := by
  obtain ⟨i, rfl⟩ : ∃ i, Fin.natAdd A.d i = x := ⟨_, natAdd_val_eq x hx⟩
  simp [sumAut]

private theorem sumAut_M_ll (a : Sig) (x y : Fin (A.d + B.d)) (hx : (x : ℕ) < A.d)
    (hy : (y : ℕ) < A.d) : (sumAut A B).M a x y = A.M a ⟨x, hx⟩ ⟨y, hy⟩ := by
  obtain ⟨i, rfl⟩ : ∃ i, Fin.castAdd B.d i = x := ⟨_, castAdd_val_eq x hx⟩
  obtain ⟨j, rfl⟩ : ∃ j, Fin.castAdd B.d j = y := ⟨_, castAdd_val_eq y hy⟩
  simp [sumAut]

private theorem sumAut_M_rr (a : Sig) (x y : Fin (A.d + B.d)) (hx : A.d ≤ (x : ℕ))
    (hy : A.d ≤ (y : ℕ)) :
    (sumAut A B).M a x y = B.M a ⟨x - A.d, by omega⟩ ⟨y - A.d, by omega⟩ := by
  obtain ⟨i, rfl⟩ : ∃ i, Fin.natAdd A.d i = x := ⟨_, natAdd_val_eq x hx⟩
  obtain ⟨j, rfl⟩ : ∃ j, Fin.natAdd A.d j = y := ⟨_, natAdd_val_eq y hy⟩
  simp [sumAut]

private theorem sumAut_M_lr (a : Sig) (x y : Fin (A.d + B.d)) (hx : (x : ℕ) < A.d)
    (hy : A.d ≤ (y : ℕ)) : (sumAut A B).M a x y = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, Fin.castAdd B.d i = x := ⟨_, castAdd_val_eq x hx⟩
  obtain ⟨j, rfl⟩ : ∃ j, Fin.natAdd A.d j = y := ⟨_, natAdd_val_eq y hy⟩
  simp [sumAut]

private theorem sumAut_M_rl (a : Sig) (x y : Fin (A.d + B.d)) (hx : A.d ≤ (x : ℕ))
    (hy : (y : ℕ) < A.d) : (sumAut A B).M a x y = 0 := by
  obtain ⟨i, rfl⟩ : ∃ i, Fin.natAdd A.d i = x := ⟨_, natAdd_val_eq x hx⟩
  obtain ⟨j, rfl⟩ : ∃ j, Fin.castAdd B.d j = y := ⟨_, castAdd_val_eq y hy⟩
  simp [sumAut]

end SumLemmas

/-- The accepting runs of `A` on `w`, as in `WeightedAutomaton.numAcceptingRuns`. -/
private abbrev RunT (A : WeightedAutomaton K Sig) (w : List Sig) : Type :=
  {q : Fin (w.length + 1) → Fin A.d //
    A.I (q 0) ≠ 0 ∧ A.F (q (Fin.last w.length)) ≠ 0 ∧
      ∀ i : Fin w.length, A.M (w.get i) (q i.castSucc) (q i.succ) ≠ 0}

/-- Runs of `A` and of `B` give runs of `A ⊔ B`. -/
private noncomputable def toSumRun (A B : WeightedAutomaton K Sig) (w : List Sig) :
    RunT A w ⊕ RunT B w → RunT (sumAut A B) w
  | .inl r => ⟨fun i => Fin.castAdd B.d (r.1 i), by
      refine ⟨?_, ?_, fun i => ?_⟩
      · simpa [sumAut] using r.2.1
      · simpa [sumAut] using r.2.2.1
      · simpa [sumAut] using r.2.2.2 i⟩
  | .inr r => ⟨fun i => Fin.natAdd A.d (r.1 i), by
      refine ⟨?_, ?_, fun i => ?_⟩
      · simpa [sumAut] using r.2.1
      · simpa [sumAut] using r.2.2.1
      · simpa [sumAut] using r.2.2.2 i⟩

/-- Every accepting run of `A ⊔ B` stays inside one block. -/
private theorem toSumRun_surjective (A B : WeightedAutomaton K Sig) (w : List Sig) :
    Function.Surjective (toSumRun A B w) := by
  rintro ⟨q, h0, hF, hM⟩
  by_cases hq0 : (q 0 : ℕ) < A.d
  · have hall : ∀ i, (q i : ℕ) < A.d := by
      intro i
      induction i using Fin.induction with
      | zero => exact hq0
      | succ i ih =>
        by_contra hne
        exact hM i (sumAut_M_lr A B _ _ _ ih (by omega))
    refine ⟨Sum.inl ⟨fun i => ⟨q i, hall i⟩, ?_, ?_, fun i => ?_⟩, ?_⟩
    · rwa [sumAut_I_left A B _ (hall 0)] at h0
    · rwa [sumAut_F_left A B _ (hall _)] at hF
    · have := hM i
      rwa [sumAut_M_ll A B _ _ _ (hall _) (hall _)] at this
    · exact Subtype.ext (funext fun i => castAdd_val_eq _ _)
  · have hall : ∀ i, A.d ≤ (q i : ℕ) := by
      intro i
      induction i using Fin.induction with
      | zero => omega
      | succ i ih =>
        by_contra hne
        exact hM i (sumAut_M_rl A B _ _ _ ih (by omega))
    refine ⟨Sum.inr ⟨fun i => ⟨q i - A.d, by
      have h1 := (q i).isLt; have h2 := hall i
      change (q i : ℕ) < A.d + B.d at h1; omega⟩, ?_, ?_, fun i => ?_⟩, ?_⟩
    · rwa [sumAut_I_right A B _ (hall 0)] at h0
    · rwa [sumAut_F_right A B _ (hall _)] at hF
    · have := hM i
      rwa [sumAut_M_rr A B _ _ _ (hall _) (hall _)] at this
    · exact Subtype.ext (funext fun i => natAdd_val_eq _ (hall i))

private theorem sumAut_runs_le (A B : WeightedAutomaton K Sig) (w : List Sig) :
    (sumAut A B).numAcceptingRuns w ≤ A.numAcceptingRuns w + B.numAcceptingRuns w := by
  have h := Nat.card_le_card_of_surjective _ (toSumRun_surjective A B w)
  rw [Nat.card_sum] at h
  exact h

/-! ## Scaling the initial vector -/

/-- `A` with initial vector scaled by `c`. -/
private noncomputable def smulAut (c : K) (A : WeightedAutomaton K Sig) : WeightedAutomaton K Sig :=
  ⟨A.d, c • A.I, A.M, A.F⟩

private theorem smulAut_recognizes (c : K) {A : WeightedAutomaton K Sig} {f : List Sig → K}
    (hA : A.Recognizes f) : (smulAut c A).Recognizes (c • f) := by
  intro w
  rw [Pi.smul_apply, ← hA w]
  exact smul_dotProduct c A.I _

private theorem smulAut_runs {c : K} (hc : c ≠ 0) (A : WeightedAutomaton K Sig) (w : List Sig) :
    (smulAut c A).numAcceptingRuns w = A.numAcceptingRuns w := by
  simp [WeightedAutomaton.numAcceptingRuns, smulAut, hc]

/-! ## Closure of rational series -/

theorem isRational_zero : IsRational K (0 : List Sig → K) :=
  ⟨zeroAut, zeroAut_recognizes⟩

theorem IsRational.add {f g : List Sig → K} (hf : IsRational K f) (hg : IsRational K g) :
    IsRational K (f + g) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  exact ⟨sumAut A B, fun w => by rw [sumAut_eval, hA w, hB w]; rfl⟩

theorem IsRational.smul {f : List Sig → K} (c : K) (hf : IsRational K f) :
    IsRational K (c • f) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨smulAut c A, smulAut_recognizes c hA⟩

theorem IsRational.sum {ι : Type} (s : Finset ι) (f : ι → List Sig → K)
    (hf : ∀ i ∈ s, IsRational K (f i)) : IsRational K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRational_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Matrix coefficients `w ↦ r · M(w) · c` of a weighted automaton are rational. -/
theorem isRational_matrixCoeff (A : WeightedAutomaton K Sig) (r c : Fin A.d → K) :
    IsRational K (fun w => r ⬝ᵥ (A.mat w *ᵥ c)) :=
  ⟨⟨A.d, r, A.M, c⟩, fun _ => rfl⟩

/-- Entries `w ↦ M(w)_{p,q}` of a weighted automaton are rational. -/
theorem isRational_mat_entry (A : WeightedAutomaton K Sig) (p q : Fin A.d) :
    IsRational K (fun w => A.mat w p q) := by
  have h := isRational_matrixCoeff A (Pi.single p 1) (Pi.single q 1)
  simpa [mulVec_single, single_dotProduct] using h

theorem IsPolyAmb.isRational {f : List Sig → K} (hf : IsPolyAmb K f) : IsRational K f := by
  obtain ⟨B, -, hB⟩ := hf
  exact ⟨B, hB⟩

/-! ## Closure of polynomially ambiguous series -/

theorem isPolyAmb_zero : IsPolyAmb K (0 : List Sig → K) :=
  ⟨zeroAut, ⟨0, fun w => by simp [zeroAut_runs]⟩, zeroAut_recognizes⟩

theorem IsPolyAmb.add {f g : List Sig → K} (hf : IsPolyAmb K f) (hg : IsPolyAmb K g) :
    IsPolyAmb K (f + g) := by
  obtain ⟨A, ⟨p, hp⟩, hA⟩ := hf
  obtain ⟨B, ⟨q, hq⟩, hB⟩ := hg
  refine ⟨sumAut A B, ⟨p + q, fun w => ?_⟩, fun w => by rw [sumAut_eval, hA w, hB w]; rfl⟩
  rw [Polynomial.eval_add]
  exact (sumAut_runs_le A B w).trans (Nat.add_le_add (hp w) (hq w))

theorem IsPolyAmb.smul {f : List Sig → K} (c : K) (hf : IsPolyAmb K f) :
    IsPolyAmb K (c • f) := by
  by_cases hc : c = 0
  · subst hc
    simpa using (isPolyAmb_zero : IsPolyAmb K (0 : List Sig → K))
  obtain ⟨A, ⟨p, hp⟩, hA⟩ := hf
  exact ⟨smulAut c A, ⟨p, fun w => by rw [smulAut_runs hc]; exact hp w⟩,
    smulAut_recognizes c hA⟩

theorem IsPolyAmb.sum {ι : Type} (s : Finset ι) (f : ι → List Sig → K)
    (hf : ∀ i ∈ s, IsPolyAmb K (f i)) : IsPolyAmb K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolyAmb_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- An unambiguous automaton (at most one accepting run on every word) is polynomially
ambiguous. -/
theorem isPolyAmb_of_unamb {f : List Sig → K} (B : WeightedAutomaton K Sig)
    (hB : B.Recognizes f) (hu : ∀ w, B.numAcceptingRuns w ≤ 1) : IsPolyAmb K f :=
  ⟨B, ⟨Polynomial.C 1, fun w => by simpa using hu w⟩, hB⟩

/-- **Bell–Smertnig** (`BellSmertnigPolya`): rational Pólya series are polynomially ambiguous
(indeed unambiguous). -/
theorem isPolyAmb_of_isPolyaSeries (hBS : BellSmertnigPolya) [Fintype Sig] [Nonempty Sig]
    {f : List Sig → K} (hf : IsPolyaSeries K f) : IsPolyAmb K f := by
  obtain ⟨B, hB, hu⟩ := hBS K Sig f hf.1 hf.2
  exact isPolyAmb_of_unamb B hB hu

/-- Over the empty alphabet every series is recognised by a one-state automaton. -/
theorem isPolyAmb_of_isEmpty [IsEmpty Sig] (f : List Sig → K) : IsPolyAmb K f := by
  have hw : ∀ w : List Sig, w = [] := fun
    | [] => rfl
    | a :: _ => isEmptyElim a
  let B : WeightedAutomaton K Sig := ⟨1, fun _ => 1, fun a => isEmptyElim a, fun _ => f []⟩
  refine isPolyAmb_of_unamb B (fun w => ?_) (fun w => ?_)
  · rw [hw w]
    simp [WeightedAutomaton.eval, WeightedAutomaton.mat, B, dotProduct]
  · unfold WeightedAutomaton.numAcceptingRuns
    have : Subsingleton (Fin (w.length + 1) → Fin B.d) := by
      change Subsingleton (Fin (w.length + 1) → Fin 1)
      infer_instance
    exact Finite.card_le_one_iff_subsingleton.mpr inferInstance

end MazowieckiPuchSmertnig2502
