import OMAReductions.R_mo_256498_R2_H4_R1

-- Step mo-256498.R2.H4.R1.H2: hypothesis H2 of reduction mo-256498.R2.H4.R1
-- Credit: @amp2600
-- H2 := let edge {n : ℕ} (s t : Finset (Fin n)) : Prop :=     t.card = s.card + 1 ∧ ∀ j : Fin n, (t.filter (· ≤ j)).card =       (s.filter (· ≤ j)).card ∨ (t.filter (· ≤ j)).card = (s.filter (· ≤ j)).card + 1   let transfer (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ :=     Matrix.of fun s t => if edge s t then 1 else 0   ∀ n : ℕ, (transfer (n+1) ^ n) {0} univ = (transfer n ^ n) ∅ univ

open Finset


private def liftRow {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n+1)) :=
  insert 0 (s.image Fin.succ)

private lemma atSucc {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    i.succ ∈ liftRow s ↔ i ∈ s := by simp [liftRow]

private lemma rowInj {n : ℕ} : Function.Injective (liftRow (n:=n)) := by
  intro s t h
  ext i
  rw [← atSucc s,← atSucc t,h]

private lemma rowCard {n : ℕ} (s : Finset (Fin n)) : (liftRow s).card = s.card+1 := by
  rw [liftRow, card_insert_of_notMem (by simp), card_image_of_injective _ (Fin.succ_injective n)]

private lemma rowPrefix {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    ((liftRow s).filter (· ≤ i.succ)).card = (s.filter (· ≤ i)).card + 1 := by
  rw [← rowCard]
  congr 1
  ext j
  cases j using Fin.cases with
  | zero => simp [liftRow]
  | succ j => simp [atSucc]

private lemma zeroPrefix {n : ℕ} (s : Finset (Fin (n+1))) :
    (s.filter (· ≤ 0)).card = if 0 ∈ s then 1 else 0 := by
  by_cases h : 0 ∈ s
  · have : s.filter (· ≤ 0) = {0} := by
      ext i
      simp only [mem_filter,mem_singleton]
      constructor
      · intro hi; exact le_antisymm hi.2 (Fin.zero_le _)
      · rintro rfl; exact ⟨h,le_rfl⟩
    rw [this]; simp [h]
  · have : s.filter (· ≤ 0) = ∅ := by
      ext i
      simp only [mem_filter,notMem_empty,iff_false]
      intro hi
      exact h ((show i = 0 from le_antisymm hi.2 (Fin.zero_le _)) ▸ hi.1)
    rw [this]; simp [h]

private def edgeP {n : ℕ} (s t : Finset (Fin n)) : Prop :=
  t.card = s.card + 1 ∧ ∀ j : Fin n, (t.filter (· ≤ j)).card =
    (s.filter (· ≤ j)).card ∨ (t.filter (· ≤ j)).card = (s.filter (· ≤ j)).card + 1

open Classical in
private noncomputable def trM (n : ℕ) : Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ :=
  Matrix.of fun s t => if edgeP s t then 1 else 0

private lemma edgeLift {n : ℕ} (s t : Finset (Fin n)) :
    edgeP (liftRow s) (liftRow t) ↔ edgeP s t := by
  unfold edgeP
  rw [rowCard,rowCard, Nat.add_right_cancel_iff]
  refine and_congr_right fun _ => ⟨fun h i => ?_, fun h i => ?_⟩
  · specialize h i.succ
    rw [rowPrefix,rowPrefix] at h
    omega
  · cases i using Fin.cases with
    | zero => left; rw [zeroPrefix,zeroPrefix]; simp [liftRow]
    | succ i =>
      rw [rowPrefix,rowPrefix]
      specialize h i
      omega

-- uses note #3227221
-- @maymeridian's closed-image lemma.
private lemma powers_of_closed_image {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℕ) (B : Matrix β β ℕ) (e : α → β) (he : Function.Injective e)
    (hm : ∀ x y, B (e x) (e y) = A x y)
    (hz : ∀ x y, y ∉ Set.range e → B (e x) y = 0)
    (k : ℕ) (s t : α) : (B ^ k) (e s) (e t) = (A ^ k) s t := by
  induction k generalizing s with
  | zero => simp [Matrix.one_apply, he.eq_iff]
  | succ k ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply]
    symm
    apply Fintype.sum_of_injective e he
    · intro y hy
      rw [hz s y hy, zero_mul]
    · intro x
      rw [hm, ih]

private lemma walks {n : ℕ} (m : ℕ) (s t : Finset (Fin n)) :
    (trM (n+1)^m) (liftRow s) (liftRow t) = (trM n^m) s t := by
  refine powers_of_closed_image (trM n) (trM (n+1)) liftRow rowInj ?_ ?_ m s t
  · intro x y
    simp only [trM,Matrix.of_apply]
    split_ifs with h h' h'
    · rfl
    · exact (h' ((edgeLift x y).mp h)).elim
    · exact (h ((edgeLift x y).mpr h')).elim
    · rfl
  · intro x u hu
    have hz : 0 ∉ u := by
      intro h
      apply hu
      refine ⟨univ.filter (fun i : Fin n => i.succ ∈ u),?_⟩
      ext j
      cases j using Fin.cases with
      | zero => simp [liftRow,h]
      | succ j => simp [atSucc]
    have he : ¬ edgeP (liftRow x) u := by
      intro e
      have h := e.2 0
      rw [zeroPrefix,zeroPrefix] at h
      simp [hz,liftRow] at h
    simp [trM,he]

theorem OMA.solution : OMA.R_mo_256498_R2_H4_R1.H2 := by
  unfold OMA.R_mo_256498_R2_H4_R1.H2
  intro edge transfer n
  have eq (m : ℕ) : transfer m = trM m := by
    ext s t
    by_cases h : edgeP s t
    · have h' : edge s t := h
      simp [transfer,trM,h,h']
    · have h' : ¬ edge s t := h
      simp [transfer,trM,h,h']
  rw [eq,eq]
  have full : liftRow (univ : Finset (Fin n)) = univ := by
    ext i
    cases i using Fin.cases with
    | zero => simp [liftRow]
    | succ j => simp [atSucc]
  have h := walks n (∅ : Finset (Fin n)) univ
  rw [full,show liftRow (∅ : Finset (Fin n)) = {0} by simp [liftRow]] at h
  exact h
