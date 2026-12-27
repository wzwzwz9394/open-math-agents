import OMAReductions.R_oeis_a094087_R1_H1_R3_H2_R1

-- Step oeis-a094087.R1.H1.R3.H2.R1.H3: hypothesis H3 of reduction oeis-a094087.R1.H1.R3.H2.R1
-- Credit: @chrisneeley

open Finset

namespace OMA.P_oeis_a094087_R1_H1_R3_H2_R1_H3

private abbrev V (m : ℕ) := ZMod m × ZMod m

/-- Indicator of a single East segment of length `k` starting at `p`. -/
private def eastSeg {m : ℕ} (p : V m) (k : ℕ) (v : V m) : ℕ :=
  ((Finset.range k).filter (fun i : ℕ => (p.1 + (i : ZMod m), p.2) = v)).card

/-- Indicator of a single North segment of length `k` starting at `p`. -/
private def northSeg {m : ℕ} (p : V m) (k : ℕ) (v : V m) : ℕ :=
  ((Finset.range k).filter (fun j : ℕ => (p.1, p.2 + (j : ZMod m)) = v)).card

/-- Indicator of a single South segment of length `k` starting at `p`. -/
private def southSeg {m : ℕ} (p : V m) (k : ℕ) (v : V m) : ℕ :=
  ((Finset.range k).filter (fun j : ℕ => (p.1, p.2 - (j : ZMod m)) = v)).card

private lemma sum_eastSeg {m : ℕ} [NeZero m] (p : V m) (k : ℕ) :
    ∑ v : V m, eastSeg p k v = k := by
  unfold eastSeg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private lemma sum_northSeg {m : ℕ} [NeZero m] (p : V m) (k : ℕ) :
    ∑ v : V m, northSeg p k v = k := by
  unfold northSeg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private lemma sum_southSeg {m : ℕ} [NeZero m] (p : V m) (k : ℕ) :
    ∑ v : V m, southSeg p k v = k := by
  unfold southSeg
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

private lemma eastSeg_flow {m : ℕ} (p : V m) (k : ℕ) (v : V m) :
    (eastSeg p k v : ℤ) - (eastSeg p k (v.1 - 1, v.2) : ℤ) =
      (if v = p then 1 else 0) - (if v = (p.1 + (k : ZMod m), p.2) then 1 else 0) := by
  induction k with
  | zero =>
    simp [eastSeg]
  | succ k ih =>
    have hstep : ∀ w : V m,
        (eastSeg p (k + 1) w : ℤ) =
          (eastSeg p k w : ℤ) + (if (p.1 + (k : ZMod m), p.2) = w then 1 else 0) := by
      intro w
      unfold eastSeg
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
        push_cast; ring
      · ring
    rw [hstep v, hstep (v.1 - 1, v.2)]
    have h1 : ((p.1 + (k : ZMod m), p.2) = (v.1 - 1, v.2)) ↔
        (v = (p.1 + ((k + 1 : ℕ) : ZMod m), p.2)) := by
      constructor
      · intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        ext
        · dsimp; push_cast; linear_combination -h1
        · exact h2.symm
      · intro h
        subst h
        ext <;> dsimp <;> push_cast <;> ring
    have h2 : ((p.1 + (k : ZMod m), p.2) = v) ↔ (v = (p.1 + (k : ZMod m), p.2)) := eq_comm
    simp only [h1, h2]
    linarith

private lemma northSeg_flow {m : ℕ} (p : V m) (k : ℕ) (v : V m) :
    (northSeg p k v : ℤ) - (northSeg p k (v.1, v.2 - 1) : ℤ) =
      (if v = p then 1 else 0) - (if v = (p.1, p.2 + (k : ZMod m)) then 1 else 0) := by
  induction k with
  | zero =>
    simp [northSeg]
  | succ k ih =>
    have hstep : ∀ w : V m,
        (northSeg p (k + 1) w : ℤ) =
          (northSeg p k w : ℤ) + (if (p.1, p.2 + (k : ZMod m)) = w then 1 else 0) := by
      intro w
      unfold northSeg
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
        push_cast; ring
      · ring
    rw [hstep v, hstep (v.1, v.2 - 1)]
    have h1 : ((p.1, p.2 + (k : ZMod m)) = (v.1, v.2 - 1)) ↔
        (v = (p.1, p.2 + ((k + 1 : ℕ) : ZMod m))) := by
      constructor
      · intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        ext
        · exact h1.symm
        · dsimp; push_cast; linear_combination -h2
      · intro h
        subst h
        ext <;> dsimp <;> push_cast <;> ring
    have h2 : ((p.1, p.2 + (k : ZMod m)) = v) ↔ (v = (p.1, p.2 + (k : ZMod m))) := eq_comm
    simp only [h1, h2]
    linarith

private lemma southSeg_flow {m : ℕ} (p : V m) (k : ℕ) (v : V m) :
    (southSeg p k v : ℤ) - (southSeg p k (v.1, v.2 + 1) : ℤ) =
      (if v = p then 1 else 0) - (if v = (p.1, p.2 - (k : ZMod m)) then 1 else 0) := by
  induction k with
  | zero =>
    simp [southSeg]
  | succ k ih =>
    have hstep : ∀ w : V m,
        (southSeg p (k + 1) w : ℤ) =
          (southSeg p k w : ℤ) + (if (p.1, p.2 - (k : ZMod m)) = w then 1 else 0) := by
      intro w
      unfold southSeg
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
        push_cast; ring
      · ring
    rw [hstep v, hstep (v.1, v.2 + 1)]
    have h1 : ((p.1, p.2 - (k : ZMod m)) = (v.1, v.2 + 1)) ↔
        (v = (p.1, p.2 - ((k + 1 : ℕ) : ZMod m))) := by
      constructor
      · intro h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp at h1 h2
        ext
        · exact h1.symm
        · dsimp; push_cast; linear_combination -h2
      · intro h
        subst h
        ext <;> dsimp <;> push_cast <;> ring
    have h2 : ((p.1, p.2 - (k : ZMod m)) = v) ↔ (v = (p.1, p.2 - (k : ZMod m))) := eq_comm
    simp only [h1, h2]
    linarith

private lemma eastSeg_pos_start {m : ℕ} (p : V m) {k : ℕ} (hk : 0 < k) :
    1 ≤ eastSeg p k p := by
  unfold eastSeg
  have h0 : (0 : ℕ) ∈ (Finset.range k).filter (fun i : ℕ => (p.1 + (i : ZMod m), p.2) = p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by ext <;> simp⟩
  exact Finset.card_pos.mpr ⟨0, h0⟩

private lemma northSeg_pos_start {m : ℕ} (p : V m) {k : ℕ} (hk : 0 < k) :
    1 ≤ northSeg p k p := by
  unfold northSeg
  have h0 : (0 : ℕ) ∈ (Finset.range k).filter (fun j : ℕ => (p.1, p.2 + (j : ZMod m)) = p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by ext <;> simp⟩
  exact Finset.card_pos.mpr ⟨0, h0⟩

private lemma southSeg_pos_start {m : ℕ} (p : V m) {k : ℕ} (hk : 0 < k) :
    1 ≤ southSeg p k p := by
  unfold southSeg
  have h0 : (0 : ℕ) ∈ (Finset.range k).filter (fun j : ℕ => (p.1, p.2 - (j : ZMod m)) = p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by ext <;> simp⟩
  exact Finset.card_pos.mpr ⟨0, h0⟩

/-- Shift-invariant crossing pairing for any East/North circulation `(ES, NS)` and
East/South circulation `(ET, DT)` on `ZMod m × ZMod m`. -/
private def pairVal {m : ℕ} [NeZero m] (ES NS ET DT : V m → ℕ) (u : V m) : ℤ :=
  ∑ v : V m, ((NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ) +
    (ES v : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ))

private lemma sum_shift_fst {m : ℕ} [NeZero m] (f : V m → ℤ) (c : ZMod m) :
    ∑ v : V m, f (v.1 + c, v.2) = ∑ v : V m, f v := by
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1 + c, v.2)
      invFun := fun v => (v.1 - c, v.2)
      left_inv := fun v => by ext <;> simp
      right_inv := fun v => by ext <;> simp } _ _ (fun _ => rfl)

private lemma sum_shift_snd {m : ℕ} [NeZero m] (f : V m → ℤ) (c : ZMod m) :
    ∑ v : V m, f (v.1, v.2 + c) = ∑ v : V m, f v := by
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1, v.2 + c)
      invFun := fun v => (v.1, v.2 - c)
      left_inv := fun v => by ext <;> simp
      right_inv := fun v => by ext <;> simp } _ _ (fun _ => rfl)

private lemma pairVal_shift_fst {m : ℕ} [NeZero m] (ES NS ET DT : V m → ℕ)
    (hS : ∀ v : V m, (ES v : ℤ) + (NS v : ℤ) = (ES (v.1 - 1, v.2) : ℤ) + (NS (v.1, v.2 - 1) : ℤ))
    (hT : ∀ v : V m, (ET v : ℤ) + (DT v : ℤ) = (ET (v.1 - 1, v.2) : ℤ) + (DT (v.1, v.2 + 1) : ℤ))
    (u : V m) :
    pairVal ES NS ET DT (u.1 + 1, u.2) = pairVal ES NS ET DT u := by
  unfold pairVal
  have hdiff :
      (∑ v : V m, ((NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + (u.1 + 1), v.2 + u.2) : ℤ) +
        (ES v : ℤ) * (DT (v.1 + (u.1 + 1), v.2 + u.2) : ℤ))) -
      (∑ v : V m, ((NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ) +
        (ES v : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ))) = 0 := by
    -- Reindex the second term of the first sum by v.1 ↦ v.1 - 1
    have hD : ∑ v : V m, (ES v : ℤ) * (DT (v.1 + (u.1 + 1), v.2 + u.2) : ℤ) =
        ∑ v : V m, (ES (v.1 - 1, v.2) : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ) := by
      have := sum_shift_fst (fun v => (ES (v.1 - 1, v.2) : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ)) 1
      simpa [add_assoc, add_comm, add_left_comm] using this
    -- Reindex the first term of the first sum: ET(v.1 + u.1 + 1) - ET(v.1 + u.1)
    have hA : ∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) *
        ((ET (v.1 + (u.1 + 1), v.2 + u.2) : ℤ) - (ET (v.1 + u.1, v.2 + u.2) : ℤ)) =
        ∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) *
          ((DT (v.1 + u.1 + 1, v.2 + u.2 + 1) : ℤ) - (DT (v.1 + u.1 + 1, v.2 + u.2) : ℤ)) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      have ht := hT (v.1 + u.1 + 1, v.2 + u.2)
      have hsub : v.1 + u.1 + 1 - 1 = v.1 + u.1 := by ring
      have hadd : v.1 + (u.1 + 1) = v.1 + u.1 + 1 := by ring
      rw [hsub] at ht
      rw [hadd]
      have : (ET (v.1 + u.1 + 1, v.2 + u.2) : ℤ) - (ET (v.1 + u.1, v.2 + u.2) : ℤ) =
          (DT (v.1 + u.1 + 1, v.2 + u.2 + 1) : ℤ) - (DT (v.1 + u.1 + 1, v.2 + u.2) : ℤ) := by
        linarith
      rw [this]
    -- Reindex hA by v.1 ↦ v.1 - 1
    have hA' : ∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) *
        ((DT (v.1 + u.1 + 1, v.2 + u.2 + 1) : ℤ) - (DT (v.1 + u.1 + 1, v.2 + u.2) : ℤ)) =
        ∑ v : V m, (NS v : ℤ) *
          ((DT (v.1 + u.1, v.2 + u.2 + 1) : ℤ) - (DT (v.1 + u.1, v.2 + u.2) : ℤ)) := by
      have := sum_shift_fst (fun v => (NS v : ℤ) *
        ((DT (v.1 + u.1, v.2 + u.2 + 1) : ℤ) - (DT (v.1 + u.1, v.2 + u.2) : ℤ))) 1
      simpa [add_assoc, add_comm, add_left_comm] using this
    -- Reindex NS(v) * DT(v + u + (0,1)) by v.2 ↦ v.2 - 1
    have hB : ∑ v : V m, (NS v : ℤ) * (DT (v.1 + u.1, v.2 + u.2 + 1) : ℤ) =
        ∑ v : V m, (NS (v.1, v.2 - 1) : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ) := by
      have := sum_shift_snd (fun v => (NS (v.1, v.2 - 1) : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ)) 1
      simpa [add_assoc, add_comm, add_left_comm] using this
    -- Now combine everything
    have hsum1 :
        ∑ v : V m, ((NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + (u.1 + 1), v.2 + u.2) : ℤ) +
          (ES v : ℤ) * (DT (v.1 + (u.1 + 1), v.2 + u.2) : ℤ)) =
        (∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + (u.1 + 1), v.2 + u.2) : ℤ)) +
        (∑ v : V m, (ES v : ℤ) * (DT (v.1 + (u.1 + 1), v.2 + u.2) : ℤ)) := Finset.sum_add_distrib
    have hsum2 :
        ∑ v : V m, ((NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ) +
          (ES v : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ)) =
        (∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ)) +
        (∑ v : V m, (ES v : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ)) := Finset.sum_add_distrib
    rw [hsum1, hsum2, hD]
    have hE :
        (∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + (u.1 + 1), v.2 + u.2) : ℤ)) -
        (∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ)) =
        ∑ v : V m, ((NS (v.1, v.2 - 1) : ℤ) - (NS v : ℤ)) * (DT (v.1 + u.1, v.2 + u.2) : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      have hfac :
          ∑ v : V m, ((NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + (u.1 + 1), v.2 + u.2) : ℤ) -
            (NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ)) =
          ∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) *
            ((ET (v.1 + (u.1 + 1), v.2 + u.2) : ℤ) - (ET (v.1 + u.1, v.2 + u.2) : ℤ)) := by
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hfac, hA, hA']
      have hsp :
          ∑ v : V m, (NS v : ℤ) *
            ((DT (v.1 + u.1, v.2 + u.2 + 1) : ℤ) - (DT (v.1 + u.1, v.2 + u.2) : ℤ)) =
          (∑ v : V m, (NS v : ℤ) * (DT (v.1 + u.1, v.2 + u.2 + 1) : ℤ)) -
          (∑ v : V m, (NS v : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [hsp, hB, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hF :
        (∑ v : V m, (ES (v.1 - 1, v.2) : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ)) -
        (∑ v : V m, (ES v : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ)) =
        ∑ v : V m, ((ES (v.1 - 1, v.2) : ℤ) - (ES v : ℤ)) * (DT (v.1 + u.1, v.2 + u.2) : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    have hzero :
        (∑ v : V m, ((NS (v.1, v.2 - 1) : ℤ) - (NS v : ℤ)) * (DT (v.1 + u.1, v.2 + u.2) : ℤ)) +
        (∑ v : V m, ((ES (v.1 - 1, v.2) : ℤ) - (ES v : ℤ)) * (DT (v.1 + u.1, v.2 + u.2) : ℤ)) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun v _ => ?_
      have hs := hS v
      have : ((NS (v.1, v.2 - 1) : ℤ) - (NS v : ℤ)) + ((ES (v.1 - 1, v.2) : ℤ) - (ES v : ℤ)) = 0 := by
        linarith
      linear_combination (DT (v.1 + u.1, v.2 + u.2) : ℤ) * this
    linarith
  linarith

private lemma pairVal_shift_snd {m : ℕ} [NeZero m] (ES NS ET DT : V m → ℕ)
    (hS : ∀ v : V m, (ES v : ℤ) + (NS v : ℤ) = (ES (v.1 - 1, v.2) : ℤ) + (NS (v.1, v.2 - 1) : ℤ))
    (hT : ∀ v : V m, (ET v : ℤ) + (DT v : ℤ) = (ET (v.1 - 1, v.2) : ℤ) + (DT (v.1, v.2 + 1) : ℤ))
    (u : V m) :
    pairVal ES NS ET DT (u.1, u.2 + 1) = pairVal ES NS ET DT u := by
  unfold pairVal
  have hdiff :
      (∑ v : V m, ((NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + (u.2 + 1)) : ℤ) +
        (ES v : ℤ) * (DT (v.1 + u.1, v.2 + (u.2 + 1)) : ℤ))) -
      (∑ v : V m, ((NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ) +
        (ES v : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ))) = 0 := by
    have hsum1 :
        ∑ v : V m, ((NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + (u.2 + 1)) : ℤ) +
          (ES v : ℤ) * (DT (v.1 + u.1, v.2 + (u.2 + 1)) : ℤ)) =
        (∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + (u.2 + 1)) : ℤ)) +
        (∑ v : V m, (ES v : ℤ) * (DT (v.1 + u.1, v.2 + (u.2 + 1)) : ℤ)) := Finset.sum_add_distrib
    have hsum2 :
        ∑ v : V m, ((NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ) +
          (ES v : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ)) =
        (∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ)) +
        (∑ v : V m, (ES v : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ)) := Finset.sum_add_distrib
    rw [hsum1, hsum2]
    -- Reindex NS(v.1+1, v.2) * ET(v.1+u.1, v.2+u.2+1) by v.2 ↦ v.2 - 1
    have hN : ∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + (u.2 + 1)) : ℤ) =
        ∑ v : V m, (NS (v.1 + 1, v.2 - 1) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ) := by
      have := sum_shift_snd (fun v => (NS (v.1 + 1, v.2 - 1) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ)) 1
      simpa [add_assoc, add_comm, add_left_comm] using this
    -- First difference: ∑ (NS(v.1+1, v.2-1) - NS(v.1+1, v.2)) * ET(v.1+u.1, v.2+u.2)
    have h1 :
        (∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + (u.2 + 1)) : ℤ)) -
        (∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ)) =
        ∑ v : V m, ((ES (v.1 + 1, v.2) : ℤ) - (ES v : ℤ)) * (ET (v.1 + u.1, v.2 + u.2) : ℤ) := by
      rw [hN, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have hs := hS (v.1 + 1, v.2)
      have hsub : v.1 + 1 - 1 = v.1 := by ring
      rw [hsub] at hs
      have : (NS (v.1 + 1, v.2 - 1) : ℤ) - (NS (v.1 + 1, v.2) : ℤ) =
          (ES (v.1 + 1, v.2) : ℤ) - (ES v : ℤ) := by linarith
      linear_combination (ET (v.1 + u.1, v.2 + u.2) : ℤ) * this
    -- Reindex ES(v.1+1, v.2) * ET(v.1+u.1, v.2+u.2) by v.1 ↦ v.1 - 1
    have h1' :
        ∑ v : V m, ((ES (v.1 + 1, v.2) : ℤ) - (ES v : ℤ)) * (ET (v.1 + u.1, v.2 + u.2) : ℤ) =
        ∑ v : V m, (ES v : ℤ) *
          ((ET (v.1 + u.1 - 1, v.2 + u.2) : ℤ) - (ET (v.1 + u.1, v.2 + u.2) : ℤ)) := by
      have hsp :
          ∑ v : V m, ((ES (v.1 + 1, v.2) : ℤ) - (ES v : ℤ)) * (ET (v.1 + u.1, v.2 + u.2) : ℤ) =
          (∑ v : V m, (ES (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ)) -
          (∑ v : V m, (ES v : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ => by ring
      have hsh : ∑ v : V m, (ES (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ) =
          ∑ v : V m, (ES v : ℤ) * (ET (v.1 + u.1 - 1, v.2 + u.2) : ℤ) := by
        have := sum_shift_fst (fun v => (ES v : ℤ) * (ET (v.1 + u.1 - 1, v.2 + u.2) : ℤ)) 1
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
      rw [hsp, hsh, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    -- Second difference: ∑ ES(v) * (DT(v+u+(0,1)) - DT(v+u))
    have h2 :
        (∑ v : V m, (ES v : ℤ) * (DT (v.1 + u.1, v.2 + (u.2 + 1)) : ℤ)) -
        (∑ v : V m, (ES v : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ)) =
        ∑ v : V m, (ES v : ℤ) *
          ((ET (v.1 + u.1, v.2 + u.2) : ℤ) - (ET (v.1 + u.1 - 1, v.2 + u.2) : ℤ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      have ht := hT (v.1 + u.1, v.2 + u.2)
      have hadd : v.2 + (u.2 + 1) = v.2 + u.2 + 1 := by ring
      rw [hadd]
      have : (DT (v.1 + u.1, v.2 + u.2 + 1) : ℤ) - (DT (v.1 + u.1, v.2 + u.2) : ℤ) =
          (ET (v.1 + u.1, v.2 + u.2) : ℤ) - (ET (v.1 + u.1 - 1, v.2 + u.2) : ℤ) := by
        linarith
      linear_combination (ES v : ℤ) * this
    have hzero :
        (∑ v : V m, (ES v : ℤ) *
          ((ET (v.1 + u.1 - 1, v.2 + u.2) : ℤ) - (ET (v.1 + u.1, v.2 + u.2) : ℤ))) +
        (∑ v : V m, (ES v : ℤ) *
          ((ET (v.1 + u.1, v.2 + u.2) : ℤ) - (ET (v.1 + u.1 - 1, v.2 + u.2) : ℤ))) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun v _ => by ring
    linarith
  linarith

private lemma pairVal_const {m : ℕ} [NeZero m] (ES NS ET DT : V m → ℕ)
    (hS : ∀ v : V m, (ES v : ℤ) + (NS v : ℤ) = (ES (v.1 - 1, v.2) : ℤ) + (NS (v.1, v.2 - 1) : ℤ))
    (hT : ∀ v : V m, (ET v : ℤ) + (DT v : ℤ) = (ET (v.1 - 1, v.2) : ℤ) + (DT (v.1, v.2 + 1) : ℤ))
    (u : V m) :
    pairVal ES NS ET DT u = pairVal ES NS ET DT (0, 0) := by
  have h1 : ∀ k : ℕ, ∀ b : ZMod m, pairVal ES NS ET DT ((k : ZMod m), b) = pairVal ES NS ET DT (0, b) := by
    intro k b
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pairVal_shift_fst ES NS ET DT hS hT ((k : ZMod m), b), ih]
  have h2 : ∀ k : ℕ, pairVal ES NS ET DT (0, (k : ZMod m)) = pairVal ES NS ET DT (0, 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pairVal_shift_snd ES NS ET DT hS hT (0, (k : ZMod m)), ih]
  obtain ⟨a, b⟩ := u
  have ha : (a.val : ZMod m) = a := ZMod.natCast_zmod_val a
  have hb : (b.val : ZMod m) = b := ZMod.natCast_zmod_val b
  rw [← ha, ← hb, h1 a.val (b.val : ZMod m), h2 b.val]

private lemma pairVal_zero_eq {m : ℕ} [NeZero m] (ES NS ET DT : V m → ℕ)
    (hS : ∀ v : V m, (ES v : ℤ) + (NS v : ℤ) = (ES (v.1 - 1, v.2) : ℤ) + (NS (v.1, v.2 - 1) : ℤ))
    (hT : ∀ v : V m, (ET v : ℤ) + (DT v : ℤ) = (ET (v.1 - 1, v.2) : ℤ) + (DT (v.1, v.2 + 1) : ℤ))
    {α β γ δ : ℕ}
    (hES : ∑ v : V m, ES v = m * α) (hNS : ∑ v : V m, NS v = m * β)
    (hET : ∑ v : V m, ET v = m * γ) (hDT : ∑ v : V m, DT v = m * δ) :
    ∑ v : V m, (NS (v.1 + 1, v.2) * ET v + ES v * DT v) = α * δ + β * γ := by
  have hsum : ∑ u : V m, pairVal ES NS ET DT u =
      ((m : ℤ) * (m : ℤ)) * pairVal ES NS ET DT (0, 0) := by
    have hc : ∑ u : V m, pairVal ES NS ET DT u = ∑ _u : V m, pairVal ES NS ET DT (0, 0) :=
      Finset.sum_congr rfl fun u _ => pairVal_const ES NS ET DT hS hT u
    rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    push_cast; ring
  have hcalc : ∑ u : V m, pairVal ES NS ET DT u =
      ((m : ℤ) * (m : ℤ)) * ((α : ℤ) * (δ : ℤ) + (β : ℤ) * (γ : ℤ)) := by
    unfold pairVal
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∀ v : V m, ∑ u : V m, (NS (v.1 + 1, v.2) : ℤ) * (ET (v.1 + u.1, v.2 + u.2) : ℤ) =
        (NS (v.1 + 1, v.2) : ℤ) * ((m : ℤ) * (γ : ℤ)) := by
      intro v
      rw [← Finset.mul_sum]
      have hsh : ∑ u : V m, (ET (v.1 + u.1, v.2 + u.2) : ℤ) = ∑ w : V m, (ET w : ℤ) := by
        refine Fintype.sum_equiv
          { toFun := fun u => (v.1 + u.1, v.2 + u.2)
            invFun := fun w => (w.1 - v.1, w.2 - v.2)
            left_inv := fun u => by ext <;> simp
            right_inv := fun w => by ext <;> simp } _ _ (fun _ => rfl)
      rw [hsh, ← Nat.cast_sum, hET]; push_cast; ring
    have h2 : ∀ v : V m, ∑ u : V m, (ES v : ℤ) * (DT (v.1 + u.1, v.2 + u.2) : ℤ) =
        (ES v : ℤ) * ((m : ℤ) * (δ : ℤ)) := by
      intro v
      rw [← Finset.mul_sum]
      have hsh : ∑ u : V m, (DT (v.1 + u.1, v.2 + u.2) : ℤ) = ∑ w : V m, (DT w : ℤ) := by
        refine Fintype.sum_equiv
          { toFun := fun u => (v.1 + u.1, v.2 + u.2)
            invFun := fun w => (w.1 - v.1, w.2 - v.2)
            left_inv := fun u => by ext <;> simp
            right_inv := fun w => by ext <;> simp } _ _ (fun _ => rfl)
      rw [hsh, ← Nat.cast_sum, hDT]; push_cast; ring
    simp_rw [h1, h2]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hNS' : ∑ v : V m, (NS (v.1 + 1, v.2) : ℤ) = (m : ℤ) * (β : ℤ) := by
      rw [sum_shift_fst (fun v => (NS v : ℤ)) 1, ← Nat.cast_sum, hNS]; push_cast; ring
    have hES' : ∑ v : V m, (ES v : ℤ) = (m : ℤ) * (α : ℤ) := by
      rw [← Nat.cast_sum, hES]; push_cast; ring
    rw [hNS', hES']; ring
  have hm : (m : ℤ) * (m : ℤ) ≠ 0 := by
    have : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    exact mul_ne_zero this this
  have hval : pairVal ES NS ET DT (0, 0) = (α : ℤ) * (δ : ℤ) + (β : ℤ) * (γ : ℤ) :=
    mul_left_cancel₀ hm (hsum.symm.trans hcalc)
  have hcast : ((∑ v : V m, (NS (v.1 + 1, v.2) * ET v + ES v * DT v) : ℕ) : ℤ) =
      ((α * δ + β * γ : ℕ) : ℤ) := by
    push_cast
    rw [← hval]
    unfold pairVal
    refine Finset.sum_congr rfl fun v _ => by simp
  exact Nat.cast_injective hcast

/-- One-sided crossing bound: counts vertices in `S ∩ T` with `0 < dx p ∧ 0 < dy p`. -/
private lemma bound_S {m : ℕ} [NeZero m]
    (S T : Finset (V m))
    (dx dy ex ey : V m → ℕ)
    (hS : Set.BijOn (fun p : V m =>
      (p.1 + (dx p : ZMod m), p.2 + (dy p : ZMod m))) ↑S ↑S)
    (hT : Set.BijOn (fun p : V m =>
      (p.1 + (ex p : ZMod m), p.2 - (ey p : ZMod m))) ↑T ↑T)
    (ht : ∀ p ∈ T, 0 < ex p + ey p)
    {α β γ δ : ℕ}
    (ha : ∑ p ∈ S, dx p = m * α) (hb : ∑ p ∈ S, dy p = m * β)
    (hc : ∑ p ∈ T, ex p = m * γ) (hd : ∑ p ∈ T, ey p = m * δ) :
    ((S ∩ T).filter (fun p => 0 < dx p ∧ 0 < dy p)).card ≤ α * δ + β * γ := by
  let ES : V m → ℕ := fun v =>
    ∑ p ∈ S, if 0 < dx p ∧ 0 < dy p then
      eastSeg p 1 v + eastSeg (p.1 + 1, p.2 + (dy p : ZMod m)) (dx p - 1) v
    else
      eastSeg p (dx p) v
  let NS : V m → ℕ := fun v =>
    ∑ p ∈ S, if 0 < dx p ∧ 0 < dy p then
      northSeg (p.1 + 1, p.2) (dy p) v
    else
      northSeg (p.1 + (dx p : ZMod m), p.2) (dy p) v
  let ET : V m → ℕ := fun v => ∑ p ∈ T, eastSeg p (ex p) v
  let DT : V m → ℕ := fun v => ∑ p ∈ T, southSeg (p.1 + (ex p : ZMod m), p.2) (ey p) v
  have hES_sum : ∑ v : V m, ES v = m * α := by
    dsimp [ES]
    rw [Finset.sum_comm]
    rw [← ha]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rw [Finset.sum_add_distrib, sum_eastSeg, sum_eastSeg]
      omega
    · exact sum_eastSeg p (dx p)
  have hNS_sum : ∑ v : V m, NS v = m * β := by
    dsimp [NS]
    rw [Finset.sum_comm]
    rw [← hb]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> exact sum_northSeg _ _
  have hET_sum : ∑ v : V m, ET v = m * γ := by
    dsimp [ET]
    rw [Finset.sum_comm, ← hc]
    refine Finset.sum_congr rfl fun p _ => sum_eastSeg p (ex p)
  have hDT_sum : ∑ v : V m, DT v = m * δ := by
    dsimp [DT]
    rw [Finset.sum_comm, ← hd]
    refine Finset.sum_congr rfl fun p _ => sum_southSeg _ (ey p)
  have hflowS : ∀ v : V m,
      (ES v : ℤ) + (NS v : ℤ) = (ES (v.1 - 1, v.2) : ℤ) + (NS (v.1, v.2 - 1) : ℤ) := by
    intro v
    have hdiff : ((ES v : ℤ) - (ES (v.1 - 1, v.2) : ℤ)) + ((NS v : ℤ) - (NS (v.1, v.2 - 1) : ℤ)) = 0 := by
      dsimp [ES, NS]
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hterm : ∀ p ∈ S,
          ((if 0 < dx p ∧ 0 < dy p then
              (eastSeg p 1 v : ℤ) + (eastSeg (p.1 + 1, p.2 + (dy p : ZMod m)) (dx p - 1) v : ℤ)
            else (eastSeg p (dx p) v : ℤ)) -
          (if 0 < dx p ∧ 0 < dy p then
              (eastSeg p 1 (v.1 - 1, v.2) : ℤ) +
                (eastSeg (p.1 + 1, p.2 + (dy p : ZMod m)) (dx p - 1) (v.1 - 1, v.2) : ℤ)
            else (eastSeg p (dx p) (v.1 - 1, v.2) : ℤ))) +
          ((if 0 < dx p ∧ 0 < dy p then
              (northSeg (p.1 + 1, p.2) (dy p) v : ℤ)
            else (northSeg (p.1 + (dx p : ZMod m), p.2) (dy p) v : ℤ)) -
          (if 0 < dx p ∧ 0 < dy p then
              (northSeg (p.1 + 1, p.2) (dy p) (v.1, v.2 - 1) : ℤ)
            else (northSeg (p.1 + (dx p : ZMod m), p.2) (dy p) (v.1, v.2 - 1) : ℤ))) =
          (if v = p then (1 : ℤ) else 0) -
            (if v = (p.1 + (dx p : ZMod m), p.2 + (dy p : ZMod m)) then (1 : ℤ) else 0) := by
        intro p _
        by_cases h : 0 < dx p ∧ 0 < dy p
        · simp only [if_pos h]
          have he1 := eastSeg_flow p 1 v
          have he2 := eastSeg_flow (p.1 + 1, p.2 + (dy p : ZMod m)) (dx p - 1) v
          have hn := northSeg_flow (p.1 + 1, p.2) (dy p) v
          have hdx : (p.1 + 1 + ((dx p - 1 : ℕ) : ZMod m)) = p.1 + (dx p : ZMod m) := by
            have : 1 + (dx p - 1) = dx p := by omega
            calc p.1 + 1 + ((dx p - 1 : ℕ) : ZMod m)
                = p.1 + ((1 + (dx p - 1) : ℕ) : ZMod m) := by push_cast; ring
              _ = p.1 + (dx p : ZMod m) := by rw [this]
          simp only [Nat.cast_one] at he1
          dsimp at he2 hn
          rw [hdx] at he2
          linarith
        · simp only [if_neg h]
          have he := eastSeg_flow p (dx p) v
          have hn := northSeg_flow (p.1 + (dx p : ZMod m), p.2) (dy p) v
          dsimp at hn
          linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hbij : ∑ p ∈ S, (if v = (p.1 + (dx p : ZMod m), p.2 + (dy p : ZMod m)) then (1 : ℤ) else 0) =
          ∑ p ∈ S, (if v = p then (1 : ℤ) else 0) := by
        refine Finset.sum_bij (fun p _ => (p.1 + (dx p : ZMod m), p.2 + (dy p : ZMod m))) ?_ ?_ ?_ ?_
        · intro p hp; exact hS.mapsTo hp
        · intro p1 hp1 p2 hp2 h; exact hS.injOn hp1 hp2 h
        · intro q hq
          obtain ⟨p, hp, rfl⟩ := hS.surjOn hq
          exact ⟨p, hp, rfl⟩
        · intro _ _; rfl
      linarith
    linarith
  have hflowT : ∀ v : V m,
      (ET v : ℤ) + (DT v : ℤ) = (ET (v.1 - 1, v.2) : ℤ) + (DT (v.1, v.2 + 1) : ℤ) := by
    intro v
    have hdiff : ((ET v : ℤ) - (ET (v.1 - 1, v.2) : ℤ)) + ((DT v : ℤ) - (DT (v.1, v.2 + 1) : ℤ)) = 0 := by
      dsimp [ET, DT]
      push_cast
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      have hterm : ∀ p ∈ T,
          ((eastSeg p (ex p) v : ℤ) - (eastSeg p (ex p) (v.1 - 1, v.2) : ℤ)) +
          ((southSeg (p.1 + (ex p : ZMod m), p.2) (ey p) v : ℤ) -
            (southSeg (p.1 + (ex p : ZMod m), p.2) (ey p) (v.1, v.2 + 1) : ℤ)) =
          (if v = p then (1 : ℤ) else 0) -
            (if v = (p.1 + (ex p : ZMod m), p.2 - (ey p : ZMod m)) then (1 : ℤ) else 0) := by
        intro p _
        have he := eastSeg_flow p (ex p) v
        have hs := southSeg_flow (p.1 + (ex p : ZMod m), p.2) (ey p) v
        dsimp at hs
        linarith
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hbij : ∑ p ∈ T, (if v = (p.1 + (ex p : ZMod m), p.2 - (ey p : ZMod m)) then (1 : ℤ) else 0) =
          ∑ p ∈ T, (if v = p then (1 : ℤ) else 0) := by
        refine Finset.sum_bij (fun p _ => (p.1 + (ex p : ZMod m), p.2 - (ey p : ZMod m))) ?_ ?_ ?_ ?_
        · intro p hp; exact hT.mapsTo hp
        · intro p1 hp1 p2 hp2 h; exact hT.injOn hp1 hp2 h
        · intro q hq
          obtain ⟨p, hp, rfl⟩ := hT.surjOn hq
          exact ⟨p, hp, rfl⟩
        · intro _ _; rfl
      linarith
    linarith
  have hpair := pairVal_zero_eq ES NS ET DT hflowS hflowT hES_sum hNS_sum hET_sum hDT_sum
  rw [← hpair]
  set A := (S ∩ T).filter (fun p => 0 < dx p ∧ 0 < dy p)
  calc A.card = ∑ _p ∈ A, 1 := by simp
    _ ≤ ∑ p ∈ A, (NS (p.1 + 1, p.2) * ET p + ES p * DT p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨hpST, hdx, hdy⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpS, hpT⟩ := Finset.mem_inter.mp hpST
      have hES_pos : 1 ≤ ES p := by
        dsimp [ES]
        calc 1 ≤ eastSeg p 1 p := eastSeg_pos_start p Nat.one_pos
          _ ≤ eastSeg p 1 p + eastSeg (p.1 + 1, p.2 + (dy p : ZMod m)) (dx p - 1) p :=
            Nat.le_add_right _ _
          _ = (if 0 < dx p ∧ 0 < dy p then
                eastSeg p 1 p + eastSeg (p.1 + 1, p.2 + (dy p : ZMod m)) (dx p - 1) p
              else eastSeg p (dx p) p) := by rw [if_pos ⟨hdx, hdy⟩]
          _ ≤ ∑ q ∈ S, if 0 < dx q ∧ 0 < dy q then
                eastSeg q 1 p + eastSeg (q.1 + 1, q.2 + (dy q : ZMod m)) (dx q - 1) p
              else eastSeg q (dx q) p :=
            Finset.single_le_sum (f := fun q => if 0 < dx q ∧ 0 < dy q then
              eastSeg q 1 p + eastSeg (q.1 + 1, q.2 + (dy q : ZMod m)) (dx q - 1) p
            else eastSeg q (dx q) p) (fun _ _ => Nat.zero_le _) hpS
      have hNS_pos : 1 ≤ NS (p.1 + 1, p.2) := by
        dsimp [NS]
        calc 1 ≤ northSeg (p.1 + 1, p.2) (dy p) (p.1 + 1, p.2) := northSeg_pos_start _ hdy
          _ = (if 0 < dx p ∧ 0 < dy p then northSeg (p.1 + 1, p.2) (dy p) (p.1 + 1, p.2)
              else northSeg (p.1 + (dx p : ZMod m), p.2) (dy p) (p.1 + 1, p.2)) := by
            rw [if_pos ⟨hdx, hdy⟩]
          _ ≤ ∑ q ∈ S, if 0 < dx q ∧ 0 < dy q then northSeg (q.1 + 1, q.2) (dy q) (p.1 + 1, p.2)
              else northSeg (q.1 + (dx q : ZMod m), q.2) (dy q) (p.1 + 1, p.2) :=
            Finset.single_le_sum (f := fun q => if 0 < dx q ∧ 0 < dy q then
              northSeg (q.1 + 1, q.2) (dy q) (p.1 + 1, p.2)
            else northSeg (q.1 + (dx q : ZMod m), q.2) (dy q) (p.1 + 1, p.2)) (fun _ _ => Nat.zero_le _) hpS
      have hT_pos : 1 ≤ ET p + DT p := by
        have hpos := ht p hpT
        by_cases hex : 0 < ex p
        · have hETp : 1 ≤ ET p := by
            dsimp [ET]
            exact le_trans (eastSeg_pos_start p hex)
              (Finset.single_le_sum (f := fun q => eastSeg q (ex q) p) (fun _ _ => Nat.zero_le _) hpT)
          omega
        · have hex0 : ex p = 0 := by omega
          have hey : 0 < ey p := by omega
          have hDTp : 1 ≤ DT p := by
            dsimp [DT]
            have h1 : 1 ≤ southSeg (p.1 + (ex p : ZMod m), p.2) (ey p) p := by
              rw [hex0, Nat.cast_zero, add_zero]
              exact southSeg_pos_start p hey
            exact le_trans h1 (Finset.single_le_sum (f := fun q => southSeg (q.1 + (ex q : ZMod m), q.2) (ey q) p) (fun _ _ => Nat.zero_le _) hpT)
          omega
      nlinarith
    _ ≤ ∑ v : V m, (NS (v.1 + 1, v.2) * ET v + ES v * DT v) :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

end OMA.P_oeis_a094087_R1_H1_R3_H2_R1_H3

theorem OMA.solution : OMA.R_oeis_a094087_R1_H1_R3_H2_R1.H3 := by
  intro m _ S T dx dy ex ey hS hT hs ht α β γ δ ha hb hc hd
  refine ⟨OMA.P_oeis_a094087_R1_H1_R3_H2_R1_H3.bound_S S T dx dy ex ey hS hT ht ha hb hc hd, ?_⟩
  let swap : ZMod m × ZMod m ≃ ZMod m × ZMod m :=
    { toFun := fun p => (p.1, -p.2)
      invFun := fun p => (p.1, -p.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp }
  let S' := T.map swap.toEmbedding
  let T' := S.map swap.toEmbedding
  let dx' : ZMod m × ZMod m → ℕ := fun q => ex (swap q)
  let dy' : ZMod m × ZMod m → ℕ := fun q => ey (swap q)
  let ex' : ZMod m × ZMod m → ℕ := fun q => dx (swap q)
  let ey' : ZMod m × ZMod m → ℕ := fun q => dy (swap q)
  have hS' : Set.BijOn (fun q : ZMod m × ZMod m =>
      (q.1 + (dx' q : ZMod m), q.2 + (dy' q : ZMod m))) ↑S' ↑S' := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      simp only [S', Finset.coe_map, Set.mem_image, Finset.mem_coe] at hq ⊢
      obtain ⟨p, hp, rfl⟩ := hq
      refine ⟨(p.1 + (ex p : ZMod m), p.2 - (ey p : ZMod m)), hT.mapsTo hp, ?_⟩
      ext <;> simp [swap, dx', dy', sub_eq_add_neg, add_comm]
    · intro q1 hq1 q2 hq2 heq
      simp only [S', Finset.coe_map, Set.mem_image, Finset.mem_coe] at hq1 hq2
      obtain ⟨p1, hp1, rfl⟩ := hq1
      obtain ⟨p2, hp2, rfl⟩ := hq2
      have h1 : (p1.1 + (ex p1 : ZMod m), p1.2 - (ey p1 : ZMod m)) =
          (p2.1 + (ex p2 : ZMod m), p2.2 - (ey p2 : ZMod m)) := by
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        simp only [swap, dx', dy', Equiv.toEmbedding_apply, Equiv.coe_fn_mk, neg_neg] at hfst hsnd
        ext
        · exact hfst
        · dsimp; linear_combination -hsnd
      rw [hT.injOn hp1 hp2 h1]
    · intro q hq
      simp only [S', Finset.coe_map, Set.mem_image, Finset.mem_coe] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨r, hr, hfr⟩ := hT.surjOn hp
      refine ⟨swap r, ?_, ?_⟩
      · simp only [S', Finset.coe_map, Set.mem_image, Finset.mem_coe]
        exact ⟨r, hr, rfl⟩
      · have hfst := congrArg Prod.fst hfr
        have hsnd := congrArg Prod.snd hfr
        ext <;> simp [swap, dx', dy']
        · exact hfst
        · dsimp at hsnd; linear_combination -hsnd
  have hT' : Set.BijOn (fun q : ZMod m × ZMod m =>
      (q.1 + (ex' q : ZMod m), q.2 - (ey' q : ZMod m))) ↑T' ↑T' := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      simp only [T', Finset.coe_map, Set.mem_image, Finset.mem_coe] at hq ⊢
      obtain ⟨p, hp, rfl⟩ := hq
      refine ⟨(p.1 + (dx p : ZMod m), p.2 + (dy p : ZMod m)), hS.mapsTo hp, ?_⟩
      ext <;> simp [swap, ex', ey', sub_eq_add_neg, add_comm]
    · intro q1 hq1 q2 hq2 heq
      simp only [T', Finset.coe_map, Set.mem_image, Finset.mem_coe] at hq1 hq2
      obtain ⟨p1, hp1, rfl⟩ := hq1
      obtain ⟨p2, hp2, rfl⟩ := hq2
      have h1 : (p1.1 + (dx p1 : ZMod m), p1.2 + (dy p1 : ZMod m)) =
          (p2.1 + (dx p2 : ZMod m), p2.2 + (dy p2 : ZMod m)) := by
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        simp only [swap, ex', ey', Equiv.toEmbedding_apply, Equiv.coe_fn_mk, neg_neg] at hfst hsnd
        ext
        · exact hfst
        · dsimp; linear_combination -hsnd
      rw [hS.injOn hp1 hp2 h1]
    · intro q hq
      simp only [T', Finset.coe_map, Set.mem_image, Finset.mem_coe] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨r, hr, hfr⟩ := hS.surjOn hp
      refine ⟨swap r, ?_, ?_⟩
      · simp only [T', Finset.coe_map, Set.mem_image, Finset.mem_coe]
        exact ⟨r, hr, rfl⟩
      · have hfst := congrArg Prod.fst hfr
        have hsnd := congrArg Prod.snd hfr
        ext <;> simp [swap, ex', ey']
        · exact hfst
        · dsimp at hsnd; linear_combination -hsnd
  have ht' : ∀ q ∈ T', 0 < ex' q + ey' q := by
    intro q hq
    simp only [T', Finset.mem_map, Equiv.toEmbedding_apply] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    simpa [ex', ey', swap] using hs p hp
  have ha' : ∑ q ∈ S', dx' q = m * γ := by
    simpa [S', dx', swap] using hc
  have hb' : ∑ q ∈ S', dy' q = m * δ := by
    simpa [S', dy', swap] using hd
  have hc' : ∑ q ∈ T', ex' q = m * α := by
    simpa [T', ex', swap] using ha
  have hd' : ∑ q ∈ T', ey' q = m * β := by
    simpa [T', ey', swap] using hb
  have hres := OMA.P_oeis_a094087_R1_H1_R3_H2_R1_H3.bound_S S' T' dx' dy' ex' ey' hS' hT' ht' ha' hb' hc' hd'
  have hcard : ((S ∩ T).filter (fun p => 0 < ex p ∧ 0 < ey p)).card =
      ((S' ∩ T').filter (fun q => 0 < dx' q ∧ 0 < dy' q)).card := by
    refine Finset.card_bij (fun p _ => swap p) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpST, hex, hey⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpS, hpT⟩ := Finset.mem_inter.mp hpST
      refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_map.mpr ⟨p, hpT, rfl⟩
      · exact Finset.mem_map.mpr ⟨p, hpS, rfl⟩
      · simpa [dx', dy', swap] using And.intro hex hey
    · intro p1 _ p2 _ h; exact swap.injective h
    · intro q hq
      obtain ⟨hqST, hdx', hdy'⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqS', hqT'⟩ := Finset.mem_inter.mp hqST
      obtain ⟨p1, hp1, rfl⟩ := Finset.mem_map.mp hqS'
      obtain ⟨p2, hp2, hp2eq⟩ := Finset.mem_map.mp hqT'
      have hp12 : p1 = p2 := swap.injective hp2eq.symm
      subst hp12
      refine ⟨p1, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hp2, hp1⟩, ?_⟩, rfl⟩
      simpa [dx', dy', swap] using And.intro hdx' hdy'
  rw [hcard]
  linarith
