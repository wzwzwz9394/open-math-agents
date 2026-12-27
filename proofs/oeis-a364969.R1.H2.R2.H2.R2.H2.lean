import OMAReductions.R_oeis_a364969_R1_H2_R2_H2_R2

-- Credit: @damred
-- For a rank above ten, take the z-th visits to 1 and 2.
-- Both visits are even, so their two distinct successors both write z.
open OMA.S_oeis_a364969 OMA.R_oeis_a364969_R1_H2_R2

private lemma count_mono (x : ℕ) {s t : ℕ} (h : s ≤ t) :
    (pre s).count x ≤ (pre t).count x := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih =>
    rw [cnt_succ]
    omega

private lemma repeated {i j t z : ℕ} (hij : i < j) (hjt : j+1 ≤ t)
    (hi : a (i+1) = z) (hj : a (j+1) = z) : 2 ≤ (pre t).count z := by
  have hm := mem_pre (m := j) (show 1 ≤ i+1 by omega) hij
  rw [hi] at hm
  have hc := List.count_pos_iff.mpr hm
  apply le_trans _ (count_mono z hjt)
  rw [cnt_succ, if_pos hj]
  omega

private lemma ones_even (i : ℕ) (hi : 31 < i) (h : a i = 1) : i % 2 = 0 := by
  by_contra ho
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 + 1 := ⟨i-2, by omega⟩
  obtain ⟨hl, hu⟩ := bounds m (by omega)
  have he := even_step (by omega) (by omega) hl hu
  have hm := mem_pre hl hu
  rw [← he] at hm
  have hc := List.count_pos_iff.mpr hm
  rw [odd_step (by omega) ho, cnt_succ m, if_pos rfl] at h
  omega

private lemma visit {x z t : ℕ} (ht : 31 ≤ t) (h0 : (pre 31).count x < z)
    (hz : z ≤ (pre t).count x) :
    ∃ i, 31 < i ∧ i ≤ t ∧ a i = x ∧ (pre i).count x = z := by
  induction t, ht using Nat.le_induction with
  | base => omega
  | succ t ht ih =>
    by_cases h : z ≤ (pre t).count x
    · obtain ⟨i, hi, hit, ha, hc⟩ := ih h
      exact ⟨i, hi, by omega, ha, hc⟩
    rw [cnt_succ] at hz
    split at hz
    · rename_i he
      exact ⟨t+1, by omega, le_rfl, he, by rw [cnt_succ, if_pos he]; omega⟩
    · omega

theorem OMA.solution : OMA.R_oeis_a364969_R1_H2_R2_H2_R2.H2 := by
  intro t ht hodd htwo z hz hb
  by_cases hsmall : t < 73
  · rw [if_pos hsmall] at hb
    have hc : ∀ i : Fin 7, 2 ≤ (pre 31).count (i.val + 1) := by decide +kernel
    have h := hc ⟨z-1, by omega⟩
    rw [show (⟨z-1, by omega⟩ : Fin 7).val + 1 = z by simp; omega] at h
    exact h.trans (count_mono z ht)
  rw [if_neg hsmall] at hb
  by_cases h10 : z ≤ 10
  · have hc : ∀ i : Fin 10, 2 ≤ (pre 73).count (i.val + 1) := by decide +kernel
    have h := hc ⟨z-1, by omega⟩
    rw [show (⟨z-1, by omega⟩ : Fin 10).val + 1 = z by simp; omega] at h
    exact h.trans (count_mono z (by omega))
  have hs : (pre 31).count 1 = 7 ∧ (pre 31).count 2 = 10 := by decide +kernel
  obtain ⟨i, hi, hit, hi1, hic⟩ := visit (x := 1) (z := z) ht (by omega) (by omega)
  obtain ⟨j, hj, hjt, hj2, hjc⟩ := visit (x := 2) (z := z) ht (by omega) (by omega)
  have ei := ones_even i hi hi1
  have ej := htwo j hj hjt hj2
  have ai : a (i+1) = z := by rw [odd_step (by omega) (by omega), hi1, hic]
  have aj : a (j+1) = z := by rw [odd_step (by omega) (by omega), hj2, hjc]
  rcases lt_trichotomy i j with hij | hij | hij
  · exact repeated hij (by omega) ai aj
  · subst j
    omega
  · exact repeated hij (by omega) aj ai
