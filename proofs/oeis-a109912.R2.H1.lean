import OMAReductions.R_oeis_a109912_R2

-- Step oeis-a109912.R2.H1: hypothesis H1 of reduction oeis-a109912.R2
-- Credit: @amp2600
-- H1 := a 12 = 46655946694656

open Finset
open OMA.S_oeis_a109912

private def avoids (xs : List ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel+1, n => n == 0 || (!xs.contains (n%10) && avoids xs fuel (n/10))

private lemma necessary {xs : List ℕ} (fuel n : ℕ)
    (h : Disjoint xs.toFinset (Nat.digits 10 n).toFinset) :
    avoids xs fuel n = true := by
  induction fuel generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hz : n = 0
    · simp [avoids,hz]
    rw [Nat.digits_of_two_le_of_pos (by decide : 2 ≤ 10) (Nat.pos_of_ne_zero hz)] at h
    have hd : n%10 ∉ xs := by
      intro hm
      exact Finset.disjoint_left.mp h (by simpa using hm) (by simp)
    have ht : Disjoint xs.toFinset (Nat.digits 10 (n/10)).toFinset :=
      h.mono_right (by intro i hi; simp only [List.toFinset_cons]; exact mem_insert_of_mem hi)
    simp [avoids,hd,ih _ ht]

private lemma trailing {xs : List ℕ} (k n : ℕ) (h : avoids xs k n = true) :
    avoids xs k (n%10^k) = true := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hn : n = 0
    · simp [hn,avoids]
    rw [avoids,Bool.or_eq_true] at h ⊢
    have p := Bool.and_eq_true_iff.mp (h.resolve_left (by simpa using hn))
    right
    rw [pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right 10 (10^k))]
    exact Bool.and_eq_true_iff.mpr ⟨p.1, ih _ p.2⟩

private def test (xs : List ℕ) (x y b d N : ℕ) : Bool :=
  (List.range b).all fun r =>
    !avoids xs d (x*r%10^d) || (List.range N).all fun i =>
      let n := x*(r+b*i)
      decide (y ≤ n) || (n%5 == 0) || !avoids xs 14 n

private lemma leastStep (x y b d N : ℕ)
    (hb : 10^d ∣ x*b) (hc : y ≤ x*(b*N))
    (hy : Valid x y) (hs : test (Nat.digits 10 x) x y b d N = true) :
    OMA.S_oeis_a109912.next x = y := by
  classical
  have hw : ∃ m, Valid x m := ⟨y,hy⟩
  unfold OMA.S_oeis_a109912.next
  rw [dif_pos hw]
  refine le_antisymm (Nat.find_min' hw hy) ?_
  by_contra! hn
  have reject (n : ℕ) (hv : Valid x n) (hn : n < y) : False := by
    obtain ⟨⟨m,rfl⟩,h5,hdis⟩ := hv
    have hmn : m < b*N := Nat.lt_of_mul_lt_mul_left (hn.trans_le hc)
    have bp : 0 < b := Nat.pos_of_ne_zero (by intro he; rw [he,zero_mul] at hmn; omega)
    have res := List.all_eq_true.mp hs (m%b) (List.mem_range.mpr (Nat.mod_lt _ bp))
    have eq : x*m%10^d = x*(m%b)%10^d := by
      have he : x*m = x*(m%b) + x*b*(m/b) := by
        rw [mul_assoc, ← mul_add, Nat.mod_add_div]
      rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hb (m/b)),add_zero,
        Nat.mod_mod]
    have ha := trailing d _ (necessary d _ hdis)
    rw [eq] at ha
    simp only [ha, Bool.not_true, Bool.false_or] at res
    have hi : m/b < N := (Nat.div_lt_iff_lt_mul bp).mpr (by rwa [mul_comm N b])
    have hi' := List.all_eq_true.mp res (m/b) (List.mem_range.mpr hi)
    have hne : x*m%5 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using h5
    simp [Nat.mod_add_div, Nat.not_le.mpr hn,hne,necessary 14 _ hdis] at hi'
  exact reject _ (Nat.find_spec hw) hn

set_option maxHeartbeats 2000000 in
private lemma lastStep : OMA.S_oeis_a109912.next 1010700288 = 46655946694656 := by
  apply leastStep _ _ 625 4 74
  · decide
  · decide
  · unfold Valid; decide +kernel
  · decide +kernel

private lemma seed0 : OMA.S_oeis_a109912.next 1 = 2 := by
  apply leastStep _ _ 1 0 2
  · decide
  · decide
  · unfold Valid; decide +kernel
  · decide +kernel

private lemma seed1 : OMA.S_oeis_a109912.next 2 = 4 := by
  apply leastStep _ _ 1 0 2
  · decide
  · decide
  · unfold Valid; decide +kernel
  · decide +kernel

private lemma seed2 : OMA.S_oeis_a109912.next 4 = 8 := by
  apply leastStep _ _ 1 0 2
  · decide
  · decide
  · unfold Valid; decide +kernel
  · decide +kernel

private lemma seed3 : OMA.S_oeis_a109912.next 8 = 16 := by
  apply leastStep _ _ 1 0 2
  · decide
  · decide
  · unfold Valid; decide +kernel
  · decide +kernel

private lemma seed4 : OMA.S_oeis_a109912.next 16 = 32 := by
  apply leastStep _ _ 1 0 2
  · decide
  · decide
  · unfold Valid; decide +kernel
  · decide +kernel

private lemma seed5 : OMA.S_oeis_a109912.next 32 = 64 := by
  apply leastStep _ _ 1 0 2
  · decide
  · decide
  · unfold Valid; decide +kernel
  · decide +kernel

private lemma seed6 : OMA.S_oeis_a109912.next 64 = 128 := by
  apply leastStep _ _ 1 0 2
  · decide
  · decide
  · unfold Valid; decide +kernel
  · decide +kernel

private lemma seed7 : OMA.S_oeis_a109912.next 128 = 3456 := by
  apply leastStep _ _ 1 0 27
  · decide
  · decide
  · unfold Valid; decide +kernel
  · decide +kernel

private lemma seed8 : OMA.S_oeis_a109912.next 3456 = 127872 := by
  apply leastStep _ _ 1 0 37
  · decide
  · decide
  · unfold Valid; decide +kernel
  · decide +kernel

private lemma seed9 : OMA.S_oeis_a109912.next 127872 = 6649344 := by
  apply leastStep _ _ 1 0 52
  · decide
  · decide
  · unfold Valid; decide +kernel
  · decide +kernel

private lemma seed10 : OMA.S_oeis_a109912.next 6649344 = 1010700288 := by
  apply leastStep _ _ 1 0 152
  · decide
  · decide
  · unfold Valid; decide +kernel
  · decide +kernel

theorem OMA.solution : OMA.R_oeis_a109912_R2.H1 := by
  unfold OMA.R_oeis_a109912_R2.H1
  have base : a 0 = 1 := rfl
  have t0 : a 1 = 2 := by rw [OMA.R_oeis_a109912_R2.a_succ 0, base, seed0]
  have t1 : a 2 = 4 := by rw [OMA.R_oeis_a109912_R2.a_succ 1, t0, seed1]
  have t2 : a 3 = 8 := by rw [OMA.R_oeis_a109912_R2.a_succ 2, t1, seed2]
  have t3 : a 4 = 16 := by rw [OMA.R_oeis_a109912_R2.a_succ 3, t2, seed3]
  have t4 : a 5 = 32 := by rw [OMA.R_oeis_a109912_R2.a_succ 4, t3, seed4]
  have t5 : a 6 = 64 := by rw [OMA.R_oeis_a109912_R2.a_succ 5, t4, seed5]
  have t6 : a 7 = 128 := by rw [OMA.R_oeis_a109912_R2.a_succ 6, t5, seed6]
  have t7 : a 8 = 3456 := by rw [OMA.R_oeis_a109912_R2.a_succ 7, t6, seed7]
  have t8 : a 9 = 127872 := by rw [OMA.R_oeis_a109912_R2.a_succ 8, t7, seed8]
  have t9 : a 10 = 6649344 := by rw [OMA.R_oeis_a109912_R2.a_succ 9, t8, seed9]
  have t10 : a 11 = 1010700288 := by rw [OMA.R_oeis_a109912_R2.a_succ 10, t9, seed10]
  have t11 : a 12 = 46655946694656 := by rw [OMA.R_oeis_a109912_R2.a_succ 11, t10, lastStep]
  exact t11
