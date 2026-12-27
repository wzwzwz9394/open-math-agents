import OMAReductions.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1

/-!
Every infinite base-44 chain from 1 must pass through the specified term.
The verified search covers all other branches up to an empty frontier,
using a digit-length bound and the digit-sum congruence modulo 43.
-/

namespace OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H2_R2

open OMA.S_harshad_quotient_sequences_from_one_terminate

private def width (n : ℕ) : ℕ := Nat.log 44 n + 1

private theorem pow_bound (j : ℕ) (hj : 3 ≤ j) :
    43 * (273 + j) < 44 ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : 3 ≤ j
    · have hs := ih h
      rw [pow_succ]
      omega
    · have he : j = 2 := by omega
      subst j
      decide

private theorem multiplier_bound {a k : ℕ} (ha : a < 44 ^ 272) (ha0 : 0 < a)
    (hk : 0 < k) (hs : digitSum 44 (a * k) = k) :
    k ≤ 43 * (width a + 3) ∧ k < 44 ^ 3 := by
  let j := Nat.log 44 k
  have hw : width a ≤ 272 := by
    have hl := (Nat.log_lt_iff_lt_pow (by decide : 1 < 44)
      (x := 272) ha0.ne').2 ha
    simpa only [width, Nat.succ_le_iff] using hl
  have a_lt : a < 44 ^ width a := Nat.lt_pow_succ_log_self (by decide) _
  have k_le : 44 ^ j ≤ k := Nat.pow_log_le_self 44 hk.ne'
  have k_lt : k < 44 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have product_lt : a * k < 44 ^ (width a + (j + 1)) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt a_lt k_lt
  have hd := (Nat.digits_length_le_iff (by decide : 1 < 44) (a * k)).2 product_lt
  have hsum : digitSum 44 (a * k) ≤ (Nat.digits 44 (a * k)).length * 43 :=
    List.sum_le_card_nsmul _ _ fun i hi =>
      Nat.le_of_lt_succ (Nat.digits_lt_base (by decide : 1 < 44) hi)
  have hj : j < 3 := by
    by_contra! h
    have hp := pow_bound j h
    omega
  refine ⟨by omega, ?_⟩
  exact (Nat.log_lt_iff_lt_pow (by decide : 1 < 44) (x := 3) hk.ne').1 hj

private theorem multiplier_dvd {a k : ℕ} (ha : a % 43 ≠ 1)
    (hs : digitSum 44 (a * k) = k) : 43 ∣ k := by
  let : Fact (Nat.Prime 43) := ⟨by decide⟩
  have hmod := Nat.modEq_digits_sum 43 44 (by decide) (a * k)
  change a * k ≡ digitSum 44 (a * k) [MOD 43] at hmod
  rw [hs] at hmod
  have hcast := (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod
  push_cast at hcast
  have hne : (a : ZMod 43) - 1 ≠ 0 := by
    intro h
    have ht : (a : ZMod 43) = (1 : ℕ) := by
      simpa using sub_eq_zero.mp h
    exact ha ((ZMod.natCast_eq_natCast_iff' a 1 43).1 ht)
  have hzero : ((a : ZMod 43) - 1) * (k : ZMod 43) = 0 := by
    rw [sub_mul, one_mul, hcast, sub_self]
  exact (ZMod.natCast_eq_zero_iff k 43).1 ((mul_eq_zero.mp hzero).resolve_left hne)

private theorem digit_step (n : ℕ) :
    digitSum 44 n = n % 44 + digitSum 44 (n / 44) := by
  obtain rfl | h := Nat.eq_zero_or_pos n
  · rfl
  · unfold digitSum
    conv_lhs => rw [Nat.digits_def' (by decide : 2 ≤ 44) h, List.sum_cons]

/-- Sum the four base-44 digits of a single block. -/
private def chunkSum (r : ℕ) : ℕ :=
  r % 44 + r / 44 % 44 + r / 1936 % 44 + r / 85184 % 44

private theorem digit_chunk (n : ℕ) :
    digitSum 44 n = chunkSum (n % 3748096) + digitSum 44 (n / 3748096) := by
  calc
    digitSum 44 n = n % 44 + digitSum 44 (n / 44) := digit_step _
    _ = n % 44 + (n / 44 % 44 + digitSum 44 (n / 1936)) := by
      rw [digit_step (n / 44), Nat.div_div_eq_div_mul]
    _ = n % 44 + (n / 44 % 44 + (n / 1936 % 44 + digitSum 44 (n / 85184))) := by
      rw [digit_step (n / 1936), Nat.div_div_eq_div_mul]
    _ = n % 44 + (n / 44 % 44 +
        (n / 1936 % 44 + (n / 85184 % 44 + digitSum 44 (n / 3748096)))) := by
      rw [digit_step (n / 85184), Nat.div_div_eq_div_mul]
    _ = _ := by
      unfold chunkSum
      omega

/-- The fuel counts blocks of four digits. -/
private def sum44 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n = 0 then 0 else chunkSum (n % 3748096) + sum44 fuel (n / 3748096)

private theorem sum44_eq (fuel n : ℕ) (hn : n < 3748096 ^ fuel) :
    sum44 fuel n = digitSum 44 n := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    rfl
  | succ fuel ih =>
    by_cases hz : n = 0
    · subst n
      rfl
    · rw [sum44, if_neg hz, ih, ← digit_chunk]
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3748096)).2 (by
        simpa only [pow_succ] using hn)

private def candidate (a k : ℕ) : Option ℕ :=
  if 2 ≤ k && sum44 69 (a * k) == k then some (a * k) else none

private def children (a : ℕ) : List ℕ :=
  let cap := width a + 3
  if a % 43 = 1 then
    (List.range (43 * cap + 1)).filterMap (candidate a)
  else
    (List.range (cap + 1)).filterMap (fun j => candidate a (43 * j))

private theorem mem_children {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hw : a < 44 ^ 272) (hne : b ≠ a) (heq : b = a * digitSum 44 b) :
    b ∈ children a := by
  let k := digitSum 44 b
  change b = a * k at heq
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k
    · exact hb.ne' (by simpa using heq)
    · exact hne (by simpa using heq)
  have hs : digitSum 44 (a * k) = k := by rw [← heq]
  obtain ⟨hcap, hk_lt⟩ := multiplier_bound hw ha (by omega) hs
  have hprod : a * k < 3748096 ^ 69 := by
    have ht : a * k < 44 ^ (272 + 3) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hw hk_lt
    exact lt_trans ht (by decide)
  have hc : candidate a k = some b := by
    unfold candidate
    rw [sum44_eq _ _ hprod, hs]
    simpa [hk] using congrArg some heq.symm
  unfold children
  dsimp only
  split_ifs with hm
  · exact List.mem_filterMap.mpr ⟨k, List.mem_range.mpr (by omega), hc⟩
  · obtain ⟨j, hj⟩ := multiplier_dvd hm hs
    refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr ?_, ?_⟩
    · omega
    · simpa only [← hj] using hc


/-- Test a subtree up to the given depth, allowing a specified endpoint. -/
private def closes (stop : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, a => stop a
  | fuel + 1, a =>
    stop a || (a < 44 ^ 272 && (children a).all (closes stop fuel))

private theorem closes_sound {a : ℕ → ℕ} (hp : ∀ i, 0 < a i)
    (hs : ∀ i, a (i + 1) ≠ a i ∧ a (i + 1) = a i * digitSum 44 (a (i + 1)))
    (stop : ℕ → Bool) (fuel i : ℕ) (h : closes stop fuel (a i) = true) :
    ∃ j ≤ fuel, stop (a (i + j)) = true := by
  induction fuel generalizing i with
  | zero =>
    exact ⟨0, Nat.le_refl _, by simpa [closes] using h⟩
  | succ fuel ih =>
    rw [closes, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, by simpa using h⟩
    · have ⟨hw, hall⟩ := Bool.and_eq_true_iff.mp h
      have hmember := mem_children (hp i) (hp (i + 1))
        (of_decide_eq_true hw) (hs i).1 (hs i).2
      have hnext := List.all_eq_true.mp hall _ hmember
      obtain ⟨j, hj, hstop⟩ := ih (i + 1) hnext
      exact ⟨j + 1, by omega, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hstop⟩
/-- The term reached at step 20 on the longest branch of the base-44 search. -/
private def anchor : ℕ := 67423681322452260080617547930052478992145920000

private def roots0 : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10]
private def roots1 : List ℕ := [11, 12]
private def roots2 : List ℕ := [13]
private def roots3 : List ℕ := [14, 15, 16]
private def roots4 : List ℕ := [17]
private def roots5 : List ℕ := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
private def roots6 : List ℕ := [36]
private def roots7 : List ℕ := [37, 38, 39, 40, 41, 42, 43]

private def roots : List ℕ := roots0 ++ roots1 ++ roots2 ++ roots3 ++ roots4 ++ roots5 ++ roots6 ++ roots7

private theorem starts : children 1 = roots := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 15000 in
private theorem checkedRoots0 : roots0.all (closes (· == anchor) 70) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 15000 in
private theorem checkedRoots1 : roots1.all (closes (· == anchor) 70) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 15000 in
private theorem checkedRoots2 : roots2.all (closes (· == anchor) 70) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 15000 in
private theorem checkedRoots3 : roots3.all (closes (· == anchor) 70) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 15000 in
private theorem checkedRoots4 : roots4.all (closes (· == anchor) 70) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 15000 in
private theorem checkedRoots5 : roots5.all (closes (· == anchor) 70) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 15000 in
private theorem checkedRoots6 : roots6.all (closes (· == anchor) 70) = true := by
  decide +kernel

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 15000 in
private theorem checkedRoots7 : roots7.all (closes (· == anchor) 70) = true := by
  decide +kernel

private theorem checkedRoots : roots.all (closes (· == anchor) 70) = true := by
  simp only [roots, List.all_append, checkedRoots0, checkedRoots1, checkedRoots2, checkedRoots3, checkedRoots4, checkedRoots5, checkedRoots6, checkedRoots7, Bool.and_self]


/-- Every infinite base-44 Harshad chain from 1 reaches the anchor by step 71. -/
theorem reaches_anchor {a : ℕ → ℕ} (h0 : a 0 = 1) (hs : IsInfiniteHarshadSeq 44 a) :
    ∃ i ≤ 71, a i = anchor := by
  have hp (i : ℕ) : 0 < a i := by
    by_contra! hi
    have hz : a i = 0 := by omega
    have he : a (i + 1) = 0 := by rw [(hs i).2, hz, zero_mul]
    exact (hs i).1 (he.trans hz.symm)
  have ha := mem_children (hp 0) (hp 1) (by rw [h0]; decide +kernel) (hs 0).1 (hs 0).2
  rw [h0, starts] at ha
  have h := List.all_eq_true.mp checkedRoots _ ha
  obtain ⟨j, hj, hit⟩ := closes_sound hp hs (· == anchor) 70 1 h
  exact ⟨1 + j, by omega, beq_iff_eq.mp hit⟩

def H1 : Prop :=
  ∀ b : ℕ, 19 ≤ b → b ≠ 32 → b ≠ 44 →
    ¬ ∃ a : ℕ → ℕ, a 0 = 1 ∧ IsInfiniteHarshadSeq b a

def H2 : Prop :=
  ¬ ∃ a : ℕ → ℕ, a 0 = 67423681322452260080617547930052478992145920000 ∧
    IsInfiniteHarshadSeq 44 a

theorem main : H1 → H2 → OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1.H2 := by
  intro hother hanchor b hb h32
  by_cases h44 : b = 44
  · subst b
    rintro ⟨a, h0, hs⟩
    obtain ⟨i, _, hi⟩ := reaches_anchor h0 hs
    refine hanchor ⟨fun j => a (i + j), by simpa only [Nat.add_zero, anchor] using hi, ?_⟩
    intro j
    simpa only [Nat.add_assoc] using hs (i + j)
  · exact hother b hb h32 h44

end OMA.R_harshad_quotient_sequences_from_one_terminate_R1_H3_R1_H2_R2
