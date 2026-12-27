import OMAReductions.R_Brocard_brocard_conjecture_R1_H2_R1_H2_R1
import Mathlib

open Finset ArithmeticFunction

private lemma brocard_step (x : ℕ) (hx2 : 2 ≤ x) (hlog : Nat.log 2 (x + 1) = 8)
    (S : Finset ℕ) (hcard : S.card = 17)
    (hsub : S ⊆ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2))
    (hpr : ∀ p ∈ S, p.Prime) :
    ((2 * Nat.log 2 (x + 1) : ℕ) : ℝ) * Real.log (x + 1) <
      ∑ m ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2), Λ m := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hpos_x : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x + 1)
  have hlog_pos : 0 < Real.log ((x + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < x + 1))
  have hsum_lt : ∑ _p ∈ S, Real.log ((x + 1 : ℕ) : ℝ) < ∑ p ∈ S, Λ p := by
    refine Finset.sum_lt_sum_of_nonempty hne fun p hp => ?_
    have hmem := hsub hp
    rw [Finset.mem_Ioo] at hmem
    have hxp : x + 1 < p := by nlinarith
    rw [ArithmeticFunction.vonMangoldt_apply_prime (hpr p hp)]
    exact Real.log_lt_log hpos_x (by exact_mod_cast hxp)
  have hsum_le : ∑ p ∈ S, Λ p ≤ ∑ m ∈ Finset.Ioo (x * (x + 1)) ((x + 1) ^ 2), Λ m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at hsum_lt
  rw [hlog]
  push_cast at hlog_pos hsum_lt ⊢
  linarith

theorem OMA.solution :
    OMA.R_Brocard_brocard_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro x hx256 hx265
  set m := x - 256
  have hm : m ≤ 9 := by omega
  have hxm : x = m + 256 := by omega
  rw [hxm]
  interval_cases m
  · exact brocard_step 256 (by omega) (by decide) {65809, 65827, 65831, 65837, 65839, 65843, 65851, 65867, 65881, 65899, 65921, 65927, 65929, 65951, 65957, 65963, 65981} (by decide) (by decide)
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · exact brocard_step 257 (by omega) (by decide) {66337, 66343, 66347, 66359, 66361, 66373, 66377, 66383, 66403, 66413, 66431, 66449, 66457, 66463, 66467, 66491, 66499} (by decide) (by decide)
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · exact brocard_step 258 (by omega) (by decide) {66841, 66851, 66853, 66863, 66877, 66883, 66889, 66919, 66923, 66931, 66943, 66947, 66949, 66959, 66973, 66977, 67003} (by decide) (by decide)
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · exact brocard_step 259 (by omega) (by decide) {67343, 67349, 67369, 67391, 67399, 67409, 67411, 67421, 67427, 67429, 67433, 67447, 67453, 67477, 67481, 67489, 67493} (by decide) (by decide)
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · exact brocard_step 260 (by omega) (by decide) {67867, 67883, 67891, 67901, 67927, 67931, 67933, 67939, 67943, 67957, 67961, 67967, 67979, 67987, 67993, 68023, 68041} (by decide) (by decide)
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · exact brocard_step 261 (by omega) (by decide) {68389, 68399, 68437, 68443, 68447, 68449, 68473, 68477, 68483, 68489, 68491, 68501, 68507, 68521, 68531, 68539, 68543} (by decide) (by decide)
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · exact brocard_step 262 (by omega) (by decide) {68909, 68917, 68927, 68947, 68963, 68993, 69001, 69011, 69019, 69029, 69031, 69061, 69067, 69073, 69109, 69119, 69127} (by decide) (by decide)
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · exact brocard_step 263 (by omega) (by decide) {69439, 69457, 69463, 69467, 69473, 69481, 69491, 69493, 69497, 69499, 69539, 69557, 69593, 69623, 69653, 69661, 69677} (by decide) (by decide)
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · exact brocard_step 264 (by omega) (by decide) {69991, 69997, 70001, 70003, 70009, 70019, 70039, 70051, 70061, 70067, 70079, 70099, 70111, 70117, 70121, 70123, 70139} (by decide) (by decide)
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  · exact brocard_step 265 (by omega) (by decide) {70501, 70507, 70529, 70537, 70549, 70571, 70573, 70583, 70589, 70607, 70619, 70621, 70627, 70639, 70657, 70663, 70667} (by decide) (by decide)
      (by intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
