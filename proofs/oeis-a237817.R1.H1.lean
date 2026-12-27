import OMAReductions.R_oeis_a237817_R1
import Mathlib

-- Credit: @bdolan02
-- OEIS A237817, Zhi-Wei Sun, conjecture (i), finite portion only.
-- Sun tabulated a(n) to 10000. The statement is by @JeremyDevs and
-- @ToshikiShimizu gave the split and reported a numerical check in R1.
-- We certify a cover by prime translates of four short intervals on
-- which the twin-prime count is constant.

open OMA.S_oeis_a237817

namespace TwinCountCover

-- Trial division from d through sqrt n, with k steps available.
private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, d => if n < d * d then true else
      decide (n % d ≠ 0) && trial n k (d + 1)

private theorem trial_spec (n k d : ℕ) (h : n.sqrt < d + k) :
    trial n k d = true ↔ ∀ j, d ≤ j → j ≤ n.sqrt → ¬ j ∣ n := by
  induction k generalizing d with
  | zero =>
    rw [trial]
    exact iff_of_true rfl (by intro j hj hj'; omega)
  | succ k ih =>
    rw [trial]
    split
    · rename_i hl
      have hd : ¬ d ≤ n.sqrt := fun e => hl.not_ge (Nat.le_sqrt.mp e)
      exact iff_of_true rfl (by intro j hj hj'; omega)
    · rename_i hl
      have hd := Nat.le_sqrt.mpr (le_of_not_gt hl)
      rw [Bool.and_eq_true, decide_eq_true_eq, ih (d + 1) (by omega)]
      constructor
      · rintro ⟨hm, ht⟩ j hj hj'
        rcases eq_or_lt_of_le hj with rfl | he
        · exact fun e => hm (Nat.mod_eq_zero_of_dvd e)
        · exact ht j he hj'
      · intro ht
        exact ⟨fun e => ht d le_rfl hd (Nat.dvd_of_mod_eq_zero e),
          fun j hj => ht j (by omega)⟩

private def isP (n : ℕ) : Bool := decide (2 ≤ n) && trial n n 2

private theorem isP_spec (n : ℕ) : isP n = true ↔ n.Prime := by
  have h := Nat.sqrt_le_self n
  rw [isP, Bool.and_eq_true, decide_eq_true_eq, trial_spec n n 2 (by omega),
    Nat.prime_def_le_sqrt]

private def tally : ℕ → ℕ
  | 0 => 0
  | n + 1 => tally n + if isP (n + 1) && isP (n + 1 + 2) then 1 else 0

private theorem finitePairs (n : ℕ) :
    Set.Finite {q : ℕ | q ≤ n ∧ q.Prime ∧ (q + 2).Prime} :=
  (Set.finite_Iic n).subset fun _ h => h.1

private theorem count_eq (n : ℕ) : r n = tally n := by
  induction n with
  | zero =>
    have h : {q : ℕ | q ≤ 0 ∧ q.Prime ∧ (q + 2).Prime} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
      exact fun hq => (not_lt_of_ge hq.1) hq.2.1.pos
    rw [r, h, Set.ncard_empty, tally]
  | succ n ih =>
    rw [tally, ← ih]
    unfold r
    split
    · rename_i h
      rw [Bool.and_eq_true, isP_spec, isP_spec] at h
      have e : {q : ℕ | q ≤ n + 1 ∧ q.Prime ∧ (q + 2).Prime} =
          insert (n + 1) {q : ℕ | q ≤ n ∧ q.Prime ∧ (q + 2).Prime} := by
        ext q
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
        constructor
        · exact fun hq => or_iff_not_imp_left.mpr fun hn => ⟨by omega, hq.2⟩
        · rintro (rfl | hq)
          · exact ⟨le_rfl, h⟩
          · exact ⟨Nat.le.step hq.1, hq.2⟩
      rw [e, Set.ncard_insert_of_notMem _ (finitePairs n)]
      exact fun hq => (Nat.not_succ_le_self n) hq.1
    · rename_i h
      rw [Bool.and_eq_true, isP_spec, isP_spec] at h
      have e : {q : ℕ | q ≤ n + 1 ∧ q.Prime ∧ (q + 2).Prime} =
          {q : ℕ | q ≤ n ∧ q.Prime ∧ (q + 2).Prime} := by
        ext q
        simp only [Set.mem_ofPred_eq]
        refine ⟨fun hq => ⟨?_, hq.2⟩, fun hq => ⟨Nat.le.step hq.1, hq.2⟩⟩
        have hn : q ≠ n + 1 := by rintro rfl; exact h hq.2
        omega
      rw [e, Nat.add_zero]

private theorem mono_r : Monotone r := by
  intro x y h
  exact Set.ncard_le_ncard (fun _ hq => ⟨hq.1.trans h, hq.2⟩) (finitePairs y)

private def band : ℕ → ℕ × ℕ
  | 0 => (11,16)
  | 1 => (29,40)
  | 2 => (137,148)
  | _ => (239,268)

private def valid (b : ℕ × ℕ) : Prop :=
  0 < b.1 ∧ ∀ m, b.1 ≤ m → m ≤ b.2 → (r m).Prime ∧ (r m + 2).Prime

private theorem ends (b : ℕ × ℕ) (c : ℕ)
    (h : 0 < b.1 ∧ tally b.1 = c ∧ tally b.2 = c ∧ isP c = true ∧ isP (c+2) = true) :
    valid b := by
  obtain ⟨hp, h₁, h₂, hc, hc'⟩ := h
  refine ⟨hp, fun m hl hu => ?_⟩
  rw [← count_eq] at h₁ h₂
  have hm := le_antisymm ((mono_r hu).trans_eq h₂) (h₁.symm.trans_le (mono_r hl))
  rw [hm]
  exact ⟨(isP_spec _).mp hc, (isP_spec _).mp hc'⟩

set_option maxRecDepth 4000 in
private theorem band_ok (i : ℕ) : valid (band i) := by
  rcases i with _ | _ | _ | i
  · exact ends (11,16) 3 (by decide +kernel)
  · exact ends (29,40) 5 (by decide +kernel)
  · exact ends (137,148) 11 (by decide +kernel)
  · exact ends (239,268) 17 (by decide +kernel)

-- Starting at s, check that each translate starts at or before the next
-- integer to be covered. Then move to one past its right endpoint.
private def verify : List (ℕ × ℕ) → ℕ → Bool
  | [], s => decide (10000 < s)
  | (p,i) :: xs, s =>
      isP p && (decide (p + (band i).1 ≤ s) && verify xs (p + (band i).2 + 1))

private theorem sound (xs : List (ℕ × ℕ)) (s : ℕ) (ok : verify xs s = true)
    (n : ℕ) (hs : s ≤ n) (hn : n ≤ 10000) : 0 < a n := by
  induction xs generalizing s with
  | nil =>
    rw [verify, decide_eq_true_eq] at ok
    omega
  | cons x xs ih =>
    obtain ⟨p, i⟩ := x
    rw [verify, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, isP_spec] at ok
    obtain ⟨hp, hl, more⟩ := ok
    by_cases hu : n ≤ p + (band i).2
    · obtain ⟨hpos, good⟩ := band_ok i
      have hgood := good (n - p) (by omega) (by omega)
      unfold a
      refine (Set.ncard_pos ?_).mpr ⟨p, hp, by omega, hgood⟩
      exact (Set.finite_Iio n).subset fun _ h => h.2.1
    · exact ih _ more (by omega)

-- Each pair gives a prime p and an index into band.
private def certificate : List (ℕ × ℕ) :=
  [ (2,0), (7,0), (13,0), (19,0), (7,1), (19,1), (31,1), (43,1),
    (53,1), (61,1), (73,1), (83,1), (113,0), (101,1), (113,1), (17,2),
    (137,1), (149,1), (53,2), (173,1), (181,1), (193,1), (97,2), (7,3),
    (37,3), (67,3), (97,3), (127,3), (157,3), (181,3), (211,3), (241,3),
    (271,3), (293,3), (317,3), (347,3), (373,3), (401,3), (431,3), (461,3),
    (491,3), (521,3), (547,3), (577,3), (607,3), (631,3), (661,3), (691,3),
    (719,3), (743,3), (773,3), (797,3), (827,3), (857,3), (887,3), (911,3),
    (941,3), (971,3), (997,3), (1021,3), (1051,3), (1069,3), (1097,3), (1123,3),
    (1153,3), (1181,3), (1201,3), (1231,3), (1259,3), (1289,3), (1319,3), (1559,1),
    (1361,3), (1381,3), (1409,3), (1439,3), (1459,3), (1489,3), (1511,3), (1531,3),
    (1559,3), (1583,3), (1613,3), (1637,3), (1667,3), (1697,3), (1723,3), (1753,3),
    (1783,3), (1811,3), (1831,3), (1861,3), (1889,3), (1913,3), (1933,3), (1951,3),
    (1979,3), (2003,3), (2029,3), (2053,3), (2083,3), (2113,3), (2143,3), (2161,3),
    (2179,3), (2207,3), (2237,3), (2267,3), (2297,3), (2311,3), (2341,3), (2371,3),
    (2399,3), (2423,3), (2447,3), (2477,3), (2503,3), (2531,3), (2557,3), (2579,3),
    (2609,3), (2633,3), (2663,3), (2693,3), (2719,3), (2749,3), (2777,3), (2803,3),
    (2833,3), (2861,3), (2887,3), (2917,3), (2939,3), (2969,3), (2999,3), (3023,3),
    (3049,3), (3079,3), (3109,3), (3137,3), (3167,3), (3191,3), (3221,3), (3251,3),
    (3271,3), (3301,3), (3331,3), (3361,3), (3391,3), (3413,3), (3433,3), (3463,3),
    (3491,3), (3517,3), (3547,3), (3571,3), (3593,3), (3623,3), (3643,3), (3673,3),
    (3701,3), (3727,3), (3967,1), (3769,3), (3797,3), (3823,3), (3853,3), (3881,3),
    (3911,3), (3931,3), (3947,3), (3967,3), (3989,3), (4019,3), (4049,3), (4079,3),
    (4099,3), (4129,3), (4159,3), (4177,3), (4201,3), (4231,3), (4261,3), (4289,3),
    (4421,2), (4327,3), (4357,3), (4373,3), (4397,3), (4423,3), (4451,3), (4481,3),
    (4507,3), (4523,3), (4549,3), (4567,3), (4597,3), (4621,3), (4651,3), (4679,3),
    (4703,3), (4733,3), (4759,3), (4789,3), (4817,3), (4831,3), (4861,3), (4889,3),
    (4919,3), (4943,3), (4973,3), (5003,3), (5023,3), (5051,3), (5081,3), (5107,3),
    (5347,1), (5147,3), (5171,3), (5197,3), (5227,3), (5237,3), (5261,3), (5281,3),
    (5309,3), (5333,3), (5351,3), (5381,3), (5407,3), (5437,3), (5569,2), (5479,3),
    (5507,3), (5531,3), (5557,3), (5581,3), (5821,1), (5623,3), (5653,3), (5683,3),
    (5711,3), (5741,3), (5981,1), (5783,3), (5813,3), (5843,3), (5869,3), (5897,3),
    (5927,3), (5953,3), (5981,3), (6011,3), (6037,3), (6067,3), (6091,3), (6121,3),
    (6151,3), (6173,3), (6203,3), (6229,3), (6257,3), (6287,3), (6317,3), (6343,3),
    (6373,3), (6397,3), (6427,3), (6451,3), (6481,3), (6719,1), (6521,3), (6551,3),
    (6581,3), (6607,3), (6637,3), (6661,3), (6691,3), (6719,3), (6737,3), (6763,3),
    (6793,3), (6823,3), (6841,3), (6871,3), (6899,3), (6917,3), (6947,3), (6977,3),
    (7001,3), (7027,3), (7057,3), (7079,3), (7109,3), (7129,3), (7159,3), (7187,3),
    (7213,3), (7243,3), (7481,1), (7283,3), (7309,3), (7333,3), (7351,3), (7369,3),
    (7393,3), (7417,3), (7433,3), (7459,3), (7489,3), (7517,3), (7547,3), (7577,3),
    (7607,3), (7621,3), (7649,3), (7673,3), (7703,3), (7727,3), (7757,3), (7993,1),
    (7793,3), (7823,3), (7853,3), (7883,3), (7907,3), (7937,3), (7963,3), (7993,3),
    (8017,3), (8039,3), (8069,3), (8093,3), (8123,3), (8147,3), (8171,3), (8191,3),
    (8221,3), (8243,3), (8273,3), (8297,3), (8317,3), (8329,3), (8353,3), (8377,3),
    (8389,3), (8419,3), (8447,3), (8467,3), (8707,1), (8501,3), (8527,3), (8543,3),
    (8573,3), (8599,3), (8629,3), (8647,3), (8677,3), (8707,3), (8737,3), (8761,3),
    (8783,3), (8807,3), (8837,3), (8867,3), (8893,3), (8923,3), (8951,3), (8971,3),
    (9001,3), (9029,3), (9059,3), (9187,2), (9091,3), (9109,3), (9137,3), (9161,3),
    (9187,3), (9209,3), (9239,3), (9257,3), (9283,3), (9311,3), (9341,3), (9371,3),
    (9397,3), (9421,3), (9439,3), (9467,3), (9497,3), (9521,3), (9551,3), (9791,1),
    (9587,3), (9613,3), (9643,3), (9661,3), (9689,3), (9719,3), (9749,3) ]

set_option maxRecDepth 8000 in
private theorem checked : verify certificate 13 = true := by decide +kernel

end TwinCountCover

open TwinCountCover

theorem OMA.solution : OMA.R_oeis_a237817_R1.H1 := by
  intro n h₁ h₂
  exact sound certificate 13 checked n h₁ h₂
