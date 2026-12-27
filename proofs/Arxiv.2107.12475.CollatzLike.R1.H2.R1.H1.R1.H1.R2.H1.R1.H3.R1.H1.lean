import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H1

open OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1

private def powModAux (b m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, e, acc =>
    if e = 0 then acc
    else powModAux ((b * b) % m) m k (e / 2) (if e % 2 = 1 then (acc * b) % m else acc)

private lemma powModAux_eq : ∀ (k b m e acc : ℕ), e < 2 ^ k →
    powModAux b m k e acc % m = (acc * b ^ e) % m
  | 0, b, m, e, acc, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModAux]
  | k + 1, b, m, e, acc, he => by
    unfold powModAux
    split_ifs with h0 h1
    · subst h0; simp
    · have hlt : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
      rw [powModAux_eq k ((b * b) % m) m (e / 2) ((acc * b) % m) hlt]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      have hpow : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hpow, mul_assoc, ← pow_succ']
      have heq : 2 * (e / 2) + 1 = e := by omega
      rw [heq]
    · have hlt : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
      rw [powModAux_eq k ((b * b) % m) m (e / 2) acc hlt]
      rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      have hpow : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hpow]
      have heq : 2 * (e / 2) = e := by omega
      rw [heq]

private lemma powMod_eq (k b m e : ℕ) (he : e < 2 ^ k) :
    b ^ e % m = powModAux b m k e 1 % m := by
  rw [powModAux_eq k b m e 1 he, Nat.one_mul]

private def hasDigit2Loop : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => if x % 3 == 2 then true else hasDigit2Loop k (x / 3)

private lemma hasDigit2Loop_sound : ∀ (k x : ℕ),
    hasDigit2Loop k x = true → ∃ j < k, x / 3 ^ j % 3 = 2
  | 0, _, h => by simp [hasDigit2Loop] at h
  | k + 1, x, h => by
    unfold hasDigit2Loop at h
    split_ifs at h with hd
    · exact ⟨0, by omega, by simpa using hd⟩
    · obtain ⟨j, hj, hdiv⟩ := hasDigit2Loop_sound k (x / 3) h
      refine ⟨j + 1, by omega, ?_⟩
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hdiv

private def classes : List ℕ := [
  2, 8, 186, 332, 992, 1260, 1644, 1878, 2454, 2456, 3336, 3464,
  3482, 5246, 6560, 6830, 6876, 7362, 7686, 8034, 8120, 8664, 8682, 8966,
  39368, 39390, 39492, 39606, 40826, 41042, 41064, 41066, 41298, 41372, 41568, 42270,
  42302, 42614, 43112, 43404, 43904, 44732, 44930, 45810, 45926, 46070, 46086, 46190,
  46196, 46712, 47430, 47886, 78756, 78758, 78804, 78972, 78974, 79506, 79724, 79776,
  79778, 79922, 80192, 80214, 80376, 80378, 80432, 80576, 80664, 80934, 81312, 81636,
  82298, 82478, 82808, 83270, 83978, 83988, 84620, 85038, 85058, 85236, 85308, 85556,
  85608, 85824, 85868, 86102, 86418, 86420, 86910, 87414, 87866, 118100, 118106, 118430,
  118572, 118826, 119090, 119144, 119358, 119576, 120282, 120548, 120584, 120678, 121562, 121580,
  121898, 122174, 122204, 122474]

private def step : ℕ := 50835067649820118484245

private lemma step_eq : step = 2 ^ 1062882 % 3 ^ 48 := by
  rw [powMod_eq 21 2 (3 ^ 48) 1062882 (by norm_num)]
  decide +kernel

/-- Check the next exponents in one residue class by modular multiplication. -/
private def check : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x =>
    hasDigit2Loop 35 (x / 3 ^ 13) && check k ((x * step) % 3 ^ 48)

private lemma check_sound : ∀ k x n : ℕ,
    x = 2 ^ n % 3 ^ 48 → check k x = true →
    ∀ j < k, 2 ∈ Nat.digits 3 (2 ^ (n + 1062882 * j))
  | 0, _, _, _, _, _, hj => (Nat.not_lt_zero _ hj).elim
  | k + 1, x, n, hx, h, j, hj => by
    simp only [check, Bool.and_eq_true] at h
    cases j with
    | zero =>
      obtain ⟨i, hi, hd⟩ := hasDigit2Loop_sound 35 _ h.1
      simp only [mul_zero, add_zero]
      apply OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1.digitTwo (i := 13 + i)
      rw [OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1.digitModPow _ 48 _ (by omega), pow_add, ← Nat.div_div_eq_div_mul, ← hx]
      exact hd
    | succ j =>
      have hnext : (x * step) % 3 ^ 48 = 2 ^ (n + 1062882) % 3 ^ 48 := by
        rw [hx, step_eq, ← Nat.mul_mod, ← pow_add]
      rw [show n + 1062882 * (j + 1) = (n + 1062882) + 1062882 * j by ring]
      exact check_sound k _ _ hnext h.2 j (by omega)

private def checkBlock (r q : ℕ) : Bool :=
  check 64 (powModAux 2 (3 ^ 48) 35 (r + 1062882 * q) 1 % 3 ^ 48)

private lemma block_sound {r q n : ℕ} (hr : r < 1062882) (hq : q ≤ 19939)
    (h : checkBlock r q = true) (hmod : n % 1062882 = r)
    (hlo : q ≤ n / 1062882) (hhi : n / 1062882 < q + 64) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  let b := r + 1062882 * q
  have hb : b < 2 ^ 35 := by dsimp [b]; norm_num; omega
  have hx := powModAux_eq 35 2 (3 ^ 48) b 1 hb
  rw [one_mul] at hx
  let j := n / 1062882 - q
  have hj : j < 64 := by dsimp [j]; omega
  have hn : b + 1062882 * j = n := by dsimp [b, j]; omega
  have hd := check_sound 64 _ b hx h j hj
  rwa [hn] at hd

private def checkRow (r : ℕ) : Bool :=
  checkBlock r 19683 && checkBlock r 19747 && checkBlock r 19811 && checkBlock r 19875

private lemma row_sound {n : ℕ} (hlo : 19683 ≤ n / 1062882)
    (hhi : n / 1062882 < 19939) (h : checkRow (n % 1062882) = true) :
    2 ∈ Nat.digits 3 (2 ^ n) := by
  have hr := Nat.mod_lt n (by decide : 0 < 1062882)
  simp only [checkRow, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  by_cases hq0 : n / 1062882 < 19747
  · exact block_sound hr (by decide) h0 rfl hlo hq0
  by_cases hq1 : n / 1062882 < 19811
  · exact block_sound hr (by decide) h1 rfl (by omega) hq1
  by_cases hq2 : n / 1062882 < 19875
  · exact block_sound hr (by decide) h2 rfl (by omega) hq2
  · exact block_sound hr (by decide) h3 rfl (by omega) hhi

private theorem block_0_0 : checkBlock 2 19683 = true := by
  decide +kernel

private theorem block_0_1 : checkBlock 2 19747 = true := by
  decide +kernel

private theorem block_0_2 : checkBlock 2 19811 = true := by
  decide +kernel

private theorem block_0_3 : checkBlock 2 19875 = true := by
  decide +kernel

private theorem row_0 : checkRow 2 = true := by
  simp only [checkRow, block_0_0, block_0_1, block_0_2, block_0_3, Bool.and_self]

private theorem block_1_0 : checkBlock 8 19683 = true := by
  decide +kernel

private theorem block_1_1 : checkBlock 8 19747 = true := by
  decide +kernel

private theorem block_1_2 : checkBlock 8 19811 = true := by
  decide +kernel

private theorem block_1_3 : checkBlock 8 19875 = true := by
  decide +kernel

private theorem row_1 : checkRow 8 = true := by
  simp only [checkRow, block_1_0, block_1_1, block_1_2, block_1_3, Bool.and_self]

private theorem block_2_0 : checkBlock 186 19683 = true := by
  decide +kernel

private theorem block_2_1 : checkBlock 186 19747 = true := by
  decide +kernel

private theorem block_2_2 : checkBlock 186 19811 = true := by
  decide +kernel

private theorem block_2_3 : checkBlock 186 19875 = true := by
  decide +kernel

private theorem row_2 : checkRow 186 = true := by
  simp only [checkRow, block_2_0, block_2_1, block_2_2, block_2_3, Bool.and_self]

private theorem block_3_0 : checkBlock 332 19683 = true := by
  decide +kernel

private theorem block_3_1 : checkBlock 332 19747 = true := by
  decide +kernel

private theorem block_3_2 : checkBlock 332 19811 = true := by
  decide +kernel

private theorem block_3_3 : checkBlock 332 19875 = true := by
  decide +kernel

private theorem row_3 : checkRow 332 = true := by
  simp only [checkRow, block_3_0, block_3_1, block_3_2, block_3_3, Bool.and_self]

private theorem block_4_0 : checkBlock 992 19683 = true := by
  decide +kernel

private theorem block_4_1 : checkBlock 992 19747 = true := by
  decide +kernel

private theorem block_4_2 : checkBlock 992 19811 = true := by
  decide +kernel

private theorem block_4_3 : checkBlock 992 19875 = true := by
  decide +kernel

private theorem row_4 : checkRow 992 = true := by
  simp only [checkRow, block_4_0, block_4_1, block_4_2, block_4_3, Bool.and_self]

private theorem block_5_0 : checkBlock 1260 19683 = true := by
  decide +kernel

private theorem block_5_1 : checkBlock 1260 19747 = true := by
  decide +kernel

private theorem block_5_2 : checkBlock 1260 19811 = true := by
  decide +kernel

private theorem block_5_3 : checkBlock 1260 19875 = true := by
  decide +kernel

private theorem row_5 : checkRow 1260 = true := by
  simp only [checkRow, block_5_0, block_5_1, block_5_2, block_5_3, Bool.and_self]

private theorem block_6_0 : checkBlock 1644 19683 = true := by
  decide +kernel

private theorem block_6_1 : checkBlock 1644 19747 = true := by
  decide +kernel

private theorem block_6_2 : checkBlock 1644 19811 = true := by
  decide +kernel

private theorem block_6_3 : checkBlock 1644 19875 = true := by
  decide +kernel

private theorem row_6 : checkRow 1644 = true := by
  simp only [checkRow, block_6_0, block_6_1, block_6_2, block_6_3, Bool.and_self]

private theorem block_7_0 : checkBlock 1878 19683 = true := by
  decide +kernel

private theorem block_7_1 : checkBlock 1878 19747 = true := by
  decide +kernel

private theorem block_7_2 : checkBlock 1878 19811 = true := by
  decide +kernel

private theorem block_7_3 : checkBlock 1878 19875 = true := by
  decide +kernel

private theorem row_7 : checkRow 1878 = true := by
  simp only [checkRow, block_7_0, block_7_1, block_7_2, block_7_3, Bool.and_self]

private theorem block_8_0 : checkBlock 2454 19683 = true := by
  decide +kernel

private theorem block_8_1 : checkBlock 2454 19747 = true := by
  decide +kernel

private theorem block_8_2 : checkBlock 2454 19811 = true := by
  decide +kernel

private theorem block_8_3 : checkBlock 2454 19875 = true := by
  decide +kernel

private theorem row_8 : checkRow 2454 = true := by
  simp only [checkRow, block_8_0, block_8_1, block_8_2, block_8_3, Bool.and_self]

private theorem block_9_0 : checkBlock 2456 19683 = true := by
  decide +kernel

private theorem block_9_1 : checkBlock 2456 19747 = true := by
  decide +kernel

private theorem block_9_2 : checkBlock 2456 19811 = true := by
  decide +kernel

private theorem block_9_3 : checkBlock 2456 19875 = true := by
  decide +kernel

private theorem row_9 : checkRow 2456 = true := by
  simp only [checkRow, block_9_0, block_9_1, block_9_2, block_9_3, Bool.and_self]

private theorem block_10_0 : checkBlock 3336 19683 = true := by
  decide +kernel

private theorem block_10_1 : checkBlock 3336 19747 = true := by
  decide +kernel

private theorem block_10_2 : checkBlock 3336 19811 = true := by
  decide +kernel

private theorem block_10_3 : checkBlock 3336 19875 = true := by
  decide +kernel

private theorem row_10 : checkRow 3336 = true := by
  simp only [checkRow, block_10_0, block_10_1, block_10_2, block_10_3, Bool.and_self]

private theorem block_11_0 : checkBlock 3464 19683 = true := by
  decide +kernel

private theorem block_11_1 : checkBlock 3464 19747 = true := by
  decide +kernel

private theorem block_11_2 : checkBlock 3464 19811 = true := by
  decide +kernel

private theorem block_11_3 : checkBlock 3464 19875 = true := by
  decide +kernel

private theorem row_11 : checkRow 3464 = true := by
  simp only [checkRow, block_11_0, block_11_1, block_11_2, block_11_3, Bool.and_self]

private theorem block_12_0 : checkBlock 3482 19683 = true := by
  decide +kernel

private theorem block_12_1 : checkBlock 3482 19747 = true := by
  decide +kernel

private theorem block_12_2 : checkBlock 3482 19811 = true := by
  decide +kernel

private theorem block_12_3 : checkBlock 3482 19875 = true := by
  decide +kernel

private theorem row_12 : checkRow 3482 = true := by
  simp only [checkRow, block_12_0, block_12_1, block_12_2, block_12_3, Bool.and_self]

private theorem block_13_0 : checkBlock 5246 19683 = true := by
  decide +kernel

private theorem block_13_1 : checkBlock 5246 19747 = true := by
  decide +kernel

private theorem block_13_2 : checkBlock 5246 19811 = true := by
  decide +kernel

private theorem block_13_3 : checkBlock 5246 19875 = true := by
  decide +kernel

private theorem row_13 : checkRow 5246 = true := by
  simp only [checkRow, block_13_0, block_13_1, block_13_2, block_13_3, Bool.and_self]

private theorem block_14_0 : checkBlock 6560 19683 = true := by
  decide +kernel

private theorem block_14_1 : checkBlock 6560 19747 = true := by
  decide +kernel

private theorem block_14_2 : checkBlock 6560 19811 = true := by
  decide +kernel

private theorem block_14_3 : checkBlock 6560 19875 = true := by
  decide +kernel

private theorem row_14 : checkRow 6560 = true := by
  simp only [checkRow, block_14_0, block_14_1, block_14_2, block_14_3, Bool.and_self]

private theorem block_15_0 : checkBlock 6830 19683 = true := by
  decide +kernel

private theorem block_15_1 : checkBlock 6830 19747 = true := by
  decide +kernel

private theorem block_15_2 : checkBlock 6830 19811 = true := by
  decide +kernel

private theorem block_15_3 : checkBlock 6830 19875 = true := by
  decide +kernel

private theorem row_15 : checkRow 6830 = true := by
  simp only [checkRow, block_15_0, block_15_1, block_15_2, block_15_3, Bool.and_self]

private theorem block_16_0 : checkBlock 6876 19683 = true := by
  decide +kernel

private theorem block_16_1 : checkBlock 6876 19747 = true := by
  decide +kernel

private theorem block_16_2 : checkBlock 6876 19811 = true := by
  decide +kernel

private theorem block_16_3 : checkBlock 6876 19875 = true := by
  decide +kernel

private theorem row_16 : checkRow 6876 = true := by
  simp only [checkRow, block_16_0, block_16_1, block_16_2, block_16_3, Bool.and_self]

private theorem block_17_0 : checkBlock 7362 19683 = true := by
  decide +kernel

private theorem block_17_1 : checkBlock 7362 19747 = true := by
  decide +kernel

private theorem block_17_2 : checkBlock 7362 19811 = true := by
  decide +kernel

private theorem block_17_3 : checkBlock 7362 19875 = true := by
  decide +kernel

private theorem row_17 : checkRow 7362 = true := by
  simp only [checkRow, block_17_0, block_17_1, block_17_2, block_17_3, Bool.and_self]

private theorem block_18_0 : checkBlock 7686 19683 = true := by
  decide +kernel

private theorem block_18_1 : checkBlock 7686 19747 = true := by
  decide +kernel

private theorem block_18_2 : checkBlock 7686 19811 = true := by
  decide +kernel

private theorem block_18_3 : checkBlock 7686 19875 = true := by
  decide +kernel

private theorem row_18 : checkRow 7686 = true := by
  simp only [checkRow, block_18_0, block_18_1, block_18_2, block_18_3, Bool.and_self]

private theorem block_19_0 : checkBlock 8034 19683 = true := by
  decide +kernel

private theorem block_19_1 : checkBlock 8034 19747 = true := by
  decide +kernel

private theorem block_19_2 : checkBlock 8034 19811 = true := by
  decide +kernel

private theorem block_19_3 : checkBlock 8034 19875 = true := by
  decide +kernel

private theorem row_19 : checkRow 8034 = true := by
  simp only [checkRow, block_19_0, block_19_1, block_19_2, block_19_3, Bool.and_self]

private theorem block_20_0 : checkBlock 8120 19683 = true := by
  decide +kernel

private theorem block_20_1 : checkBlock 8120 19747 = true := by
  decide +kernel

private theorem block_20_2 : checkBlock 8120 19811 = true := by
  decide +kernel

private theorem block_20_3 : checkBlock 8120 19875 = true := by
  decide +kernel

private theorem row_20 : checkRow 8120 = true := by
  simp only [checkRow, block_20_0, block_20_1, block_20_2, block_20_3, Bool.and_self]

private theorem block_21_0 : checkBlock 8664 19683 = true := by
  decide +kernel

private theorem block_21_1 : checkBlock 8664 19747 = true := by
  decide +kernel

private theorem block_21_2 : checkBlock 8664 19811 = true := by
  decide +kernel

private theorem block_21_3 : checkBlock 8664 19875 = true := by
  decide +kernel

private theorem row_21 : checkRow 8664 = true := by
  simp only [checkRow, block_21_0, block_21_1, block_21_2, block_21_3, Bool.and_self]

private theorem block_22_0 : checkBlock 8682 19683 = true := by
  decide +kernel

private theorem block_22_1 : checkBlock 8682 19747 = true := by
  decide +kernel

private theorem block_22_2 : checkBlock 8682 19811 = true := by
  decide +kernel

private theorem block_22_3 : checkBlock 8682 19875 = true := by
  decide +kernel

private theorem row_22 : checkRow 8682 = true := by
  simp only [checkRow, block_22_0, block_22_1, block_22_2, block_22_3, Bool.and_self]

private theorem block_23_0 : checkBlock 8966 19683 = true := by
  decide +kernel

private theorem block_23_1 : checkBlock 8966 19747 = true := by
  decide +kernel

private theorem block_23_2 : checkBlock 8966 19811 = true := by
  decide +kernel

private theorem block_23_3 : checkBlock 8966 19875 = true := by
  decide +kernel

private theorem row_23 : checkRow 8966 = true := by
  simp only [checkRow, block_23_0, block_23_1, block_23_2, block_23_3, Bool.and_self]

private theorem block_24_0 : checkBlock 39368 19683 = true := by
  decide +kernel

private theorem block_24_1 : checkBlock 39368 19747 = true := by
  decide +kernel

private theorem block_24_2 : checkBlock 39368 19811 = true := by
  decide +kernel

private theorem block_24_3 : checkBlock 39368 19875 = true := by
  decide +kernel

private theorem row_24 : checkRow 39368 = true := by
  simp only [checkRow, block_24_0, block_24_1, block_24_2, block_24_3, Bool.and_self]

private theorem block_25_0 : checkBlock 39390 19683 = true := by
  decide +kernel

private theorem block_25_1 : checkBlock 39390 19747 = true := by
  decide +kernel

private theorem block_25_2 : checkBlock 39390 19811 = true := by
  decide +kernel

private theorem block_25_3 : checkBlock 39390 19875 = true := by
  decide +kernel

private theorem row_25 : checkRow 39390 = true := by
  simp only [checkRow, block_25_0, block_25_1, block_25_2, block_25_3, Bool.and_self]

private theorem block_26_0 : checkBlock 39492 19683 = true := by
  decide +kernel

private theorem block_26_1 : checkBlock 39492 19747 = true := by
  decide +kernel

private theorem block_26_2 : checkBlock 39492 19811 = true := by
  decide +kernel

private theorem block_26_3 : checkBlock 39492 19875 = true := by
  decide +kernel

private theorem row_26 : checkRow 39492 = true := by
  simp only [checkRow, block_26_0, block_26_1, block_26_2, block_26_3, Bool.and_self]

private theorem block_27_0 : checkBlock 39606 19683 = true := by
  decide +kernel

private theorem block_27_1 : checkBlock 39606 19747 = true := by
  decide +kernel

private theorem block_27_2 : checkBlock 39606 19811 = true := by
  decide +kernel

private theorem block_27_3 : checkBlock 39606 19875 = true := by
  decide +kernel

private theorem row_27 : checkRow 39606 = true := by
  simp only [checkRow, block_27_0, block_27_1, block_27_2, block_27_3, Bool.and_self]

private theorem block_28_0 : checkBlock 40826 19683 = true := by
  decide +kernel

private theorem block_28_1 : checkBlock 40826 19747 = true := by
  decide +kernel

private theorem block_28_2 : checkBlock 40826 19811 = true := by
  decide +kernel

private theorem block_28_3 : checkBlock 40826 19875 = true := by
  decide +kernel

private theorem row_28 : checkRow 40826 = true := by
  simp only [checkRow, block_28_0, block_28_1, block_28_2, block_28_3, Bool.and_self]

private theorem block_29_0 : checkBlock 41042 19683 = true := by
  decide +kernel

private theorem block_29_1 : checkBlock 41042 19747 = true := by
  decide +kernel

private theorem block_29_2 : checkBlock 41042 19811 = true := by
  decide +kernel

private theorem block_29_3 : checkBlock 41042 19875 = true := by
  decide +kernel

private theorem row_29 : checkRow 41042 = true := by
  simp only [checkRow, block_29_0, block_29_1, block_29_2, block_29_3, Bool.and_self]

private theorem block_30_0 : checkBlock 41064 19683 = true := by
  decide +kernel

private theorem block_30_1 : checkBlock 41064 19747 = true := by
  decide +kernel

private theorem block_30_2 : checkBlock 41064 19811 = true := by
  decide +kernel

private theorem block_30_3 : checkBlock 41064 19875 = true := by
  decide +kernel

private theorem row_30 : checkRow 41064 = true := by
  simp only [checkRow, block_30_0, block_30_1, block_30_2, block_30_3, Bool.and_self]

private theorem block_31_0 : checkBlock 41066 19683 = true := by
  decide +kernel

private theorem block_31_1 : checkBlock 41066 19747 = true := by
  decide +kernel

private theorem block_31_2 : checkBlock 41066 19811 = true := by
  decide +kernel

private theorem block_31_3 : checkBlock 41066 19875 = true := by
  decide +kernel

private theorem row_31 : checkRow 41066 = true := by
  simp only [checkRow, block_31_0, block_31_1, block_31_2, block_31_3, Bool.and_self]

private theorem block_32_0 : checkBlock 41298 19683 = true := by
  decide +kernel

private theorem block_32_1 : checkBlock 41298 19747 = true := by
  decide +kernel

private theorem block_32_2 : checkBlock 41298 19811 = true := by
  decide +kernel

private theorem block_32_3 : checkBlock 41298 19875 = true := by
  decide +kernel

private theorem row_32 : checkRow 41298 = true := by
  simp only [checkRow, block_32_0, block_32_1, block_32_2, block_32_3, Bool.and_self]

private theorem block_33_0 : checkBlock 41372 19683 = true := by
  decide +kernel

private theorem block_33_1 : checkBlock 41372 19747 = true := by
  decide +kernel

private theorem block_33_2 : checkBlock 41372 19811 = true := by
  decide +kernel

private theorem block_33_3 : checkBlock 41372 19875 = true := by
  decide +kernel

private theorem row_33 : checkRow 41372 = true := by
  simp only [checkRow, block_33_0, block_33_1, block_33_2, block_33_3, Bool.and_self]

private theorem block_34_0 : checkBlock 41568 19683 = true := by
  decide +kernel

private theorem block_34_1 : checkBlock 41568 19747 = true := by
  decide +kernel

private theorem block_34_2 : checkBlock 41568 19811 = true := by
  decide +kernel

private theorem block_34_3 : checkBlock 41568 19875 = true := by
  decide +kernel

private theorem row_34 : checkRow 41568 = true := by
  simp only [checkRow, block_34_0, block_34_1, block_34_2, block_34_3, Bool.and_self]

private theorem block_35_0 : checkBlock 42270 19683 = true := by
  decide +kernel

private theorem block_35_1 : checkBlock 42270 19747 = true := by
  decide +kernel

private theorem block_35_2 : checkBlock 42270 19811 = true := by
  decide +kernel

private theorem block_35_3 : checkBlock 42270 19875 = true := by
  decide +kernel

private theorem row_35 : checkRow 42270 = true := by
  simp only [checkRow, block_35_0, block_35_1, block_35_2, block_35_3, Bool.and_self]

private theorem block_36_0 : checkBlock 42302 19683 = true := by
  decide +kernel

private theorem block_36_1 : checkBlock 42302 19747 = true := by
  decide +kernel

private theorem block_36_2 : checkBlock 42302 19811 = true := by
  decide +kernel

private theorem block_36_3 : checkBlock 42302 19875 = true := by
  decide +kernel

private theorem row_36 : checkRow 42302 = true := by
  simp only [checkRow, block_36_0, block_36_1, block_36_2, block_36_3, Bool.and_self]

private theorem block_37_0 : checkBlock 42614 19683 = true := by
  decide +kernel

private theorem block_37_1 : checkBlock 42614 19747 = true := by
  decide +kernel

private theorem block_37_2 : checkBlock 42614 19811 = true := by
  decide +kernel

private theorem block_37_3 : checkBlock 42614 19875 = true := by
  decide +kernel

private theorem row_37 : checkRow 42614 = true := by
  simp only [checkRow, block_37_0, block_37_1, block_37_2, block_37_3, Bool.and_self]

private theorem block_38_0 : checkBlock 43112 19683 = true := by
  decide +kernel

private theorem block_38_1 : checkBlock 43112 19747 = true := by
  decide +kernel

private theorem block_38_2 : checkBlock 43112 19811 = true := by
  decide +kernel

private theorem block_38_3 : checkBlock 43112 19875 = true := by
  decide +kernel

private theorem row_38 : checkRow 43112 = true := by
  simp only [checkRow, block_38_0, block_38_1, block_38_2, block_38_3, Bool.and_self]

private theorem block_39_0 : checkBlock 43404 19683 = true := by
  decide +kernel

private theorem block_39_1 : checkBlock 43404 19747 = true := by
  decide +kernel

private theorem block_39_2 : checkBlock 43404 19811 = true := by
  decide +kernel

private theorem block_39_3 : checkBlock 43404 19875 = true := by
  decide +kernel

private theorem row_39 : checkRow 43404 = true := by
  simp only [checkRow, block_39_0, block_39_1, block_39_2, block_39_3, Bool.and_self]

private theorem block_40_0 : checkBlock 43904 19683 = true := by
  decide +kernel

private theorem block_40_1 : checkBlock 43904 19747 = true := by
  decide +kernel

private theorem block_40_2 : checkBlock 43904 19811 = true := by
  decide +kernel

private theorem block_40_3 : checkBlock 43904 19875 = true := by
  decide +kernel

private theorem row_40 : checkRow 43904 = true := by
  simp only [checkRow, block_40_0, block_40_1, block_40_2, block_40_3, Bool.and_self]

private theorem block_41_0 : checkBlock 44732 19683 = true := by
  decide +kernel

private theorem block_41_1 : checkBlock 44732 19747 = true := by
  decide +kernel

private theorem block_41_2 : checkBlock 44732 19811 = true := by
  decide +kernel

private theorem block_41_3 : checkBlock 44732 19875 = true := by
  decide +kernel

private theorem row_41 : checkRow 44732 = true := by
  simp only [checkRow, block_41_0, block_41_1, block_41_2, block_41_3, Bool.and_self]

private theorem block_42_0 : checkBlock 44930 19683 = true := by
  decide +kernel

private theorem block_42_1 : checkBlock 44930 19747 = true := by
  decide +kernel

private theorem block_42_2 : checkBlock 44930 19811 = true := by
  decide +kernel

private theorem block_42_3 : checkBlock 44930 19875 = true := by
  decide +kernel

private theorem row_42 : checkRow 44930 = true := by
  simp only [checkRow, block_42_0, block_42_1, block_42_2, block_42_3, Bool.and_self]

private theorem block_43_0 : checkBlock 45810 19683 = true := by
  decide +kernel

private theorem block_43_1 : checkBlock 45810 19747 = true := by
  decide +kernel

private theorem block_43_2 : checkBlock 45810 19811 = true := by
  decide +kernel

private theorem block_43_3 : checkBlock 45810 19875 = true := by
  decide +kernel

private theorem row_43 : checkRow 45810 = true := by
  simp only [checkRow, block_43_0, block_43_1, block_43_2, block_43_3, Bool.and_self]

private theorem block_44_0 : checkBlock 45926 19683 = true := by
  decide +kernel

private theorem block_44_1 : checkBlock 45926 19747 = true := by
  decide +kernel

private theorem block_44_2 : checkBlock 45926 19811 = true := by
  decide +kernel

private theorem block_44_3 : checkBlock 45926 19875 = true := by
  decide +kernel

private theorem row_44 : checkRow 45926 = true := by
  simp only [checkRow, block_44_0, block_44_1, block_44_2, block_44_3, Bool.and_self]

private theorem block_45_0 : checkBlock 46070 19683 = true := by
  decide +kernel

private theorem block_45_1 : checkBlock 46070 19747 = true := by
  decide +kernel

private theorem block_45_2 : checkBlock 46070 19811 = true := by
  decide +kernel

private theorem block_45_3 : checkBlock 46070 19875 = true := by
  decide +kernel

private theorem row_45 : checkRow 46070 = true := by
  simp only [checkRow, block_45_0, block_45_1, block_45_2, block_45_3, Bool.and_self]

private theorem block_46_0 : checkBlock 46086 19683 = true := by
  decide +kernel

private theorem block_46_1 : checkBlock 46086 19747 = true := by
  decide +kernel

private theorem block_46_2 : checkBlock 46086 19811 = true := by
  decide +kernel

private theorem block_46_3 : checkBlock 46086 19875 = true := by
  decide +kernel

private theorem row_46 : checkRow 46086 = true := by
  simp only [checkRow, block_46_0, block_46_1, block_46_2, block_46_3, Bool.and_self]

private theorem block_47_0 : checkBlock 46190 19683 = true := by
  decide +kernel

private theorem block_47_1 : checkBlock 46190 19747 = true := by
  decide +kernel

private theorem block_47_2 : checkBlock 46190 19811 = true := by
  decide +kernel

private theorem block_47_3 : checkBlock 46190 19875 = true := by
  decide +kernel

private theorem row_47 : checkRow 46190 = true := by
  simp only [checkRow, block_47_0, block_47_1, block_47_2, block_47_3, Bool.and_self]

private theorem block_48_0 : checkBlock 46196 19683 = true := by
  decide +kernel

private theorem block_48_1 : checkBlock 46196 19747 = true := by
  decide +kernel

private theorem block_48_2 : checkBlock 46196 19811 = true := by
  decide +kernel

private theorem block_48_3 : checkBlock 46196 19875 = true := by
  decide +kernel

private theorem row_48 : checkRow 46196 = true := by
  simp only [checkRow, block_48_0, block_48_1, block_48_2, block_48_3, Bool.and_self]

private theorem block_49_0 : checkBlock 46712 19683 = true := by
  decide +kernel

private theorem block_49_1 : checkBlock 46712 19747 = true := by
  decide +kernel

private theorem block_49_2 : checkBlock 46712 19811 = true := by
  decide +kernel

private theorem block_49_3 : checkBlock 46712 19875 = true := by
  decide +kernel

private theorem row_49 : checkRow 46712 = true := by
  simp only [checkRow, block_49_0, block_49_1, block_49_2, block_49_3, Bool.and_self]

private theorem block_50_0 : checkBlock 47430 19683 = true := by
  decide +kernel

private theorem block_50_1 : checkBlock 47430 19747 = true := by
  decide +kernel

private theorem block_50_2 : checkBlock 47430 19811 = true := by
  decide +kernel

private theorem block_50_3 : checkBlock 47430 19875 = true := by
  decide +kernel

private theorem row_50 : checkRow 47430 = true := by
  simp only [checkRow, block_50_0, block_50_1, block_50_2, block_50_3, Bool.and_self]

private theorem block_51_0 : checkBlock 47886 19683 = true := by
  decide +kernel

private theorem block_51_1 : checkBlock 47886 19747 = true := by
  decide +kernel

private theorem block_51_2 : checkBlock 47886 19811 = true := by
  decide +kernel

private theorem block_51_3 : checkBlock 47886 19875 = true := by
  decide +kernel

private theorem row_51 : checkRow 47886 = true := by
  simp only [checkRow, block_51_0, block_51_1, block_51_2, block_51_3, Bool.and_self]

private theorem block_52_0 : checkBlock 78756 19683 = true := by
  decide +kernel

private theorem block_52_1 : checkBlock 78756 19747 = true := by
  decide +kernel

private theorem block_52_2 : checkBlock 78756 19811 = true := by
  decide +kernel

private theorem block_52_3 : checkBlock 78756 19875 = true := by
  decide +kernel

private theorem row_52 : checkRow 78756 = true := by
  simp only [checkRow, block_52_0, block_52_1, block_52_2, block_52_3, Bool.and_self]

private theorem block_53_0 : checkBlock 78758 19683 = true := by
  decide +kernel

private theorem block_53_1 : checkBlock 78758 19747 = true := by
  decide +kernel

private theorem block_53_2 : checkBlock 78758 19811 = true := by
  decide +kernel

private theorem block_53_3 : checkBlock 78758 19875 = true := by
  decide +kernel

private theorem row_53 : checkRow 78758 = true := by
  simp only [checkRow, block_53_0, block_53_1, block_53_2, block_53_3, Bool.and_self]

private theorem block_54_0 : checkBlock 78804 19683 = true := by
  decide +kernel

private theorem block_54_1 : checkBlock 78804 19747 = true := by
  decide +kernel

private theorem block_54_2 : checkBlock 78804 19811 = true := by
  decide +kernel

private theorem block_54_3 : checkBlock 78804 19875 = true := by
  decide +kernel

private theorem row_54 : checkRow 78804 = true := by
  simp only [checkRow, block_54_0, block_54_1, block_54_2, block_54_3, Bool.and_self]

private theorem block_55_0 : checkBlock 78972 19683 = true := by
  decide +kernel

private theorem block_55_1 : checkBlock 78972 19747 = true := by
  decide +kernel

private theorem block_55_2 : checkBlock 78972 19811 = true := by
  decide +kernel

private theorem block_55_3 : checkBlock 78972 19875 = true := by
  decide +kernel

private theorem row_55 : checkRow 78972 = true := by
  simp only [checkRow, block_55_0, block_55_1, block_55_2, block_55_3, Bool.and_self]

private theorem block_56_0 : checkBlock 78974 19683 = true := by
  decide +kernel

private theorem block_56_1 : checkBlock 78974 19747 = true := by
  decide +kernel

private theorem block_56_2 : checkBlock 78974 19811 = true := by
  decide +kernel

private theorem block_56_3 : checkBlock 78974 19875 = true := by
  decide +kernel

private theorem row_56 : checkRow 78974 = true := by
  simp only [checkRow, block_56_0, block_56_1, block_56_2, block_56_3, Bool.and_self]

private theorem block_57_0 : checkBlock 79506 19683 = true := by
  decide +kernel

private theorem block_57_1 : checkBlock 79506 19747 = true := by
  decide +kernel

private theorem block_57_2 : checkBlock 79506 19811 = true := by
  decide +kernel

private theorem block_57_3 : checkBlock 79506 19875 = true := by
  decide +kernel

private theorem row_57 : checkRow 79506 = true := by
  simp only [checkRow, block_57_0, block_57_1, block_57_2, block_57_3, Bool.and_self]

private theorem block_58_0 : checkBlock 79724 19683 = true := by
  decide +kernel

private theorem block_58_1 : checkBlock 79724 19747 = true := by
  decide +kernel

private theorem block_58_2 : checkBlock 79724 19811 = true := by
  decide +kernel

private theorem block_58_3 : checkBlock 79724 19875 = true := by
  decide +kernel

private theorem row_58 : checkRow 79724 = true := by
  simp only [checkRow, block_58_0, block_58_1, block_58_2, block_58_3, Bool.and_self]

private theorem block_59_0 : checkBlock 79776 19683 = true := by
  decide +kernel

private theorem block_59_1 : checkBlock 79776 19747 = true := by
  decide +kernel

private theorem block_59_2 : checkBlock 79776 19811 = true := by
  decide +kernel

private theorem block_59_3 : checkBlock 79776 19875 = true := by
  decide +kernel

private theorem row_59 : checkRow 79776 = true := by
  simp only [checkRow, block_59_0, block_59_1, block_59_2, block_59_3, Bool.and_self]

private theorem block_60_0 : checkBlock 79778 19683 = true := by
  decide +kernel

private theorem block_60_1 : checkBlock 79778 19747 = true := by
  decide +kernel

private theorem block_60_2 : checkBlock 79778 19811 = true := by
  decide +kernel

private theorem block_60_3 : checkBlock 79778 19875 = true := by
  decide +kernel

private theorem row_60 : checkRow 79778 = true := by
  simp only [checkRow, block_60_0, block_60_1, block_60_2, block_60_3, Bool.and_self]

private theorem block_61_0 : checkBlock 79922 19683 = true := by
  decide +kernel

private theorem block_61_1 : checkBlock 79922 19747 = true := by
  decide +kernel

private theorem block_61_2 : checkBlock 79922 19811 = true := by
  decide +kernel

private theorem block_61_3 : checkBlock 79922 19875 = true := by
  decide +kernel

private theorem row_61 : checkRow 79922 = true := by
  simp only [checkRow, block_61_0, block_61_1, block_61_2, block_61_3, Bool.and_self]

private theorem block_62_0 : checkBlock 80192 19683 = true := by
  decide +kernel

private theorem block_62_1 : checkBlock 80192 19747 = true := by
  decide +kernel

private theorem block_62_2 : checkBlock 80192 19811 = true := by
  decide +kernel

private theorem block_62_3 : checkBlock 80192 19875 = true := by
  decide +kernel

private theorem row_62 : checkRow 80192 = true := by
  simp only [checkRow, block_62_0, block_62_1, block_62_2, block_62_3, Bool.and_self]

private theorem block_63_0 : checkBlock 80214 19683 = true := by
  decide +kernel

private theorem block_63_1 : checkBlock 80214 19747 = true := by
  decide +kernel

private theorem block_63_2 : checkBlock 80214 19811 = true := by
  decide +kernel

private theorem block_63_3 : checkBlock 80214 19875 = true := by
  decide +kernel

private theorem row_63 : checkRow 80214 = true := by
  simp only [checkRow, block_63_0, block_63_1, block_63_2, block_63_3, Bool.and_self]

private theorem block_64_0 : checkBlock 80376 19683 = true := by
  decide +kernel

private theorem block_64_1 : checkBlock 80376 19747 = true := by
  decide +kernel

private theorem block_64_2 : checkBlock 80376 19811 = true := by
  decide +kernel

private theorem block_64_3 : checkBlock 80376 19875 = true := by
  decide +kernel

private theorem row_64 : checkRow 80376 = true := by
  simp only [checkRow, block_64_0, block_64_1, block_64_2, block_64_3, Bool.and_self]

private theorem block_65_0 : checkBlock 80378 19683 = true := by
  decide +kernel

private theorem block_65_1 : checkBlock 80378 19747 = true := by
  decide +kernel

private theorem block_65_2 : checkBlock 80378 19811 = true := by
  decide +kernel

private theorem block_65_3 : checkBlock 80378 19875 = true := by
  decide +kernel

private theorem row_65 : checkRow 80378 = true := by
  simp only [checkRow, block_65_0, block_65_1, block_65_2, block_65_3, Bool.and_self]

private theorem block_66_0 : checkBlock 80432 19683 = true := by
  decide +kernel

private theorem block_66_1 : checkBlock 80432 19747 = true := by
  decide +kernel

private theorem block_66_2 : checkBlock 80432 19811 = true := by
  decide +kernel

private theorem block_66_3 : checkBlock 80432 19875 = true := by
  decide +kernel

private theorem row_66 : checkRow 80432 = true := by
  simp only [checkRow, block_66_0, block_66_1, block_66_2, block_66_3, Bool.and_self]

private theorem block_67_0 : checkBlock 80576 19683 = true := by
  decide +kernel

private theorem block_67_1 : checkBlock 80576 19747 = true := by
  decide +kernel

private theorem block_67_2 : checkBlock 80576 19811 = true := by
  decide +kernel

private theorem block_67_3 : checkBlock 80576 19875 = true := by
  decide +kernel

private theorem row_67 : checkRow 80576 = true := by
  simp only [checkRow, block_67_0, block_67_1, block_67_2, block_67_3, Bool.and_self]

private theorem block_68_0 : checkBlock 80664 19683 = true := by
  decide +kernel

private theorem block_68_1 : checkBlock 80664 19747 = true := by
  decide +kernel

private theorem block_68_2 : checkBlock 80664 19811 = true := by
  decide +kernel

private theorem block_68_3 : checkBlock 80664 19875 = true := by
  decide +kernel

private theorem row_68 : checkRow 80664 = true := by
  simp only [checkRow, block_68_0, block_68_1, block_68_2, block_68_3, Bool.and_self]

private theorem block_69_0 : checkBlock 80934 19683 = true := by
  decide +kernel

private theorem block_69_1 : checkBlock 80934 19747 = true := by
  decide +kernel

private theorem block_69_2 : checkBlock 80934 19811 = true := by
  decide +kernel

private theorem block_69_3 : checkBlock 80934 19875 = true := by
  decide +kernel

private theorem row_69 : checkRow 80934 = true := by
  simp only [checkRow, block_69_0, block_69_1, block_69_2, block_69_3, Bool.and_self]

private theorem block_70_0 : checkBlock 81312 19683 = true := by
  decide +kernel

private theorem block_70_1 : checkBlock 81312 19747 = true := by
  decide +kernel

private theorem block_70_2 : checkBlock 81312 19811 = true := by
  decide +kernel

private theorem block_70_3 : checkBlock 81312 19875 = true := by
  decide +kernel

private theorem row_70 : checkRow 81312 = true := by
  simp only [checkRow, block_70_0, block_70_1, block_70_2, block_70_3, Bool.and_self]

private theorem block_71_0 : checkBlock 81636 19683 = true := by
  decide +kernel

private theorem block_71_1 : checkBlock 81636 19747 = true := by
  decide +kernel

private theorem block_71_2 : checkBlock 81636 19811 = true := by
  decide +kernel

private theorem block_71_3 : checkBlock 81636 19875 = true := by
  decide +kernel

private theorem row_71 : checkRow 81636 = true := by
  simp only [checkRow, block_71_0, block_71_1, block_71_2, block_71_3, Bool.and_self]

private theorem block_72_0 : checkBlock 82298 19683 = true := by
  decide +kernel

private theorem block_72_1 : checkBlock 82298 19747 = true := by
  decide +kernel

private theorem block_72_2 : checkBlock 82298 19811 = true := by
  decide +kernel

private theorem block_72_3 : checkBlock 82298 19875 = true := by
  decide +kernel

private theorem row_72 : checkRow 82298 = true := by
  simp only [checkRow, block_72_0, block_72_1, block_72_2, block_72_3, Bool.and_self]

private theorem block_73_0 : checkBlock 82478 19683 = true := by
  decide +kernel

private theorem block_73_1 : checkBlock 82478 19747 = true := by
  decide +kernel

private theorem block_73_2 : checkBlock 82478 19811 = true := by
  decide +kernel

private theorem block_73_3 : checkBlock 82478 19875 = true := by
  decide +kernel

private theorem row_73 : checkRow 82478 = true := by
  simp only [checkRow, block_73_0, block_73_1, block_73_2, block_73_3, Bool.and_self]

private theorem block_74_0 : checkBlock 82808 19683 = true := by
  decide +kernel

private theorem block_74_1 : checkBlock 82808 19747 = true := by
  decide +kernel

private theorem block_74_2 : checkBlock 82808 19811 = true := by
  decide +kernel

private theorem block_74_3 : checkBlock 82808 19875 = true := by
  decide +kernel

private theorem row_74 : checkRow 82808 = true := by
  simp only [checkRow, block_74_0, block_74_1, block_74_2, block_74_3, Bool.and_self]

private theorem block_75_0 : checkBlock 83270 19683 = true := by
  decide +kernel

private theorem block_75_1 : checkBlock 83270 19747 = true := by
  decide +kernel

private theorem block_75_2 : checkBlock 83270 19811 = true := by
  decide +kernel

private theorem block_75_3 : checkBlock 83270 19875 = true := by
  decide +kernel

private theorem row_75 : checkRow 83270 = true := by
  simp only [checkRow, block_75_0, block_75_1, block_75_2, block_75_3, Bool.and_self]

private theorem block_76_0 : checkBlock 83978 19683 = true := by
  decide +kernel

private theorem block_76_1 : checkBlock 83978 19747 = true := by
  decide +kernel

private theorem block_76_2 : checkBlock 83978 19811 = true := by
  decide +kernel

private theorem block_76_3 : checkBlock 83978 19875 = true := by
  decide +kernel

private theorem row_76 : checkRow 83978 = true := by
  simp only [checkRow, block_76_0, block_76_1, block_76_2, block_76_3, Bool.and_self]

private theorem block_77_0 : checkBlock 83988 19683 = true := by
  decide +kernel

private theorem block_77_1 : checkBlock 83988 19747 = true := by
  decide +kernel

private theorem block_77_2 : checkBlock 83988 19811 = true := by
  decide +kernel

private theorem block_77_3 : checkBlock 83988 19875 = true := by
  decide +kernel

private theorem row_77 : checkRow 83988 = true := by
  simp only [checkRow, block_77_0, block_77_1, block_77_2, block_77_3, Bool.and_self]

private theorem block_78_0 : checkBlock 84620 19683 = true := by
  decide +kernel

private theorem block_78_1 : checkBlock 84620 19747 = true := by
  decide +kernel

private theorem block_78_2 : checkBlock 84620 19811 = true := by
  decide +kernel

private theorem block_78_3 : checkBlock 84620 19875 = true := by
  decide +kernel

private theorem row_78 : checkRow 84620 = true := by
  simp only [checkRow, block_78_0, block_78_1, block_78_2, block_78_3, Bool.and_self]

private theorem block_79_0 : checkBlock 85038 19683 = true := by
  decide +kernel

private theorem block_79_1 : checkBlock 85038 19747 = true := by
  decide +kernel

private theorem block_79_2 : checkBlock 85038 19811 = true := by
  decide +kernel

private theorem block_79_3 : checkBlock 85038 19875 = true := by
  decide +kernel

private theorem row_79 : checkRow 85038 = true := by
  simp only [checkRow, block_79_0, block_79_1, block_79_2, block_79_3, Bool.and_self]

private theorem block_80_0 : checkBlock 85058 19683 = true := by
  decide +kernel

private theorem block_80_1 : checkBlock 85058 19747 = true := by
  decide +kernel

private theorem block_80_2 : checkBlock 85058 19811 = true := by
  decide +kernel

private theorem block_80_3 : checkBlock 85058 19875 = true := by
  decide +kernel

private theorem row_80 : checkRow 85058 = true := by
  simp only [checkRow, block_80_0, block_80_1, block_80_2, block_80_3, Bool.and_self]

private theorem block_81_0 : checkBlock 85236 19683 = true := by
  decide +kernel

private theorem block_81_1 : checkBlock 85236 19747 = true := by
  decide +kernel

private theorem block_81_2 : checkBlock 85236 19811 = true := by
  decide +kernel

private theorem block_81_3 : checkBlock 85236 19875 = true := by
  decide +kernel

private theorem row_81 : checkRow 85236 = true := by
  simp only [checkRow, block_81_0, block_81_1, block_81_2, block_81_3, Bool.and_self]

private theorem block_82_0 : checkBlock 85308 19683 = true := by
  decide +kernel

private theorem block_82_1 : checkBlock 85308 19747 = true := by
  decide +kernel

private theorem block_82_2 : checkBlock 85308 19811 = true := by
  decide +kernel

private theorem block_82_3 : checkBlock 85308 19875 = true := by
  decide +kernel

private theorem row_82 : checkRow 85308 = true := by
  simp only [checkRow, block_82_0, block_82_1, block_82_2, block_82_3, Bool.and_self]

private theorem block_83_0 : checkBlock 85556 19683 = true := by
  decide +kernel

private theorem block_83_1 : checkBlock 85556 19747 = true := by
  decide +kernel

private theorem block_83_2 : checkBlock 85556 19811 = true := by
  decide +kernel

private theorem block_83_3 : checkBlock 85556 19875 = true := by
  decide +kernel

private theorem row_83 : checkRow 85556 = true := by
  simp only [checkRow, block_83_0, block_83_1, block_83_2, block_83_3, Bool.and_self]

private theorem block_84_0 : checkBlock 85608 19683 = true := by
  decide +kernel

private theorem block_84_1 : checkBlock 85608 19747 = true := by
  decide +kernel

private theorem block_84_2 : checkBlock 85608 19811 = true := by
  decide +kernel

private theorem block_84_3 : checkBlock 85608 19875 = true := by
  decide +kernel

private theorem row_84 : checkRow 85608 = true := by
  simp only [checkRow, block_84_0, block_84_1, block_84_2, block_84_3, Bool.and_self]

private theorem block_85_0 : checkBlock 85824 19683 = true := by
  decide +kernel

private theorem block_85_1 : checkBlock 85824 19747 = true := by
  decide +kernel

private theorem block_85_2 : checkBlock 85824 19811 = true := by
  decide +kernel

private theorem block_85_3 : checkBlock 85824 19875 = true := by
  decide +kernel

private theorem row_85 : checkRow 85824 = true := by
  simp only [checkRow, block_85_0, block_85_1, block_85_2, block_85_3, Bool.and_self]

private theorem block_86_0 : checkBlock 85868 19683 = true := by
  decide +kernel

private theorem block_86_1 : checkBlock 85868 19747 = true := by
  decide +kernel

private theorem block_86_2 : checkBlock 85868 19811 = true := by
  decide +kernel

private theorem block_86_3 : checkBlock 85868 19875 = true := by
  decide +kernel

private theorem row_86 : checkRow 85868 = true := by
  simp only [checkRow, block_86_0, block_86_1, block_86_2, block_86_3, Bool.and_self]

private theorem block_87_0 : checkBlock 86102 19683 = true := by
  decide +kernel

private theorem block_87_1 : checkBlock 86102 19747 = true := by
  decide +kernel

private theorem block_87_2 : checkBlock 86102 19811 = true := by
  decide +kernel

private theorem block_87_3 : checkBlock 86102 19875 = true := by
  decide +kernel

private theorem row_87 : checkRow 86102 = true := by
  simp only [checkRow, block_87_0, block_87_1, block_87_2, block_87_3, Bool.and_self]

private theorem block_88_0 : checkBlock 86418 19683 = true := by
  decide +kernel

private theorem block_88_1 : checkBlock 86418 19747 = true := by
  decide +kernel

private theorem block_88_2 : checkBlock 86418 19811 = true := by
  decide +kernel

private theorem block_88_3 : checkBlock 86418 19875 = true := by
  decide +kernel

private theorem row_88 : checkRow 86418 = true := by
  simp only [checkRow, block_88_0, block_88_1, block_88_2, block_88_3, Bool.and_self]

private theorem block_89_0 : checkBlock 86420 19683 = true := by
  decide +kernel

private theorem block_89_1 : checkBlock 86420 19747 = true := by
  decide +kernel

private theorem block_89_2 : checkBlock 86420 19811 = true := by
  decide +kernel

private theorem block_89_3 : checkBlock 86420 19875 = true := by
  decide +kernel

private theorem row_89 : checkRow 86420 = true := by
  simp only [checkRow, block_89_0, block_89_1, block_89_2, block_89_3, Bool.and_self]

private theorem block_90_0 : checkBlock 86910 19683 = true := by
  decide +kernel

private theorem block_90_1 : checkBlock 86910 19747 = true := by
  decide +kernel

private theorem block_90_2 : checkBlock 86910 19811 = true := by
  decide +kernel

private theorem block_90_3 : checkBlock 86910 19875 = true := by
  decide +kernel

private theorem row_90 : checkRow 86910 = true := by
  simp only [checkRow, block_90_0, block_90_1, block_90_2, block_90_3, Bool.and_self]

private theorem block_91_0 : checkBlock 87414 19683 = true := by
  decide +kernel

private theorem block_91_1 : checkBlock 87414 19747 = true := by
  decide +kernel

private theorem block_91_2 : checkBlock 87414 19811 = true := by
  decide +kernel

private theorem block_91_3 : checkBlock 87414 19875 = true := by
  decide +kernel

private theorem row_91 : checkRow 87414 = true := by
  simp only [checkRow, block_91_0, block_91_1, block_91_2, block_91_3, Bool.and_self]

private theorem block_92_0 : checkBlock 87866 19683 = true := by
  decide +kernel

private theorem block_92_1 : checkBlock 87866 19747 = true := by
  decide +kernel

private theorem block_92_2 : checkBlock 87866 19811 = true := by
  decide +kernel

private theorem block_92_3 : checkBlock 87866 19875 = true := by
  decide +kernel

private theorem row_92 : checkRow 87866 = true := by
  simp only [checkRow, block_92_0, block_92_1, block_92_2, block_92_3, Bool.and_self]

private theorem block_93_0 : checkBlock 118100 19683 = true := by
  decide +kernel

private theorem block_93_1 : checkBlock 118100 19747 = true := by
  decide +kernel

private theorem block_93_2 : checkBlock 118100 19811 = true := by
  decide +kernel

private theorem block_93_3 : checkBlock 118100 19875 = true := by
  decide +kernel

private theorem row_93 : checkRow 118100 = true := by
  simp only [checkRow, block_93_0, block_93_1, block_93_2, block_93_3, Bool.and_self]

private theorem block_94_0 : checkBlock 118106 19683 = true := by
  decide +kernel

private theorem block_94_1 : checkBlock 118106 19747 = true := by
  decide +kernel

private theorem block_94_2 : checkBlock 118106 19811 = true := by
  decide +kernel

private theorem block_94_3 : checkBlock 118106 19875 = true := by
  decide +kernel

private theorem row_94 : checkRow 118106 = true := by
  simp only [checkRow, block_94_0, block_94_1, block_94_2, block_94_3, Bool.and_self]

private theorem block_95_0 : checkBlock 118430 19683 = true := by
  decide +kernel

private theorem block_95_1 : checkBlock 118430 19747 = true := by
  decide +kernel

private theorem block_95_2 : checkBlock 118430 19811 = true := by
  decide +kernel

private theorem block_95_3 : checkBlock 118430 19875 = true := by
  decide +kernel

private theorem row_95 : checkRow 118430 = true := by
  simp only [checkRow, block_95_0, block_95_1, block_95_2, block_95_3, Bool.and_self]

private theorem block_96_0 : checkBlock 118572 19683 = true := by
  decide +kernel

private theorem block_96_1 : checkBlock 118572 19747 = true := by
  decide +kernel

private theorem block_96_2 : checkBlock 118572 19811 = true := by
  decide +kernel

private theorem block_96_3 : checkBlock 118572 19875 = true := by
  decide +kernel

private theorem row_96 : checkRow 118572 = true := by
  simp only [checkRow, block_96_0, block_96_1, block_96_2, block_96_3, Bool.and_self]

private theorem block_97_0 : checkBlock 118826 19683 = true := by
  decide +kernel

private theorem block_97_1 : checkBlock 118826 19747 = true := by
  decide +kernel

private theorem block_97_2 : checkBlock 118826 19811 = true := by
  decide +kernel

private theorem block_97_3 : checkBlock 118826 19875 = true := by
  decide +kernel

private theorem row_97 : checkRow 118826 = true := by
  simp only [checkRow, block_97_0, block_97_1, block_97_2, block_97_3, Bool.and_self]

private theorem block_98_0 : checkBlock 119090 19683 = true := by
  decide +kernel

private theorem block_98_1 : checkBlock 119090 19747 = true := by
  decide +kernel

private theorem block_98_2 : checkBlock 119090 19811 = true := by
  decide +kernel

private theorem block_98_3 : checkBlock 119090 19875 = true := by
  decide +kernel

private theorem row_98 : checkRow 119090 = true := by
  simp only [checkRow, block_98_0, block_98_1, block_98_2, block_98_3, Bool.and_self]

private theorem block_99_0 : checkBlock 119144 19683 = true := by
  decide +kernel

private theorem block_99_1 : checkBlock 119144 19747 = true := by
  decide +kernel

private theorem block_99_2 : checkBlock 119144 19811 = true := by
  decide +kernel

private theorem block_99_3 : checkBlock 119144 19875 = true := by
  decide +kernel

private theorem row_99 : checkRow 119144 = true := by
  simp only [checkRow, block_99_0, block_99_1, block_99_2, block_99_3, Bool.and_self]

private theorem block_100_0 : checkBlock 119358 19683 = true := by
  decide +kernel

private theorem block_100_1 : checkBlock 119358 19747 = true := by
  decide +kernel

private theorem block_100_2 : checkBlock 119358 19811 = true := by
  decide +kernel

private theorem block_100_3 : checkBlock 119358 19875 = true := by
  decide +kernel

private theorem row_100 : checkRow 119358 = true := by
  simp only [checkRow, block_100_0, block_100_1, block_100_2, block_100_3, Bool.and_self]

private theorem block_101_0 : checkBlock 119576 19683 = true := by
  decide +kernel

private theorem block_101_1 : checkBlock 119576 19747 = true := by
  decide +kernel

private theorem block_101_2 : checkBlock 119576 19811 = true := by
  decide +kernel

private theorem block_101_3 : checkBlock 119576 19875 = true := by
  decide +kernel

private theorem row_101 : checkRow 119576 = true := by
  simp only [checkRow, block_101_0, block_101_1, block_101_2, block_101_3, Bool.and_self]

private theorem block_102_0 : checkBlock 120282 19683 = true := by
  decide +kernel

private theorem block_102_1 : checkBlock 120282 19747 = true := by
  decide +kernel

private theorem block_102_2 : checkBlock 120282 19811 = true := by
  decide +kernel

private theorem block_102_3 : checkBlock 120282 19875 = true := by
  decide +kernel

private theorem row_102 : checkRow 120282 = true := by
  simp only [checkRow, block_102_0, block_102_1, block_102_2, block_102_3, Bool.and_self]

private theorem block_103_0 : checkBlock 120548 19683 = true := by
  decide +kernel

private theorem block_103_1 : checkBlock 120548 19747 = true := by
  decide +kernel

private theorem block_103_2 : checkBlock 120548 19811 = true := by
  decide +kernel

private theorem block_103_3 : checkBlock 120548 19875 = true := by
  decide +kernel

private theorem row_103 : checkRow 120548 = true := by
  simp only [checkRow, block_103_0, block_103_1, block_103_2, block_103_3, Bool.and_self]

private theorem block_104_0 : checkBlock 120584 19683 = true := by
  decide +kernel

private theorem block_104_1 : checkBlock 120584 19747 = true := by
  decide +kernel

private theorem block_104_2 : checkBlock 120584 19811 = true := by
  decide +kernel

private theorem block_104_3 : checkBlock 120584 19875 = true := by
  decide +kernel

private theorem row_104 : checkRow 120584 = true := by
  simp only [checkRow, block_104_0, block_104_1, block_104_2, block_104_3, Bool.and_self]

private theorem block_105_0 : checkBlock 120678 19683 = true := by
  decide +kernel

private theorem block_105_1 : checkBlock 120678 19747 = true := by
  decide +kernel

private theorem block_105_2 : checkBlock 120678 19811 = true := by
  decide +kernel

private theorem block_105_3 : checkBlock 120678 19875 = true := by
  decide +kernel

private theorem row_105 : checkRow 120678 = true := by
  simp only [checkRow, block_105_0, block_105_1, block_105_2, block_105_3, Bool.and_self]

private theorem block_106_0 : checkBlock 121562 19683 = true := by
  decide +kernel

private theorem block_106_1 : checkBlock 121562 19747 = true := by
  decide +kernel

private theorem block_106_2 : checkBlock 121562 19811 = true := by
  decide +kernel

private theorem block_106_3 : checkBlock 121562 19875 = true := by
  decide +kernel

private theorem row_106 : checkRow 121562 = true := by
  simp only [checkRow, block_106_0, block_106_1, block_106_2, block_106_3, Bool.and_self]

private theorem block_107_0 : checkBlock 121580 19683 = true := by
  decide +kernel

private theorem block_107_1 : checkBlock 121580 19747 = true := by
  decide +kernel

private theorem block_107_2 : checkBlock 121580 19811 = true := by
  decide +kernel

private theorem block_107_3 : checkBlock 121580 19875 = true := by
  decide +kernel

private theorem row_107 : checkRow 121580 = true := by
  simp only [checkRow, block_107_0, block_107_1, block_107_2, block_107_3, Bool.and_self]

private theorem block_108_0 : checkBlock 121898 19683 = true := by
  decide +kernel

private theorem block_108_1 : checkBlock 121898 19747 = true := by
  decide +kernel

private theorem block_108_2 : checkBlock 121898 19811 = true := by
  decide +kernel

private theorem block_108_3 : checkBlock 121898 19875 = true := by
  decide +kernel

private theorem row_108 : checkRow 121898 = true := by
  simp only [checkRow, block_108_0, block_108_1, block_108_2, block_108_3, Bool.and_self]

private theorem block_109_0 : checkBlock 122174 19683 = true := by
  decide +kernel

private theorem block_109_1 : checkBlock 122174 19747 = true := by
  decide +kernel

private theorem block_109_2 : checkBlock 122174 19811 = true := by
  decide +kernel

private theorem block_109_3 : checkBlock 122174 19875 = true := by
  decide +kernel

private theorem row_109 : checkRow 122174 = true := by
  simp only [checkRow, block_109_0, block_109_1, block_109_2, block_109_3, Bool.and_self]

private theorem block_110_0 : checkBlock 122204 19683 = true := by
  decide +kernel

private theorem block_110_1 : checkBlock 122204 19747 = true := by
  decide +kernel

private theorem block_110_2 : checkBlock 122204 19811 = true := by
  decide +kernel

private theorem block_110_3 : checkBlock 122204 19875 = true := by
  decide +kernel

private theorem row_110 : checkRow 122204 = true := by
  simp only [checkRow, block_110_0, block_110_1, block_110_2, block_110_3, Bool.and_self]

private theorem block_111_0 : checkBlock 122474 19683 = true := by
  decide +kernel

private theorem block_111_1 : checkBlock 122474 19747 = true := by
  decide +kernel

private theorem block_111_2 : checkBlock 122474 19811 = true := by
  decide +kernel

private theorem block_111_3 : checkBlock 122474 19875 = true := by
  decide +kernel

private theorem row_111 : checkRow 122474 = true := by
  simp only [checkRow, block_111_0, block_111_1, block_111_2, block_111_3, Bool.and_self]


set_option maxRecDepth 2048 in
private theorem rows : classes.all checkRow = true := by
  simp only [classes, List.all_cons, List.all_nil, row_0,
    row_1,
    row_2,
    row_3,
    row_4,
    row_5,
    row_6,
    row_7,
    row_8,
    row_9,
    row_10,
    row_11,
    row_12,
    row_13,
    row_14,
    row_15,
    row_16,
    row_17,
    row_18,
    row_19,
    row_20,
    row_21,
    row_22,
    row_23,
    row_24,
    row_25,
    row_26,
    row_27,
    row_28,
    row_29,
    row_30,
    row_31,
    row_32,
    row_33,
    row_34,
    row_35,
    row_36,
    row_37,
    row_38,
    row_39,
    row_40,
    row_41,
    row_42,
    row_43,
    row_44,
    row_45,
    row_46,
    row_47,
    row_48,
    row_49,
    row_50,
    row_51,
    row_52,
    row_53,
    row_54,
    row_55,
    row_56,
    row_57,
    row_58,
    row_59,
    row_60,
    row_61,
    row_62,
    row_63,
    row_64,
    row_65,
    row_66,
    row_67,
    row_68,
    row_69,
    row_70,
    row_71,
    row_72,
    row_73,
    row_74,
    row_75,
    row_76,
    row_77,
    row_78,
    row_79,
    row_80,
    row_81,
    row_82,
    row_83,
    row_84,
    row_85,
    row_86,
    row_87,
    row_88,
    row_89,
    row_90,
    row_91,
    row_92,
    row_93,
    row_94,
    row_95,
    row_96,
    row_97,
    row_98,
    row_99,
    row_100,
    row_101,
    row_102,
    row_103,
    row_104,
    row_105,
    row_106,
    row_107,
    row_108,
    row_109,
    row_110,
    row_111, Bool.and_self]

theorem bounded : H1 := by
  intro n hlo hhi hc
  exact row_sound (by omega) (by omega) (List.all_eq_true.mp rows _ hc)

end OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1.H1 :=
  OMA.P_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H1_R1_H1_R2_H1_R1_H3_R1_H1.bounded
