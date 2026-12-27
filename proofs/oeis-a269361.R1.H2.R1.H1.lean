import OMAReductions.R_oeis_a269361_R1_H2_R1

namespace OMA.R_oeis_a269361_R1_H2_R1
open OMA.S_oeis_a269361

private theorem fib_not_mod_four_eq_three {n : ℕ} (h : IsFibbinary n) : n % 4 ≠ 3 := by
  intro hm
  apply h 0
  constructor
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have : n % 2 = 1 := by omega
    simp [this]
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have : n / 2 % 2 = 1 := by omega
    simp [this]

private theorem fib_div_two_pow {n j : ℕ} (h : IsFibbinary n) : IsFibbinary (n / 2 ^ j) := by
  intro i ⟨h1, h2⟩
  apply h (j + i)
  constructor
  · simpa [Nat.testBit_div_two_pow, Nat.add_comm] using h1
  · simpa [Nat.testBit_div_two_pow, Nat.add_assoc, Nat.add_comm] using h2

private theorem fib_mod_two_pow {n j : ℕ} (h : IsFibbinary n) : IsFibbinary (n % 2 ^ j) := by
  intro i ⟨h1, h2⟩
  rw [Nat.testBit_mod_two_pow] at h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  exact h i ⟨h1.2, h2.2⟩

private theorem fib_split_low {q r j : ℕ} (h : IsFibbinary (2 ^ j * q + r)) (hr : r < 2 ^ j) :
    IsFibbinary r := by
  have hmod := fib_mod_two_pow (j := j) h
  rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at hmod

private theorem fib_split_high {q r j : ℕ} (h : IsFibbinary (2 ^ j * q + r)) (hr : r < 2 ^ j) :
    IsFibbinary q := by
  have hdiv := fib_div_two_pow (j := j) h
  rwa [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, Nat.add_zero] at hdiv

private theorem fib_two_pow_add {r j : ℕ} (hr : IsFibbinary r) (hsmall : 2 * r < 2 ^ j) :
    IsFibbinary (2 ^ j + r) := by
  have hlt : r < 2 ^ j := by omega
  have hbit : ∀ i, (2 ^ j + r).testBit i = (decide (i = j) || r.testBit i) := by
    intro i
    by_cases hi : i < j
    · have : (2 ^ j + r).testBit i = r.testBit i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hd : 2 ^ i ∣ 2 ^ j := Nat.pow_dvd_pow 2 hi.le
        obtain ⟨c, hc⟩ := hd
        have hc2 : 2 ∣ c := by
          have : 2 ^ (i + 1) ∣ 2 ^ j := Nat.pow_dvd_pow 2 hi
          rw [hc, pow_succ] at this
          exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp this
        obtain ⟨d, rfl⟩ := hc2
        rw [hc, show 2 ^ i * (2 * d) + r = 2 ^ i * (2 * d) + r from rfl,
          Nat.mul_add_div (by positivity)]
        simp [Nat.add_mod]
      simp [this, hi.ne]
    · push Not at hi
      rcases eq_or_lt_of_le hi with rfl | hgt
      · rw [Nat.testBit_eq_decide_div_mod_eq]
        rw [Nat.add_comm, Nat.add_div_right _ (by positivity)]
        rw [Nat.div_eq_of_lt hlt]
        simp
      · have h2 : 2 ^ j + r < 2 ^ i := by
          have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt
          rw [pow_succ] at this
          omega
        have hrf : r.testBit i = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]
          simp
        have hsf : (2 ^ j + r).testBit i = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h2]
          simp
        simp [hsf, hrf, hgt.ne']
  intro i ⟨h1, h2⟩
  rw [hbit i] at h1
  rw [hbit (i + 1)] at h2
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1 h2
  rcases h1 with rfl | hr1
  · rcases h2 with h | hr2
    · omega
    · rw [Nat.testBit_eq_decide_div_mod_eq] at hr2
      have : r < 2 ^ (i + 1) := by omega
      rw [Nat.div_eq_of_lt this] at hr2
      simp at hr2
  · rcases h2 with h | hr2
    · have hj : r < 2 ^ i := by
        rw [← h, pow_succ] at hsmall
        omega
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hj] at hr1
      simp at hr1
    · exact hr i ⟨hr1, hr2⟩

private theorem fib_not_three_mul : ∀ y : ℕ, 0 < y → IsFibbinary y → ¬ IsFibbinary (3 * y) := by
  intro y
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro hy hf h3
    by_cases he : y % 2 = 0
    · have hqpos : 0 < y / 2 := by omega
      have hqlt : y / 2 < y := Nat.div_lt_self hy (by decide)
      have hqf : IsFibbinary (y / 2) := by
        simpa using fib_div_two_pow (j := 1) hf
      have h3q : IsFibbinary (3 * (y / 2)) := by
        have := fib_div_two_pow (j := 1) h3
        rwa [show 3 * y / 2 ^ 1 = 3 * (y / 2) by omega] at this
      exact ih (y / 2) hqlt hqpos hqf h3q
    · have hm4 := fib_not_mod_four_eq_three hf
      have : y % 4 = 1 := by omega
      exact fib_not_mod_four_eq_three h3 (by omega)

private theorem fib_three_mul_add_one :
    ∀ r : ℕ, IsFibbinary r → IsFibbinary (3 * r + 1) → ∃ m : ℕ, 3 * r + 1 = 4 ^ m := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr h3
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hpos
    · exact ⟨0, by norm_num⟩
    have hm4 := fib_not_mod_four_eq_three hr
    have h3m4 := fib_not_mod_four_eq_three h3
    have hr_mod : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 := by omega
    rcases hr_mod with h0 | h1 | h2
    · have hqpos : 0 < r / 4 := by omega
      have hqf : IsFibbinary (r / 4) := by
        simpa using fib_div_two_pow (j := 2) hr
      have h3q : IsFibbinary (3 * (r / 4)) := by
        have := fib_div_two_pow (j := 2) h3
        rwa [show (3 * r + 1) / 2 ^ 2 = 3 * (r / 4) by omega] at this
      exact (fib_not_three_mul (r / 4) hqpos hqf h3q).elim
    · have hqlt : r / 4 < r := Nat.div_lt_self hpos (by decide)
      have hqf : IsFibbinary (r / 4) := by
        simpa using fib_div_two_pow (j := 2) hr
      have h3q : IsFibbinary (3 * (r / 4) + 1) := by
        have := fib_div_two_pow (j := 2) h3
        rwa [show (3 * r + 1) / 2 ^ 2 = 3 * (r / 4) + 1 by omega] at this
      obtain ⟨m, hm⟩ := ih (r / 4) hqlt hqf h3q
      refine ⟨m + 1, ?_⟩
      rw [pow_succ', ← hm]
      omega
    · omega

private theorem fib_one : IsFibbinary 1 := by
  intro i ⟨h1, h2⟩
  rw [Nat.testBit_eq_decide_div_mod_eq] at h2
  have : 1 / 2 ^ (i + 1) = 0 := Nat.div_eq_of_lt (by
    have : 1 < 2 ^ (i + 1) := Nat.one_lt_pow (by omega) (by decide)
    exact this)
  rw [this] at h2
  simp at h2

private theorem fib_geom (k : ℕ) : IsFibbinary ((4 * 4 ^ k - 1) / 3) := by
  induction k with
  | zero =>
    simpa using fib_one
  | succ k ih =>
    have hpow : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
    have heq : (4 * 4 ^ (k + 1) - 1) / 3 = 2 ^ (2 * k + 2) + (4 * 4 ^ k - 1) / 3 := by
      have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      have h2 : 2 ^ (2 * k + 2) = 4 * 4 ^ k := by
        rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]
        norm_num
        ring
      rw [h2, hpow]
      omega
    rw [heq]
    apply fib_two_pow_add ih
    have h2 : 2 ^ (2 * k + 2) = 4 * 4 ^ k := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]
      norm_num
      ring
    rw [h2]
    have hpos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    omega

private theorem two_pow_two_k (k : ℕ) : 2 ^ (2 * k) = 4 ^ k := by
  rw [pow_mul]
  norm_num

private theorem fib_prod1 (k : ℕ) (hk : 2 ≤ k) :
    let B := 4 ^ k
    IsFibbinary ((3 * B + 1) * ((4 * B - 1) / 3)) := by
  intro B
  have hBpos : 16 ≤ B := by
    have : 4 ^ 2 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa [B] using this
  have hmul : 3 * ((4 * B - 1) / 3) = 4 * B - 1 := by
    have h3 : 3 ∣ 4 * B - 1 := by
      have aux : ∀ n : ℕ, 3 ∣ 4 * 4 ^ n - 1 := by
        intro n
        induction n with
        | zero => decide
        | succ n ih =>
          obtain ⟨c, hc⟩ := ih
          exact ⟨4 * c + 1, by
            have : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
            rw [pow_succ']
            omega⟩
      exact aux k
    exact Nat.mul_div_cancel' h3
  have heq : (3 * B + 1) * ((4 * B - 1) / 3) = 2 ^ (4 * k + 2) + (4 * 4 ^ (k - 1) - 1) / 3 := by
    have hBsplit : B = 4 * 4 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      dsimp only [B]
      conv_lhs => rw [this, pow_succ']
    have h2 : 2 ^ (4 * k + 2) = 4 * B * B := by
      rw [show 4 * k + 2 = 2 * k + 2 * k + 2 by ring, pow_add, pow_add, two_pow_two_k]
      norm_num [B]
      ring
    have hsub : (4 * B - 1) / 3 = B + (B - 1) / 3 := by omega
    rw [h2, ← hBsplit]
    have h1 : (3 * B + 1) * ((4 * B - 1) / 3) = B * (3 * ((4 * B - 1) / 3)) + (4 * B - 1) / 3 := by ring
    rw [h1, hmul, hsub]
    have : B * (4 * B - 1) + B = 4 * B * B := by
      have : 1 ≤ 4 * B := by omega
      zify [this]
      ring
    omega
  rw [heq]
  apply fib_two_pow_add (fib_geom (k - 1))
  have hBsplit : B = 4 * 4 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    dsimp only [B]
    conv_lhs => rw [this, pow_succ']
  have h2 : 2 ^ (4 * k + 2) = 4 * B * B := by
    rw [show 4 * k + 2 = 2 * k + 2 * k + 2 by ring, pow_add, pow_add, two_pow_two_k]
    norm_num [B]
    ring
  rw [h2, ← hBsplit]
  have : (B - 1) / 3 ≤ B := by omega
  nlinarith

private theorem fib_prod2 (k : ℕ) (hk : 2 ≤ k) :
    let B := 4 ^ k
    IsFibbinary ((6 * B + 1) * (3 * B + 1)) := by
  intro B
  have hB16 : 16 ≤ B := by
    have : 4 ^ 2 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa [B] using this
  have heq : (6 * B + 1) * (3 * B + 1) =
      2 ^ (4 * k + 4) + (2 ^ (4 * k + 1) + (2 ^ (2 * k + 3) + (2 ^ (2 * k) + 1))) := by
    have h1 : 2 ^ (2 * k) = B := two_pow_two_k k
    have h2 : 2 ^ (2 * k + 3) = 8 * B := by rw [pow_add, h1]; norm_num; ring
    have h3 : 2 ^ (4 * k + 1) = 2 * B * B := by
      rw [show 4 * k + 1 = 2 * k + 2 * k + 1 by ring, pow_add, pow_add, h1]; norm_num; ring
    have h4 : 2 ^ (4 * k + 4) = 16 * B * B := by
      rw [show 4 * k + 4 = 2 * k + 2 * k + 4 by ring, pow_add, pow_add, h1]; norm_num; ring
    rw [h1, h2, h3, h4]
    ring
  rw [heq]
  have hB : 2 ^ (2 * k) = B := two_pow_two_k k
  have h8B : 2 ^ (2 * k + 3) = 8 * B := by rw [pow_add, hB]; norm_num; ring
  have h2B2 : 2 ^ (4 * k + 1) = 2 * B * B := by
    rw [show 4 * k + 1 = 2 * k + 2 * k + 1 by ring, pow_add, pow_add, hB]; norm_num; ring
  have h16B2 : 2 ^ (4 * k + 4) = 16 * B * B := by
    rw [show 4 * k + 4 = 2 * k + 2 * k + 4 by ring, pow_add, pow_add, hB]; norm_num; ring
  have s1 : IsFibbinary (2 ^ (2 * k) + 1) :=
    fib_two_pow_add fib_one (by rw [hB]; omega)
  have s2 : IsFibbinary (2 ^ (2 * k + 3) + (2 ^ (2 * k) + 1)) :=
    fib_two_pow_add s1 (by rw [hB, h8B]; omega)
  have s3 : IsFibbinary (2 ^ (4 * k + 1) + (2 ^ (2 * k + 3) + (2 ^ (2 * k) + 1))) :=
    fib_two_pow_add s2 (by rw [hB, h8B, h2B2]; nlinarith)
  exact fib_two_pow_add s3 (by rw [hB, h8B, h2B2, h16B2]; nlinarith)

private theorem min_first (k : ℕ) (hk : 2 ≤ k) :
    let B := 4 ^ k
    sInf {y : ℕ | 0 < y ∧ IsFibbinary ((3 * B + 1) * y)} = (4 * B - 1) / 3 := by
  intro B
  have hB16 : 16 ≤ B := by
    have : 4 ^ 2 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa [B] using this
  have hmem : (4 * B - 1) / 3 ∈ {y : ℕ | 0 < y ∧ IsFibbinary ((3 * B + 1) * y)} :=
    ⟨by omega, fib_prod1 k hk⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    intro y ⟨hypos, hyfib⟩
    by_contra hlt
    push Not at hlt
    by_cases hsmall : y < B
    · have hprod : IsFibbinary (2 ^ (2 * k) * (3 * y) + y) := by
        rwa [two_pow_two_k, show B * (3 * y) + y = (3 * B + 1) * y by ring]
      have hfy : IsFibbinary y := fib_split_low hprod (by rwa [two_pow_two_k])
      have hf3y : IsFibbinary (3 * y) := fib_split_high hprod (by rwa [two_pow_two_k])
      exact fib_not_three_mul y hypos hfy hf3y
    · push Not at hsmall
      set r := y - B
      have h3r : 3 * r + 1 < B := by omega
      have hprod : IsFibbinary (2 ^ (2 * k) * (3 * B + 3 * r + 1) + r) := by
        rw [two_pow_two_k]
        convert hyfib using 1
        have hy : y = B + r := by omega
        rw [hy]
        dsimp only [B]
        ring
      have hhigh : IsFibbinary (2 ^ (2 * k) * 3 + (3 * r + 1)) := by
        have := fib_split_high hprod (by rw [two_pow_two_k]; omega)
        rwa [two_pow_two_k, show B * 3 + (3 * r + 1) = 3 * B + 3 * r + 1 by ring]
      have hf3 : IsFibbinary 3 := fib_split_high hhigh (by rwa [two_pow_two_k])
      exact fib_not_mod_four_eq_three hf3 (by decide)

private theorem min_second (k : ℕ) (hk : 2 ≤ k) :
    let B := 4 ^ k
    sInf {y : ℕ | 0 < y ∧ IsFibbinary ((6 * B + 1) * y)} = 3 * B + 1 := by
  intro B
  have hB16 : 16 ≤ B := by
    have : 4 ^ 2 ≤ 4 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa [B] using this
  have hmem : 3 * B + 1 ∈ {y : ℕ | 0 < y ∧ IsFibbinary ((6 * B + 1) * y)} :=
    ⟨by omega, fib_prod2 k hk⟩
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf ⟨_, hmem⟩
    intro y ⟨hypos, hyfib⟩
    by_contra hlt
    push Not at hlt
    have h2B : 2 ^ (2 * k + 1) = 2 * B := by
      rw [pow_succ, two_pow_two_k]; ring
    by_cases h1 : y < 2 * B
    · have hprod : IsFibbinary (2 ^ (2 * k + 1) * (3 * y) + y) := by
        rwa [h2B, show 2 * B * (3 * y) + y = (6 * B + 1) * y by ring]
      have hfy : IsFibbinary y := fib_split_low hprod (by rwa [h2B])
      have hf3y : IsFibbinary (3 * y) := fib_split_high hprod (by rwa [h2B])
      exact fib_not_three_mul y hypos hfy hf3y
    · push Not at h1
      by_cases h2 : y = 3 * B
      · subst h2
        have hprod : IsFibbinary (2 ^ (2 * k) * (18 * B + 3) + 0) := by
          rw [two_pow_two_k, Nat.add_zero]
          convert hyfib using 1
          ring
        have hhigh : IsFibbinary (18 * B + 3) := fib_split_high hprod (by positivity)
        have h4B : 4 ∣ B := by
          dsimp only [B]
          exact ⟨4 ^ (k - 1), by
            have : k = (k - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']⟩
        exact fib_not_mod_four_eq_three hhigh (by
          obtain ⟨c, hc⟩ := h4B
          omega)
      · have hy3B : y < 3 * B := by omega
        set r := y - 2 * B
        have hrlt : r < B := by omega
        have hprod : IsFibbinary (2 ^ (2 * k + 1) * (6 * B + 3 * r + 1) + r) := by
          rw [h2B]
          convert hyfib using 1
          have : y = 2 * B + r := by omega
          nlinarith
        have hfr : IsFibbinary r := fib_split_low hprod (by rw [h2B]; omega)
        have hhigh : IsFibbinary (6 * B + 3 * r + 1) := fib_split_high hprod (by rw [h2B]; omega)
        by_cases h3r : 3 * r + 1 < 2 * B
        · have hhh : IsFibbinary (2 ^ (2 * k + 1) * 3 + (3 * r + 1)) := by
            rwa [h2B, show 2 * B * 3 + (3 * r + 1) = 6 * B + 3 * r + 1 by ring]
          have hf3 : IsFibbinary 3 := fib_split_high hhh (by rwa [h2B])
          exact fib_not_mod_four_eq_three hf3 (by decide)
        · push Not at h3r
          set t := 3 * r + 1 - 2 * B
          have htlt : t < B := by omega
          have h8B : 2 ^ (2 * k + 3) = 8 * B := by
            rw [pow_add, two_pow_two_k]; norm_num; ring
          have hhh : IsFibbinary (2 ^ (2 * k + 3) * 1 + t) := by
            rw [h8B, mul_one]
            convert hhigh using 1
            omega
          have hft : IsFibbinary t := fib_split_low hhh (by rw [h8B]; omega)
          have hf3r1 : IsFibbinary (3 * r + 1) := by
            have := fib_two_pow_add (j := 2 * k + 1) hft (by rw [h2B]; omega)
            rwa [h2B, show 2 * B + t = 3 * r + 1 by omega] at this
          obtain ⟨m, hm⟩ := fib_three_mul_add_one r hfr hf3r1
          by_cases hmk : m ≤ k
          · have : 4 ^ m ≤ B := Nat.pow_le_pow_right (by decide) hmk
            omega
          · have : 4 * B ≤ 4 ^ m := by
              have : 4 ^ (k + 1) ≤ 4 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
              rw [pow_succ'] at this
              exact this
            omega

end OMA.R_oeis_a269361_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a269361_R1_H2_R1.H1 := by
  intro k hk
  refine ⟨OMA.R_oeis_a269361_R1_H2_R1.min_first k hk,
          OMA.R_oeis_a269361_R1_H2_R1.fib_geom k,
          OMA.R_oeis_a269361_R1_H2_R1.min_second k hk⟩
