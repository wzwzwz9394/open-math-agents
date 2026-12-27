import OMAReductions.R_oeis_a233539_R1_H2_R1

namespace OMA_A233539_H1

open OMA.S_oeis_a233539

def pow2 (n : ℕ) : ℕ := (2 ^ 256) ^ (n / 256) * 2 ^ (n % 256)
def mask32768 : ℕ := pow2 32768 - 1
def mask2048 : ℕ := pow2 2048 - 1

def primeMultMask (p : ℕ) : ℕ :=
  let s := (p * p - 1) / 2
  let k := (32768 - s) / p + 1
  (((pow2 (k * p) - 1) / (pow2 p - 1)) * pow2 s) &&& mask32768

def smallOddPrimes : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
   83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

def compMask : ℕ :=
  smallOddPrimes.foldl (fun acc p => acc ||| primeMultMask p) 1

def oddPrimeMask : ℕ := mask32768 ^^^ compMask

def testBitFast (x i : ℕ) : Bool := (x / pow2 i) % 2 == 1

def isPrimeFast (om : ℕ) (x : ℕ) : Bool :=
  (x == 2) || (x % 2 == 1 && testBitFast om (x / 2))

def swarMask (w : ℕ) : ℕ := mask32768 / (2 ^ w + 1)

def swarStep (w : ℕ) (x : ℕ) : ℕ :=
  let m := swarMask w
  (x &&& m) + ((x / 2 ^ w) &&& m)

def popcount15 (x : ℕ) : ℕ :=
  let x := swarStep 1 x
  let x := swarStep 2 x
  let x := swarStep 4 x
  let x := swarStep 8 x
  x % 65535

-- ============================================================
-- Module 1: pow2 and testBitFast
-- ============================================================

lemma pow2_eq (n : ℕ) : pow2 n = 2 ^ n := by
  unfold pow2
  rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]

lemma testBitFast_eq (x i : ℕ) : testBitFast x i = x.testBit i := by
  unfold testBitFast
  rw [pow2_eq, Nat.testBit_eq_decide_div_mod_eq]
  cases h : (x / 2 ^ i) % 2 == 1 <;> simp_all

lemma testBit_mul_two_pow (x s i : ℕ) :
    (x * 2 ^ s).testBit i = (decide (s ≤ i) && x.testBit (i - s)) := by
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]

lemma testBit_div_two_pow (x s i : ℕ) :
    (x / 2 ^ s).testBit i = x.testBit (i + s) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm]

-- ============================================================
-- Module 2: Geometric sieve soundness and completeness
-- ============================================================

def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 2 ^ p * geomSum p k

lemma geomSum_mul (p k : ℕ) : (2 ^ p - 1) * geomSum p k = 2 ^ (k * p) - 1 := by
  induction k with
  | zero => simp [geomSum]
  | succ k ih =>
    simp only [geomSum, Nat.mul_add, Nat.mul_one]
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (k * p) := Nat.one_le_two_pow
    have hmul : (2 ^ p - 1) * (2 ^ p * geomSum p k) = 2 ^ p * (2 ^ (k * p) - 1) := by
      rw [Nat.mul_left_comm, ih]
    rw [hmul, Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.pow_add, Nat.add_mul, Nat.one_mul,
      Nat.add_comm p (k * p)]
    have h3 : 2 ^ p ≤ 2 ^ (k * p + p) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

lemma geomSum_div (p k : ℕ) (hp : 0 < p) : (2 ^ (k * p) - 1) / (2 ^ p - 1) = geomSum p k := by
  rw [← geomSum_mul]
  have hpos : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hp)
    omega
  exact Nat.mul_div_cancel_left _ hpos

lemma testBit_one_add_mul_two_pow (p M i : ℕ) (hp : 0 < p) :
    (1 + 2 ^ p * M).testBit i =
      if i < p then decide (i = 0) else M.testBit (i - p) := by
  by_cases hi : i < p
  · rw [if_pos hi]
    rcases i with _ | i
    · simp only [Nat.testBit_zero, decide_true]
      have h2 : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
      rcases h2 with ⟨t, ht⟩
      rw [ht]
      simp [Nat.mul_assoc]
    · simp only [decide_eq_false (Nat.succ_ne_zero i)]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hle : i + 1 ≤ p := Nat.le_of_lt hi
      have hpow : 2 ^ p = 2 ^ (i + 1) * 2 ^ (p - (i + 1)) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hle]
      have hdiv : (1 + 2 ^ p * M) / 2 ^ (i + 1) = 2 ^ (p - (i + 1)) * M := by
        rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
        have hlt : 1 < 2 ^ (i + 1) := by
          have : 2 ≤ 2 ^ (i + 1) := le_trans (by decide) (Nat.pow_le_pow_right (by omega) (Nat.succ_pos i))
          omega
        rw [Nat.div_eq_of_lt hlt, Nat.zero_add]
      rw [hdiv]
      have h2 : 2 ∣ 2 ^ (p - (i + 1)) := dvd_pow_self 2 (by omega)
      rcases h2 with ⟨t, ht⟩
      rw [ht, Nat.mul_assoc]
      simp
  · rw [if_neg hi]
    have hle : p ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ i = 2 ^ p * 2 ^ (i - p) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos p)]
    have hlt : 1 < 2 ^ p := by
      have : 2 ≤ 2 ^ p := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hp)
      omega
    rw [Nat.div_eq_of_lt hlt, Nat.zero_add]

lemma geomSum_testBit (p : ℕ) (hp : 0 < p) (k i : ℕ) :
    (geomSum p k).testBit i = true ↔ i < k * p ∧ p ∣ i := by
  induction k generalizing i with
  | zero => simp [geomSum]
  | succ k ih =>
    simp only [geomSum]
    rw [testBit_one_add_mul_two_pow p (geomSum p k) i hp]
    by_cases hi : i < p
    · rw [if_pos hi]
      constructor
      · intro h
        have hi0 : i = 0 := of_decide_eq_true h
        subst hi0
        exact ⟨Nat.mul_pos (Nat.succ_pos k) hp, dvd_zero p⟩
      · rintro ⟨_, hdvd⟩
        have hi0 : i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hi
        simp [hi0]
    · rw [if_neg hi, ih (i - p)]
      have hle : p ≤ i := Nat.le_of_not_lt hi
      constructor
      · rintro ⟨hlt, hdvd⟩
        refine ⟨?_, ?_⟩
        · rw [Nat.succ_mul]; omega
        · rcases hdvd with ⟨t, ht⟩
          exact ⟨t + 1, by rw [Nat.mul_add, Nat.mul_one]; omega⟩
      · rintro ⟨hlt, hdvd⟩
        refine ⟨?_, ?_⟩
        · rw [Nat.succ_mul] at hlt; omega
        · rcases hdvd with ⟨t, ht⟩
          rcases t with _ | t
          · omega
          · exact ⟨t, by rw [Nat.mul_succ] at ht; omega⟩

lemma primeMultMask_testBit (p : ℕ) (hp : 0 < p) (i : ℕ) (hi : i < 32768) :
    (primeMultMask p).testBit i = true ↔
      (p * p - 1) / 2 ≤ i ∧ p ∣ (i - (p * p - 1) / 2) := by
  unfold primeMultMask mask32768
  simp only [pow2_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi,
    Bool.and_true, testBit_mul_two_pow, Bool.and_eq_true, decide_eq_true_eq]
  rw [geomSum_div p _ hp, geomSum_testBit p hp]
  constructor
  · rintro ⟨hle, _, hdvd⟩
    exact ⟨hle, hdvd⟩
  · rintro ⟨hle, hdvd⟩
    refine ⟨hle, ?_, hdvd⟩
    set r := 32768 - (p * p - 1) / 2
    have hrem : r < (r / p + 1) * p := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (r / p) p]
      have h1 := Nat.div_add_mod r p
      have h2 := Nat.mod_lt r hp
      omega
    omega

lemma foldl_or_testBit {α : Type*} (f : α → ℕ) (l : List α) (init i : ℕ) :
    (l.foldl (fun acc a => acc ||| f a) init).testBit i = true ↔
      init.testBit i = true ∨ ∃ a ∈ l, (f a).testBit i = true := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨b, hb, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨a, Or.inl rfl, h⟩
      · exact Or.inr ⟨b, Or.inr hb, h⟩
    · rintro (h | ⟨b, rfl | hb, h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨b, hb, h⟩

lemma smallOddPrimes_props :
    smallOddPrimes.all (fun p => decide (3 ≤ p ∧ p % 2 = 1)) = true := by decide

lemma odd_prime_lt_257_check_0 :
    (List.range 64).all (fun q =>
      !(decide (3 ≤ q ∧ q % 2 = 1) && [3, 5, 7, 11, 13].all (fun d => decide (q ≤ d ∨ q % d ≠ 0))) ||
        decide (q ∈ smallOddPrimes)) = true := by decide
lemma odd_prime_lt_257_check_1 :
    (List.range 64).all (fun k =>
      let q := k + 64
      !(decide (3 ≤ q ∧ q % 2 = 1) && [3, 5, 7, 11, 13].all (fun d => decide (q ≤ d ∨ q % d ≠ 0))) ||
        decide (q ∈ smallOddPrimes)) = true := by decide
lemma odd_prime_lt_257_check_2 :
    (List.range 64).all (fun k =>
      let q := k + 128
      !(decide (3 ≤ q ∧ q % 2 = 1) && [3, 5, 7, 11, 13].all (fun d => decide (q ≤ d ∨ q % d ≠ 0))) ||
        decide (q ∈ smallOddPrimes)) = true := by decide
lemma odd_prime_lt_257_check_3 :
    (List.range 65).all (fun k =>
      let q := k + 192
      !(decide (3 ≤ q ∧ q % 2 = 1) && [3, 5, 7, 11, 13].all (fun d => decide (q ≤ d ∨ q % d ≠ 0))) ||
        decide (q ∈ smallOddPrimes)) = true := by decide

lemma odd_prime_lt_257_mem (p : ℕ) (hp : p < 257) (hodd : p % 2 = 1) (hpr : p.Prime) :
    p ∈ smallOddPrimes := by
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  have hdiv : [3, 5, 7, 11, 13].all (fun d => decide (p ≤ d ∨ p % d ≠ 0)) = true := by
    rw [List.all_eq_true]
    intro d hd
    have hd2 : 2 ≤ d := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl <;> omega
    by_cases hpd : p ≤ d
    · exact decide_eq_true (Or.inl hpd)
    · refine decide_eq_true (Or.inr fun hmod => ?_)
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases hpr.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
  have hcond : (decide (3 ≤ p ∧ p % 2 = 1) &&
      [3, 5, 7, 11, 13].all (fun d => decide (p ≤ d ∨ p % d ≠ 0))) = true := by
    rw [hdiv]; simp [hp3, hodd]
  by_cases h1 : p < 64
  · have h := (List.all_eq_true.mp odd_prime_lt_257_check_0) p (List.mem_range.mpr h1)
    rw [hcond] at h; simpa using h
  · by_cases h2 : p < 128
    · have h := (List.all_eq_true.mp odd_prime_lt_257_check_1) (p - 64) (List.mem_range.mpr (by omega))
      have heq : p - 64 + 64 = p := by omega
      dsimp only at h; rw [heq, hcond] at h; simpa using h
    · by_cases h3 : p < 192
      · have h := (List.all_eq_true.mp odd_prime_lt_257_check_2) (p - 128) (List.mem_range.mpr (by omega))
        have heq : p - 128 + 128 = p := by omega
        dsimp only at h; rw [heq, hcond] at h; simpa using h
      · have h := (List.all_eq_true.mp odd_prime_lt_257_check_3) (p - 192) (List.mem_range.mpr (by omega))
        have heq : p - 192 + 192 = p := by omega
        dsimp only at h; rw [heq, hcond] at h; simpa using h

lemma compMask_testBit_iff (i : ℕ) (hi : i < 32768) :
    compMask.testBit i = true ↔ ¬ (2 * i + 1).Prime := by
  unfold compMask
  rw [foldl_or_testBit]
  have h1 : (1 : ℕ).testBit i = true ↔ i = 0 := by
    cases i with
    | zero => simp
    | succ i =>
      simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (show 1 < 2 ^ (i + 1) by
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (Nat.succ_pos i); omega)]
  rw [h1]
  constructor
  · rintro (rfl | ⟨p, hp_mem, hp_tb⟩)
    · exact Nat.not_prime_one
    · have hp_prop := (List.all_eq_true.mp smallOddPrimes_props) p hp_mem
      have ⟨hp3, hp_odd⟩ : 3 ≤ p ∧ p % 2 = 1 := of_decide_eq_true hp_prop
      rw [primeMultMask_testBit p (by omega) i hi] at hp_tb
      rcases hp_tb with ⟨hle, t, ht⟩
      have hsq_odd : (p * p) % 2 = 1 := by
        rw [Nat.mul_mod, hp_odd]
      have h2s : 2 * ((p * p - 1) / 2) + 1 = p * p := by omega
      have hfac : 2 * i + 1 = p * (p + 2 * t) := by
        have hi_eq : i = (p * p - 1) / 2 + p * t := by omega
        calc 2 * i + 1 = 2 * ((p * p - 1) / 2) + 1 + 2 * (p * t) := by omega
          _ = p * p + 2 * (p * t) := by rw [h2s]
          _ = p * (p + 2 * t) := by
            rw [Nat.mul_add]; congr 1; ac_rfl
      rw [hfac]
      exact Nat.not_prime_mul (by omega) (by omega)
  · intro hnp
    by_cases hi0 : i = 0
    · exact Or.inl hi0
    · right
      set n := 2 * i + 1
      have hn1 : n ≠ 1 := by omega
      have hn0 : n ≠ 0 := by omega
      set p := n.minFac
      have hp_pr : p.Prime := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_sq : p * p ≤ n := by
        simpa [sq] using Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hn0) hnp
      have hp_lt : p < 257 := by
        by_contra hge
        have : 257 * 257 ≤ p * p := Nat.mul_le_mul (by omega) (by omega)
        omega
      have hp_odd : p % 2 = 1 := by
        by_contra hev
        have h2p : 2 ∣ p := by omega
        have h2n : 2 ∣ n := dvd_trans h2p hp_dvd
        omega
      have hp_mem : p ∈ smallOddPrimes := odd_prime_lt_257_mem p hp_lt hp_odd hp_pr
      refine ⟨p, hp_mem, ?_⟩
      rw [primeMultMask_testBit p hp_pr.pos i hi]
      rcases hp_dvd with ⟨q, hq⟩
      have hpq : p ≤ q := by
        by_contra hlt
        have : p * q < p * p := Nat.mul_lt_mul_of_pos_left (by omega) hp_pr.pos
        omega
      have hq_odd : q % 2 = 1 := by
        by_contra hev
        have h2q : 2 ∣ q := by omega
        have h2n : 2 ∣ n := by rw [hq]; exact dvd_mul_of_dvd_right h2q p
        omega
      have h2s : 2 * ((p * p - 1) / 2) + 1 = p * p := by
        have : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hp_odd]
        omega
      set t := (q - p) / 2
      have hq_eq : q = p + 2 * t := by omega
      have h2i : 2 * i + 1 = p * p + 2 * (p * t) := by
        calc 2 * i + 1 = n := rfl
          _ = p * q := hq
          _ = p * (p + 2 * t) := by rw [hq_eq]
          _ = p * p + 2 * (p * t) := by
            rw [Nat.mul_add]; congr 1; ac_rfl
      have hi_eq : i = (p * p - 1) / 2 + p * t := by omega
      exact ⟨by omega, t, by omega⟩

lemma oddPrimeMask_testBit (i : ℕ) (hi : i < 32768) :
    oddPrimeMask.testBit i = true ↔ (2 * i + 1).Prime := by
  unfold oddPrimeMask mask32768
  rw [pow2_eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  cases hc : compMask.testBit i
  · simp only [Bool.xor_false, true_iff]
    by_contra hnp
    have := (compMask_testBit_iff i hi).mpr hnp
    rw [hc] at this
    cases this
  · simp only [Bool.xor_true, Bool.not_true, Bool.false_eq_true, false_iff]
    exact (compMask_testBit_iff i hi).mp hc

lemma isPrimeFast_iff (x : ℕ) (hx : x < 65536) :
    isPrimeFast oddPrimeMask x = true ↔ x.Prime := by
  unfold isPrimeFast
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, testBitFast_eq]
  by_cases hx2 : x = 2
  · subst hx2; simp [Nat.prime_two]
  · simp only [hx2, false_or]
    by_cases hodd : x % 2 = 1
    · simp only [hodd, true_and]
      have hq : x / 2 < 32768 := by omega
      rw [oddPrimeMask_testBit (x / 2) hq]
      have : 2 * (x / 2) + 1 = x := by omega
      rw [this]
    · simp only [hodd, false_and, false_iff]
      intro hp
      rcases hp.eq_two_or_odd with rfl | h1
      · exact hx2 rfl
      · exact hodd h1

-- ============================================================
-- Module 3: 4-step SWAR popcount + Nat.count Nat.Prime -> prime m = p
-- ============================================================

def evenLanes (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => (x % 2 ^ w) + 2 ^ (2 * w) * evenLanes w n (x / 2 ^ (2 * w))

def digitSum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + digitSum w n (x / 2 ^ w)

def digitsBound (w B : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | n + 1, x => x % 2 ^ w ≤ B ∧ digitsBound w B n (x / 2 ^ w)

lemma testBit_add_mul_two_pow (a b m i : ℕ) (ha : a < 2 ^ m) :
    (a + 2 ^ m * b).testBit i = if i < m then a.testBit i else b.testBit (i - m) := by
  by_cases hi : i < m
  · rw [if_pos hi]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (le_of_lt hi)]
    rw [hpow, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have h2 : 2 ∣ 2 ^ (m - i) := dvd_pow_self 2 (by omega)
    rcases h2 with ⟨t, ht⟩
    rw [ht, Nat.mul_assoc]
    simp
  · rw [if_neg hi]
    have hle : m ≤ i := Nat.le_of_not_lt hi
    have hpow : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hle]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
      ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
      Nat.div_eq_of_lt ha, Nat.zero_add]

lemma evenLanes_testBit (w : ℕ) (hw : 0 < w) (n x i : ℕ) :
    (evenLanes w n x).testBit i = true ↔
      i < n * (2 * w) ∧ (i / w) % 2 = 0 ∧ x.testBit i = true := by
  induction n generalizing x i with
  | zero => simp [evenLanes]
  | succ n ih =>
    simp only [evenLanes]
    have hlt : x % 2 ^ w < 2 ^ (2 * w) :=
      lt_of_lt_of_le (Nat.mod_lt x (Nat.two_pow_pos w))
        (Nat.pow_le_pow_right (by omega) (by omega))
    rw [testBit_add_mul_two_pow _ _ (2 * w) i hlt]
    by_cases hi : i < 2 * w
    · rw [if_pos hi, Nat.testBit_mod_two_pow]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hiw, hxt⟩
        refine ⟨by rw [Nat.succ_mul]; omega, ?_, hxt⟩
        rw [Nat.div_eq_of_lt hiw]
      · rintro ⟨_, hdiv, hxt⟩
        refine ⟨?_, hxt⟩
        by_contra hge
        have h1 : i / w = 1 := by
          have : w ≤ i := Nat.le_of_not_lt hge
          have h1' : 1 ≤ i / w := Nat.div_pos this hw
          have h2' : i / w < 2 := Nat.div_lt_of_lt_mul (by omega)
          omega
        omega
    · rw [if_neg hi, ih (x / 2 ^ (2 * w)) (i - 2 * w), testBit_div_two_pow]
      have hle : 2 * w ≤ i := Nat.le_of_not_lt hi
      have hsub : i - 2 * w + 2 * w = i := Nat.sub_add_cancel hle
      rw [hsub]
      have hdiv : (i - 2 * w) / w % 2 = i / w % 2 := by
        have : i = (i - 2 * w) + 2 * w := by omega
        conv_rhs => rw [this]
        rw [Nat.add_mul_div_right _ _ hw]
        omega
      rw [hdiv]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by rw [Nat.succ_mul]; omega, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨by rw [Nat.succ_mul] at h1; omega, h2, h3⟩

lemma swarMask_eq_evenLanes (w n : ℕ) (hw : 0 < w) (hn : n * (2 * w) = 32768) :
    swarMask w = evenLanes w n mask32768 := by
  unfold swarMask
  have hfact : (2 ^ w + 1) * evenLanes w n mask32768 = mask32768 := by
    have hmul : evenLanes w n mask32768 = (2 ^ w - 1) * geomSum (2 * w) n := by
      have hstep : ∀ k y,
          (∀ j < k * (2 * w), y.testBit j = true) →
          evenLanes w k y = (2 ^ w - 1) * geomSum (2 * w) k := by
        intro k
        induction k with
        | zero => intro _ _; simp [evenLanes, geomSum]
        | succ k ih =>
          intro y hy
          simp only [evenLanes, geomSum, Nat.mul_add, Nat.mul_one]
          have hmod : y % 2 ^ w = 2 ^ w - 1 := by
            apply Nat.eq_of_testBit_eq
            intro j
            rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
            by_cases hj : j < w
            · simp [hj, hy j (by rw [Nat.succ_mul]; omega)]
            · simp [hj]
          rw [hmod]
          congr 1
          rw [Nat.mul_left_comm]
          congr 1
          apply ih (y / 2 ^ (2 * w))
          intro j hj
          rw [testBit_div_two_pow]
          have hkj : j + 2 * w < (k + 1) * (2 * w) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          exact hy (j + 2 * w) hkj
      apply hstep n mask32768
      intro j hj
      unfold mask32768
      rw [pow2_eq, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]
    rw [hmul, ← Nat.mul_assoc]
    have hdiff : (2 ^ w + 1) * (2 ^ w - 1) = 2 ^ (2 * w) - 1 := by
      have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      have hle : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one,
        ← Nat.pow_add, ← two_mul]
      omega
    rw [hdiff, geomSum_mul, hn]
    unfold mask32768; rw [pow2_eq]
  conv_lhs => rw [← hfact]
  exact Nat.mul_div_cancel_left _ (Nat.succ_pos _)

lemma land_swarMask_eq_evenLanes (w n x : ℕ) (hw : 0 < w) (hn : n * (2 * w) = 32768) :
    x &&& swarMask w = evenLanes w n x := by
  rw [swarMask_eq_evenLanes w n hw hn]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases h : (evenLanes w n x).testBit i
  · by_contra hne
    have h1 : (x.testBit i && (evenLanes w n mask32768).testBit i) = true := by
      cases h2 : x.testBit i && (evenLanes w n mask32768).testBit i <;> simp_all
    rw [Bool.and_eq_true, evenLanes_testBit w hw] at h1
    have h3 : (evenLanes w n x).testBit i = true :=
      (evenLanes_testBit w hw n x i).mpr ⟨h1.2.1, h1.2.2.1, h1.1⟩
    rw [h] at h3; cases h3
  · rw [evenLanes_testBit w hw] at h
    rw [Bool.and_eq_true]
    refine ⟨h.2.2, (evenLanes_testBit w hw n mask32768 i).mpr ⟨h.1, h.2.1, ?_⟩⟩
    unfold mask32768
    rw [pow2_eq, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega)]

lemma evenLanes_add_step (w B n x : ℕ) (hB : 2 * B < 2 ^ (2 * w))
    (hb : digitsBound w B (2 * n) x) :
    digitSum (2 * w) n (evenLanes w n x + evenLanes w n (x / 2 ^ w)) = digitSum w (2 * n) x ∧
    digitsBound (2 * w) (2 * B) n (evenLanes w n x + evenLanes w n (x / 2 ^ w)) ∧
    evenLanes w n x + evenLanes w n (x / 2 ^ w) < 2 ^ (n * (2 * w)) := by
  induction n generalizing x with
  | zero => simp [evenLanes, digitSum, digitsBound]
  | succ n ih =>
    have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2n] at hb ⊢
    rcases hb with ⟨ha, hb1, hbrest⟩
    have hdiv2 : (x / 2 ^ w) / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, two_mul]
    rw [hdiv2] at hbrest
    have hdiv_comm : (x / 2 ^ w) / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) / 2 ^ w := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
    simp only [evenLanes, digitSum, digitsBound]
    rw [hdiv2, hdiv_comm]
    set a := x % 2 ^ w
    set b := (x / 2 ^ w) % 2 ^ w
    set S := evenLanes w n (x / 2 ^ (2 * w)) + evenLanes w n ((x / 2 ^ (2 * w)) / 2 ^ w)
    have hsum : (a + 2 ^ (2 * w) * evenLanes w n (x / 2 ^ (2 * w))) +
        (b + 2 ^ (2 * w) * evenLanes w n ((x / 2 ^ (2 * w)) / 2 ^ w)) =
        (a + b) + 2 ^ (2 * w) * S := by
      rw [Nat.mul_add]; omega
    rw [hsum]
    have hab : a + b < 2 ^ (2 * w) := by omega
    have hmod : ((a + b) + 2 ^ (2 * w) * S) % 2 ^ (2 * w) = a + b := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hab]
    have hdiv : ((a + b) + 2 ^ (2 * w) * S) / 2 ^ (2 * w) = S := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hab, Nat.zero_add]
    rcases ih (x / 2 ^ (2 * w)) hbrest with ⟨ih_sum, ih_bnd, ih_lt⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hmod, hdiv, ih_sum, Nat.add_assoc]
    · exact ⟨by rw [hmod]; omega, by rw [hdiv]; exact ih_bnd⟩
    · have hpow : 2 ^ ((n + 1) * (2 * w)) = 2 ^ (2 * w) * 2 ^ (n * (2 * w)) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
      rw [hpow]
      have hS : S + 1 ≤ 2 ^ (n * (2 * w)) := ih_lt
      calc (a + b) + 2 ^ (2 * w) * S
          < 2 ^ (2 * w) + 2 ^ (2 * w) * S := by omega
        _ = 2 ^ (2 * w) * (S + 1) := by symm; rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ 2 ^ (2 * w) * 2 ^ (n * (2 * w)) := Nat.mul_le_mul_left _ hS

lemma swarStep_spec (w B n x : ℕ) (hw : 0 < w) (hn : n * (2 * w) = 32768)
    (hB : 2 * B < 2 ^ (2 * w)) (hb : digitsBound w B (2 * n) x) :
    digitSum (2 * w) n (swarStep w x) = digitSum w (2 * n) x ∧
    digitsBound (2 * w) (2 * B) n (swarStep w x) ∧
    swarStep w x < 2 ^ 32768 := by
  unfold swarStep
  dsimp only
  rw [land_swarMask_eq_evenLanes w n x hw hn, land_swarMask_eq_evenLanes w n (x / 2 ^ w) hw hn]
  have h := evenLanes_add_step w B n x hB hb
  rw [hn] at h
  exact h

lemma digitSum_mod (n x : ℕ) (hx : x < 2 ^ (n * 16)) :
    x % 65535 = digitSum 16 n x % 65535 := by
  induction n generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0; simp [digitSum]
  | succ n ih =>
    simp only [digitSum]
    have h2 : (2 : ℕ) ^ 16 = 65536 := by decide
    have hdiv_lt : x / 65536 < 2 ^ (n * 16) := by
      have : 2 ^ ((n + 1) * 16) = 65536 * 2 ^ (n * 16) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, h2, Nat.mul_comm]
      rw [this] at hx
      exact Nat.div_lt_of_lt_mul hx
    rw [h2]
    have hdecomp : x = x % 65536 + 65536 * (x / 65536) := by omega
    have hih := ih (x / 65536) hdiv_lt
    have h65 : (x % 65536 + 65536 * (x / 65536)) % 65535 =
        (x % 65536 + (x / 65536) % 65535) % 65535 := by
      have : 65536 * (x / 65536) = 65535 * (x / 65536) + (x / 65536) := by omega
      rw [this]
      calc (x % 65536 + (65535 * (x / 65536) + x / 65536)) % 65535
          = ((x % 65536 + x / 65536) + 65535 * (x / 65536)) % 65535 := by
            congr 1; omega
        _ = (x % 65536 + x / 65536) % 65535 := Nat.add_mul_mod_self_left _ _ _
        _ = (x % 65536 + (x / 65536) % 65535) % 65535 := by
            rw [Nat.add_mod (x % 65536), Nat.add_mod (x % 65536) ((x / 65536) % 65535), Nat.mod_mod]
    conv_lhs => rw [hdecomp]
    rw [h65, hih, Nat.add_mod (x % 65536), Nat.mod_mod, ← Nat.add_mod]

lemma digitSum_le (w B n x : ℕ) (h : digitsBound w B n x) : digitSum w n x ≤ n * B := by
  induction n generalizing x with
  | zero => simp [digitSum]
  | succ n ih =>
    rcases h with ⟨h1, h2⟩
    simp only [digitSum]
    have := ih (x / 2 ^ w) h2
    rw [Nat.succ_mul]
    omega

lemma digitsBound_one (n x : ℕ) : digitsBound 1 1 n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    refine ⟨?_, ih _⟩
    have := Nat.mod_lt x (show 0 < 2 ^ 1 by decide)
    omega

lemma popcount15_eq_digitSum (x : ℕ) : popcount15 x = digitSum 1 32768 x := by
  unfold popcount15
  have h1 := swarStep_spec 1 1 16384 x (by omega) (by decide) (by decide) (digitsBound_one 32768 x)
  have h2 := swarStep_spec 2 2 8192 _ (by omega) (by decide) (by decide) h1.2.1
  have h3 := swarStep_spec 4 4 4096 _ (by omega) (by decide) (by decide) h2.2.1
  have h4 := swarStep_spec 8 8 2048 _ (by omega) (by decide) (by decide) h3.2.1
  have hlt : swarStep 8 (swarStep 4 (swarStep 2 (swarStep 1 x))) < 2 ^ (2048 * 16) := by
    have heq : 2048 * 16 = 32768 := by decide
    rw [heq]
    exact h4.2.2
  have hmod := digitSum_mod 2048 _ hlt
  have hle := digitSum_le 16 16 2048 _ h4.2.1
  have hsum : digitSum 16 2048 (swarStep 8 (swarStep 4 (swarStep 2 (swarStep 1 x)))) =
      digitSum 1 32768 x := by
    rw [h4.1, h3.1, h2.1, h1.1]
  rw [hmod, hsum]
  exact Nat.mod_eq_of_lt (by omega)

lemma digitSum_one_eq_card (n x : ℕ) :
    digitSum 1 n x = ((Finset.range n).filter (fun i => x.testBit i)).card := by
  induction n generalizing x with
  | zero => simp [digitSum]
  | succ n ih =>
    simp only [digitSum, pow_one]
    rw [Finset.card_filter, Finset.sum_range_succ', ← Finset.card_filter]
    have h0 : (if x.testBit 0 = true then 1 else 0) = x % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    have hshift : (Finset.range n).filter (fun i => x.testBit (i + 1)) =
        (Finset.range n).filter (fun i => (x / 2).testBit i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      rw [Nat.testBit_succ]
    rw [h0, hshift, ← ih (x / 2), Nat.add_comm]

lemma prime_eq_of_popcount (p m : ℕ) (hp_lt : p < 65536) (hp_odd : p % 2 = 1)
    (hp_tb : oddPrimeMask.testBit (p / 2) = true)
    (hpop : popcount15 (oddPrimeMask &&& (pow2 (p / 2) - 1)) + 2 = m) :
    prime m = p := by
  have hq : p / 2 < 32768 := by omega
  have hp_eq : 2 * (p / 2) + 1 = p := by omega
  have hp_pr : p.Prime := by
    have := (oddPrimeMask_testBit (p / 2) hq).mp hp_tb
    rwa [hp_eq] at this
  have h2lt : 2 < p := by
    have := hp_pr.two_le
    omega
  have hcnt : Nat.count Nat.Prime p = m - 1 := by
    rw [Nat.count_eq_card_filter_range]
    have h2mem : 2 ∈ (Finset.range p).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2lt, Nat.prime_two⟩
    have herase : ((Finset.range p).filter Nat.Prime).card =
        (((Finset.range p).filter Nat.Prime).erase 2).card + 1 :=
      (Finset.card_erase_add_one h2mem).symm
    rw [herase]
    have hbij : (((Finset.range p).filter Nat.Prime).erase 2).card =
        ((Finset.range 32768).filter
          (fun i => (oddPrimeMask &&& (pow2 (p / 2) - 1)).testBit i)).card := by
      symm
      apply Finset.card_bij (fun i _ => 2 * i + 1)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, pow2_eq,
          Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq] at hi
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, by omega, (oddPrimeMask_testBit i hi.1).mp hi.2.1⟩
      · intro a _ b _ hab; omega
      · intro r hr
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hr
        have hrodd : r % 2 = 1 := by
          rcases hr.2.2.eq_two_or_odd with rfl | h1
          · exact absurd rfl hr.1
          · exact h1
        refine ⟨r / 2, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_and, pow2_eq,
          Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by omega, ?_, by omega⟩
        rw [oddPrimeMask_testBit (r / 2) (by omega)]
        have : 2 * (r / 2) + 1 = r := by omega
        rw [this]
        exact hr.2.2
    rw [hbij, ← digitSum_one_eq_card, ← popcount15_eq_digitSum]
    omega
  unfold prime
  rw [← hcnt]
  exact Nat.nth_count hp_pr

-- ============================================================
-- Module 4: evalFact soundness
-- ============================================================

lemma totient_mul_prime_of_dvd (p y : ℕ) (hp : p.Prime) (hdvd : p ∣ y) :
    Nat.totient (y * p) = Nat.totient y * p := by
  by_cases hyz : y = 0
  · subst hyz; simp
  · have hpos : 0 < y.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hyz hdvd
    set k := y.factorization p
    have hpk : p ^ k ∣ y := Nat.ordProj_dvd y p
    rcases hpk with ⟨m, hm⟩
    have hcop : Nat.Coprime p m := by
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have hpow : p ^ (k + 1) ∣ y := by
        rcases hpm with ⟨t, ht⟩
        exact ⟨t, by rw [hm, ht, pow_succ, Nat.mul_assoc]⟩
      have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization hyz).mp hpow
      omega
    have hcop1 : Nat.Coprime (p ^ k) m := hcop.pow_left k
    have hcop2 : Nat.Coprime (p ^ (k + 1)) m := hcop.pow_left (k + 1)
    have h1 : y * p = p ^ (k + 1) * m := by
      rw [hm, pow_succ, Nat.mul_right_comm]
    rw [h1, Nat.totient_mul hcop2, Nat.totient_prime_pow hp (Nat.succ_pos k)]
    conv_rhs => rw [hm, Nat.totient_mul hcop1, Nat.totient_prime_pow hp hpos]
    have hks : k - 1 + 1 = k := Nat.sub_add_cancel hpos
    calc p ^ (k + 1 - 1) * (p - 1) * m.totient
        = p ^ k * (p - 1) * m.totient := by simp
      _ = p ^ (k - 1 + 1) * (p - 1) * m.totient := by rw [hks]
      _ = p ^ (k - 1) * (p - 1) * m.totient * p := by
        rw [pow_succ]
        ac_rfl

def evalFact (om rad targetPhi : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | fuel + 1, prev, y, ph, s =>
    if s == 0 then
      if ph == targetPhi then y else 0
    else
      let p := s % rad
      if prev ≤ p && isPrimeFast om p then
        let ph' := if p == prev then ph * p else ph * (p - 1)
        evalFact om rad targetPhi fuel p (y * p) ph' (s / rad)
      else 0

lemma evalFact_sound_aux (rad targetPhi : ℕ) (hrad : rad ≤ 65536) (hrpos : 0 < rad) :
    ∀ fuel prev y ph s,
      0 < y → ph = Nat.totient y →
      (∀ q : ℕ, q.Prime → q ∣ y → q ≤ prev) →
      (prev = 1 ∨ prev ∣ y) →
      0 < evalFact oddPrimeMask rad targetPhi fuel prev y ph s →
      Nat.totient (evalFact oddPrimeMask rad targetPhi fuel prev y ph s) = targetPhi := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [evalFact] at h
  | succ fuel ih =>
    intro prev y ph s hy hph hmax hdvd hpos
    simp only [evalFact] at hpos ⊢
    split_ifs at hpos ⊢ with hs htar hcond hpeq
    · have hEq : ph = targetPhi := beq_iff_eq.mp htar
      rw [← hph, hEq]
    · omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      set p := s % rad
      have hplt : p < 65536 := lt_of_lt_of_le (Nat.mod_lt s hrpos) hrad
      have hp_pr : p.Prime := (isPrimeFast_iff p hplt).mp hcond.2
      have hpe : p = prev := beq_iff_eq.mp hpeq
      have hp_dvd : p ∣ y := by
        rcases hdvd with h1 | h2
        · have := hp_pr.two_le; omega
        · rwa [← hpe] at h2
      apply ih p (y * p) (ph * p) (s / rad)
      · exact Nat.mul_pos hy hp_pr.pos
      · rw [totient_mul_prime_of_dvd p y hp_pr hp_dvd, hph]
      · intro q hq hqyp
        rcases hq.dvd_mul.mp hqyp with hqy | hqp
        · exact le_trans (hmax q hq hqy) hcond.1
        · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hqp)
      · exact Or.inr (dvd_mul_left p y)
      · exact hpos
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      set p := s % rad
      have hplt : p < 65536 := lt_of_lt_of_le (Nat.mod_lt s hrpos) hrad
      have hp_pr : p.Prime := (isPrimeFast_iff p hplt).mp hcond.2
      have hpne : p ≠ prev := by intro h; exact hpeq (beq_iff_eq.mpr h)
      have hndvd : ¬ p ∣ y := by
        intro hpy
        have := hmax p hp_pr hpy
        omega
      have hcop : Nat.Coprime y p := (hp_pr.coprime_iff_not_dvd.mpr hndvd).symm
      apply ih p (y * p) (ph * (p - 1)) (s / rad)
      · exact Nat.mul_pos hy hp_pr.pos
      · rw [Nat.totient_mul hcop, Nat.totient_prime hp_pr, hph]
      · intro q hq hqyp
        rcases hq.dvd_mul.mp hqyp with hqy | hqp
        · exact le_trans (hmax q hq hqy) hcond.1
        · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hq hp_pr).mp hqp)
      · exact Or.inr (dvd_mul_left p y)
      · exact hpos
    · omega

lemma evalFact_sound (rad targetPhi fuel s : ℕ) (hrad : rad ≤ 65536) (hrpos : 0 < rad)
    (hpos : 0 < evalFact oddPrimeMask rad targetPhi fuel 1 1 1 s) :
    Nat.totient (evalFact oddPrimeMask rad targetPhi fuel 1 1 1 s) = targetPhi := by
  apply evalFact_sound_aux rad targetPhi hrad hrpos fuel 1 1 1 s
  · omega
  · exact Nat.totient_one.symm
  · intro q hq hq1
    exact absurd (Nat.eq_one_of_dvd_one hq1) hq.ne_one
  · exact Or.inl rfl
  · exact hpos

-- ============================================================
-- Module 5: Generic tree and block soundness lemmas
-- ============================================================

inductive KTree
  | empty
  | leaf (mask : ℕ)
  | node (l r : KTree)

inductive KCert
  | empty
  | leaf (fks : List ℕ)
  | node (l r : KCert)

def KTree.lookup : ℕ → KTree → ℕ → ℕ
  | _, KTree.empty, _ => 0
  | 0, KTree.leaf m, _ => m
  | _, KTree.leaf _, _ => 0
  | 0, KTree.node _ _, _ => 0
  | d + 1, KTree.node l r, v =>
    if v % 2 == 0 then KTree.lookup d l (v / 2) else KTree.lookup d r (v / 2)

def evalKLeaf (om v : ℕ) (fks : List ℕ) : ℕ :=
  fks.foldl (fun acc f =>
    let k := evalFact om 1024 v 12 1 1 1 f
    if 1 ≤ k && k ≤ 556 then acc ||| pow2 k else acc) 0

def checkKTree (om : ℕ) : ℕ → ℕ → ℕ → KTree → KCert → Bool
  | _, _, _, KTree.empty, KCert.empty => true
  | 0, v, _, KTree.leaf m, KCert.leaf fks => evalKLeaf om v fks == m
  | d + 1, v, bit, KTree.node l r, KCert.node cl cr =>
    checkKTree om d v (2 * bit) l cl && checkKTree om d (v + bit) (2 * bit) r cr
  | _, _, _, _, _ => false

lemma evalKLeaf_foldl (v k : ℕ) (fks : List ℕ) :
    ∀ init : ℕ,
      (fks.foldl (fun acc f =>
        let k0 := evalFact oddPrimeMask 1024 v 12 1 1 1 f
        if 1 ≤ k0 && k0 ≤ 556 then acc ||| pow2 k0 else acc) init).testBit k = true →
      init.testBit k = true ∨ (1 ≤ k ∧ k ≤ 556 ∧ Nat.totient k = v) := by
  induction fks with
  | nil => intro init h; exact Or.inl h
  | cons f rest ih =>
    intro init h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h1 | h2
    · split_ifs at h1 with hc
      · rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · right
          rw [pow2_eq, Nat.testBit_two_pow, decide_eq_true_eq] at h1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          subst h1
          exact ⟨hc.1, hc.2, evalFact_sound 1024 v 12 f (by omega) (by omega) (by omega)⟩
      · exact Or.inl h1
    · exact Or.inr h2

lemma evalKLeaf_sound (v : ℕ) (fks : List ℕ) (k : ℕ)
    (hk : (evalKLeaf oddPrimeMask v fks).testBit k = true) :
    1 ≤ k ∧ k ≤ 556 ∧ Nat.totient k = v := by
  rcases evalKLeaf_foldl v k fks 0 hk with h0 | hok
  · simp at h0
  · exact hok

lemma checkKTree_sound (d v bit : ℕ) (t : KTree) (c : KCert)
    (hchk : checkKTree oddPrimeMask d v bit t c = true)
    (u k : ℕ) (hu : u < 2 ^ d) (hk : (KTree.lookup d t u).testBit k = true) :
    1 ≤ k ∧ k ≤ 556 ∧ Nat.totient k = v + bit * u := by
  induction d generalizing v bit t c u with
  | zero =>
    have hu0 : u = 0 := by simpa using hu
    subst hu0
    cases t <;> cases c <;> simp [checkKTree, KTree.lookup] at hchk hk
    rw [← hchk] at hk
    simpa using evalKLeaf_sound v _ k hk
  | succ d ih =>
    cases t <;> cases c <;> simp [checkKTree, KTree.lookup] at hchk hk
    rcases hchk with ⟨hl, hr⟩
    split_ifs at hk with hev
    · have hres := ih v (2 * bit) _ _ hl (u / 2) (by rw [pow_succ] at hu; omega) hk
      have heq : v + 2 * bit * (u / 2) = v + bit * u := by
        have : 2 * (u / 2) = u := by omega
        calc v + 2 * bit * (u / 2) = v + bit * (2 * (u / 2)) := by
              congr 1; ac_rfl
          _ = v + bit * u := by rw [this]
      rw [heq] at hres
      exact hres
    · have hres := ih (v + bit) (2 * bit) _ _ hr (u / 2) (by rw [pow_succ] at hu; omega) hk
      have heq : v + bit + 2 * bit * (u / 2) = v + bit * u := by
        have : 1 + 2 * (u / 2) = u := by omega
        calc v + bit + 2 * bit * (u / 2) = v + (bit + bit * (2 * (u / 2))) := by
              rw [Nat.add_assoc]; congr 2; ac_rfl
          _ = v + bit * (1 + 2 * (u / 2)) := by
              rw [Nat.mul_add, Nat.mul_one]
          _ = v + bit * u := by rw [this]
      rw [heq] at hres
      exact hres

inductive GTree
  | empty
  | leaf (r : ℕ) (ms : List ℕ) (ys : List ℕ)
  | node (l r : GTree)

def evalGoodKMask (gm : ℕ) (kt : KTree) (r : ℕ) (ms : List ℕ) : ℕ :=
  ms.foldl (fun acc m =>
    if r < m && m - r ≤ 556 && testBitFast gm m then
      acc ||| KTree.lookup 10 kt (m - r)
    else acc) 0

def evalYs (om : ℕ) (base r km : ℕ) (ys : List ℕ) : ℕ :=
  ys.foldl (fun acc f =>
    let y := evalFact om 32768 (4 * r) 16 1 1 1 f
    if 0 < y then
      let shifted :=
        if base ≤ y then (km * pow2 (y - base)) &&& mask2048
        else (km / pow2 (base - y)) &&& mask2048
      acc ||| shifted
    else acc) 0

def evalGTree (om gm : ℕ) (kt : KTree) (base : ℕ) : GTree → ℕ
  | GTree.empty => 0
  | GTree.leaf r ms ys => evalYs om base r (evalGoodKMask gm kt r ms) ys
  | GTree.node l r => evalGTree om gm kt base l ||| evalGTree om gm kt base r

lemma evalGoodKMask_foldl (gm : ℕ) (kt : KTree)
    (hgm : ∀ m, gm.testBit m = true → (prime m - m).Prime ∧ (prime m + m).Prime)
    (hkt : ∀ u k, u < 1024 → (KTree.lookup 10 kt u).testBit k = true →
      1 ≤ k ∧ k ≤ 556 ∧ Nat.totient k = u)
    (r k : ℕ) (ms : List ℕ) :
    ∀ init : ℕ,
      (ms.foldl (fun acc m =>
        if r < m && m - r ≤ 556 && testBitFast gm m then
          acc ||| KTree.lookup 10 kt (m - r)
        else acc) init).testBit k = true →
      init.testBit k = true ∨
        (1 ≤ k ∧ k ≤ 556 ∧
          (prime (Nat.totient k + r) - (Nat.totient k + r)).Prime ∧
          (prime (Nat.totient k + r) + (Nat.totient k + r)).Prime) := by
  induction ms with
  | nil => intro init h; exact Or.inl h
  | cons m rest ih =>
    intro init h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h1 | h2
    · split_ifs at h1 with hc
      · rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · right
          simp only [Bool.and_eq_true, decide_eq_true_eq, testBitFast_eq] at hc
          have ⟨hk1, hk556, hphi⟩ := hkt (m - r) k (by omega) h1
          have hmr : Nat.totient k + r = m := by omega
          rw [hmr]
          have ⟨hp1, hp2⟩ := hgm m hc.2
          exact ⟨hk1, hk556, hp1, hp2⟩
      · exact Or.inl h1
    · exact Or.inr h2

lemma evalGoodKMask_sound (gm : ℕ) (kt : KTree)
    (hgm : ∀ m, gm.testBit m = true → (prime m - m).Prime ∧ (prime m + m).Prime)
    (hkt : ∀ u k, u < 1024 → (KTree.lookup 10 kt u).testBit k = true →
      1 ≤ k ∧ k ≤ 556 ∧ Nat.totient k = u)
    (r : ℕ) (ms : List ℕ) (k : ℕ)
    (hk : (evalGoodKMask gm kt r ms).testBit k = true) :
    1 ≤ k ∧ k ≤ 556 ∧
      (prime (Nat.totient k + r) - (Nat.totient k + r)).Prime ∧
      (prime (Nat.totient k + r) + (Nat.totient k + r)).Prime := by
  rcases evalGoodKMask_foldl gm kt hgm hkt r k ms 0 hk with h0 | hok
  · simp at h0
  · exact hok

lemma evalYs_foldl (base r km i : ℕ)
    (hkm : ∀ k, km.testBit k = true →
      1 ≤ k ∧ k ≤ 556 ∧
        (prime (Nat.totient k + r) - (Nat.totient k + r)).Prime ∧
        (prime (Nat.totient k + r) + (Nat.totient k + r)).Prime)
    (ys : List ℕ) :
    ∀ init : ℕ,
      (ys.foldl (fun acc f =>
        let y := evalFact oddPrimeMask 32768 (4 * r) 16 1 1 1 f
        if 0 < y then
          let shifted :=
            if base ≤ y then (km * pow2 (y - base)) &&& mask2048
            else (km / pow2 (base - y)) &&& mask2048
          acc ||| shifted
        else acc) init).testBit i = true →
      init.testBit i = true ∨
        ∃ k : ℕ, k ≤ 556 ∧ 0 < k ∧ k < base + i ∧ 4 ∣ Nat.totient (base + i - k) ∧
          let m := Nat.totient k + Nat.totient (base + i - k) / 4
          (prime m - m).Prime ∧ (prime m + m).Prime := by
  induction ys with
  | nil => intro init h; exact Or.inl h
  | cons f rest ih =>
    intro init h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h1 | h2
    · split_ifs at h1 with hy hby
      · rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · right
          set y := evalFact oddPrimeMask 32768 (4 * r) 16 1 1 1 f
          have hphiy : Nat.totient y = 4 * r :=
            evalFact_sound 32768 (4 * r) 16 f (by omega) (by omega) hy
          simp only [Nat.testBit_and, pow2_eq, testBit_mul_two_pow,
            Bool.and_eq_true, decide_eq_true_eq] at h1
          set k := i - (y - base)
          have ⟨hk1, hk556, hp1, hp2⟩ := hkm k h1.1.2
          have hsub : base + i - k = y := by omega
          refine ⟨k, hk556, by omega, by omega, ?_, ?_, ?_⟩
          · rw [hsub, hphiy]; exact ⟨r, rfl⟩
          · rw [hsub, hphiy, Nat.mul_div_cancel_left r (by omega)]; exact hp1
          · rw [hsub, hphiy, Nat.mul_div_cancel_left r (by omega)]; exact hp2
      · rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact Or.inl h1
        · right
          set y := evalFact oddPrimeMask 32768 (4 * r) 16 1 1 1 f
          have hphiy : Nat.totient y = 4 * r :=
            evalFact_sound 32768 (4 * r) 16 f (by omega) (by omega) hy
          simp only [Nat.testBit_and, pow2_eq, testBit_div_two_pow,
            Bool.and_eq_true] at h1
          set k := i + (base - y)
          have ⟨hk1, hk556, hp1, hp2⟩ := hkm k h1.1
          have hsub : base + i - k = y := by omega
          refine ⟨k, hk556, by omega, by omega, ?_, ?_, ?_⟩
          · rw [hsub, hphiy]; exact ⟨r, rfl⟩
          · rw [hsub, hphiy, Nat.mul_div_cancel_left r (by omega)]; exact hp1
          · rw [hsub, hphiy, Nat.mul_div_cancel_left r (by omega)]; exact hp2
      · exact Or.inl h1
    · exact Or.inr h2

lemma evalYs_sound (base r km : ℕ) (ys : List ℕ) (i : ℕ)
    (hkm : ∀ k, km.testBit k = true →
      1 ≤ k ∧ k ≤ 556 ∧
        (prime (Nat.totient k + r) - (Nat.totient k + r)).Prime ∧
        (prime (Nat.totient k + r) + (Nat.totient k + r)).Prime)
    (hi : (evalYs oddPrimeMask base r km ys).testBit i = true) :
    ∃ k : ℕ, k ≤ 556 ∧ 0 < k ∧ k < base + i ∧ 4 ∣ Nat.totient (base + i - k) ∧
      let m := Nat.totient k + Nat.totient (base + i - k) / 4
      (prime m - m).Prime ∧ (prime m + m).Prime := by
  rcases evalYs_foldl base r km i hkm ys 0 hi with h0 | hok
  · simp at h0
  · exact hok

lemma evalGTree_sound (gm : ℕ) (kt : KTree)
    (hgm : ∀ m, gm.testBit m = true → (prime m - m).Prime ∧ (prime m + m).Prime)
    (hkt : ∀ u k, u < 1024 → (KTree.lookup 10 kt u).testBit k = true →
      1 ≤ k ∧ k ≤ 556 ∧ Nat.totient k = u)
    (base : ℕ) (t : GTree) (i : ℕ)
    (hi : (evalGTree oddPrimeMask gm kt base t).testBit i = true) :
    ∃ k : ℕ, k ≤ 556 ∧ 0 < k ∧ k < base + i ∧ 4 ∣ Nat.totient (base + i - k) ∧
      let m := Nat.totient k + Nat.totient (base + i - k) / 4
      (prime m - m).Prime ∧ (prime m + m).Prime := by
  induction t with
  | empty => simp [evalGTree] at hi
  | leaf r ms ys =>
    exact evalYs_sound base r (evalGoodKMask gm kt r ms) ys i
      (evalGoodKMask_sound gm kt hgm hkt r ms) hi
  | node l r ihl ihr =>
    simp only [evalGTree, Nat.testBit_or, Bool.or_eq_true] at hi
    rcases hi with hl | hr
    · exact ihl hl
    · exact ihr hr

lemma target_cover_bit (x tgt i : ℕ) (hok : (x &&& tgt == tgt) = true)
    (htgt : tgt.testBit i = true) : x.testBit i = true := by
  have heq : x &&& tgt = tgt := beq_iff_eq.mp hok
  have h1 : (x &&& tgt).testBit i = true := by rw [heq]; exact htgt
  rw [Nat.testBit_and, Bool.and_eq_true] at h1
  exact h1.1

lemma mask2048_testBit (i : ℕ) (hi : i < 2048) : mask2048.testBit i = true := by
  unfold mask2048
  rw [pow2_eq, Nat.testBit_two_pow_sub_one, decide_eq_true hi]

lemma target0_testBit (i : ℕ) (hlo : 59 < i) (hhi : i < 2048) :
    ((pow2 1988 - 1) * pow2 60).testBit i = true := by
  rw [pow2_eq, pow2_eq, testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
  simp [show 60 ≤ i by omega, show i - 60 < 1988 by omega]


-- ============================================================
-- Module 6: Certificate values and reflection checks
-- ============================================================

def oddPrimeMaskVal : ℕ := 0x1801008001840a48104205000a04048061008004200a6802412886100884016022400100810980420c80500012010c02020004404082c00124510830810000102120006090002804400004880c028800048900060205800204021028005024840100040101240000941808129044100908849300a2180412986100804490024812802806104c10912120582014000900020c02000402810900922000c00006c300021900900144200220108041108220040a00240921024840204240025025220000901008000a00a08b0010000102490c02000d308020108148801220a60904048040008840240240004004801240809121224a05200801928008a04a0c801001120060240a60001220044008820000101841100220001220a0090000110902d06180420000420102434014880810806184892904000002090414000112020404084010920400500832000910000190424802c32400014414080420480110000880800100104822012812022400ca20065200040940200141001a04b0030892110c84400000110802906184080884402920424486004c304820a00901165100000008000060224044808248805000804300248049000800140061821221821a0010114000080024c128940301a0100c200125120a04008140028024060100248840121a4400812894110820514000112020c001800848021000204044848060300040a0c22100c021824204a2082110502094000094802484130c160101020245800a48021201840908a0014020c80100086884c10d20424810110910800400820006810c00184022804022106490004180012420080406900d100801244b4892002000414812112c009861204200024100840804101800208044008b60100200021204349000220200844800905300041100a4084400c20014402014000822480800914000920080c90100d028260140b40040124065300129020228804844020001001040a08241004220021040061120008820a4032900510082400894080020c02410014094930580100c008028008004140229005009000a04201860009800144061060105045844028001028044a4810080c12806004014800810420490c120120008a01000a2910c104841000140100000a2130000110430022504080104d02120090080106120024100816004410122400c24086102420180400190022902084804890502082014880990410ca6480080106c100200a0090184102d001048160040000860a08001140304801204060121109040004148104020200208028020009a4000ca0810900006010092002902804510802810c000a4080010092032884484406810c009800040b09800204804208829068004260808101068009204240000861320020140a20141301801a0026002100c04400082990130402034480104102582120c04012000020120c30800d10826094806000000d041800a20140220064a00129908104005840820105001820108208804005220240021840209001004900005120a2404880104102402184830000d00586010034084810884120084912520002010830806402182004494884020404080400106912880480032100100500004004080410424400c328000304a00a0082980812902010c048840020a2104812980020804000c10806400984004420082c201244000a6010430024000422094800000480484112d000020a4810002120522010804086010504420092100000920420410100d10c205100a08100004860100329800024044000048028229020844048820228021044160104100860a0012910d00022020496082522000500010004c204800000041969100040b04220800328841808241065004a0530884010030020400000116d00900014802004430120584834000c00402090012102022c800000021900220840040809041008804040840028304024204209109120060000a4184400520480890884d12420130002004130400400422812d225001a4824084122022430010082c105261040220004121840200b4080c10d240808948808320005100121801108000904229025325020004a01920208204200060864004844000201049021a44304b0104c205000140128809201004104248009028205904a4102022882000434000000c201048900808308224a08200168000200148800000124004148040141121801a0824800800c805004a20101100040a44909864008821104048848008a20008a0800412084010ca0000422802104086880c025044000021961108840340240929108000b00a00101209004340820124209040208808061121a2404c060840321001940800004000065808000101200805940a0910400c820144908140009000204048800205a00a4800002110884480806080c00020004026000912102080c269061104a45200809008104021340301160005004200901844208020240108005108064240240028329060848108104101a60904201141224804244008828228841a0014096120100000484010c009224044821041100a0010812006102124004016890912080420830084820c801340020920300000048000001025805000969060200041840a09104021020a48021821200240100020944104a21304260028000040304200901024801b0020800402c221100848920300804a0c800049009860a0c10084402004190810890d02126400816000820c241a0000000500982004000900522080500892006030480584c201108008000944b4186512020510084884500020520810096830484180000800822886010c00092022180504484092830406404c008040029800344a2004000d204800048104320225300160029208200304861005329040b04b0000520500420c84080c00c021244b20060120844240000020221021800100900300841b0020802912020090084802c205801144000000005a20040149820004a25848a0014d009a2030002184820902400092004520080410c26184112004424000812910484124800010100d021044160060100a0020c00802402920400c24100822424110034094930082080406004800820094000192820502020400190402400020c801140208245800128004021004244821868020224808908040220841908248121320040040a0012d100020104049044008a2024014814020980120890804d120a60a4826086500502404080894032120000c00086112c00000422100c02080020c309041200a2014080912c00c044200028029129824a0cb4000530100480812000c000861804009801104a01840009001100020348241800204820000808068205260208120124009a0090086180c109044100900801325864b0400912000480414020010510802104890892020422014414002c304201204921104009a2020004104502c041008a60908101201900201900228244040840921029041304b0100502000000c948808300804844a0106c000044a4420004832120094810810100580400432810802c201040229004109040a04040041224820008820100200a04844201140028064808260801104000100028848024061008141169224841204a0910520400104c248941001a2410404912c00800184c800168129040b44320041001020808100800304024908160840200201344048808204020908b4186522100430090102400486400012802910086094432084022c06400006804c20084030404910010484180480002822d82080400014020d20520c06092820ca04248101009100804108a2180502820484830810402104180016186112c001340a69020001020948b0002402d000244008024201a21244a01024100260008b6100c028221100b0890110000180406096820c20410080182020900020c84106002c00030802894010d244a0010804410182010094106812524100882804c20582430410890030024430024110102982084430900400000124092090c20024124c90916d020a6400004084410122104826800c02406010000994020480510024082000d820004200800025204044820904208840040100128001060340841005229204140228104101a41804160149208841004869801104061b0004006520c02130c82100820c20080c80106110120030430002810c065008200841324a01208301169008844940260001008801a0c80880102422404004916420126020092900c12880020c820020028241000a60105301820a0004912010800494006812520004130424080400120500c90016800006080892816d001000908060801029241940200009124a04904368000028a41b0420900c10884080814012422820410894184030922184ca01121009204104321024225044008140008104a21200128860220a44040a2892522502020414096400180034c940808108041848a29060100240b00841000320040840140948000200b0812014030c000a0006112c02d02010c00884402c80130c16984010122404810810102102084492100520c040800328141200221104300029228a00904a40008125001b00a4890402ca2500004104c108840240a01109100824940261049101260848928901205045108340028120041144861820224000344800965001801340028024309064a04908028009a44904b0000820c06114010010500522000c008809320a00a4082090810180114820890522800404016184020d004a0c30802002122404430004832026484800084420102520c028029208a04944008800301060840b4016000880104096110c101a24a00820105128864008a6086400c001800048044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e

theorem oddPrimeMask_eq : oddPrimeMask = oddPrimeMaskVal := rfl

def goodMPairs : List (ℕ × ℕ) :=
  [(4, 7), (6, 13), (18, 61), (42, 181), (66, 317), (144, 827), (282, 1831), (384, 2657), (408, 2801), (450, 3181), (522, 3739), (564, 4093), (618, 4561), (672, 5011), (720, 5443), (732, 5531), (744, 5653), (828, 6359), (858, 6659), (1122, 9029), (1308, 10729), (1374, 11383), (1560, 13109), (1644, 13907), (1698, 14489), (1776, 15217), (1848, 15859), (1920, 16603), (2022, 17581), (2304, 20393), (2412, 21499), (2616, 23537), (2766, 25037), (2778, 25169), (2874, 26153), (2958, 26959), (2970, 27077), (3036, 27803), (3042, 27851), (3240, 29921), (3258, 30119), (3354, 31147), (3360, 31183), (3432, 31991), (3540, 33023), (3594, 33577), (3732, 34981), (3918, 36931), (4158, 39511), (4200, 39971), (4236, 40387), (4278, 40849), (4290, 40973), (4350, 41603), (4416, 42227), (4530, 43451), (4554, 43717), (4620, 44449), (4740, 45757), (4908, 47609), (5070, 49339), (5106, 49727), (5544, 54497), (5550, 54541), (5580, 54877), (5592, 55009), (5718, 56401), (5730, 56503), (5754, 56747), (5844, 57697), (5994, 59273)]

def goodMMaskVal : ℕ := 0x40000000000000000000000000000000000001000000000000000000000040000040040000000000000000000000000000001001000000041000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000040000000000000000000000000000000000000001000000000000000000000000000000000000000001000000000000000000000000000001000000000000000040000040000000000000000000000000001000000000000000040000000000000040040000000001000000001000000000040000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000001000000000000000000000000000000000040000000000001000000000000000000000000001000000000000000001040000000000000000000000040001000000000000000000000000000000000000000000000000041000000000000000040040000000000000000000040000000000000000000000040040000000000000000000000000000000000001000000000000000000000000000000000000000000000000001000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000001000000000000000001000000000000000001000000000000000000040000000000001000000000000000000001000000000000000000000000000000000000000000000040000000000000001000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000040000001000000000000000000001001001000000000001000000000000040000000000001000000000040000000000000000040000000001000001000000000000000000000000040000000000000000000000000000000001000000000000000000040000040000040050

def checkGoodM (om : ℕ) : Bool :=
  goodMPairs.all fun (m, p) =>
    m ≥ 2 && p % 2 == 1 && p + m < 65536 &&
    testBitFast om (p / 2) &&
    popcount15 (om &&& (pow2 (p / 2) - 1)) + 2 == m &&
    isPrimeFast om (p - m) && isPrimeFast om (p + m)

def buildGoodMMask : ℕ :=
  goodMPairs.foldl (fun acc mp => acc ||| pow2 mp.1) 0

theorem checkGoodM_eq : checkGoodM oddPrimeMaskVal = true := rfl

theorem goodMMask_eq : buildGoodMMask = goodMMaskVal := rfl

lemma goodMMaskVal_sound (m : ℕ) (hm : goodMMaskVal.testBit m = true) :
    (prime m - m).Prime ∧ (prime m + m).Prime := by
  rw [← goodMMask_eq] at hm
  unfold buildGoodMMask at hm
  rw [foldl_or_testBit (fun mp : ℕ × ℕ => pow2 mp.1) goodMPairs 0 m] at hm
  rcases hm with h0 | ⟨⟨m', p⟩, hmem, htb⟩
  · simp at h0
  · dsimp only at htb
    rw [pow2_eq, Nat.testBit_two_pow, decide_eq_true_eq] at htb
    subst htb
    have hchk : checkGoodM oddPrimeMask = true := by
      rw [oddPrimeMask_eq]
      exact checkGoodM_eq
    unfold checkGoodM at hchk
    have hp := (List.all_eq_true.mp hchk) (m', p) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, testBitFast_eq] at hp
    rcases hp with ⟨⟨⟨⟨⟨⟨hm2, hpodd⟩, hlt⟩, htb_p⟩, hpop⟩, hpm⟩, hpp⟩
    have hpr : prime m' = p :=
      prime_eq_of_popcount p m' (by omega) hpodd htb_p hpop
    rw [hpr]
    exact ⟨(isPrimeFast_iff (p - m') (by omega)).mp hpm,
           (isPrimeFast_iff (p + m') (by omega)).mp hpp⟩

def kTreeVal : KTree := (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node KTree.empty (KTree.node (KTree.leaf 0x10000000500000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x40000001000000000000000001000001000000000010000100000000000100018000000000000000000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x1000000001001000004010000010100000000002000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x10000000000100000010400000100000014000000200000000000000008000000000000000020000002000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x2000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x1000041000100110008000000000000) KTree.empty) (KTree.node (KTree.leaf 0x8000000000000000000000008800000000000000000000020000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x1000000001000000000000100000004010000004000010000010000000000000000000000000000002000080000000000000000000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x100000004000000100000100000104000101000010000040010001000c000000000200000000800002000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x2000000000000080000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x100100008000000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x20800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x1001010500020000) KTree.empty) (KTree.node (KTree.leaf 0x100000000000000000000000000000000008000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x41000000001000000001001001041000000000000100410000000000008010110200200000000000008000000020000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x2000000000000080000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40000001000000001000040000010000100000100300000000008000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x20000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x4000000000000000000000000010000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000) KTree.empty) KTree.empty))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40000001001001001100400010300000000020000000000000000) KTree.empty) KTree.empty) (KTree.node (KTree.node (KTree.leaf 0x1000040000000000000000010000000000000000000000100100200000000000000000008000000000000000000000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x20000000080000002000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x1000000000000004000000000000010400000000000000000002000000020000000000000000000000000000) KTree.empty) KTree.empty) (KTree.node (KTree.node (KTree.leaf 0x200000018104000200000000200000000002000200000000002000020000800000000002000000000000000000000000000000000000000000000000000000000000) KTree.empty) KTree.empty))))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x41118000) (KTree.leaf 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (KTree.node (KTree.leaf 0x100000000000008000000000000000000000000000000000000800000000800000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000000000000000020000000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40001000041041000000404000000114008000208000880002000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x400000000000100000000000000000000000100000008000000000000000008000000800000000000000000000000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40001000004010010408000080020000000000) KTree.empty) (KTree.node (KTree.leaf 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x41000000400000000000000400000400100000000000100000000000000000000200020000000800800000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40000000000000000000000000100000000000008000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x208000000000000000080000000000080000880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x10400000000000000000000000000000000000000000080000000000000020000000000000000000000000000000000000000000000000000000000) KTree.empty) KTree.empty)))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x41041400110208800000000) KTree.empty) (KTree.node (KTree.leaf 0x80000000080000000020000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node KTree.empty (KTree.node (KTree.leaf 0x800000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x1000000000004000000000010400000000000000080000020000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x10004000004000000000000010000000208000000000008000208000000000000000080080000000000000000000000000000000000000000000000000000000000000) KTree.empty) KTree.empty))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40000000000000100000008000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x8000000208000000000000000000800000800000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x4000000000000000000000010000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40040000000000001000001040004000000000500000400000000110008200000000008080000800800000000000000000000000000000000000) KTree.empty) KTree.empty) (KTree.node KTree.empty (KTree.node (KTree.leaf 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))))))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x1520) KTree.empty) (KTree.node (KTree.leaf 0x100000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x40040000000000000000000400000000000010000000000000008200000000020000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))) (KTree.node (KTree.node KTree.empty (KTree.node (KTree.leaf 0x200000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000) KTree.empty) KTree.empty))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40041000000014008200002000000000) KTree.empty) (KTree.node (KTree.leaf 0x20000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x40000000000000000000000000000000000000000100000000000000000000200000000000000000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x800000000020000020000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x400000000000400000000000000000020000020000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x4000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000) KTree.empty) KTree.empty)))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40004100202000000) KTree.empty) (KTree.node (KTree.leaf 0x14000000000000000000000000000000008200000000000000000000020000000000002000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000000000000000000020000000000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40000000040000000000000010000010000008000200000000000000000000000000000000) KTree.empty) KTree.empty) (KTree.node (KTree.node (KTree.leaf 0x100000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x400000000000020000000000000) KTree.empty) KTree.empty) (KTree.node (KTree.node (KTree.leaf 0x4000400000000000004000000000000000200008000000000000002020000002000000000000000000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40000000000000000000000000000100000000000000200000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) KTree.empty)))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x41014202000) KTree.empty) (KTree.node (KTree.leaf 0x400000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x40000000000000000000000000000000000100000000000000000200000000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x2000000020000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))) (KTree.node (KTree.node KTree.empty (KTree.node (KTree.leaf 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x10000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x2000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40000000000100000200000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x200000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000000000000000000000000020000000000000000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40000000040001000000000000004000000000004000000200008000000002000002000000000000000000000000000) KTree.empty) KTree.empty) KTree.empty))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x400000020000000) (KTree.leaf 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) KTree.empty) (KTree.node (KTree.node (KTree.leaf 0x40000000000000000000000000000000004000014000000000000000000200000000000000002002000000000000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40000000000000000000000100000000000200000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x8000000000000000000000000000020000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x4000010000000000000000000000000000008000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000) KTree.empty) KTree.empty))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40040000000400000014000008200020002000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) KTree.empty) (KTree.node KTree.empty (KTree.node (KTree.node (KTree.leaf 0x10000000000000000200000000000008200000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)))))))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x58) KTree.empty) KTree.empty) (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000000000000000800000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x4000000000000000080000000000000000) KTree.empty) KTree.empty) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.node KTree.empty (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) KTree.empty) (KTree.node (KTree.node (KTree.leaf 0x40000000000000000000000000000000000000004000000000000000000008000000000000000000080000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))) (KTree.node KTree.empty (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000) KTree.empty) KTree.empty)))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40004008080000) KTree.empty) KTree.empty) KTree.empty) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000800000000000000000000) KTree.empty) KTree.empty) (KTree.node (KTree.node (KTree.leaf 0x4000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)))) (KTree.node (KTree.node (KTree.node KTree.empty (KTree.node (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000000000000000000000000000800000000000000000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node KTree.empty (KTree.node KTree.empty (KTree.node (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)))))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x400800) (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) KTree.empty) (KTree.node (KTree.node (KTree.leaf 0x4000000000000000000000000000000000080000000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node (KTree.node KTree.empty (KTree.node (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x4004000000002080000000000) KTree.empty) KTree.empty) KTree.empty) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000000000800000000000000000000000000) KTree.empty) KTree.empty) (KTree.node KTree.empty (KTree.node (KTree.leaf 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))))) (KTree.node (KTree.node (KTree.node (KTree.node KTree.empty (KTree.node (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) KTree.empty) (KTree.node (KTree.node KTree.empty (KTree.node (KTree.leaf 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x400000000000000800000000000000) KTree.empty) KTree.empty) (KTree.node KTree.empty (KTree.node (KTree.leaf 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))) (KTree.node (KTree.node KTree.empty (KTree.node (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))))))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x44280) KTree.empty) (KTree.node (KTree.leaf 0x400000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) KTree.empty) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x400000000000000000800000000000000000) KTree.empty) KTree.empty) (KTree.node (KTree.node (KTree.leaf 0x4000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000) KTree.empty) KTree.empty))) (KTree.node (KTree.node (KTree.node KTree.empty (KTree.node (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000000000000000000000000800000000000000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x4000000000000000000000000080000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node KTree.empty (KTree.node (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x400000800000) KTree.empty) KTree.empty) (KTree.node (KTree.node (KTree.leaf 0x4000000000000000000000000000000000000080000000000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node (KTree.node KTree.empty (KTree.node (KTree.leaf 0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x40000000000000000000200000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x800000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node KTree.empty (KTree.node (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))) (KTree.node KTree.empty (KTree.node KTree.empty (KTree.node (KTree.leaf 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)))))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node KTree.empty (KTree.node (KTree.leaf 0x4000000000000000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) KTree.empty) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x4000000000000000000080000000000000000000) KTree.empty) KTree.empty) (KTree.node KTree.empty (KTree.node (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x400000000000800000000000) KTree.empty) KTree.empty) (KTree.node KTree.empty (KTree.node (KTree.leaf 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty))) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x4000000000000000000000000000002000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000) KTree.empty) KTree.empty)))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x4000000080000000) KTree.empty) KTree.empty) KTree.empty) (KTree.node KTree.empty (KTree.node (KTree.node (KTree.leaf 0x4000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)))) (KTree.node (KTree.node KTree.empty (KTree.node (KTree.node (KTree.leaf 0x400000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000) KTree.empty) KTree.empty)) (KTree.node (KTree.node (KTree.node (KTree.leaf 0x4000000000000000000000000000000080000000000000000000000000000000) KTree.empty) (KTree.node (KTree.leaf 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) KTree.empty)) KTree.empty))))))) (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.node (KTree.leaf 0x6) KTree.empty) KTree.empty) KTree.empty) KTree.empty) KTree.empty) KTree.empty) KTree.empty) KTree.empty) KTree.empty))

def kCertVal : KCert := (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node KCert.empty (KCert.node (KCert.leaf [0x101, 0x200802008020080200802, 0x40402, 0x44020080200802]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x1101403, 0x802008020080200802, 0x110080200802, 0x5008020080200802, 0x440500802, 0xc02008020080200802, 0x1100c0200802, 0x500c020080200802, 0x440500c02]) KCert.empty) (KCert.node (KCert.leaf [0x18405]) KCert.empty))) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x4405, 0x2008020080200802, 0x440200802, 0x14020080200802, 0x1101402, 0x3008020080200802, 0x440300802, 0x14030080200802]) KCert.empty) (KCert.node (KCert.leaf [0x1101405]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0xc1, 0x440d, 0x18403, 0x1101c03, 0x30402, 0x6100802, 0x34020080200802, 0x1103402, 0x7008020080200802, 0x440700802, 0xd0140200802]) KCert.empty) (KCert.node (KCert.leaf [0x1c1, 0x7411]) KCert.empty)))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x4403, 0x8020080200802, 0x1100802, 0x50080200802, 0xc020080200802, 0x1100c02, 0x500c0200802]) KCert.empty) (KCert.node (KCert.leaf [0x4c11, 0x12405, 0xd01c05, 0x440300c03, 0x2501403]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x440b, 0xa405, 0xa40200802, 0x2c020080200802, 0x1102c02, 0x14050080200802, 0x2901402, 0xb0140200802, 0xa40300802, 0x2c030080200802]) KCert.empty) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x61, 0x4407, 0x1100c03, 0x18402, 0xd01403, 0xd0080200802, 0x1c020080200802, 0x1101c02, 0x340500802, 0x70140200802, 0x300c020080200802, 0x440300c02, 0xd00c0200802, 0x1c030080200802, 0x140300c0200802, 0x340500c02, 0x70140300802]) KCert.empty) (KCert.node (KCert.leaf [0x161, 0x5c11, 0x16405]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x1c403, 0x1d01403, 0x7100802, 0x1d0080200802]) KCert.empty) (KCert.node (KCert.leaf [0x7c11, 0xa40d]) KCert.empty))))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x11, 0x20080200802, 0x4402, 0x140200802, 0x30080200802, 0x140300802]) KCert.empty) (KCert.node (KCert.leaf [0x4411, 0x22403, 0x8900802]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x9405, 0x12403, 0xd01c03, 0x1301403, 0x4900802, 0x940200802, 0x130080200802, 0x1c0500c03, 0x340700802, 0x2501402, 0x4c0500802, 0x300c030080200802, 0x4900c02, 0x940300802, 0x1300c0200802, 0xd00c0300802, 0x1c0300c0200802, 0x140300c0300802, 0x340700c02]) KCert.empty) (KCert.node (KCert.leaf [0x191, 0xa40b, 0x19405]) KCert.empty))) (KCert.node (KCert.node (KCert.node (KCert.leaf [0xa403, 0x2900802, 0xb01403, 0xb0080200802, 0x50140200802, 0x2c0500802, 0x2900c02, 0xb00c0200802, 0x50140300802, 0x2c0500c02]) KCert.empty) (KCert.node (KCert.leaf [0x151, 0x740d]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0xd405, 0xd40200802, 0x3501402]) KCert.empty) KCert.empty))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x3405, 0x340200802, 0x701403, 0x70080200802, 0xd01402, 0x1c0500802, 0xc030080200802, 0x340300802, 0x700c0200802, 0x500c0300802, 0x1c0500c02]) KCert.empty) KCert.empty) (KCert.node (KCert.node (KCert.leaf [0x16403, 0x1701403, 0x5900802, 0x170080200802, 0x5c0500802, 0x5900c02, 0x1700c0200802]) KCert.empty) (KCert.node (KCert.leaf [0x1b1, 0x940d, 0x12407, 0x1b405]) KCert.empty))) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x71, 0x7405, 0x1c402, 0x740200802, 0x1d01402, 0x740300802]) KCert.empty) KCert.empty) (KCert.node (KCert.node (KCert.leaf [0xf1, 0xa407, 0xf405, 0xd01405, 0x2900c03, 0xb01c05, 0xd02c03, 0x1f01403, 0x3c402, 0xf40200802, 0x2c0500c03, 0x1f0080200802, 0x1c0501403]) KCert.empty) KCert.empty))))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x1403, 0x80200802, 0x500802, 0xc0200802, 0x500c02]) (KCert.leaf [0x209])) (KCert.node (KCert.leaf [0x5c0d, 0x10c05, 0x1701c03, 0x10c0200802]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x89, 0x22402]) KCert.empty) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x49, 0x3407, 0x4c05, 0x9403, 0xd00c03, 0x140300c03, 0x12402, 0x2500802, 0x4c0200802, 0xd01c02, 0x1301402, 0xc0300c0200802, 0x2500c02, 0x4c0300802, 0x340300c02, 0x700c0300802, 0x500c0300c02]) KCert.empty) (KCert.node (KCert.leaf [0x14c05]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0xb01405, 0x19403, 0x140501403, 0x6500802, 0x50140500802, 0x2c0501402]) KCert.empty) (KCert.node (KCert.leaf [0x1c9]) KCert.empty)))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x29, 0x2c05, 0x501403, 0xa402, 0x2c0200802, 0x140500802, 0xb01402, 0x2c0300802, 0x140500c02]) KCert.empty) (KCert.node (KCert.leaf [0x25403]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x7407, 0xac05, 0x701c05, 0x1d00c03, 0xac0200802, 0x701c0200802, 0x1d01c02, 0x2b01402, 0x1c0701402, 0xac0300802, 0x740300c02]) KCert.empty) (KCert.node (KCert.leaf [0x1ac05]) KCert.empty))) (KCert.node (KCert.node (KCert.node (KCert.leaf [0xd403, 0x3500802, 0x3500c02]) KCert.empty) (KCert.node (KCert.leaf [0x7c0d, 0x940b, 0xf407, 0x1301405, 0x2d403, 0x3d00c03]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0xe9, 0xec05, 0x3a402, 0xec0200802]) KCert.empty) KCert.empty)))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x1c05, 0x3403, 0x500c03, 0xd00802, 0x1c0200802, 0x701402, 0x300c0200802, 0xd00c02, 0x1c0300802, 0x140300c02]) KCert.empty) (KCert.node (KCert.leaf [0x119, 0x740b, 0x11c05]) KCert.empty)) (KCert.node KCert.empty (KCert.node (KCert.leaf [0x199, 0x19c05]) KCert.empty))) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x59, 0x5c05, 0x16402, 0x5c0200802, 0x1701402, 0x5c0300802]) KCert.empty) (KCert.node (KCert.leaf [0x2b403]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x4c0d, 0x9407, 0x1b403, 0x2500c03, 0x340300c03, 0x1301c03, 0x500c0300c03, 0x6d00802, 0x1303402, 0x2501c02, 0x4c0700802]) KCert.empty) KCert.empty))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x7403, 0x1d00802, 0x1d00c02]) KCert.empty) (KCert.node (KCert.leaf [0x139, 0xd407, 0x13c05, 0x27403, 0x3500c03, 0xd03403]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0xbc05, 0xbc0200802, 0x2f01402]) KCert.empty) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x340b, 0x7c05, 0x701405, 0xf403, 0x140500c03, 0xb01c03, 0x3d00802, 0x7c0200802, 0xd02c02, 0x2c0700802, 0x1f01402, 0x1c0501402, 0x3d00c02, 0x7c0300802, 0xb00c0300802, 0x50140300c02, 0x2c0700c02]) KCert.empty) KCert.empty) (KCert.node KCert.empty (KCert.node (KCert.leaf [0x7413]) KCert.empty))))))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x5, 0x200802, 0x1402, 0x300802]) KCert.empty) (KCert.node (KCert.leaf [0x20c03, 0x8300802]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x5c07, 0x10c03, 0x1700c03, 0x4300802, 0x1701c02, 0x4300c02, 0x5c0300c02]) KCert.empty) (KCert.node (KCert.leaf [0x185]) KCert.empty))) (KCert.node (KCert.node KCert.empty (KCert.node (KCert.leaf [0x28c03, 0x4c0300c03]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0xc5, 0x31402]) KCert.empty) KCert.empty))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x25, 0x4c03, 0x700c03, 0x9402, 0x1300802, 0x300c0300802, 0x1300c02, 0x1c0300c02]) KCert.empty) (KCert.node (KCert.leaf [0x125]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x14c03, 0x5300802, 0x5300c02]) KCert.empty) (KCert.node (KCert.leaf [0x1a5, 0xac0b, 0x11c07, 0xb01c07]) KCert.empty))) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x65, 0x501405, 0x19402, 0x140501402]) KCert.empty) (KCert.node (KCert.leaf [0x2cc03]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0xe5, 0x39402]) KCert.empty) KCert.empty)))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x1405, 0x2c03, 0xb00802, 0x501402, 0xb00c02]) KCert.empty) (KCert.node (KCert.leaf [0x115, 0xbc07, 0x22c03, 0x2f00c03, 0x45402, 0x8b00802]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x95, 0x25402]) KCert.empty) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.leaf [0xac03, 0x701c03, 0x2b00802, 0x1c0700802, 0x2b00c02, 0x1c0700c02]) KCert.empty) KCert.empty) (KCert.node (KCert.node (KCert.leaf [0x1ac03, 0x6b00802]) KCert.empty) (KCert.node (KCert.leaf [0x13c07]) KCert.empty)))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x35, 0xd402]) KCert.empty) KCert.empty) (KCert.node (KCert.node (KCert.leaf [0xb5, 0x4c0b, 0x7c07, 0x1f00c03, 0x2c0300c03, 0x2d402, 0x1302c02, 0x1f01c02]) KCert.empty) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.leaf [0xec03, 0x3b00802, 0x3b00c02]) KCert.empty) (KCert.node (KCert.leaf [0x175]) KCert.empty)) KCert.empty)))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0xd, 0x1c03, 0x3402, 0x700802, 0xc0300802, 0x700c02]) KCert.empty) (KCert.node (KCert.leaf [0x10d, 0x43402]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x11c03, 0x4700802, 0x4700c02]) KCert.empty) (KCert.node (KCert.leaf [0x18d, 0x5c13, 0x10c07]) KCert.empty))) (KCert.node (KCert.node KCert.empty (KCert.node (KCert.leaf [0x29c03]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x19c03, 0x6700802]) KCert.empty) (KCert.node (KCert.leaf [0x1cd, 0xbc0b]) KCert.empty)))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x5c03, 0x1700802, 0x1700c02]) KCert.empty) (KCert.node (KCert.leaf [0x7c0b, 0x25c03]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0xad, 0x2b402]) KCert.empty) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x6d, 0x4c07, 0x1300c03, 0x1c0300c03, 0x1b402, 0x1301c02, 0xc0300c0300802, 0x4c0300c02, 0x700c0300c02]) KCert.empty) KCert.empty) KCert.empty))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x1d, 0x7402]) (KCert.leaf [0x21d])) KCert.empty) (KCert.node (KCert.node (KCert.leaf [0x9d, 0x340d, 0x13c03, 0x27402, 0x4f00802, 0xd03402, 0x4f00c02]) KCert.empty) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.leaf [0xbc03, 0x2f00802, 0x2f00c02]) KCert.empty) (KCert.node (KCert.leaf [0x15d, 0xec07, 0x3b00c03]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0x5c0b, 0xb02c03, 0x2c0b00802, 0x1702c02]) KCert.empty) KCert.empty))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x3d, 0x2c07, 0x7c03, 0xb00c03, 0xf402, 0x1f00802, 0xb01c02, 0x1f00c02, 0x2c0300c02]) KCert.empty) (KCert.node (KCert.leaf [0x13d]) KCert.empty)) KCert.empty) (KCert.node KCert.empty (KCert.node (KCert.node (KCert.leaf [0xac07, 0x1fc03, 0x2b00c03, 0x1c0700c03, 0x7f00802]) KCert.empty) (KCert.node (KCert.leaf [0x1fd]) KCert.empty)))))))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x3, 0x802, 0xc02]) KCert.empty) KCert.empty) (KCert.node (KCert.node (KCert.leaf [0x83, 0x20c02]) KCert.empty) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x43, 0x10c02]) KCert.empty) KCert.empty) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.node KCert.empty (KCert.leaf [0x223])) KCert.empty) (KCert.node (KCert.node (KCert.leaf [0xa3, 0x300c0300c03, 0x28c02, 0xc0300c0300c02]) KCert.empty) (KCert.node (KCert.leaf [0x1a3]) KCert.empty))) (KCert.node KCert.empty (KCert.node (KCert.node (KCert.leaf [0xe3, 0x38c02]) KCert.empty) KCert.empty)))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x13, 0x300c03, 0x4c02, 0xc0300c02]) KCert.empty) KCert.empty) KCert.empty) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x53, 0x14c02]) KCert.empty) KCert.empty) (KCert.node (KCert.node (KCert.leaf [0xd3, 0x34c02]) KCert.empty) (KCert.node (KCert.leaf [0x1d3]) KCert.empty)))) (KCert.node (KCert.node (KCert.node KCert.empty (KCert.node (KCert.leaf [0x133]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0xb3, 0x2cc02]) KCert.empty) KCert.empty)) (KCert.node KCert.empty (KCert.node KCert.empty (KCert.node (KCert.leaf [0x1f3]) KCert.empty)))))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0xb, 0x2c02]) (KCert.leaf [0x20b])) KCert.empty) (KCert.node (KCert.node (KCert.leaf [0x8b, 0x22c02]) KCert.empty) KCert.empty)) (KCert.node (KCert.node KCert.empty (KCert.node (KCert.leaf [0x14b]) KCert.empty)) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x2b, 0x1c07, 0xac02, 0x701c02]) KCert.empty) KCert.empty) KCert.empty) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x6b, 0x1ac02]) KCert.empty) KCert.empty) (KCert.node KCert.empty (KCert.node (KCert.leaf [0x1eb]) KCert.empty))))) (KCert.node (KCert.node (KCert.node (KCert.node KCert.empty (KCert.node (KCert.leaf [0x11b]) KCert.empty)) KCert.empty) (KCert.node (KCert.node KCert.empty (KCert.node (KCert.leaf [0x15b]) KCert.empty)) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x3b, 0xec02]) KCert.empty) KCert.empty) (KCert.node KCert.empty (KCert.node (KCert.leaf [0x1bb]) KCert.empty))) (KCert.node (KCert.node KCert.empty (KCert.node (KCert.leaf [0x17b]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0xfb, 0x3ec02]) KCert.empty) (KCert.node (KCert.leaf [0x5c17]) KCert.empty))))))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x7, 0xc03, 0x1c02, 0x300c02]) KCert.empty) (KCert.node (KCert.leaf [0x107, 0x41c02]) KCert.empty)) KCert.empty) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x47, 0x11c02]) KCert.empty) KCert.empty) (KCert.node (KCert.node (KCert.leaf [0xc7, 0x31c02]) KCert.empty) KCert.empty))) (KCert.node (KCert.node (KCert.node KCert.empty (KCert.node (KCert.leaf [0x701c07]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0xa7, 0x29c02]) KCert.empty) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x67, 0x19c02]) KCert.empty) (KCert.node (KCert.leaf [0x167]) KCert.empty)) (KCert.node KCert.empty (KCert.node (KCert.leaf [0x1e7]) KCert.empty))))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x17, 0x5c02]) KCert.empty) KCert.empty) (KCert.node (KCert.node (KCert.leaf [0x97, 0x25c02]) KCert.empty) KCert.empty)) (KCert.node (KCert.node KCert.empty (KCert.node (KCert.leaf [0x4c13]) KCert.empty)) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0xc0300c03, 0x300c0300c02]) KCert.empty) (KCert.node (KCert.leaf [0x137]) KCert.empty)) (KCert.node KCert.empty (KCert.node (KCert.leaf [0x1b7]) KCert.empty))) (KCert.node KCert.empty (KCert.node KCert.empty (KCert.node (KCert.leaf [0x1f7]) KCert.empty)))))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node KCert.empty (KCert.node (KCert.leaf [0x10f, 0x43c02]) KCert.empty)) KCert.empty) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x4f, 0x13c02]) KCert.empty) KCert.empty) (KCert.node KCert.empty (KCert.node (KCert.leaf [0x1cf]) KCert.empty)))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x2f, 0xbc02]) KCert.empty) KCert.empty) (KCert.node KCert.empty (KCert.node (KCert.leaf [0x1af]) KCert.empty))) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x2c0b, 0xb02c02]) KCert.empty) (KCert.node (KCert.leaf [0x16f]) KCert.empty)) (KCert.node (KCert.node (KCert.leaf [0xef, 0x3bc02]) KCert.empty) KCert.empty)))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x1f, 0x7c02]) KCert.empty) KCert.empty) KCert.empty) (KCert.node KCert.empty (KCert.node (KCert.node (KCert.leaf [0xdf, 0x37c02]) KCert.empty) (KCert.node (KCert.leaf [0x1df]) KCert.empty)))) (KCert.node (KCert.node KCert.empty (KCert.node (KCert.node (KCert.leaf [0xbf, 0x2fc02]) KCert.empty) KCert.empty)) (KCert.node (KCert.node (KCert.node (KCert.leaf [0x7f, 0x1fc02]) KCert.empty) (KCert.node (KCert.leaf [0x17f]) KCert.empty)) KCert.empty))))))) (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.node (KCert.leaf [0x0, 0x2]) KCert.empty) KCert.empty) KCert.empty) KCert.empty) KCert.empty) KCert.empty) KCert.empty) KCert.empty) KCert.empty))

theorem kTree_ok : checkKTree oddPrimeMaskVal 10 0 1 kTreeVal kCertVal = true := rfl

lemma kTreeVal_sound (u k : ℕ) (hu : u < 1024)
    (hk : (KTree.lookup 10 kTreeVal u).testBit k = true) :
    1 ≤ k ∧ k ≤ 556 ∧ Nat.totient k = u := by
  have hchk : checkKTree oddPrimeMask 10 0 1 kTreeVal kCertVal = true := by
    rw [oddPrimeMask_eq]
    exact kTree_ok
  have h := checkKTree_sound 10 0 1 kTreeVal kCertVal hchk u k (by norm_num; exact hu) hk
  simpa using h

def target0 : ℕ := (pow2 1988 - 1) * pow2 60

def blockTree0 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2 [4, 6, 18, 42, 66, 282, 384, 450, 522] [0x28003, 0x400080010002, 0x140010002, 0x140018002]) (GTree.node (GTree.leaf 4 [6, 144] [0x2000400080010002]) (GTree.leaf 6 [18, 42, 66, 144, 282, 384] [0x68003, 0x140018003, 0x340010002, 0xe00080010002, 0x1c0028002, 0x340018002]))) (GTree.node (GTree.node (GTree.leaf 8 [18, 66, 144, 408, 450] [0x88003, 0x10002000400080010002]) (GTree.leaf 10 [18, 42, 66, 282] [0x58005])) (GTree.node (GTree.leaf 12 [18, 42, 66, 144, 282, 384, 408, 450] [0x68005, 0x1a00080010002, 0x1c0028003, 0x7000400080010002, 0x340028002, 0x18003000400080010002]) (GTree.leaf 18 [42, 66, 144, 282, 384, 450, 522, 564] [0x49, 0x98005, 0x128003, 0x248002, 0x940010002, 0x2600080010002, 0x4c0028002, 0x940018002, 0x1a000c0018002, 0x50006000c0018002])))) (GTree.node (GTree.node (GTree.leaf 20 [42, 66, 282, 408, 450, 522] [0x148003]) (GTree.node (GTree.leaf 22 [42, 66, 282] [0x2e00080010002]) (GTree.leaf 24 [42, 66, 144, 384, 408, 522, 564] [0x61, 0x88007, 0x440018003, 0x308002, 0x340028003, 0xd000400080010002, 0x440038002, 0x1a00140010002, 0x7000a00080010002, 0xc0018002000400080010002, 0x22000c0018002, 0x28003000600080010002, 0x1a00140018002, 0x7000a000c0010002]))) (GTree.node (GTree.node (GTree.leaf 26 [42, 66, 282, 384, 408, 450] [0xd40018002]) (GTree.leaf 30 [42, 66, 282, 408, 450] [0x1c0028005, 0x2c0038003, 0x5000a000c0018002, 0x16001c0018002])) (GTree.node (GTree.leaf 32 [42, 144, 282, 384, 450, 522] [0x440028003, 0x140018002000400080010002]) (GTree.leaf 36 [42, 66, 144, 384, 408, 522] [0x13000600080010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 42 [66, 144, 282, 384, 408, 450, 522, 564] [0x158005, 0x1c0038005, 0x5600080010002, 0x7000e00080010002, 0x740038002, 0xac0028002, 0xe001c0028002, 0x56000c0010002, 0x7000e000c0010002]) (GTree.node (GTree.leaf 44 [66, 144, 282, 522, 564] [0x17000600080010002]) (GTree.leaf 48 [66, 144, 384, 408] [0xc1, 0x308003, 0x440038003, 0x608002, 0x22001c0010002, 0xd000a00080010002, 0x110006000c0010002, 0x68003000400080010002, 0x22001c0018002, 0x140018003000400080010002, 0x38005000600080010002]))) (GTree.node (GTree.node (GTree.leaf 54 [66, 282, 384, 450, 522] [0x368003]) (GTree.leaf 60 [66, 144, 282, 384, 408, 522, 564] [0x340028005, 0x1600140018003, 0x58003000600080010002])) (GTree.node (GTree.leaf 72 [144, 282, 384, 408, 450, 618] [0x248005, 0x22000c0018003, 0x940028003, 0x1a00140018003, 0x98002000400080010002, 0xd000e00080010002, 0x13000a00080010002, 0x110006000c0018002, 0x140018003000600080010002, 0x4a00140018002]) (GTree.leaf 74 [144, 282, 384, 522, 564] [0x2540018002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 84 [144, 282, 384, 408, 450, 522, 564] [0x151, 0xe800d, 0x38007000400080010002, 0x3a001c0010002, 0x7000e00140018002]) (GTree.leaf 90 [144, 282, 384, 450, 522] [0x2d40010002, 0x7c0068002, 0x3e001c0018002])) (GTree.node (GTree.leaf 96 [144, 384, 408, 564, 618] [0x3040010002, 0xc2000c0010002]) (GTree.leaf 108 [144, 384, 408, 450, 564] [0x12800d, 0x1b40028002]))) (GTree.node (GTree.node (GTree.leaf 112 [144, 384, 408, 618] [0xe8011, 0x388005]) (GTree.leaf 114 [144, 282, 384, 408, 450, 522, 618] [0x3940010002])) (GTree.node (GTree.leaf 116 [144, 282, 384, 408, 564, 618] [0x748003]) (GTree.leaf 120 [144, 282, 384, 408, 450, 618] [0xf40028003, 0x3d000400080010002, 0xd001600080010002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 126 [144, 282, 408, 450, 522, 564, 672] [0x3f8005]) (GTree.node (GTree.leaf 128 [144, 384, 408, 618] [0x808003]) (GTree.leaf 132 [144, 282, 384, 408, 564, 618, 672] [0x2e00140018003, 0x43000400080010002, 0x17000e00080010002]))) (GTree.node (GTree.node (GTree.leaf 138 [144, 282, 408, 450, 522, 618] [0x17800d, 0x4540010002]) (GTree.leaf 144 [282, 384, 408, 450, 522, 564] [0x241])) (GTree.node (GTree.leaf 162 [282, 384, 450, 522, 618] [0x128013, 0x518005, 0x1b40018003, 0x4a000c0018003, 0xd0006000c0018003, 0x940098002]) (GTree.leaf 168 [384, 408, 450, 564, 672] [0x2a1, 0x158002000400080010002, 0xac0088002, 0x3a00340010002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 176 [282, 384, 408, 522, 564, 618] [0x2e00440010002]) (GTree.leaf 180 [282, 384, 408, 450, 522, 564, 618, 720] [0x940028005, 0xf40068002])) (GTree.node (GTree.leaf 186 [282, 384, 408, 450, 522, 564, 618, 672, 732] [0xba8003]) (GTree.leaf 210 [282, 408, 450, 522, 618, 672, 732] [0xf801d, 0x23800d, 0x698005, 0xd28003, 0x1a600080010002]))) (GTree.node (GTree.node (GTree.leaf 216 [282, 384, 408, 522, 564, 672, 720] [0x4c0068005]) (GTree.leaf 224 [282, 384, 408, 450, 672, 732, 744] [0x740088003])) (GTree.node (GTree.leaf 234 [282, 384, 450, 522, 564, 618, 672, 720, 732] [0x3a9, 0x1a8013, 0x340068007]) (GTree.leaf 240 [282, 384, 408, 450, 522, 564, 618, 672, 720, 744] [0x1e8011, 0x30800b, 0x788005, 0xa40038005]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 246 [282, 384, 408, 450, 522, 618, 732, 744] [0x29800d]) (GTree.node (GTree.leaf 250 [282, 450, 522] [0x7d8005]) (GTree.leaf 264 [282, 384, 408, 564, 672, 720, 732, 744] [0x5c0068005]))) (GTree.node (GTree.node (GTree.leaf 270 [282, 408, 450, 522, 564, 618, 732] [0x1e8013, 0x36800b, 0x7a000c0018003]) (GTree.leaf 288 [384, 408, 450, 564, 618, 672, 720, 744, 828] [0x481, 0x608007, 0x440068007, 0x1208003])) (GTree.node (GTree.leaf 306 [384, 408, 450, 522, 618, 672, 744, 828] [0x998005]) (GTree.leaf 312 [384, 408, 450, 522, 564, 618, 672, 720, 732, 744, 858] [0x4e1, 0x278011, 0x9c8005])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 324 [384, 408, 450, 522, 564, 618, 672, 720, 732, 744, 828] [0x248013]) (GTree.leaf 330 [384, 408, 450, 522, 618, 672, 828] [0x34005800b, 0xa58005])) (GTree.node (GTree.leaf 336 [384, 408, 564, 618, 672, 720, 732, 744, 858] [0x38800d]) (GTree.leaf 342 [384, 408, 450, 522, 564, 618, 672, 720, 828] [0x728007]))) (GTree.node (GTree.node (GTree.leaf 360 [384, 408, 522, 564, 672, 720, 732, 744, 828, 858] [0x148025]) (GTree.leaf 378 [384, 408, 450, 522, 618, 672, 720, 744, 858] [0x158025, 0x3f800d])) (GTree.node (GTree.leaf 390 [408, 450, 522, 618, 672, 720, 732, 828, 858] [0x4e800b]) (GTree.leaf 402 [408, 450, 522, 564, 618, 672, 732, 744, 858] [0x649])))))))
theorem block0_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 0 blockTree0 &&& target0 == target0) = true := rfl
def blockTree1 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 150 [282, 450, 522, 618, 672] [0x12e000c0010002]) (GTree.leaf 168 [384, 408, 450, 564, 672] [0xe8003000600080010002])) (GTree.node (GTree.leaf 192 [384, 408, 522, 564, 672, 732] [0x11000e00140010002]) (GTree.node (GTree.leaf 200 [282, 384, 408, 450, 618, 720] [0x65000400080010002]) (GTree.leaf 210 [282, 408, 450, 522, 618, 672, 732] [0x16001c0038003, 0x11c0068002])))) (GTree.node (GTree.node (GTree.leaf 216 [282, 384, 408, 522, 564, 672, 720] [0x490006000c0010002, 0x25000e000c0010002]) (GTree.node (GTree.leaf 234 [282, 384, 450, 522, 564, 618, 672, 720, 732] [0xd001a000c0018002]) (GTree.leaf 240 [282, 384, 408, 450, 522, 564, 618, 672, 720, 744] [0x22002c0018003, 0x5200140018003, 0x1e8002000400080010002, 0x3d000a00080010002, 0x22002c0038002, 0x3e00440018002, 0x29000a000c0018002]))) (GTree.node (GTree.leaf 246 [282, 384, 408, 450, 522, 618, 732, 744] [0x14c0038003]) (GTree.node (GTree.leaf 252 [282, 384, 408, 450, 522, 564, 618, 672, 720, 732] [0x7000e00140018003, 0x5600340010002]) (GTree.leaf 264 [282, 384, 408, 564, 672, 720, 732, 744] [0x218003000400080010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 276 [282, 384, 408, 564, 618, 672, 732, 744] [0xbc0068003, 0x22c0028003]) (GTree.node (GTree.leaf 282 [384, 408, 450, 522, 564, 618, 720, 744, 828] [0x23600080010002]) (GTree.leaf 288 [384, 408, 450, 564, 618, 672, 720, 744, 828] [0x1208003, 0x940088003, 0x2200340018003, 0x9040010002, 0x248002000400080010002, 0xc2001c0010002, 0x340038002000400080010002, 0x9040018002, 0x610006000c0010002, 0x248003000400080010002, 0x940018002000400080010002, 0x440018003000600080010002]))) (GTree.node (GTree.leaf 300 [384, 408, 450, 522, 564, 672, 720, 732] [0x1940038003]) (GTree.node (GTree.leaf 306 [384, 408, 450, 522, 618, 672, 744, 828] [0x670006000c0010002]) (GTree.leaf 312 [384, 408, 450, 522, 564, 618, 672, 720, 732, 744, 858] [0xd40038005, 0xd40068003, 0x6a00140018003, 0x27200080010002, 0x278002000400080010002, 0x6800d000400080010002, 0x4f000a00080010002, 0xd001a00140010002])))) (GTree.node (GTree.node (GTree.leaf 324 [384, 408, 450, 522, 564, 618, 672, 720, 732, 744, 828] [0x13000a000c0018003]) (GTree.node (GTree.leaf 330 [384, 408, 450, 522, 618, 672, 828] [0x2e002c0038002]) (GTree.leaf 348 [384, 408, 450, 564, 618, 672, 720, 732, 744, 828] [0xec0038005, 0xec0068003, 0x2ba00080010002]))) (GTree.node (GTree.leaf 360 [384, 408, 522, 564, 672, 720, 732, 744, 828, 858] [0x7c0068005, 0x940058005, 0x26002c0028003]) (GTree.node (GTree.leaf 378 [384, 408, 450, 522, 618, 672, 720, 744, 858] [0x940038007, 0xbd8005, 0x17a8003, 0x1d0006000c0018003, 0xac0098003, 0x26001c0038003, 0x2f600080010002, 0xac0128002, 0x1fc0068002]) (GTree.leaf 390 [408, 450, 522, 618, 672, 720, 732, 828, 858] [0x20c0038003])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 396 [408, 450, 522, 564, 618, 672, 720, 732, 744, 828, 858] [0x248017, 0x17000a000c0018003, 0x31a00080010002, 0x1640098002]) (GTree.leaf 408 [450, 564, 618, 672, 720, 732, 744, 828] [0x2200440018003])) (GTree.node (GTree.leaf 420 [450, 522, 564, 618, 672, 720, 732, 744, 828, 858] [0x158029, 0x1e801d, 0x4640018003, 0xac0148002, 0x3e00740010002, 0x7000e00140028003]) (GTree.node (GTree.leaf 432 [450, 564, 672, 720, 732, 744, 828] [0x2600340028003]) (GTree.leaf 438 [450, 522, 564, 618, 720, 732, 744, 858] [0x36c8002])))) (GTree.node (GTree.node (GTree.leaf 450 [522, 618, 672, 720, 732, 744, 828, 858] [0x5a800b]) (GTree.node (GTree.leaf 468 [522, 564, 618, 672, 720, 732, 744, 828] [0x1a8025, 0x4e800d, 0xd40098003]) (GTree.leaf 480 [522, 564, 618, 672, 720, 732, 744, 828, 858] [0x60800b, 0x3c40028003]))) (GTree.node (GTree.leaf 492 [522, 564, 618, 672, 720, 732, 744, 828, 858] [0x14c0038005]) (GTree.node (GTree.leaf 504 [522, 564, 672, 720, 732, 744, 828] [0x388013, 0x740068007, 0x5440018003, 0xe2000c0018003, 0x1a001c0038005]) (GTree.leaf 516 [522, 564, 618, 672, 720, 732, 744, 828, 858] [0x56800d]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 522 [564, 618, 672, 720, 732, 744, 828, 858] [0x829, 0x5740018003]) (GTree.node (GTree.leaf 528 [564, 672, 720, 732, 744, 828, 858] [0x841, 0x308017]) (GTree.leaf 540 [564, 618, 672, 720, 732, 744, 828] [0x4a002c0018003, 0x7a001c0018003]))) (GTree.node (GTree.leaf 552 [564, 618, 672, 720, 732, 744, 828, 858] [0xbc0068005]) (GTree.node (GTree.leaf 576 [618, 672, 720, 732, 744, 828, 858, 1122] [0x1208005, 0x940088005, 0x1840038005, 0x2408003]) (GTree.leaf 600 [618, 672, 720, 732, 744, 828, 1122] [0x1e8029, 0x78800b, 0xc88007, 0xa40058007, 0x1940038005, 0x1a002c0028005, 0x2588003, 0xa400f8003])))) (GTree.node (GTree.node (GTree.leaf 612 [618, 672, 720, 732, 744, 828] [0x1328005]) (GTree.node (GTree.leaf 648 [672, 720, 732, 744, 828, 858] [0xa21, 0x248025, 0x518011, 0x1b40038005]) (GTree.leaf 660 [672, 720, 732, 744, 828, 858, 1122] [0x7c00b8005]))) (GTree.node (GTree.leaf 684 [720, 732, 744, 828, 1122] [0xe48007]) (GTree.node (GTree.leaf 714 [720, 732, 744, 858, 1122] [0x77800d]) (GTree.leaf 756 [828, 858, 1122] [0x24802b])))))))
theorem block1_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 2048 blockTree1 &&& mask2048 == mask2048) = true := rfl
def blockTree2 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 216 [282, 384, 408, 522, 564, 672, 720] [0x13000e00140018002]) (GTree.leaf 240 [282, 384, 408, 450, 522, 564, 618, 672, 720, 744] [0x2c0028003000600080010002, 0x1c0028005000600080010002])) (GTree.node (GTree.leaf 270 [282, 408, 450, 522, 564, 618, 732] [0x1400280030006000c0018002]) (GTree.node (GTree.leaf 288 [384, 408, 450, 564, 618, 672, 720, 744, 828] [0x70006000c0010002000400080010002, 0xc2001c0018002, 0x340038003000400080010002]) (GTree.leaf 300 [384, 408, 450, 522, 564, 672, 720, 732] [0x1f000a00140018002])))) (GTree.node (GTree.node (GTree.leaf 312 [384, 408, 450, 522, 564, 618, 672, 720, 732, 744, 858] [0x278003000400080010002, 0x35000e000c0010002, 0x13a00140018002, 0xd001a00140018002]) (GTree.leaf 330 [384, 408, 450, 522, 618, 672, 828] [0xb0016001c0018002])) (GTree.node (GTree.leaf 336 [384, 408, 564, 618, 672, 720, 732, 744, 858] [0xa840018002, 0x710006000c0010002]) (GTree.node (GTree.leaf 348 [384, 408, 450, 564, 618, 672, 720, 732, 744, 828] [0x2ba000c0010002, 0x1d8003000600080010002, 0x7600340018002]) (GTree.leaf 354 [384, 408, 450, 522, 564, 618, 720, 732, 858] [0xb140018002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 378 [384, 408, 450, 522, 618, 672, 720, 744, 858] [0x4a001c0038002, 0xe80030006000c0018002, 0x1c00380030006000c0010002, 0x13000e001c0018002]) (GTree.leaf 380 [384, 408, 450, 564, 618, 672, 732, 828, 858] [0x17e00140018002])) (GTree.node (GTree.leaf 388 [408, 564, 720, 732, 744] [0x30a000c0010002]) (GTree.node (GTree.leaf 396 [408, 450, 522, 564, 618, 672, 720, 732, 744, 828, 858] [0x2e00340038002, 0x8600340018002]) (GTree.leaf 420 [450, 522, 564, 618, 672, 720, 732, 744, 828, 858] [0x58007000e00080010002, 0x3a002c0038002, 0x3e00740018002])))) (GTree.node (GTree.node (GTree.leaf 426 [450, 522, 564, 618, 720, 732, 858] [0xd540018002]) (GTree.node (GTree.leaf 432 [450, 564, 672, 720, 732, 744, 828] [0x92001c0028002, 0x368003000400080010002, 0x1a000c0018003000400080010002, 0x25001a000c0010002]) (GTree.leaf 448 [450, 564, 672, 720, 744] [0x1c40088002]))) (GTree.node (GTree.leaf 450 [522, 618, 672, 720, 732, 744, 828, 858] [0x12e001c0010002]) (GTree.node (GTree.leaf 456 [522, 564, 618, 672, 720, 732, 744, 828] [0x39200080010002, 0x392000c0010002]) (GTree.leaf 464 [522, 564, 672, 720, 732, 744] [0xe840018002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 468 [522, 564, 618, 672, 720, 732, 744, 828] [0x4e40038002, 0xea40018002, 0x272000c0018002, 0x9d0006000c0010002]) (GTree.leaf 480 [522, 564, 618, 672, 720, 732, 744, 828, 858] [0x1f002200080010002, 0x29001a00080010002, 0xc200140028002, 0xe00140028002000400080010002, 0x6800b000a00080010002])) (GTree.node (GTree.leaf 504 [522, 564, 672, 720, 732, 744, 828] [0x3f08002, 0xfc40010002, 0x4a00740010002, 0x3a004c0028002, 0x5600340028002]) (GTree.node (GTree.leaf 516 [522, 564, 618, 672, 720, 732, 744, 828, 858] [0x2b40068002]) (GTree.leaf 522 [564, 618, 672, 720, 732, 744, 828, 858] [0x41600080010002])))) (GTree.node (GTree.node (GTree.leaf 528 [564, 672, 720, 732, 744, 828, 858] [0x18400b8002, 0x59000e00080010002]) (GTree.node (GTree.leaf 540 [564, 618, 672, 720, 732, 744, 828] [0x43c0028003, 0x1f000a000c0018003, 0x10f000400080010002, 0x12400f8002]) (GTree.leaf 552 [564, 618, 672, 720, 732, 744, 828, 858] [0x458002000400080010002, 0x178007000400080010002, 0x22a00140010002, 0x8b000a00080010002]))) (GTree.node (GTree.leaf 564 [618, 672, 720, 732, 744, 828, 858] [0x11b000400080010002]) (GTree.node (GTree.leaf 576 [618, 672, 720, 732, 744, 828, 858, 1122] [0x3040038003, 0xc200140018003, 0x48200080010002, 0x2600440028003, 0x13000400080010002000400080010002, 0xc200340010002, 0x11000e00140018003, 0x182001c0010002]) (GTree.leaf 588 [618, 672, 720, 732, 744, 828, 858] [0x5600740010002, 0x18a001c0010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 600 [618, 672, 720, 732, 744, 828, 1122] [0x1940068003, 0x52002c0018003, 0xca00140018003, 0x7a00140028003, 0x12c40010002, 0x4b200080010002, 0x4b8002000400080010002, 0xd000a00140028003, 0xf40148002, 0x52007c0010002, 0x3e002c0028003, 0xca00340010002, 0x3c40058002, 0xf800b000400080010002, 0x65000e00080010002, 0xb000e00140028003]) (GTree.leaf 624 [672, 720, 732, 744, 828, 1122] [0x13c0088003, 0x4e40028003, 0x9e00440010002, 0x6a001c0028003])) (GTree.node (GTree.leaf 648 [672, 720, 732, 744, 828, 858] [0x6c40018003, 0x4a00340018003, 0xda00140018003, 0x680050006000c0018003, 0xda00340010002]) (GTree.node (GTree.leaf 660 [672, 720, 732, 744, 828, 858, 1122] [0x2e001c0028005, 0x14a40010002]) (GTree.leaf 672 [720, 732, 744, 828] [0x1c40038005, 0x3a00440018003, 0xe200340010002])))) (GTree.node (GTree.node (GTree.leaf 684 [720, 732, 744, 828, 1122] [0x26004c0028003, 0x3940068002]) (GTree.node (GTree.leaf 690 [720, 732, 744, 828, 858, 1122] [0x56600080010002]) (GTree.leaf 726 [732, 744, 828, 858, 1122] [0x2d68003]))) (GTree.node (GTree.leaf 1122 [1374, 1560, 1644] [0x2318005]) (GTree.node (GTree.leaf 1206 [1308, 1374, 1644] [0x868013]) (GTree.leaf 1344 [1374, 1560, 1644, 1776, 1848] [0x60801d])))))))
theorem block2_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 4096 blockTree2 &&& mask2048 == mask2048) = true := rfl
def blockTree3 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 336 [384, 408, 564, 618, 672, 720, 732, 744, 858] [0x1d000e00140018002]) (GTree.leaf 360 [384, 408, 522, 564, 672, 720, 732, 744, 828, 858] [0x13001600140018002, 0x1f000e00140018002])) (GTree.node (GTree.leaf 396 [408, 450, 522, 564, 618, 672, 720, 732, 744, 828, 858] [0x43000a000c0018002]) (GTree.node (GTree.leaf 420 [450, 522, 564, 618, 672, 720, 732, 744, 828, 858] [0x1a600140018002, 0x2b000a00140018002]) (GTree.leaf 432 [450, 564, 672, 720, 732, 744, 828] [0x9800d000600080010002, 0x49000e000c0010002, 0x4c0038003000400080010002, 0x4c0028003000600080010002, 0x13001a00140018002])))) (GTree.node (GTree.node (GTree.leaf 462 [522, 564, 618, 672, 732, 744, 828, 858] [0x17000e001c0018002]) (GTree.node (GTree.leaf 468 [522, 564, 618, 672, 720, 732, 744, 828] [0x6a004c0018002, 0x6800d0006000c0010002]) (GTree.leaf 480 [522, 564, 618, 672, 720, 732, 744, 828, 858] [0xf1000600080010002, 0x11000e00140028002, 0x3e000c0010002000400080010002, 0x7a00440018002, 0xc2002c0018002, 0x8800b0006000c0010002, 0x1e200140018002, 0x1e8005000600080010002, 0x1480050006000c0010002, 0x340028005000600080010002]))) (GTree.node (GTree.leaf 492 [522, 564, 618, 672, 720, 732, 744, 828, 858] [0x298003000600080010002, 0x53000e000c0010002, 0x53000a000c0018002]) (GTree.node (GTree.leaf 498 [522, 564, 618, 720, 828, 858] [0x3e6000c0010002]) (GTree.leaf 504 [522, 564, 672, 720, 732, 744, 828] [0xac0018003000400080010002, 0x2b001a000c0010002, 0xe001c0018003000400080010002, 0x158007000600080010002, 0xe80070006000c0010002, 0x7f000a000c0010002, 0x68007000e000c0010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 510 [522, 564, 618, 672, 720, 732, 858] [0xff40018002]) (GTree.node (GTree.leaf 516 [522, 564, 618, 672, 720, 732, 744, 828, 858] [0x15a001c0018002]) (GTree.leaf 522 [564, 618, 672, 720, 732, 744, 828, 858] [0x2ba000c0018002]))) (GTree.node (GTree.leaf 528 [564, 672, 720, 732, 744, 828, 858] [0x2c8003000600080010002, 0x10c0018002000400080010002]) (GTree.node (GTree.leaf 552 [564, 618, 672, 720, 732, 744, 828, 858] [0x2f000e00140010002, 0x115000600080010002, 0x458003000400080010002, 0x2f001a000c0010002, 0x178007000600080010002]) (GTree.leaf 576 [618, 672, 720, 732, 744, 828, 858, 1122] [0x940028002000400080010002, 0x13002200140010002, 0xc2001c0028002, 0x12040018002, 0x482000c0010002, 0x308003000600080010002, 0x1240018002000400080010002, 0x4a000c0010002000400080010002, 0x13000600080010002000400080010002, 0x22000c0018003000400080010002, 0x9200440018002, 0xd0006000c0010002000400080010002, 0x250022000c0010002])))) (GTree.node (GTree.node (GTree.leaf 588 [618, 672, 720, 732, 744, 828, 858] [0x38007000e00140010002]) (GTree.node (GTree.leaf 600 [618, 672, 720, 732, 744, 828, 1122] [0x97000a00080010002, 0x3d000a00140010002, 0xf8005000a00080010002, 0x52002c0038002, 0x68005000a00140010002, 0x7a002c0028002, 0x1f001600140010002, 0x1c0028005000a00080010002, 0xca001c0028002, 0x4b2000c0010002, 0x322000c0018002, 0x4b8003000400080010002, 0x328003000600080010002, 0x52007c0018002, 0x58007000a00140010002, 0xca00340018002]) (GTree.leaf 612 [618, 672, 720, 732, 744, 828] [0x9940028002, 0xce001c0028002, 0x133000600080010002]))) (GTree.node (GTree.leaf 618 [672, 720, 744, 828, 858, 1122] [0x4d6000c0010002]) (GTree.node (GTree.leaf 624 [672, 720, 732, 744, 828, 1122] [0x9d000a00080010002, 0x9e00440018002]) (GTree.leaf 648 [672, 720, 732, 744, 828, 858] [0x13000e00140018003, 0x6d000e00080010002, 0xa3000a00080010002, 0x13001a001c0010002, 0xda001c0028002, 0x362000c0018002, 0x368003000600080010002, 0x2480030006000c0010002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 660 [672, 720, 732, 744, 828, 858, 1122] [0x2e00340058002, 0x29600140010002, 0x3e005c0028002, 0x14a40018002, 0x52a000c0010002, 0x17000e00140028002]) (GTree.node (GTree.leaf 672 [720, 732, 744, 828] [0xe800d000400080010002, 0xe2001c0028002]) (GTree.leaf 684 [720, 732, 744, 828, 1122] [0x13002600140010002]))) (GTree.node (GTree.leaf 780 [828, 858, 1122] [0x13a00140028002]) (GTree.node (GTree.leaf 870 [1122, 1308, 1374] [0x5740058002]) (GTree.leaf 912 [1122, 1308, 1374] [0x3940088002])))) (GTree.node (GTree.node (GTree.leaf 918 [1122, 1374] [0xce004c0010002]) (GTree.node (GTree.leaf 1050 [1122, 1374] [0x11c00f8003]) (GTree.leaf 1212 [1308, 1374, 1560, 1644, 1698] [0x25e8005]))) (GTree.node (GTree.leaf 1230 [1308, 1374, 1560, 1698, 1776] [0x14c00f8003]) (GTree.node (GTree.leaf 1368 [1374, 1560, 1644, 1698, 1776, 1848] [0xe4800d]) (GTree.leaf 1428 [1560, 1644, 1698, 1776, 1848] [0x44802b]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1440 [1560, 1644, 1776, 1848, 1920] [0xa40128005]) (GTree.node (GTree.leaf 1476 [1560, 1644, 1698, 1776, 1848, 2022] [0x298049]) (GTree.leaf 1488 [1560, 1644, 1698, 1776, 1848, 1920] [0x1741]))) (GTree.node (GTree.leaf 1500 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x12c800b]) (GTree.node (GTree.leaf 1554 [1560, 1698, 1776, 1848, 1920, 2022] [0x1849, 0x6f801d]) (GTree.leaf 1584 [1644, 1776, 1848, 1920, 2022] [0xb08013])))) (GTree.node (GTree.node (GTree.leaf 1632 [1644, 1698, 1776, 1848, 1920] [0xcc8011]) (GTree.node (GTree.leaf 1764 [1776, 1848, 1920, 2304] [0x1b91]) (GTree.leaf 1776 [1848, 1920] [0x128800d]))) (GTree.node (GTree.leaf 1792 [1848, 1920] [0x80801d]) (GTree.node (GTree.leaf 1800 [1848, 1920, 2022, 2304] [0x328049, 0xc88013]) (GTree.leaf 1824 [1848, 1920, 2022, 2304] [0xe48011])))))))
theorem block3_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 6144 blockTree3 &&& mask2048 == mask2048) = true := rfl
def blockTree4 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 432 [450, 564, 672, 720, 732, 744, 828] [0x98007000a000c0010002]) (GTree.leaf 480 [522, 564, 618, 672, 720, 732, 744, 828, 858] [0x1600140018003000400080010002, 0xe00140028003000400080010002, 0x6800b000a000c0010002, 0x2c0038005000600080010002])) (GTree.node (GTree.leaf 504 [522, 564, 672, 720, 732, 744, 828] [0x1c00380050006000c0010002]) (GTree.leaf 528 [564, 672, 720, 732, 744, 828, 858] [0x218005000600080010002, 0xb8007000a000c0010002]))) (GTree.node (GTree.node (GTree.leaf 540 [564, 618, 672, 720, 732, 744, 828] [0x2c00380030006000c0010002, 0xf80050006000c0018002, 0x130016001c0018002]) (GTree.leaf 552 [564, 618, 672, 720, 732, 744, 828, 858] [0x22a00140018002, 0x8b000a000c0010002, 0x1780050006000c0010002, 0x2f000e00140018002])) (GTree.node (GTree.leaf 576 [618, 672, 720, 732, 744, 828, 858, 1122] [0x98011000600080010002, 0x61000e000c0010002, 0x440038003000600080010002, 0x280030006000c0010002000400080010002, 0x61000a000c0018002, 0x1a001c0018002000400080010002, 0x940028003000400080010002, 0x4400280030006000c0010002, 0x11001a001c0018002, 0x1a00140018003000400080010002, 0x13002200140018002]) (GTree.leaf 588 [618, 672, 720, 732, 744, 828, 858] [0x1c0038007000600080010002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 600 [618, 672, 720, 732, 744, 828, 1122] [0xf800b000600080010002, 0x65000e000c0010002, 0xa00140028003000600080010002, 0x97000a000c0010002, 0x65000a000c0018002, 0x3d000a00140018002, 0xf8005000a000c0010002, 0x68005000a00140018002, 0x2c00280050006000c0010002]) (GTree.leaf 612 [618, 672, 720, 732, 744, 828] [0x67000e000c0010002, 0x67000a000c0018002])) (GTree.node (GTree.leaf 624 [672, 720, 732, 744, 828, 1122] [0x340068003000400080010002, 0x27200140018002, 0x9d000a000c0010002, 0x278005000600080010002]) (GTree.leaf 636 [672, 720, 732, 744, 828, 858, 1122] [0x6b000a000c0018002]))) (GTree.node (GTree.node (GTree.leaf 648 [672, 720, 732, 744, 828, 858] [0x26000c0018003000400080010002, 0x4400180030006000c0018002, 0x1a000c0018003000600080010002, 0xda00340018002, 0x25001a000c0018002, 0x49000e000c0018002, 0x1280070006000c0010002, 0x4c0038003000600080010002, 0x50006000c0018003000600080010002, 0xa3000a000c0010002, 0x6d000a000c0018002, 0x3400380030006000c0010002, 0x1280050006000c0018002]) (GTree.leaf 660 [672, 720, 732, 744, 828, 858, 1122] [0x2c0058003000600080010002, 0x430016000c0010002, 0xb800b0006000c0010002, 0xd0016002c0018002, 0x29600140018002])) (GTree.node (GTree.leaf 666 [672, 720, 732, 744, 828, 858, 1122] [0x1be001c0018002]) (GTree.leaf 672 [720, 732, 744, 828] [0x382000c0018002, 0x151000600080010002, 0x388003000600080010002, 0x11000e001c0028002, 0xe800d000600080010002]))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 684 [720, 732, 744, 828, 1122] [0x392000c0018002, 0xe50006000c0010002, 0x98013000600080010002]) (GTree.leaf 690 [720, 732, 744, 828, 858, 1122] [0x566000c0010002, 0x116002c0018002])) (GTree.node (GTree.leaf 756 [828, 858, 1122] [0xfe001c0028002]) (GTree.leaf 810 [828, 858, 1122, 1308] [0x656000c0010002, 0x10f0006000c0010002, 0xb50006000c0018002]))) (GTree.node (GTree.node (GTree.leaf 952 [1308] [0xef000a00080010002]) (GTree.leaf 966 [1122, 1308, 1374] [0xf1c0028002])) (GTree.node (GTree.leaf 1014 [1122, 1308, 1374, 1560] [0x13c01a8002]) (GTree.leaf 1032 [1308, 1374] [0xad000e00080010002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1044 [1122, 1308, 1374] [0x3b000a000c0018003]) (GTree.leaf 1056 [1122, 1308, 1560] [0x30400b8002])) (GTree.node (GTree.leaf 1080 [1122, 1308, 1374, 1560] [0x3d002600080010002]) (GTree.leaf 1134 [1374] [0x1b40158002, 0x1fc0128002]))) (GTree.node (GTree.node (GTree.leaf 1188 [1308, 1560, 1644] [0x1240218002]) (GTree.leaf 1200 [1308, 1560, 1698] [0x259000400080010002])) (GTree.node (GTree.leaf 1212 [1308, 1374, 1560, 1644, 1698] [0x97a00080010002, 0x25f000400080010002]) (GTree.node (GTree.leaf 1296 [1308, 1374, 1560, 1644, 1776] [0x6c40038003]) (GTree.leaf 1404 [1560, 1644, 1698, 1776] [0x272000c0018003, 0x6a004c0018003, 0x13a001c0018003]))))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1428 [1560, 1644, 1698, 1776, 1848] [0x19c00e8003]) (GTree.leaf 1440 [1560, 1644, 1776, 1848, 1920] [0x7a00440018003])) (GTree.node (GTree.leaf 1458 [1560, 1698, 1920] [0x5b28003]) (GTree.leaf 1464 [1560, 1644, 1776, 1848, 1920] [0xf440018003]))) (GTree.node (GTree.node (GTree.leaf 1500 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0xd000a00140028005, 0x25c0058005, 0x3e002c0028005, 0x3ec0038005, 0x5dc8003, 0x19400f8003, 0xb000e00140028005]) (GTree.leaf 1512 [1560, 1644, 1776, 1848, 1920] [0xac0128005, 0x1240158003])) (GTree.node (GTree.leaf 1530 [1560, 1698] [0x19c00f8003]) (GTree.leaf 1548 [1560, 1644, 1698, 1776, 1848, 1920] [0x2b40098003])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1560 [1644, 1698, 1776, 1848, 1920, 2022] [0x2740058005, 0x1a00340058005, 0xf401a8003]) (GTree.leaf 1570 [1698] [0x3118005])) (GTree.node (GTree.leaf 1584 [1644, 1776, 1848, 1920, 2022] [0x2c2000c0018003]) (GTree.leaf 1608 [1644, 1776, 1848, 1920] [0x4340038005, 0x6488003]))) (GTree.node (GTree.node (GTree.leaf 1620 [1644, 1698, 1776, 1848, 1920] [0x28c0058005]) (GTree.leaf 1632 [1644, 1698, 1776, 1848, 1920] [0x19c0088005, 0x2240068005])) (GTree.node (GTree.leaf 1650 [1698, 1776, 1848, 1920, 2022] [0x6728003]) (GTree.node (GTree.leaf 1656 [1698, 1776, 1848, 1920, 2022] [0x33c8005, 0x4540038005, 0x6788003]) (GTree.leaf 1662 [1698, 2022] [0x22a8007])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1664 [1776, 1848, 1920, 2022] [0x6808003]) (GTree.leaf 1666 [1698, 1776, 2022] [0x3418005])) (GTree.node (GTree.leaf 1680 [1698, 1776, 1848, 1920, 2022] [0xac008800b, 0xa400e8007, 0x5440028005, 0x1c40058007, 0x22002c0038007, 0x3a00340028005, 0x4640038005]) (GTree.leaf 1698 [1776, 1848, 1920, 2022] [0x3518005]))) (GTree.node (GTree.node (GTree.leaf 1720 [1776, 1848, 1920] [0x2b40058005]) (GTree.leaf 1728 [1776, 1848, 1920, 2022] [0x2408007, 0x94008800d, 0x1840098005])) (GTree.node (GTree.leaf 1776 [1848, 1920] [0x3788005, 0x2540068005]) (GTree.leaf 1800 [1848, 1920, 2022, 2304] [0xf4006800b, 0xa400f8007, 0x1940098005, 0x25c0068005])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1872 [1920, 2022, 2304, 2412] [0x2708007]) (GTree.leaf 1950 [2022, 2412] [0x4b8035])) (GTree.node (GTree.leaf 2160 [2304, 2412, 2616] [0x21c1, 0x10e8011]) (GTree.leaf 2184 [2304, 2412, 2616] [0x9c801d]))) (GTree.node (GTree.node (GTree.leaf 2196 [2304, 2412, 2616] [0x16e800d]) (GTree.leaf 2236 [2412] [0x568035])) (GTree.node (GTree.leaf 2284 [2304, 2412, 2616] [0x23b1]) (GTree.node (GTree.leaf 2340 [2412, 2616, 2778] [0x418049]) (GTree.leaf 2376 [2412, 2616, 2874] [0x368059]))))))))
theorem block4_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 8192 blockTree4 &&& mask2048 == mask2048) = true := rfl
def blockTree5 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 552 [564, 618, 672, 720, 732, 744, 828, 858] [0x2f000e00140018002]) (GTree.node (GTree.leaf 576 [618, 672, 720, 732, 744, 828, 858, 1122] [0x7000a000c0018002000400080010002, 0x88007000a000c0018002, 0x340038005000600080010002]) (GTree.leaf 600 [618, 672, 720, 732, 744, 828, 1122] [0x1f001600140018002, 0x1c0028005000a000c0010002, 0x58007000a00140018002]))) (GTree.node (GTree.leaf 624 [672, 720, 732, 744, 828, 1122] [0x6800d000a000c0010002, 0x35000e00140018002]) (GTree.node (GTree.leaf 640 [672, 720, 732, 744] [0x440028005000600080010002]) (GTree.leaf 648 [672, 720, 732, 744, 828, 858] [0x4c00280030006000c0010002, 0x13001a001c0018002, 0x3400280030006000c0018002, 0xe001400180030006000c0010002, 0x98007000a000c0018002])))) (GTree.node (GTree.node (GTree.leaf 660 [672, 720, 732, 744, 828, 858, 1122] [0xb8005000a000c0018002, 0x170016001c0018002, 0x5800b000a000c0018002]) (GTree.node (GTree.leaf 672 [720, 732, 744, 828] [0x71000a000c0018002, 0x740028003000600080010002, 0x1d001a00140018002, 0xe001c0028003000400080010002]) (GTree.leaf 684 [720, 732, 744, 828, 1122] [0x13002600140018002]))) (GTree.node (GTree.node (GTree.leaf 704 [720, 732, 744, 1122] [0x2e00140018002000400080010002]) (GTree.leaf 720 [732, 744, 828, 858] [0x1e80050006000c0010002, 0x7c0028003000600080010002])) (GTree.node (GTree.leaf 756 [828, 858, 1122] [0x68007000e000c0018002]) (GTree.leaf 792 [828, 858, 1122] [0xc7000a000c0010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 810 [828, 858, 1122, 1308] [0xf80070006000c0018002]) (GTree.node (GTree.leaf 828 [858, 1122, 1308, 1374] [0x11600340018002]) (GTree.leaf 882 [1122] [0x6e6000c0010002]))) (GTree.node (GTree.node (GTree.leaf 966 [1122, 1308, 1374] [0x78e000c0010002]) (GTree.leaf 996 [1122, 1308, 1374] [0x14e001c0028002])) (GTree.node (GTree.leaf 1020 [1122, 1308, 1560] [0xff40028002]) (GTree.leaf 1080 [1122, 1308, 1374, 1560] [0x58007000a000c0018003])))) (GTree.node (GTree.node (GTree.leaf 1102 [1122, 1374] [0x113c0028002]) (GTree.node (GTree.leaf 1152 [1308, 1374, 1560, 1698] [0x49002200080010002, 0x12040028002]) (GTree.leaf 1164 [1308, 1374, 1560, 1644] [0x6140068002]))) (GTree.node (GTree.node (GTree.leaf 1176 [1308, 1374, 1560, 1644, 1698] [0x1c40158002]) (GTree.leaf 1188 [1308, 1560, 1644] [0x6340068002])) (GTree.node (GTree.leaf 1200 [1308, 1560, 1698] [0x7c0058002000400080010002, 0x322001c0010002]) (GTree.leaf 1230 [1308, 1374, 1560, 1698, 1776] [0x14c01e8002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1236 [1308, 1374, 1560, 1644, 1698, 1776] [0x26b000400080010002]) (GTree.node (GTree.leaf 1248 [1308, 1374, 1560, 1644] [0x1a00340010002000400080010002]) (GTree.leaf 1254 [1308, 1374, 1560, 1776] [0x39400b8002]))) (GTree.node (GTree.node (GTree.leaf 1260 [1308, 1560, 1644, 1698] [0x7a00ac0010002, 0x47002600080010002]) (GTree.leaf 1284 [1308, 1560, 1644] [0x283000400080010002])) (GTree.node (GTree.leaf 1296 [1308, 1374, 1560, 1644, 1776] [0xa2200080010002, 0x14600440010002]) (GTree.leaf 1300 [1308, 1560, 1644] [0xa2a00080010002])))) (GTree.node (GTree.node (GTree.leaf 1304 [1308, 1374, 1560] [0x28c40010002]) (GTree.node (GTree.leaf 1320 [1374, 1560, 1644, 1698, 1776] [0xa508002, 0x16401e8002, 0x3c400b8002]) (GTree.leaf 1344 [1374, 1560, 1644, 1776, 1848] [0xa840028003, 0x2b000400080010002000400080010002, 0x7040068002, 0x71001a00080010002]))) (GTree.node (GTree.node (GTree.leaf 1350 [1374, 1560, 1644, 1698, 1848] [0x12e004c0010002]) (GTree.leaf 1360 [1560] [0x2240148002])) (GTree.node (GTree.leaf 1368 [1374, 1560, 1644, 1698, 1776, 1848] [0x7240068002]) (GTree.leaf 1380 [1560, 1644, 1776, 1848, 1920] [0xacc0028003, 0x11600140028003]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1392 [1560, 1644, 1698, 1776, 1848] [0x7600340028003, 0x5740088002]) (GTree.node (GTree.leaf 1404 [1560, 1644, 1698, 1776] [0x2740128002, 0x9e00940010002]) (GTree.leaf 1416 [1560, 1644, 1698, 1776, 1848, 1920] [0x2c440010002]))) (GTree.node (GTree.node (GTree.leaf 1440 [1560, 1644, 1776, 1848, 1920] [0x2d40010002000400080010002, 0x110016001c0018003]) (GTree.leaf 1464 [1560, 1644, 1776, 1848, 1920] [0xb78002000400080010002])) (GTree.node (GTree.leaf 1488 [1560, 1644, 1698, 1776, 1848, 1920] [0xba200080010002, 0xba8002000400080010002]) (GTree.leaf 1500 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x1f600140018003, 0x12e00140028003])))) (GTree.node (GTree.node (GTree.leaf 1512 [1560, 1644, 1776, 1848, 1920] [0x92001c0038003, 0xbd40028003, 0xe80050006000c0018003]) (GTree.node (GTree.leaf 1536 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x3040088003, 0x4040068003]) (GTree.leaf 1560 [1644, 1698, 1776, 1848, 1920, 2022] [0x4e40058003]))) (GTree.node (GTree.node (GTree.leaf 1572 [1644, 1698, 1776, 1848, 1920] [0x41c0068003, 0x20e00140018003]) (GTree.leaf 1590 [1644, 1698, 1920, 2022] [0xd6002c0018003])) (GTree.node (GTree.leaf 1602 [1644, 1698, 2022] [0x2cc0098003, 0x166001c0018003]) (GTree.leaf 1608 [1644, 1776, 1848, 1920] [0x4340068003]))))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1620 [1644, 1698, 1776, 1848, 1920] [0x2d40098003, 0x4a007c0018003, 0x7a004c0018003, 0xda002c0018003]) (GTree.node (GTree.leaf 1632 [1644, 1698, 1776, 1848, 1920] [0x2200440038005]) (GTree.leaf 1650 [1698, 1776, 1848, 1920, 2022] [0x25c00b8003]))) (GTree.node (GTree.node (GTree.leaf 1656 [1698, 1776, 1848, 1920, 2022] [0x4540068003]) (GTree.leaf 1680 [1698, 1776, 1848, 1920, 2022] [0x52001c0038005, 0x6908003, 0x1c400f8003, 0x4640068003, 0x5440058003, 0x3a002c0038005])) (GTree.node (GTree.leaf 1716 [1776, 1848, 1920, 2022] [0x6b48003, 0x10c01a8003, 0x27400b8003]) (GTree.leaf 1728 [1776, 1848, 1920, 2022] [0x6c08003, 0x12040018003, 0x1840128003, 0x3040098003, 0xc200340018003])))) (GTree.node (GTree.node (GTree.leaf 1740 [1776, 1848, 1920, 2022] [0x76001c0028005]) (GTree.node (GTree.leaf 1752 [1776, 1848, 1920, 2022] [0x4940068003]) (GTree.leaf 1760 [1776, 1848, 1920, 2022] [0x2e00440028005]))) (GTree.node (GTree.node (GTree.leaf 1776 [1848, 1920] [0x37c0088003]) (GTree.leaf 1800 [1848, 1920, 2022, 2304] [0x3e00340028005, 0x7a001c0028005])) (GTree.node (GTree.leaf 1806 [1848, 2022, 2304] [0x70e8003]) (GTree.leaf 1824 [1848, 1920, 2022, 2304] [0x13040018003]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1836 [1848, 1920, 2304] [0x4cc0038005]) (GTree.node (GTree.leaf 1848 [1920, 2304] [0x7388003]) (GTree.leaf 1872 [1920, 2022, 2304, 2412] [0x13840018003]))) (GTree.node (GTree.node (GTree.leaf 1944 [2022, 2304, 2412] [0x1b40068007, 0x7988003]) (GTree.leaf 2016 [2022, 2304, 2412] [0x2200340038007])) (GTree.node (GTree.leaf 2040 [2304, 2412] [0x6640028005]) (GTree.leaf 2100 [2304, 2412] [0x11c00f8005])))) (GTree.node (GTree.node (GTree.leaf 2184 [2304, 2412, 2616] [0x13c00e8005]) (GTree.node (GTree.leaf 2268 [2304, 2412, 2616, 2766] [0x17a800d, 0xac009800d]) (GTree.leaf 2292 [2304, 2412, 2616, 2778] [0x47a8005]))) (GTree.node (GTree.node (GTree.leaf 2340 [2412, 2616, 2778] [0x1d4800b, 0xf4006800d]) (GTree.leaf 2376 [2412, 2616, 2874] [0x12400b8007])) (GTree.node (GTree.leaf 2400 [2412, 2616, 2766, 2778] [0x12c8011]) (GTree.leaf 2424 [2616, 2766, 2970] [0x12f8011])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2484 [2616, 2766, 2778, 2970] [0x19e800d]) (GTree.node (GTree.leaf 2496 [2616, 2766, 2778, 2874, 2958, 3036, 3042] [0xd4008800d]) (GTree.leaf 2502 [2766, 2778, 2874, 2958, 2970, 3042] [0x3428007]))) (GTree.node (GTree.node (GTree.leaf 2520 [2616, 2958, 3042] [0x78802b]) (GTree.leaf 2568 [2616, 2766, 2778, 2874, 3036] [0x1ac800d])) (GTree.node (GTree.leaf 2574 [2616, 2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x638035]) (GTree.leaf 2610 [2616, 2766, 2778, 2874, 2958, 2970, 3042] [0x5a803b, 0xae801f])))) (GTree.node (GTree.node (GTree.leaf 2622 [2766, 2778, 2874, 2958, 2970, 3042] [0x72802f]) (GTree.node (GTree.leaf 2646 [2766, 2778, 2874, 2958, 2970, 3042] [0x1b9800d]) (GTree.leaf 2658 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x1bb800d]))) (GTree.node (GTree.node (GTree.leaf 2664 [2766, 2874, 2958, 2970, 3036, 3042] [0x29a1]) (GTree.leaf 2670 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x216800b])) (GTree.node (GTree.leaf 2682 [2766, 2778, 2874, 2958, 2970, 3042] [0x29e9]) (GTree.leaf 2718 [2766, 2778, 2874, 2958, 2970, 3042, 3240, 3258] [0x1c5800d]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2730 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x4e8047, 0x698035, 0x1c7800d, 0x11c006800d, 0x222800b]) (GTree.node (GTree.leaf 2734 [2766, 2778, 2874, 2958, 3240] [0x2ab9]) (GTree.leaf 2754 [2766, 2778, 2874, 2958, 2970, 3036, 3042, 3240, 3258] [0x368067, 0x998025, 0x1328013]))) (GTree.node (GTree.node (GTree.leaf 2760 [2766, 2778, 2958, 2970, 3036, 3042, 3240, 3258] [0x1598011]) (GTree.leaf 2778 [2874, 2958, 2970, 3042, 3240, 3258] [0x2b69])) (GTree.node (GTree.leaf 2790 [2874, 2958, 2970, 3042, 3258] [0xba801f]) (GTree.leaf 2794 [2874, 2958, 2970] [0x2ba9])))) (GTree.node (GTree.node (GTree.leaf 2814 [2874, 2958, 2970, 3036, 3042, 3354, 3360] [0x2bf9, 0x86802b]) (GTree.node (GTree.leaf 2874 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360] [0x2ce9]) (GTree.leaf 2898 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360] [0x2d49, 0x8a802b]))) (GTree.node (GTree.node (GTree.leaf 2910 [2958, 2970, 3036, 3042, 3240, 3258, 3432] [0xc2801f]) (GTree.leaf 2922 [2958, 2970, 3042, 3258, 3354, 3360] [0x2da9])) (GTree.node (GTree.leaf 2964 [2970, 3036, 3042, 3240, 3258, 3360, 3432] [0x728035]) (GTree.leaf 2970 [3036, 3042, 3240, 3258, 3354, 3432] [0x5a8043]))))))))
theorem block5_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 10240 blockTree5 &&& mask2048 == mask2048) = true := rfl
def blockTree6 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 672 [720, 732, 744, 828] [0xe8007000a000c0010002]) (GTree.node (GTree.leaf 696 [720, 732, 744, 828, 858] [0x3b000e00140018002]) (GTree.leaf 720 [732, 744, 828, 858] [0x9800b000a000c0010002]))) (GTree.node (GTree.leaf 768 [828, 1308] [0xd000a000c0010002000400080010002]) (GTree.node (GTree.leaf 990 [1122, 1374] [0x296001c0018002]) (GTree.leaf 996 [1122, 1308, 1374] [0x7ca000c0010002])))) (GTree.node (GTree.node (GTree.leaf 1014 [1122, 1308, 1374, 1560] [0x54a000c0018002]) (GTree.node (GTree.leaf 1134 [1374] [0x3f80030006000c0010002]) (GTree.leaf 1140 [1308, 1560, 1644] [0x23b000600080010002]))) (GTree.node (GTree.leaf 1152 [1308, 1374, 1560, 1698] [0x61000e00140010002]) (GTree.node (GTree.leaf 1200 [1308, 1560, 1698] [0x290016001c0010002]) (GTree.leaf 1212 [1308, 1374, 1560, 1644, 1698] [0x12f40028002, 0x4be00140010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1230 [1308, 1374, 1560, 1698, 1776] [0xa6002c0038002]) (GTree.node (GTree.leaf 1290 [1308, 1374, 1560, 1698, 1776] [0x142c0028002]) (GTree.leaf 1296 [1308, 1374, 1560, 1644, 1776] [0x25001a001c0010002]))) (GTree.node (GTree.leaf 1302 [1308, 1374, 1644, 1698, 1848] [0x145c0028002]) (GTree.node (GTree.leaf 1320 [1374, 1560, 1644, 1698, 1776] [0x6800b001600080010002]) (GTree.leaf 1344 [1374, 1560, 1644, 1776, 1848] [0x740068002000400080010002])))) (GTree.node (GTree.node (GTree.leaf 1350 [1374, 1560, 1644, 1698, 1848] [0x8740058002]) (GTree.node (GTree.leaf 1368 [1374, 1560, 1644, 1698, 1776, 1848] [0x7240068002, 0x26004c0088002]) (GTree.leaf 1380 [1560, 1644, 1776, 1848, 1920] [0x8b001600080010002]))) (GTree.node (GTree.node (GTree.leaf 1386 [1698, 1848] [0x56005c0038002]) (GTree.leaf 1404 [1560, 1644, 1698, 1776] [0x4f002600080010002])) (GTree.node (GTree.leaf 1428 [1560, 1644, 1698, 1776, 1848] [0x112001c0038002]) (GTree.leaf 1440 [1560, 1644, 1776, 1848, 1920] [0x7a00340028003, 0x29004a00080010002, 0xf1000e00080010002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1488 [1560, 1644, 1698, 1776, 1848, 1920] [0x5d40088002]) (GTree.node (GTree.leaf 1500 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x2ee40010002, 0x2ef000400080010002, 0x19401e8002, 0x58005000a00140018003, 0x25c0148002, 0xca007c0010002, 0x38005000a00140028003, 0x9640058002, 0x97001600080010002]) (GTree.leaf 1512 [1560, 1644, 1776, 1848, 1920] [0x56004c0028003, 0xda00740010002, 0x5ec0088002]))) (GTree.node (GTree.leaf 1536 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x301000400080010002, 0x3040010002000400080010002, 0xc200080010002000400080010002, 0x340010002000400080010002000400080010002, 0x20200340010002]) (GTree.node (GTree.leaf 1560 [1644, 1698, 1776, 1848, 1920, 2022] [0x7a00d40010002, 0x9e002c0028003, 0x35003e00080010002, 0x272002c0010002, 0x9d001600080010002]) (GTree.leaf 1584 [1644, 1776, 1848, 1920, 2022] [0x31840010002, 0xc68002000400080010002, 0x1640248002, 0x17001a00140018003, 0x18e00440010002, 0x21800d000400080010002])))) (GTree.node (GTree.node (GTree.leaf 1608 [1644, 1776, 1848, 1920] [0x21a00140018003, 0x32440010002, 0xc9200080010002]) (GTree.node (GTree.leaf 1616 [1644, 1698, 1776, 1848] [0x329000400080010002]) (GTree.leaf 1620 [1644, 1698, 1776, 1848, 1920] [0xca88002, 0xda007c0010002]))) (GTree.node (GTree.leaf 1626 [1644, 1698, 1776, 1848, 1920, 2022] [0x32d40010002]) (GTree.node (GTree.leaf 1632 [1644, 1698, 1776, 1848, 1920] [0x11002200140018003, 0xcc08002, 0xcc8002000400080010002, 0xce00080010002000400080010002]) (GTree.leaf 1636 [1644, 1776, 1848] [0xcca00080010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1644 [1698, 1776, 1848, 1920, 2022] [0xcdc0028003]) (GTree.node (GTree.leaf 1656 [1698, 1776, 1848, 1920, 2022] [0x22a00140018003, 0x5e00340038003]) (GTree.leaf 1668 [1698, 1776, 1848, 1920] [0xd0a00080010002]))) (GTree.node (GTree.leaf 1680 [1698, 1776, 1848, 1920, 2022] [0x3a00340058003, 0x23200140018003, 0x34840010002, 0xd28002000400080010002, 0x3e00740028003, 0x34c0010002000400080010002, 0x1840238002, 0x1c401e8002, 0x8e00340028003, 0xe2007c0010002]) (GTree.node (GTree.leaf 1704 [1776, 1848, 1920] [0xd540028003, 0x355000400080010002]) (GTree.leaf 1716 [1776, 1848, 1920, 2022] [0x8600d40010002])))) (GTree.node (GTree.node (GTree.leaf 1720 [1776, 1848, 1920] [0x15a00140028003]) (GTree.node (GTree.leaf 1728 [1776, 1848, 1920, 2022] [0x182001c0018003, 0x2600440068003, 0xd88002000400080010002, 0x11001a001c0018003]) (GTree.leaf 1740 [1776, 1848, 1920, 2022] [0xd9a00080010002]))) (GTree.node (GTree.node (GTree.leaf 1752 [1776, 1848, 1920, 2022] [0xdb40028003, 0x24a00140018003, 0xdb200080010002]) (GTree.leaf 1776 [1848, 1920] [0x9440038003])) (GTree.node (GTree.leaf 1782 [1848, 1920, 2022, 2304] [0x18e001c0018003, 0x43000e000c0018003]) (GTree.leaf 1872 [1920, 2022, 2304, 2412] [0x4e40068003]))))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1944 [2022, 2304, 2412] [0x25001a000c0018003]) (GTree.node (GTree.leaf 1950 [2022, 2412] [0x20c00f8003]) (GTree.leaf 1980 [2022, 2304, 2412] [0x7a005c0018003]))) (GTree.node (GTree.leaf 2040 [2304, 2412] [0x112002c0018003]) (GTree.node (GTree.leaf 2112 [2304, 2412, 2616] [0x16040018003]) (GTree.leaf 2160 [2304, 2412, 2616] [0x4a00340028005, 0x3c40098003, 0x43c0088003])))) (GTree.node (GTree.node (GTree.leaf 2184 [2304, 2412, 2616] [0x6a00740018003]) (GTree.node (GTree.leaf 2220 [2304, 2412, 2616, 2766] [0x37c0058005, 0x25400f8003]) (GTree.leaf 2340 [2412, 2616, 2778] [0x2740058007]))) (GTree.node (GTree.leaf 2538 [2616, 2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x4f58005]) (GTree.node (GTree.leaf 2562 [2616, 2766, 2778, 2874, 2958, 2970, 3042] [0x3568007]) (GTree.leaf 2598 [2616, 2766, 2778, 2874, 2958, 2970, 3036] [0x3628007]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2610 [2616, 2766, 2778, 2874, 2958, 2970, 3042] [0xec00f8007, 0x82c0028005]) (GTree.node (GTree.leaf 2646 [2766, 2778, 2874, 2958, 2970, 3042] [0x4a001c0038007, 0x52b8005]) (GTree.leaf 2658 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x5318005]))) (GTree.node (GTree.leaf 2670 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x2cc0058007]) (GTree.node (GTree.leaf 2682 [2766, 2778, 2874, 2958, 2970, 3042] [0x37e8007, 0x53d8005]) (GTree.leaf 2698 [2778, 2874, 2958, 2970, 3042] [0x5458005])))) (GTree.node (GTree.node (GTree.leaf 2706 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x5498005]) (GTree.node (GTree.leaf 2730 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x11c006800d, 0x222800b, 0x5558005, 0x88c0028005]) (GTree.leaf 2754 [2766, 2778, 2874, 2958, 2970, 3036, 3042, 3240, 3258] [0x19c0098007]))) (GTree.node (GTree.node (GTree.leaf 2766 [2778, 2874, 2958, 2970, 3036, 3042] [0x5678005]) (GTree.leaf 2802 [2874, 2958, 2970, 3042, 3240, 3258] [0x5798005])) (GTree.node (GTree.leaf 2814 [2874, 2958, 2970, 3036, 3042, 3354, 3360] [0x4340038007]) (GTree.leaf 2838 [2874, 2958, 2970, 3036, 3042, 3258, 3360] [0x1d9800d])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2850 [2874, 2958, 2970, 3042, 3258, 3354] [0x3b68007]) (GTree.node (GTree.leaf 2880 [2958, 3036, 3042, 3240, 3258, 3360] [0x60803d]) (GTree.leaf 2898 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360] [0x1e3800d, 0x3c68007, 0x4540038007]))) (GTree.node (GTree.leaf 2910 [2958, 2970, 3036, 3042, 3240, 3258, 3432] [0x1e5800d]) (GTree.node (GTree.leaf 2922 [2958, 2970, 3042, 3258, 3354, 3360] [0x3ce8007]) (GTree.leaf 2934 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3432] [0x1468013])))) (GTree.node (GTree.node (GTree.leaf 2940 [2958, 2970, 3036, 3042, 3240, 3360] [0xac00e800b]) (GTree.node (GTree.leaf 2946 [2958, 2970, 3042, 3240, 3258, 3354, 3432] [0x1eb800d]) (GTree.leaf 2970 [3036, 3042, 3240, 3258, 3354, 3432] [0x5a8043]))) (GTree.node (GTree.leaf 3000 [3036, 3042, 3240, 3360, 3432, 3540] [0x258800b]) (GTree.node (GTree.leaf 3024 [3036, 3042, 3240, 3354, 3360, 3432] [0x38806d, 0xd8801d]) (GTree.leaf 3078 [3240, 3258, 3354, 3360, 3540] [0x940098013]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3114 [3240, 3258, 3354, 3594] [0x30a9]) (GTree.node (GTree.leaf 3120 [3240, 3258, 3360, 3432, 3540] [0x418061, 0x788035, 0x9c8029, 0x270800b]) (GTree.leaf 3138 [3240, 3258, 3354, 3360, 3432, 3594] [0x3109]))) (GTree.node (GTree.leaf 3144 [3240, 3354, 3360, 3432, 3540] [0x3121]) (GTree.node (GTree.leaf 3168 [3240, 3360, 3432, 3540] [0x608043]) (GTree.leaf 3174 [3240, 3258, 3354, 3540, 3594] [0x8a802f])))) (GTree.node (GTree.node (GTree.leaf 3180 [3240, 3258, 3360, 3432, 3540] [0x212800d]) (GTree.node (GTree.leaf 3234 [3240, 3258, 3354, 3360, 3432, 3540, 3594, 3732] [0x628043]) (GTree.leaf 3240 [3258, 3360, 3432, 3540] [0x5a8049, 0x1958011]))) (GTree.node (GTree.node (GTree.leaf 3288 [3354, 3360, 3432, 3540, 3594] [0x19b8011]) (GTree.leaf 3300 [3354, 3360, 3432, 3540, 3594, 3732] [0x12c8017])) (GTree.node (GTree.leaf 3312 [3354, 3360, 3432, 3540, 3594, 3732] [0x33c1]) (GTree.leaf 3348 [3354, 3360, 3432, 3540, 3732] [0xba8025]))))))))
theorem block6_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 12288 blockTree6 &&& mask2048 == mask2048) = true := rfl
def blockTree7 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1026 [1122, 1308, 1374] [0x130026001c0018002]) (GTree.node (GTree.leaf 1134 [1374] [0x2b0026000c0018002]) (GTree.leaf 1152 [1308, 1374, 1560, 1698] [0x1840018003000400080010002]))) (GTree.node (GTree.leaf 1188 [1308, 1560, 1644] [0x10c0018003000600080010002, 0x43001a000c0018002]) (GTree.node (GTree.leaf 1200 [1308, 1560, 1698] [0x29003e000c0010002, 0x12e00440018002, 0x1e2002c0018002]) (GTree.leaf 1224 [1308, 1374, 1560, 1644] [0x19c0018003000400080010002])))) (GTree.node (GTree.node (GTree.leaf 1236 [1308, 1374, 1560, 1644, 1698, 1776] [0x9aa000c0010002]) (GTree.node (GTree.leaf 1248 [1308, 1374, 1560, 1644] [0x9c8003000400080010002]) (GTree.leaf 1296 [1308, 1374, 1560, 1644, 1776] [0x1240018003000600080010002]))) (GTree.node (GTree.leaf 1320 [1374, 1560, 1644, 1698, 1776] [0xa52000c0010002, 0xa58003000400080010002]) (GTree.node (GTree.leaf 1332 [1374, 1560, 1644, 1698] [0x4a80030006000c0010002]) (GTree.leaf 1344 [1374, 1560, 1644, 1776, 1848] [0x7000e00140010002000400080010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1392 [1560, 1644, 1698, 1776, 1848] [0x7600440038002, 0x3b001a00140010002]) (GTree.node (GTree.leaf 1400 [1560, 1848, 1920] [0x1d001600140028002]) (GTree.leaf 1440 [1560, 1644, 1776, 1848, 1920] [0x3d001a00140010002]))) (GTree.node (GTree.leaf 1482 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x172c0028002]) (GTree.node (GTree.leaf 1488 [1560, 1644, 1698, 1776, 1848, 1920] [0x175000a00080010002]) (GTree.leaf 1500 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0xfb000e00080010002, 0x5de00140010002, 0x3d000a00140028002, 0xf8005000a00140010002, 0xca002c0038002])))) (GTree.node (GTree.node (GTree.leaf 1512 [1560, 1644, 1776, 1848, 1920] [0x17b000a00080010002, 0x2b001a001c0010002]) (GTree.node (GTree.leaf 1520 [1560, 1698, 1776, 1848, 1920, 2022] [0x5f8005000400080010002]) (GTree.leaf 1536 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0xe00080010002000400080010002000400080010002, 0x101000e00080010002, 0x11000e00080010002000400080010002, 0x60200140010002, 0x608005000400080010002, 0x1840028002000400080010002]))) (GTree.node (GTree.leaf 1548 [1560, 1644, 1698, 1776, 1848, 1920] [0x10240038002]) (GTree.node (GTree.leaf 1560 [1644, 1698, 1776, 1848, 1920, 2022] [0x418007000400080010002, 0x278005000a00080010002]) (GTree.leaf 1572 [1644, 1698, 1776, 1848, 1920] [0x62600140010002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1584 [1644, 1776, 1848, 1920, 2022] [0x638005000400080010002]) (GTree.node (GTree.leaf 1608 [1644, 1776, 1848, 1920] [0x21a00340010002]) (GTree.leaf 1620 [1644, 1698, 1776, 1848, 1920] [0x19540028002]))) (GTree.node (GTree.leaf 1632 [1644, 1698, 1776, 1848, 1920] [0x6640088002, 0x112001c0028003, 0x11002200340010002, 0x448007000400080010002]) (GTree.node (GTree.leaf 1650 [1698, 1776, 1848, 1920, 2022] [0x1f0016002c0010002]) (GTree.leaf 1656 [1698, 1776, 1848, 1920, 2022] [0x22a00340010002, 0x115000e00080010002])))) (GTree.node (GTree.node (GTree.leaf 1680 [1698, 1776, 1848, 1920, 2022] [0x3c400e8002, 0x3d003a00080010002, 0x6940088002, 0x1a600440010002, 0x1d001600140018003, 0xf801d000400080010002, 0x23200340010002, 0xa840058002, 0x2a2002c0010002, 0xac0058002000400080010002, 0x1d000e00140028003, 0x119000e00080010002, 0x11c0038002000400080010002]) (GTree.node (GTree.leaf 1704 [1776, 1848, 1920] [0x8e40068002, 0x472001c0010002]) (GTree.leaf 1710 [1776, 1848, 1920, 2022] [0x2fc0128002, 0x8ec0068002]))) (GTree.node (GTree.leaf 1720 [1776, 1848, 1920] [0x6bc0088002]) (GTree.node (GTree.leaf 1728 [1776, 1848, 1920, 2022] [0x1840248002, 0x9200340028003, 0x13002200140018003, 0x182004c0010002, 0x61002600080010002, 0x940068002000400080010002, 0x2600340010002000400080010002, 0x88007000a000c0018003, 0x12040038002]) (GTree.leaf 1752 [1776, 1848, 1920, 2022] [0xdb200080010002, 0x6dc0088002, 0x24a00340010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1772 [1776, 1920, 2022] [0x377000400080010002]) (GTree.node (GTree.leaf 1776 [1848, 1920] [0xde200080010002, 0x1be00440010002]) (GTree.leaf 1782 [1848, 1920, 2022, 2304] [0xdec8002, 0x31c0128002]))) (GTree.node (GTree.leaf 1800 [1848, 1920, 2022, 2304] [0x7a002c0038003, 0x3c400f8002, 0x65002600080010002, 0x13001600140028003, 0xb5001600080010002]) (GTree.node (GTree.leaf 1824 [1848, 1920, 2022, 2304] [0x3940010002000400080010002, 0x1ca00440010002]) (GTree.leaf 1840 [1848, 1920] [0x2f005200080010002])))) (GTree.node (GTree.node (GTree.leaf 1848 [1920, 2304] [0xe708002]) (GTree.node (GTree.leaf 1872 [1920, 2022, 2304, 2412] [0x6a004c0028003, 0x1840278002, 0x9e00340028003, 0x9200d40010002]) (GTree.leaf 1950 [2022, 2412] [0x25c01a8002]))) (GTree.node (GTree.node (GTree.leaf 2112 [2304, 2412, 2616] [0x2e00440068003]) (GTree.leaf 2160 [2304, 2412, 2616] [0x4a002c0038005, 0x6c40058003, 0x4a00340058003])) (GTree.node (GTree.leaf 2196 [2304, 2412, 2616] [0x5bc0068003]) (GTree.leaf 2268 [2304, 2412, 2616, 2766] [0x28c00e8003, 0x5ec0068003, 0xfe00340018003, 0x1d0026000c0018003, 0xda001c0038003]))))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2292 [2304, 2412, 2616, 2778] [0x5fc0068003]) (GTree.node (GTree.leaf 2310 [2412, 2616, 2766, 2778] [0x56002c0058003]) (GTree.leaf 2340 [2412, 2616, 2778] [0x3e00340068003]))) (GTree.node (GTree.leaf 2406 [2412, 2616, 2766, 2778, 2874] [0x9668003]) (GTree.node (GTree.leaf 2454 [2616, 2766, 2778, 2874, 2958] [0x9968003]) (GTree.leaf 2520 [2616, 2958, 3042] [0x1fc0148003])))) (GTree.node (GTree.node (GTree.leaf 2538 [2616, 2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x1a740018003]) (GTree.node (GTree.leaf 2552 [2616, 2778, 2970, 3042] [0x16401d8003]) (GTree.leaf 2574 [2616, 2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x13c0218003]))) (GTree.node (GTree.leaf 2592 [2616, 2874, 2958, 2970] [0xc10006000c0018003]) (GTree.node (GTree.leaf 2598 [2616, 2766, 2778, 2874, 2958, 2970, 3036] [0xa268003, 0x1b140018003]) (GTree.leaf 2618 [2766, 2778, 2874, 2970, 3036, 3042] [0xa3a8003]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2646 [2766, 2778, 2874, 2958, 2970, 3042] [0xc50006000c0018003]) (GTree.node (GTree.leaf 2700 [2766, 2778, 2970, 3036, 3042, 3240] [0x43c0058005]) (GTree.leaf 2760 [2766, 2778, 2958, 2970, 3036, 3042, 3240, 3258] [0xf40178005, 0x4540058005]))) (GTree.node (GTree.leaf 2772 [2778, 2874, 2970, 3036, 3042, 3240, 3258] [0x10c0158005]) (GTree.node (GTree.leaf 2842 [2874, 2958, 2970, 3042] [0x58d8005]) (GTree.leaf 2850 [2874, 2958, 2970, 3042, 3258, 3354] [0x8ec0028005, 0x2fc0058007])))) (GTree.node (GTree.node (GTree.leaf 2862 [2874, 2958, 2970, 3042, 3240, 3258, 3360] [0x1ac0098007]) (GTree.node (GTree.leaf 2880 [2958, 3036, 3042, 3240, 3258, 3360] [0x18400f8005, 0x3c40068005, 0x4a00440028005]) (GTree.leaf 2916 [2958, 2970, 3036, 3042, 3240, 3258, 3354] [0x28c0098005]))) (GTree.node (GTree.node (GTree.leaf 2940 [2958, 2970, 3036, 3042, 3240, 3360] [0x52001c0038007, 0x11c0158005]) (GTree.leaf 2952 [2958, 2970, 3036, 3240, 3258, 3360, 3432] [0x14c0128005])) (GTree.node (GTree.leaf 2970 [3036, 3042, 3240, 3258, 3354, 3432] [0x10c00f8007]) (GTree.leaf 3000 [3036, 3042, 3240, 3360, 3432, 3540] [0x194006800b, 0x9640028005, 0x19400f8005])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 3024 [3036, 3042, 3240, 3354, 3360, 3432] [0x9400e800d, 0x1c40098007, 0x1b400e8005]) (GTree.node (GTree.leaf 3030 [3036, 3042, 3240, 3258, 3354, 3360] [0x97c0028005]) (GTree.leaf 3036 [3042, 3240, 3258, 3360, 3432, 3540] [0x22c00b8005]))) (GTree.node (GTree.leaf 3042 [3240, 3258, 3354, 3540] [0x3f68007, 0x1a00340068007]) (GTree.node (GTree.leaf 3078 [3240, 3258, 3354, 3360, 3540] [0x4028007]) (GTree.leaf 3120 [3240, 3258, 3360, 3432, 3540] [0x4108007, 0x6188005])))) (GTree.node (GTree.node (GTree.leaf 3162 [3240, 3258, 3354, 3360, 3432, 3540, 3594] [0x62d8005]) (GTree.node (GTree.leaf 3168 [3240, 3360, 3432, 3540] [0x9400b8011, 0x4208007, 0x10c008800d, 0x6308005]) (GTree.leaf 3180 [3240, 3258, 3360, 3432, 3540] [0x6368005]))) (GTree.node (GTree.leaf 3192 [3240, 3258, 3354, 3360, 3432, 3540, 3732] [0x4288007]) (GTree.node (GTree.leaf 3210 [3240, 3258, 3354, 3360, 3432, 3540, 3594, 3732] [0x42e8007]) (GTree.leaf 3216 [3240, 3258, 3354, 3360, 3432, 3540, 3594] [0x6488005]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3240 [3258, 3360, 3432, 3540] [0x9400f800d, 0xf4009800d, 0x4388007, 0x1b4006800b, 0xf40128007, 0x12400f8007]) (GTree.node (GTree.leaf 3288 [3354, 3360, 3432, 3540, 3594] [0x224800d]) (GTree.leaf 3300 [3354, 3360, 3432, 3540, 3594, 3732] [0x294800b, 0xf400b800b]))) (GTree.node (GTree.leaf 3312 [3354, 3360, 3432, 3540, 3594, 3732] [0xbc0098011]) (GTree.node (GTree.leaf 3348 [3354, 3360, 3432, 3540, 3732] [0x22e800d]) (GTree.leaf 3360 [3432, 3540, 3732] [0xa400e800d, 0x11c008800d])))) (GTree.node (GTree.node (GTree.leaf 3402 [3432, 3540, 3594, 3732] [0xf3801d]) (GTree.node (GTree.leaf 3432 [3540, 3594, 3732, 3918] [0xd400b800d]) (GTree.leaf 3492 [3540, 3594, 3732] [0xc28025]))) (GTree.node (GTree.node (GTree.leaf 3762 [3918, 4158, 4200] [0x728043]) (GTree.leaf 3774 [3918, 4158, 4236, 4278] [0x4a8067])) (GTree.node (GTree.leaf 3840 [3918, 4200, 4236, 4278] [0x3c01]) (GTree.leaf 3978 [4158, 4200, 4278, 4290, 4350, 4416] [0x3e29]))))))))
theorem block7_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 14336 blockTree7 &&& mask2048 == mask2048) = true := rfl
def blockTree8 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1080 [1122, 1308, 1374, 1560] [0x1f002600140018002]) (GTree.leaf 1124 [1308, 1374, 1644] [0x46600140018002])) (GTree.node (GTree.leaf 1200 [1308, 1560, 1698] [0x7c0058003000400080010002]) (GTree.node (GTree.leaf 1224 [1308, 1374, 1560, 1644] [0x67001a000c0010002, 0x89000e000c0018002]) (GTree.leaf 1248 [1308, 1374, 1560, 1644] [0x1a00340018002000400080010002])))) (GTree.node (GTree.node (GTree.leaf 1260 [1308, 1560, 1644, 1698] [0x3d000e001c0018002]) (GTree.node (GTree.leaf 1296 [1308, 1374, 1560, 1644, 1776] [0x490026000c0010002]) (GTree.leaf 1320 [1374, 1560, 1644, 1698, 1776] [0x3d002e000c0010002, 0x16002c0018003000400080010002]))) (GTree.node (GTree.leaf 1328 [1374, 1560, 1644, 1776, 1848] [0x29840018002]) (GTree.node (GTree.leaf 1344 [1374, 1560, 1644, 1776, 1848] [0x2a1000600080010002]) (GTree.leaf 1350 [1374, 1560, 1644, 1698, 1848] [0x3280030006000c0018002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1404 [1560, 1644, 1698, 1776] [0x4e80030006000c0010002]) (GTree.node (GTree.leaf 1416 [1560, 1644, 1698, 1776, 1848, 1920] [0x2c440018002]) (GTree.leaf 1430 [1560, 1698, 1776, 1848, 1920] [0x2cb40018002]))) (GTree.node (GTree.leaf 1440 [1560, 1644, 1776, 1848, 1920] [0x4c0058005000400080010002]) (GTree.node (GTree.leaf 1464 [1560, 1644, 1776, 1848, 1920] [0xb78003000400080010002]) (GTree.leaf 1488 [1560, 1644, 1698, 1776, 1848, 1920] [0xba2000c0010002, 0xba8003000400080010002])))) (GTree.node (GTree.node (GTree.leaf 1500 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x68005000a00140028002, 0x12e002c0028002, 0x1f001600140028002, 0x2ee40018002, 0x7d8003000600080010002]) (GTree.node (GTree.leaf 1536 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0xc200440028002, 0x1c0028002000400080010002000400080010002]) (GTree.leaf 1560 [1644, 1698, 1776, 1848, 1920, 2022] [0x350016001c0010002, 0x6800d000a00140010002, 0x10600340028002]))) (GTree.node (GTree.leaf 1584 [1644, 1776, 1848, 1920, 2022] [0xb200340038002]) (GTree.node (GTree.leaf 1632 [1644, 1698, 1776, 1848, 1920] [0x88011000e00080010002, 0x19c0028002000400080010002, 0xce00440028002, 0x11200340028002]) (GTree.leaf 1656 [1698, 1776, 1848, 1920, 2022] [0x19e40028002, 0x5e00940028002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1680 [1698, 1776, 1848, 1920, 2022] [0x5600440058002, 0x1d001a002c0010002, 0x1a5000a00080010002, 0x2a200140028002, 0x698005000400080010002, 0x8e00440038002, 0xac0028005000400080010002, 0x16001c0038002000400080010002, 0xe2002c0038002, 0x5600a40028002, 0x7a00740028002, 0xe800b000e00080010002, 0x1f003a00140010002]) (GTree.node (GTree.leaf 1728 [1776, 1848, 1920, 2022] [0x12040038002, 0x1240038002000400080010002, 0x4a00440068002, 0x9200440038002, 0x1b40028002000400080010002, 0x98011000e00080010002]) (GTree.leaf 1752 [1776, 1848, 1920, 2022] [0x1b7000a00080010002]))) (GTree.node (GTree.leaf 1760 [1776, 1848, 1920, 2022] [0x2c200140028002]) (GTree.node (GTree.leaf 1776 [1848, 1920] [0x4a8007000400080010002, 0x1bc40028002, 0x6f8005000400080010002]) (GTree.leaf 1782 [1848, 1920, 2022, 2304] [0x1bdc0028002])))) (GTree.node (GTree.node (GTree.leaf 1800 [1848, 1920, 2022, 2304] [0x52004c0058002, 0x58007000a00140018003, 0x7a00340058002, 0x1f001a002c0010002, 0x49000a00140028002]) (GTree.node (GTree.leaf 1890 [1920, 2022, 2412] [0x6940098002, 0x1a6004c0010002, 0x9dc0068002]) (GTree.leaf 1944 [2022, 2304, 2412] [0xa3001a00080010002]))) (GTree.node (GTree.leaf 2088 [2304, 2412] [0x3b004a00080010002]) (GTree.node (GTree.leaf 2112 [2304, 2412, 2616] [0x61002e00080010002]) (GTree.leaf 2136 [2304, 2412, 2616] [0x42c40010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2160 [2304, 2412, 2616] [0x7a00340038003, 0xda00a40010002]) (GTree.node (GTree.leaf 2208 [2304, 2412, 2616] [0x5e00440038003]) (GTree.leaf 2268 [2304, 2412, 2616, 2766] [0xe80070006000c0018003]))) (GTree.node (GTree.leaf 2400 [2412, 2616, 2766, 2778] [0x3e00440058003, 0x12c40028003]) (GTree.node (GTree.leaf 2538 [2616, 2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x236001c0018003]) (GTree.leaf 2544 [2616, 2766, 2874, 3042] [0xd600440018003])))) (GTree.node (GTree.node (GTree.leaf 2592 [2616, 2874, 2958, 2970] [0x250022000c0018003]) (GTree.node (GTree.leaf 2610 [2616, 2766, 2778, 2874, 2958, 2970, 3042] [0x82c0058003, 0x3b0016000c0018003]) (GTree.leaf 2646 [2766, 2778, 2874, 2958, 2970, 3042] [0x1fc0158003]))) (GTree.node (GTree.leaf 2670 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x166002c0018003]) (GTree.node (GTree.leaf 2682 [2766, 2778, 2874, 2958, 2970, 3042] [0x1bf40018003]) (GTree.leaf 2706 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0xa928003, 0x14c0218003, 0xa6005c0018003]))))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2718 [2766, 2778, 2874, 2958, 2970, 3042, 3240, 3258] [0xa9e8003]) (GTree.leaf 2730 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x13c0238003, 0x20c0158003, 0x88c0058003])) (GTree.node (GTree.leaf 2738 [2766, 2778, 2874, 2958, 2970, 3240, 3258] [0xab28003]) (GTree.node (GTree.leaf 2754 [2766, 2778, 2874, 2958, 2970, 3036, 3042, 3240, 3258] [0x4ca000c0018003, 0x4cc0098003, 0xce004c0018003]) (GTree.leaf 2760 [2766, 2778, 2958, 2970, 3036, 3042, 3240, 3258] [0xac88003])))) (GTree.node (GTree.node (GTree.leaf 2814 [2874, 2958, 2970, 3036, 3042, 3354, 3360] [0x1d540018003]) (GTree.node (GTree.leaf 2826 [2874, 2958, 2970, 3036, 3042, 3258] [0xb0a8003]) (GTree.leaf 2844 [2874, 2970, 3036, 3042, 3240] [0xb1c8003]))) (GTree.node (GTree.leaf 2850 [2874, 2958, 2970, 3042, 3258, 3354] [0xb228003, 0x1db40018003, 0x2fc00f8003]) (GTree.node (GTree.leaf 2874 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360] [0xb3a8003]) (GTree.leaf 2898 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360] [0x1e340018003, 0x1fc0178003, 0x22c0158003]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2922 [2958, 2970, 3042, 3258, 3354, 3360] [0x1e740018003]) (GTree.node (GTree.leaf 2934 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3432] [0x51a000c0018003]) (GTree.leaf 3048 [3240, 3258, 3354, 3360, 3432, 3594] [0x7f40038005]))) (GTree.node (GTree.leaf 3072 [3240, 3354, 3360, 3432, 3540, 3594] [0x4040068005]) (GTree.node (GTree.leaf 3120 [3240, 3258, 3360, 3432, 3540] [0xf401a8005, 0x13c0148005]) (GTree.leaf 3144 [3240, 3354, 3360, 3432, 3540] [0x41c0068005])))) (GTree.node (GTree.node (GTree.leaf 3168 [3240, 3360, 3432, 3540] [0x1640128005]) (GTree.node (GTree.leaf 3252 [3258, 3354, 3360, 3432, 3540, 3594, 3732] [0x65a8005]) (GTree.leaf 3264 [3360, 3432, 3540, 3594, 3732] [0x2240088007]))) (GTree.node (GTree.leaf 3300 [3354, 3360, 3432, 3540, 3594, 3732] [0x19400b8007, 0x3e005c0028005, 0x52c0058005]) (GTree.node (GTree.leaf 3312 [3354, 3360, 3432, 3540, 3594, 3732] [0x22c0088007, 0x4540068005]) (GTree.leaf 3420 [3432, 3540, 3732, 3918] [0x3940058007])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 3444 [3540, 3594, 3732] [0x14c00e8007]) (GTree.node (GTree.leaf 3588 [3594, 3732, 3918] [0x4ac8007, 0xd40178007]) (GTree.leaf 3774 [3918, 4158, 4236, 4278] [0x275800d]))) (GTree.node (GTree.leaf 3870 [3918, 4158, 4200, 4236, 4278, 4290, 4350, 4416] [0xd78025]) (GTree.node (GTree.leaf 3906 [3918, 4158, 4200, 4236, 4278, 4290] [0x28b800d]) (GTree.leaf 3996 [4158, 4200, 4236, 4278, 4290, 4416] [0x4a806d])))) (GTree.node (GTree.node (GTree.leaf 4014 [4158, 4236, 4278, 4290, 4350, 4554] [0x3eb9]) (GTree.node (GTree.leaf 4080 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4620] [0x1fe8011]) (GTree.leaf 4098 [4158, 4200, 4236, 4278, 4290, 4350, 4530, 4554, 4620] [0x2ab800d]))) (GTree.node (GTree.leaf 4134 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4530, 4554, 4620] [0x4e806b, 0x1ac006800d]) (GTree.node (GTree.leaf 4140 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4620] [0x40b1, 0x8a803d]) (GTree.leaf 4158 [4200, 4236, 4278, 4290, 4350, 4530, 4554, 4620] [0x40f9, 0x17a8017]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 4164 [4200, 4236, 4290, 4416, 4530, 4620] [0x4111]) (GTree.node (GTree.leaf 4182 [4200, 4236, 4278, 4290, 4350, 4530, 4554, 4620] [0x4159]) (GTree.leaf 4192 [4200, 4236, 4416] [0x20c8011]))) (GTree.node (GTree.leaf 4194 [4200, 4236, 4278, 4290, 4350, 4416, 4530, 4554, 4740] [0xe98025, 0x2bb800d]) (GTree.node (GTree.leaf 4200 [4236, 4278, 4350, 4416, 4530, 4620, 4740] [0x20d8011]) (GTree.leaf 4224 [4236, 4278, 4290, 4350, 4416, 4530, 4554, 4620] [0x608059])))) (GTree.node (GTree.node (GTree.leaf 4230 [4236, 4278, 4290, 4350, 4530, 4554] [0x4219, 0x1d68013]) (GTree.node (GTree.leaf 4302 [4350, 4530, 4554, 4740] [0xef8025]) (GTree.leaf 4354 [4530, 4554] [0x4409]))) (GTree.node (GTree.leaf 4380 [4416, 4530, 4620, 4740] [0xdb8029]) (GTree.node (GTree.leaf 4434 [4530, 4554, 4740] [0x4549]) (GTree.leaf 4450 [4530, 4554] [0x598065]))))))))
theorem block8_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 16384 blockTree8 &&& mask2048 == mask2048) = true := rfl
def blockTree9 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1200 [1308, 1560, 1698] [0x1e8005000a000c0010002, 0x1600140028003000600080010002]) (GTree.node (GTree.leaf 1224 [1308, 1374, 1560, 1644] [0x133000a000c0010002]) (GTree.leaf 1400 [1560, 1848, 1920] [0x23800b000600080010002]))) (GTree.node (GTree.leaf 1440 [1560, 1644, 1776, 1848, 1920] [0xc2007c0018002, 0x24800b000600080010002, 0x940058003000400080010002, 0x26002c0018002000400080010002]) (GTree.node (GTree.leaf 1476 [1560, 1644, 1698, 1776, 1848, 2022] [0x14c0018003000600080010002, 0x530026000c0010002, 0x53001a000c0018002]) (GTree.leaf 1500 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0xca007c0018002, 0x58007000a00140028002, 0x970016000c0010002, 0x650016000c0018002])))) (GTree.node (GTree.node (GTree.leaf 1512 [1560, 1644, 1776, 1848, 1920] [0x7f001a000c0010002]) (GTree.node (GTree.leaf 1520 [1560, 1698, 1776, 1848, 1920, 2022] [0x2f9000600080010002]) (GTree.leaf 1524 [1560, 1644, 1776, 1848, 1920, 2022] [0x2fa40018002]))) (GTree.node (GTree.leaf 1536 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x202001c0028002, 0x3000600080010002000400080010002000400080010002, 0x301000600080010002, 0x808003000600080010002, 0x3040018002000400080010002, 0xc2000c0010002000400080010002, 0x22001c0028002000400080010002, 0x88003000600080010002000400080010002, 0x18200440018002, 0x610022000c0010002, 0x340018002000400080010002000400080010002, 0x20200340018002]) (GTree.node (GTree.leaf 1542 [1560, 1644, 1698, 1848, 1920, 2022] [0xc0e000c0010002]) (GTree.leaf 1548 [1560, 1644, 1698, 1776, 1848, 1920] [0xc1a000c0010002, 0x5680030006000c0010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1560 [1644, 1698, 1776, 1848, 1920, 2022] [0x83000e00140010002]) (GTree.node (GTree.leaf 1566 [1644, 1698, 1776, 1848, 2022] [0x15d0006000c0018002]) (GTree.leaf 1572 [1644, 1698, 1776, 1848, 1920] [0x838003000600080010002]))) (GTree.node (GTree.leaf 1584 [1644, 1776, 1848, 1920, 2022] [0x218007000a00080010002, 0x31840018002, 0x1640018003000600080010002]) (GTree.node (GTree.leaf 1596 [1644, 1698, 1776, 1848, 1920] [0xc7a000c0010002]) (GTree.leaf 1656 [1698, 1776, 1848, 1920, 2022] [0x22a001c0028002, 0x33c40018002, 0x33d000600080010002, 0x8a8003000600080010002, 0x22c0018003000400080010002])))) (GTree.node (GTree.node (GTree.leaf 1662 [1698, 2022] [0x8aa000c0018002]) (GTree.node (GTree.leaf 1664 [1776, 1848, 1920, 2022] [0x34040018002]) (GTree.leaf 1680 [1698, 1776, 1848, 1920, 2022] [0x110016001c0038002, 0x47001a00140010002, 0x1d001a00140028002, 0x15800b000a00080010002, 0xe001c0028005000400080010002, 0x232001c0028002, 0x238007000a00080010002, 0x29000e001c0028002]))) (GTree.node (GTree.node (GTree.leaf 1728 [1776, 1848, 1920, 2022] [0x4c0068005000400080010002]) (GTree.leaf 1792 [1848, 1920] [0xe200440028002])) (GTree.node (GTree.leaf 1800 [1848, 1920, 2022, 2304] [0xca00340038002, 0x12e00340028002, 0x16a002c0028002]) (GTree.leaf 1848 [1920, 2304] [0x8600740028002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1878 [1920, 2022] [0x1d5c0028002]) (GTree.node (GTree.leaf 1920 [2022, 2304] [0xd001600080010002000400080010002, 0x7a00140010002000400080010002]) (GTree.leaf 1980 [2022, 2304, 2412] [0x9800b001600080010002]))) (GTree.node (GTree.leaf 2064 [2304, 2412] [0x15a001c0028003]) (GTree.node (GTree.leaf 2080 [2304, 2412] [0x6a00440058002]) (GTree.leaf 2112 [2304, 2412, 2616] [0x218011000400080010002])))) (GTree.node (GTree.node (GTree.leaf 2136 [2304, 2412, 2616] [0xb3001a00080010002]) (GTree.node (GTree.leaf 2160 [2304, 2412, 2616] [0x1f001a00140018003, 0x1e8013000400080010002, 0x7c0098002000400080010002, 0x3e004c0088002]) (GTree.leaf 2184 [2304, 2412, 2616] [0x4f003a00080010002]))) (GTree.node (GTree.leaf 2196 [2304, 2412, 2616] [0x2de00340010002]) (GTree.node (GTree.leaf 2244 [2304, 2412, 2616, 2766] [0x2240218002]) (GTree.leaf 2340 [2412, 2616, 2778] [0x8240098002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2376 [2412, 2616, 2874] [0x1b402c8002, 0x17002600140018003, 0x43004a00080010002]) (GTree.node (GTree.leaf 2556 [2616, 2766, 2778, 3036, 3042] [0x13fc0028003]) (GTree.leaf 2658 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0xddc0038003]))) (GTree.node (GTree.leaf 2718 [2766, 2778, 2874, 2958, 2970, 3042, 3240, 3258] [0xe2c0038003]) (GTree.node (GTree.leaf 2730 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x88c0058003, 0xe3c0038003, 0x106001c0038003]) (GTree.leaf 2736 [2766, 2778, 2874, 2958, 3036, 3042, 3240, 3258] [0x26004c0088003])))) (GTree.node (GTree.node (GTree.leaf 2754 [2766, 2778, 2874, 2958, 2970, 3036, 3042, 3240, 3258] [0x266001c0018003, 0x67000e000c0018003]) (GTree.node (GTree.leaf 2808 [2874, 2958, 2970, 3036, 3240, 3354] [0x13a00340018003]) (GTree.leaf 2810 [2874, 2958, 2970, 3036, 3042, 3240, 3258] [0x8cc0058003]))) (GTree.node (GTree.node (GTree.leaf 2820 [2874, 2958, 2970, 3036, 3042, 3240, 3258, 3360] [0xeb40038003]) (GTree.leaf 2844 [2874, 2970, 3036, 3042, 3240] [0x27a001c0018003])) (GTree.node (GTree.leaf 2850 [2874, 2958, 2970, 3042, 3258, 3354] [0x8ec0058003, 0x17e002c0018003]) (GTree.leaf 2880 [2958, 3036, 3042, 3240, 3258, 3360] [0x3e00440038005, 0x9040058003]))))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2898 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360] [0x5e00ac0018003]) (GTree.node (GTree.leaf 2916 [2958, 2970, 3036, 3042, 3240, 3258, 3354] [0x9800d0006000c0018003]) (GTree.leaf 2940 [2958, 2970, 3036, 3042, 3240, 3360] [0x8e00740018003]))) (GTree.node (GTree.leaf 2970 [3036, 3042, 3240, 3258, 3354, 3432] [0x86007c0018003]) (GTree.node (GTree.leaf 2976 [3036, 3042, 3240, 3258, 3354, 3360, 3432] [0x5d40088003]) (GTree.leaf 3000 [3036, 3042, 3240, 3360, 3432, 3540] [0x25c0148003])))) (GTree.node (GTree.node (GTree.leaf 3018 [3036, 3042, 3240, 3258, 3354, 3360, 3540] [0xbca8003]) (GTree.node (GTree.leaf 3024 [3036, 3042, 3240, 3354, 3360, 3432] [0xfe00440018003]) (GTree.leaf 3078 [3240, 3258, 3354, 3360, 3540] [0xe50006000c0018003]))) (GTree.node (GTree.leaf 3096 [3240, 3258, 3360, 3432, 3594] [0x2b40128003]) (GTree.node (GTree.leaf 3114 [3240, 3258, 3354, 3594] [0x56c0098003]) (GTree.leaf 3120 [3240, 3258, 3360, 3432, 3540] [0x8240038005, 0x20840018003, 0x6a00a40018003, 0x10600440018003]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3132 [3240, 3258, 3354, 3360, 3432, 3540, 3594] [0x82c0038005]) (GTree.node (GTree.leaf 3138 [3240, 3258, 3354, 3360, 3432, 3594] [0xc428003]) (GTree.leaf 3168 [3240, 3360, 3432, 3540] [0x5840098003]))) (GTree.node (GTree.leaf 3180 [3240, 3258, 3360, 3432, 3540] [0xc6c8003]) (GTree.node (GTree.leaf 3192 [3240, 3258, 3354, 3360, 3432, 3540, 3732] [0x39400e8003]) (GTree.leaf 3210 [3240, 3258, 3354, 3360, 3432, 3540, 3594, 3732] [0x21740018003])))) (GTree.node (GTree.node (GTree.leaf 3228 [3240, 3258, 3354, 3360, 3432, 3540, 3594, 3732] [0x21a40018003]) (GTree.node (GTree.leaf 3234 [3240, 3258, 3354, 3360, 3432, 3540, 3594, 3732] [0xca28003]) (GTree.leaf 3240 [3258, 3360, 3432, 3540] [0x2600340058007, 0xca88003, 0x21c40018003, 0xf10006000c0018003, 0x1b401e8003, 0x2d40128003]))) (GTree.node (GTree.node (GTree.leaf 3276 [3354, 3360, 3432, 3540, 3732] [0x2740158003]) (GTree.leaf 3288 [3354, 3360, 3432, 3540, 3594] [0xcd88003])) (GTree.node (GTree.leaf 3318 [3354, 3360, 3540, 3594] [0xcf68003]) (GTree.leaf 3420 [3432, 3540, 3732, 3918] [0x26004c0058005, 0x8ec0038005])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 3588 [3594, 3732, 3918] [0x13c0178005]) (GTree.node (GTree.leaf 3888 [3918, 4158, 4200, 4236, 4350] [0x5108007]) (GTree.leaf 3960 [4158, 4200, 4236, 4290, 4416] [0x164009800b]))) (GTree.node (GTree.leaf 3984 [4200, 4236, 4278, 4290, 4350, 4416, 4530] [0x29c0088007]) (GTree.node (GTree.leaf 4002 [4158, 4200, 4278, 4290, 4350] [0x7d18005]) (GTree.leaf 4038 [4158, 4200, 4236, 4278, 4290, 4350, 4416] [0x5428007])))) (GTree.node (GTree.node (GTree.leaf 4050 [4158, 4200, 4278, 4290, 4350, 4416, 4530, 4554] [0x25c0098007]) (GTree.node (GTree.leaf 4068 [4200, 4236, 4278, 4290, 4350, 4416, 4530, 4554] [0x54c8007]) (GTree.leaf 4092 [4158, 4200, 4236, 4290, 4416, 4530, 4554] [0x5548007]))) (GTree.node (GTree.node (GTree.leaf 4110 [4158, 4236, 4278, 4290, 4350, 4416, 4530] [0x55a8007]) (GTree.leaf 4128 [4158, 4200, 4236, 4278, 4290, 4350, 4416] [0x5608007])) (GTree.node (GTree.leaf 4134 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4530, 4554, 4620] [0x1ac006800d, 0xd401a8007]) (GTree.leaf 4140 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4620] [0xbc012800b]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 4170 [4200, 4236, 4278, 4290, 4350, 4530, 4554] [0x342800b]) (GTree.node (GTree.leaf 4182 [4200, 4236, 4278, 4290, 4350, 4530, 4554, 4620] [0x5728007]) (GTree.leaf 4194 [4200, 4236, 4278, 4290, 4350, 4416, 4530, 4554, 4740] [0x5768007]))) (GTree.node (GTree.leaf 4224 [4236, 4278, 4290, 4350, 4416, 4530, 4554, 4620] [0x164008800d]) (GTree.node (GTree.leaf 4272 [4278, 4290, 4350, 4416, 4554, 4620, 4740] [0x2168011]) (GTree.leaf 4284 [4290, 4350, 4416, 4554, 4620, 4740] [0x6640038007])))) (GTree.node (GTree.node (GTree.leaf 4320 [4350, 4416, 4530, 4620, 4740] [0x9400f8011, 0xf40098011]) (GTree.node (GTree.leaf 4410 [4416, 4530, 4554, 4620, 4740, 4908] [0xf58025]) (GTree.leaf 4446 [4530, 4554, 4740, 4908] [0x2e5800d]))) (GTree.node (GTree.node (GTree.leaf 4488 [4530, 4554, 4620, 4740, 4908] [0x2318011]) (GTree.leaf 4500 [4530, 4554, 4620, 4740, 4908] [0x7d8049, 0x12c801f])) (GTree.node (GTree.leaf 4524 [4530, 4554, 4620, 4740, 4908, 5070] [0x74804f, 0x9c803b]) (GTree.leaf 4644 [4740, 4908, 5106] [0x2048013]))))))))
theorem block9_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 18432 blockTree9 &&& mask2048 == mask2048) = true := rfl
def blockTree10 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1320 [1374, 1560, 1644, 1698, 1776] [0x5c00280050006000c0010002]) (GTree.node (GTree.leaf 1344 [1374, 1560, 1644, 1776, 1848] [0x3a00140018003000400080010002]) (GTree.leaf 1392 [1560, 1644, 1698, 1776, 1848] [0x15d000a000c0010002]))) (GTree.node (GTree.leaf 1440 [1560, 1644, 1776, 1848, 1920] [0x26002c0018002000400080010002, 0xa40038003000600080010002, 0x5a8005000600080010002, 0xf40028003000600080010002]) (GTree.node (GTree.leaf 1464 [1560, 1644, 1776, 1848, 1920] [0x16f000a000c0010002]) (GTree.leaf 1500 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0xfb000e000c0010002])))) (GTree.node (GTree.node (GTree.leaf 1524 [1560, 1644, 1776, 1848, 1920, 2022] [0x3fa001c0018002]) (GTree.node (GTree.leaf 1536 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x2200340018002000400080010002]) (GTree.leaf 1560 [1644, 1698, 1776, 1848, 1920, 2022] [0x83001a000c0010002, 0x9d0016000c0010002, 0x418007000600080010002]))) (GTree.node (GTree.leaf 1584 [1644, 1776, 1848, 1920, 2022] [0x49002e000c0010002]) (GTree.node (GTree.leaf 1632 [1644, 1698, 1776, 1848, 1920] [0x670022000c0010002]) (GTree.leaf 1656 [1698, 1776, 1848, 1920, 2022] [0x9200bc0018002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1680 [1698, 1776, 1848, 1920, 2022] [0x8c8003000600080010002, 0x34c0018002000400080010002, 0xe8007000a00140010002, 0x8e000c0018002000400080010002, 0xe2007c0018002, 0x2b0052000c0010002, 0x29003a000c0018002, 0x1a600440018002, 0x2c0038007000a00080010002, 0x470022000c0018002, 0x23200340018002, 0x23800d000600080010002]) (GTree.node (GTree.leaf 1704 [1776, 1848, 1920] [0x355000600080010002]) (GTree.leaf 1728 [1776, 1848, 1920, 2022] [0x940038005000400080010002, 0x6000c0018003000400080010002000400080010002, 0x36040018002, 0x902000c0018002, 0x2410006000c0010002, 0xda000c0010002000400080010002, 0x1840018003000600080010002, 0x26001c0028002000400080010002, 0x98003000600080010002000400080010002, 0x182004c0018002, 0x110006000c0018003000400080010002, 0x610026000c0010002]))) (GTree.node (GTree.leaf 1740 [1776, 1848, 1920, 2022] [0x7a00ec0018002]) (GTree.node (GTree.leaf 1752 [1776, 1848, 1920, 2022] [0xdb2000c0010002, 0x928003000600080010002]) (GTree.leaf 1760 [1776, 1848, 1920, 2022] [0x5c0058005000400080010002])))) (GTree.node (GTree.node (GTree.leaf 1776 [1848, 1920] [0x95000e00140010002, 0x2540018003000400080010002]) (GTree.node (GTree.leaf 1788 [1848, 1920] [0xdfa000c0010002]) (GTree.leaf 1800 [1848, 1920, 2022, 2304] [0x1910006000c0018002, 0xf8007000a00140010002, 0x25c0018003000400080010002]))) (GTree.node (GTree.node (GTree.leaf 1824 [1848, 1920, 2022, 2304] [0x3940018002000400080010002]) (GTree.leaf 1848 [1920, 2304] [0xe78003000400080010002])) (GTree.node (GTree.leaf 2112 [2304, 2412, 2616] [0xb8011000e00080010002]) (GTree.leaf 2144 [2304, 2412] [0x868005000400080010002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2160 [2304, 2412, 2616] [0x5200940038002]) (GTree.node (GTree.leaf 2232 [2304, 2412, 2616, 2778] [0x17440038002]) (GTree.leaf 2448 [2616, 2778, 2970] [0x19c0308002]))) (GTree.node (GTree.leaf 2496 [2616, 2766, 2778, 2874, 2958, 3036, 3042] [0x4f000400080010002000400080010002, 0x9d002200080010002, 0xd40068002000400080010002]) (GTree.node (GTree.leaf 2538 [2616, 2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x46c0128002]) (GTree.leaf 2580 [2616, 2778, 2874, 2958, 3036, 3042] [0x2b401e8002])))) (GTree.node (GTree.node (GTree.leaf 2592 [2616, 2874, 2958, 2970] [0x25001a00140018003]) (GTree.node (GTree.leaf 2610 [2616, 2766, 2778, 2874, 2958, 2970, 3042] [0x57400f8002]) (GTree.leaf 2618 [2766, 2778, 2874, 2970, 3036, 3042] [0x51d40010002]))) (GTree.node (GTree.leaf 2622 [2766, 2778, 2874, 2958, 2970, 3042] [0x3940178002]) (GTree.node (GTree.leaf 2646 [2766, 2778, 2874, 2958, 2970, 3042] [0x14ae00080010002, 0xfe00ac0010002, 0x5ec00e8002]) (GTree.leaf 2658 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x14c600080010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2670 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x14de00080010002, 0x166007c0010002]) (GTree.node (GTree.leaf 2682 [2766, 2778, 2874, 2958, 2970, 3042] [0x14f600080010002]) (GTree.leaf 2688 [2766, 2958, 2970, 3036] [0x38200140018003]))) (GTree.node (GTree.leaf 2706 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x152600080010002, 0xa6010c0010002]) (GTree.node (GTree.leaf 2718 [2766, 2778, 2874, 2958, 2970, 3042, 3240, 3258] [0x54f40010002, 0x153e00080010002]) (GTree.leaf 2730 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x155600080010002])))) (GTree.node (GTree.node (GTree.leaf 2760 [2766, 2778, 2958, 2970, 3036, 3042, 3240, 3258] [0x56440010002]) (GTree.node (GTree.leaf 2778 [2874, 2958, 2970, 3042, 3240, 3258] [0x56d40010002]) (GTree.leaf 2880 [2958, 3036, 3042, 3240, 3258, 3360] [0x61000a00140018003]))) (GTree.node (GTree.node (GTree.leaf 2892 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360, 3432] [0x169c0028003]) (GTree.leaf 2898 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360] [0xf1c0038003, 0x116001c0038003, 0x2f000e001c0018003])) (GTree.node (GTree.leaf 2910 [2958, 2970, 3036, 3042, 3240, 3258, 3432] [0xf2c0038003]) (GTree.leaf 2916 [2958, 2970, 3036, 3042, 3240, 3258, 3354] [0x6d000e000c0018003]))))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2940 [2958, 2970, 3036, 3042, 3240, 3360] [0x16fc0028003]) (GTree.node (GTree.leaf 2960 [2970, 3042, 3240, 3360] [0x17240028003]) (GTree.leaf 2970 [3036, 3042, 3240, 3258, 3354, 3432] [0xb800b0006000c0018003, 0xf7c0038003, 0x296001c0018003]))) (GTree.node (GTree.leaf 2988 [3036, 3042, 3240, 3258, 3354, 3360] [0xf940038003]) (GTree.node (GTree.leaf 3096 [3240, 3258, 3360, 3432, 3594] [0x15a00340018003]) (GTree.leaf 3114 [3240, 3258, 3354, 3594] [0x103c0038003, 0x2b6001c0018003])))) (GTree.node (GTree.node (GTree.leaf 3120 [3240, 3258, 3360, 3432, 3540] [0x6a002c0038005]) (GTree.node (GTree.leaf 3132 [3240, 3258, 3354, 3360, 3432, 3540, 3594] [0x82c0068003]) (GTree.leaf 3168 [3240, 3360, 3432, 3540] [0x2e004c0088003]))) (GTree.node (GTree.leaf 3222 [3240, 3258, 3354, 3360, 3432, 3594] [0x59c0098003]) (GTree.node (GTree.leaf 3240 [3258, 3360, 3432, 3540] [0x3e004c0038005, 0x16a00340018003, 0x3d001a000c0018003]) (GTree.leaf 3264 [3360, 3432, 3540, 3594, 3732] [0x6640088003]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3276 [3354, 3360, 3432, 3540, 3732] [0x88c0068003]) (GTree.node (GTree.leaf 3300 [3354, 3360, 3432, 3540, 3594, 3732] [0x17000e00140028005, 0x1940218003, 0xca005c0018003]) (GTree.leaf 3312 [3354, 3360, 3432, 3540, 3594, 3732] [0x11600440018003, 0x5e00340038005]))) (GTree.node (GTree.leaf 3336 [3354, 3360, 3432, 3540, 3732] [0x8b40068003]) (GTree.node (GTree.leaf 3420 [3432, 3540, 3732, 3918] [0xd5c8003]) (GTree.leaf 3444 [3540, 3594, 3732] [0xa6001c0038005, 0x23e40018003])))) (GTree.node (GTree.node (GTree.leaf 3456 [3540, 3594, 3732, 3918] [0x9040038005, 0x2600440068005]) (GTree.node (GTree.leaf 3476 [3540, 3732, 3918] [0x4f400b8003]) (GTree.leaf 3498 [3540, 3594, 3918] [0x24740018003]))) (GTree.node (GTree.node (GTree.leaf 3570 [3594, 3732, 3918] [0x19c0238003]) (GTree.leaf 3960 [4158, 4200, 4236, 4290, 4416] [0x10c01e8005, 0x4a005c0028005])) (GTree.node (GTree.leaf 4002 [4158, 4200, 4278, 4290, 4350] [0x7d18005]) (GTree.leaf 4020 [4158, 4200, 4236, 4290, 4350, 4416] [0x4340058007])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 4056 [4158, 4200, 4236, 4278, 4350, 4416, 4554] [0x7ec8005]) (GTree.node (GTree.leaf 4098 [4158, 4200, 4236, 4278, 4290, 4350, 4530, 4554, 4620] [0x8018005]) (GTree.leaf 4110 [4158, 4236, 4278, 4290, 4350, 4416, 4530] [0xcdc0028005]))) (GTree.node (GTree.leaf 4128 [4158, 4200, 4236, 4278, 4290, 4350, 4416] [0x2b40088007, 0x8108005]) (GTree.node (GTree.leaf 4140 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4620] [0xcf40028005, 0x4540058007, 0x22c00f8005]) (GTree.leaf 4152 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4530, 4620] [0x81c8005])))) (GTree.node (GTree.node (GTree.leaf 4158 [4200, 4236, 4278, 4290, 4350, 4530, 4554, 4620] [0x81f8005, 0x2e004c0038007]) (GTree.node (GTree.leaf 4218 [4236, 4278, 4290, 4350, 4416, 4530, 4554, 4740] [0x83d8005]) (GTree.leaf 4230 [4236, 4278, 4290, 4350, 4530, 4554] [0x46c0058007]))) (GTree.node (GTree.leaf 4290 [4350, 4416, 4530, 4554, 4620] [0x5968007]) (GTree.node (GTree.leaf 4320 [4350, 4416, 4530, 4620, 4740] [0x184009800b]) (GTree.leaf 4410 [4416, 4530, 4554, 4620, 4740, 4908] [0x6940038007, 0x7a001c0038007]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 4434 [4530, 4554, 4740] [0x5c68007]) (GTree.node (GTree.leaf 4500 [4530, 4554, 4620, 4740, 4908] [0xf400f800b, 0x5dc8007, 0x194009800b, 0x25c006800b, 0x19400f8007]) (GTree.leaf 4560 [4620, 4740, 4908, 5106] [0x5f08007]))) (GTree.node (GTree.leaf 4788 [4908, 5070] [0x31e800d]) (GTree.node (GTree.leaf 5070 [5106, 5550, 5592] [0x152801f]) (GTree.leaf 5184 [5544, 5550, 5580, 5592, 5730] [0x60806d])))) (GTree.node (GTree.node (GTree.leaf 5380 [5544, 5580, 5592] [0x5411]) (GTree.node (GTree.leaf 5400 [5544, 5550, 5580, 5592, 5730] [0x5461]) (GTree.leaf 5424 [5544, 5550, 5580, 5592, 5718, 5730, 5754, 5844] [0x718061]))) (GTree.node (GTree.node (GTree.leaf 5472 [5544, 5550, 5580, 5592, 5754, 5844, 5994] [0x728061]) (GTree.leaf 5484 [5544, 5550, 5580, 5592, 5754, 5844] [0x55b1])) (GTree.node (GTree.leaf 5490 [5544, 5550, 5592, 5718, 5730, 5754, 5994] [0xb7803d]) (GTree.leaf 5532 [5544, 5550, 5580, 5592, 5730, 5754, 5844, 5994] [0x5671]))))))))
theorem block10_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 20480 blockTree10 &&& mask2048 == mask2048) = true := rfl
def blockTree11 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1320 [1374, 1560, 1644, 1698, 1776] [0xb800b000a000c0018002]) (GTree.node (GTree.leaf 1344 [1374, 1560, 1644, 1776, 1848] [0xe800d000a000c0010002]) (GTree.leaf 1440 [1560, 1644, 1776, 1848, 1920] [0xb000e000c0018002000400080010002, 0x29002600140018002, 0xf800d000a000c0010002]))) (GTree.node (GTree.leaf 1488 [1560, 1644, 1698, 1776, 1848, 1920] [0x175000a000c0010002]) (GTree.node (GTree.leaf 1500 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0xa001400280050006000c0010002, 0xfb000a000c0018002]) (GTree.leaf 1520 [1560, 1698, 1776, 1848, 1920, 2022] [0x5f8005000600080010002])))) (GTree.node (GTree.node (GTree.leaf 1536 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x11000e000c0010002000400080010002, 0xa000c0018002000400080010002000400080010002, 0x60200140018002, 0x608005000600080010002]) (GTree.node (GTree.leaf 1560 [1644, 1698, 1776, 1848, 1920, 2022] [0x6800d0016000c0010002, 0x9d000a00140018002, 0x4180050006000c0010002]) (GTree.leaf 1572 [1644, 1698, 1776, 1848, 1920] [0x62600140018002, 0x107000a000c0018002]))) (GTree.node (GTree.leaf 1584 [1644, 1776, 1848, 1920, 2022] [0x2c80050006000c0018002]) (GTree.node (GTree.leaf 1656 [1698, 1776, 1848, 1920, 2022] [0x458007000600080010002]) (GTree.leaf 1680 [1698, 1776, 1848, 1920, 2022] [0x2a2002c0018002, 0x1d0016001c0028002, 0x740058003000600080010002, 0x119000e000c0010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1704 [1776, 1848, 1920] [0x472001c0018002]) (GTree.node (GTree.leaf 1728 [1776, 1848, 1920, 2022] [0x490022000c0018002, 0x130022001c0028002, 0x1280110006000c0010002, 0x2600340018002000400080010002, 0x1c0018003000600080010002000400080010002, 0x482001c0018002]) (GTree.leaf 1752 [1776, 1848, 1920, 2022] [0x24a00340018002]))) (GTree.node (GTree.leaf 1760 [1776, 1848, 1920, 2022] [0x2c800b000600080010002]) (GTree.node (GTree.leaf 1776 [1848, 1920] [0x1be00440018002, 0x95001a000c0010002]) (GTree.leaf 1782 [1848, 1920, 2022, 2304] [0x2e000c00180030006000c0010002])))) (GTree.node (GTree.node (GTree.leaf 1800 [1848, 1920, 2022, 2304] [0xca00940018002, 0x65001a000c0018002]) (GTree.node (GTree.leaf 1806 [1848, 2022, 2304] [0x2b0056000c0010002]) (GTree.leaf 1860 [1920, 2022] [0x26e00340018002]))) (GTree.node (GTree.node (GTree.leaf 1872 [1920, 2022, 2304, 2412] [0x3a9000600080010002]) (GTree.leaf 2112 [2304, 2412, 2616] [0x5c0068005000400080010002])) (GTree.node (GTree.leaf 2160 [2304, 2412, 2616] [0x490016001c0010002, 0x7a00940028002, 0x16a00340028002]) (GTree.leaf 2184 [2304, 2412, 2616] [0x6a00ac0028002, 0x9e00740028002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2220 [2304, 2412, 2616, 2766] [0xdf000a00140010002]) (GTree.node (GTree.leaf 2268 [2304, 2412, 2616, 2766] [0xfe00340038002, 0xfe004c0028002, 0x13001a001c0038002]) (GTree.leaf 2280 [2304, 2412, 2616, 2766, 2778] [0x23b000a00080010002]))) (GTree.node (GTree.leaf 2296 [2304, 2412, 2616] [0xa600740028002]) (GTree.node (GTree.leaf 2304 [2412, 2616, 2766] [0x90200140010002]) (GTree.leaf 2340 [2412, 2616, 2778] [0x10600340038002])))) (GTree.node (GTree.node (GTree.leaf 2376 [2412, 2616, 2874] [0x92005c0038002]) (GTree.node (GTree.leaf 2496 [2616, 2766, 2778, 2874, 2958, 3036, 3042] [0x6a00440068002]) (GTree.leaf 2520 [2616, 2958, 3042] [0x1f000e001c0028003]))) (GTree.node (GTree.leaf 2586 [2616, 2766, 2778, 2874, 2958, 2970, 3042] [0xd7c0068002]) (GTree.node (GTree.leaf 2658 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0xddc0068002]) (GTree.leaf 2670 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x10b40058002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2718 [2766, 2778, 2874, 2958, 2970, 3042, 3240, 3258] [0xe2c0068002]) (GTree.node (GTree.leaf 2730 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x2740238002, 0x9e011c0010002, 0x10600ac0010002, 0xe3c0068002, 0x8e00340068002, 0x11140058002, 0x446002c0010002]) (GTree.leaf 2754 [2766, 2778, 2874, 2958, 2970, 3036, 3042, 3240, 3258] [0x1b40338002, 0x4cc0128002, 0x9940098002, 0x266004c0010002, 0xe5c0068002]))) (GTree.node (GTree.leaf 2760 [2766, 2778, 2958, 2970, 3036, 3042, 3240, 3258] [0x116002c0028003, 0x2f001600140018003]) (GTree.node (GTree.leaf 2766 [2778, 2874, 2958, 2970, 3036, 3042] [0x159e00080010002]) (GTree.leaf 2802 [2874, 2958, 2970, 3042, 3240, 3258] [0x15e600080010002])))) (GTree.node (GTree.node (GTree.leaf 2826 [2874, 2958, 2970, 3036, 3042, 3258] [0x58540010002]) (GTree.node (GTree.leaf 2842 [2874, 2958, 2970, 3042] [0x163600080010002]) (GTree.leaf 2850 [2874, 2958, 2970, 3042, 3258, 3354] [0x59140010002, 0x164600080010002, 0x2fc01e8002, 0x17e007c0010002]))) (GTree.node (GTree.node (GTree.leaf 2856 [2874, 2958, 3036, 3240, 3354, 3360] [0x1c40338002]) (GTree.leaf 2868 [2874, 2970, 3036, 3240, 3354] [0x59a40010002])) (GTree.node (GTree.leaf 2874 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360] [0x16748002]) (GTree.leaf 2880 [2958, 3036, 3042, 3240, 3258, 3360] [0x5200940028003, 0x182007c0010002, 0x29001a00140018003]))))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2886 [2958, 2970, 3036, 3042, 3258, 3354, 3432] [0x37c01a8002]) (GTree.node (GTree.leaf 2898 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360] [0x16a48002, 0x4540158002, 0xfe00bc0010002, 0x11600ac0010002]) (GTree.leaf 2910 [2958, 2970, 3036, 3042, 3240, 3258, 3432] [0x61400f8002]))) (GTree.node (GTree.leaf 2916 [2958, 2970, 3036, 3042, 3240, 3258, 3354] [0x28c0248002]) (GTree.node (GTree.leaf 2922 [2958, 2970, 3042, 3258, 3354, 3360] [0x16d48002]) (GTree.leaf 2928 [2958, 2970, 3036, 3240, 3258, 3360, 3432] [0x5bc0010002000400080010002])))) (GTree.node (GTree.node (GTree.leaf 2940 [2958, 2970, 3036, 3042, 3240, 3360] [0x5be40010002]) (GTree.node (GTree.leaf 2952 [2958, 2970, 3036, 3240, 3258, 3360, 3432] [0x171200080010002]) (GTree.leaf 3000 [3036, 3042, 3240, 3360, 3432, 3540] [0xca002c0038003, 0x177200080010002, 0x1778002000400080010002]))) (GTree.node (GTree.leaf 3096 [3240, 3258, 3360, 3432, 3594] [0x18340028003]) (GTree.node (GTree.leaf 3120 [3240, 3258, 3360, 3432, 3540] [0x6a00340058003]) (GTree.leaf 3168 [3240, 3360, 3432, 3540] [0x8600440038003]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3180 [3240, 3258, 3360, 3432, 3540] [0x6b000a00140018003]) (GTree.node (GTree.leaf 3192 [3240, 3258, 3354, 3360, 3432, 3540, 3732] [0x18f40028003]) (GTree.leaf 3216 [3240, 3258, 3354, 3360, 3432, 3540, 3594] [0x19240028003]))) (GTree.node (GTree.leaf 3300 [3354, 3360, 3432, 3540, 3594, 3732] [0x3e005c0058003]) (GTree.node (GTree.leaf 3420 [3432, 3540, 3732, 3918] [0x1ca002c0018003]) (GTree.leaf 3564 [3594, 3732] [0x6340098003])))) (GTree.node (GTree.node (GTree.leaf 3588 [3594, 3732, 3918] [0x5e00340068003]) (GTree.node (GTree.leaf 3948 [4158, 4200, 4236, 4278, 4290, 4416] [0x29240018003]) (GTree.leaf 3960 [4158, 4200, 4236, 4290, 4416] [0x2e004c0058005]))) (GTree.node (GTree.node (GTree.leaf 3996 [4158, 4200, 4236, 4278, 4290, 4416] [0xf9c8003]) (GTree.leaf 4032 [4158, 4200, 4236, 4416, 4530, 4554] [0xc2001c0038005])) (GTree.node (GTree.leaf 4046 [4158, 4236, 4278, 4554] [0xfce8003]) (GTree.leaf 4092 [4158, 4200, 4236, 4290, 4416, 4530, 4554] [0xaac0038005])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 4140 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4620] [0x5e004c0028005]) (GTree.node (GTree.leaf 4152 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4530, 4620] [0x56c0068005]) (GTree.leaf 4224 [4236, 4278, 4290, 4350, 4416, 4530, 4554, 4620] [0x5840068005]))) (GTree.node (GTree.leaf 4320 [4350, 4416, 4530, 4620, 4740] [0x1b40148005, 0x6c40058005]) (GTree.node (GTree.leaf 4410 [4416, 4530, 4554, 4620, 4740, 4908] [0x56002c0038007]) (GTree.leaf 4464 [4530, 4620, 4740] [0x5d40068005])))) (GTree.node (GTree.node (GTree.leaf 4500 [4530, 4554, 4620, 4740, 4908] [0x25000a00140028005, 0x25c00f8005, 0x3ec0098005]) (GTree.node (GTree.leaf 4524 [4530, 4554, 4620, 4740, 4908, 5070] [0x13c01d8005]) (GTree.leaf 4596 [4620, 4740, 4908] [0x8fa8005]))) (GTree.node (GTree.leaf 4800 [4908, 5070, 5106] [0x9608005]) (GTree.node (GTree.leaf 4812 [4908, 5106] [0x9668005]) (GTree.leaf 5040 [5070, 5106, 5544, 5580] [0x11c0098011]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 5304 [5544, 5580, 5592, 5844] [0x13c0088011]) (GTree.node (GTree.leaf 5328 [5544, 5550, 5580, 5592] [0x378800d]) (GTree.leaf 5376 [5544, 5580, 5592, 5718, 5754, 5844] [0x180801d]))) (GTree.node (GTree.leaf 5400 [5544, 5550, 5580, 5592, 5730] [0x10e8029, 0x2588013, 0x384800d, 0x438800b, 0xa400f8013]) (GTree.node (GTree.leaf 5478 [5544, 5550, 5580, 5718, 5730, 5754, 5844] [0x1f28017]) (GTree.leaf 5508 [5544, 5550, 5580, 5592, 5718, 5730, 5844, 5994] [0x1328025])))) (GTree.node (GTree.node (GTree.leaf 5530 [5550, 5730, 5754] [0x9e8047]) (GTree.node (GTree.leaf 5538 [5544, 5550, 5580, 5592, 5718, 5730, 5754, 5844, 5994] [0x39b800d]) (GTree.leaf 5544 [5550, 5580, 5592, 5754, 5844] [0x1f88017]))) (GTree.node (GTree.node (GTree.leaf 5610 [5718, 5730, 5754, 5994] [0x57a9, 0x1fe8017, 0x3a7800d]) (GTree.leaf 5658 [5718, 5730, 5754, 5994] [0x8a8053])) (GTree.node (GTree.leaf 5670 [5718, 5730, 5754, 5994] [0x13b8025, 0x17a801f]) (GTree.leaf 5700 [5718, 5730, 5754, 5844, 5994] [0x728065, 0x11d8029]))))))))
theorem block11_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 22528 blockTree11 &&& mask2048 == mask2048) = true := rfl
def blockTree12 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1440 [1560, 1644, 1776, 1848, 1920] [0x4c0058005000600080010002]) (GTree.node (GTree.leaf 1500 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x2c0028005000a000c0018002]) (GTree.leaf 1536 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x11000a000c0018002000400080010002]))) (GTree.node (GTree.leaf 1560 [1644, 1698, 1776, 1848, 1920, 2022] [0x4f001600140018002]) (GTree.node (GTree.leaf 1608 [1644, 1776, 1848, 1920] [0x10d000a000c0018002]) (GTree.leaf 1632 [1644, 1698, 1776, 1848, 1920] [0x4480050006000c0010002, 0x19c0028003000400080010002, 0x88011000a000c0018002])))) (GTree.node (GTree.node (GTree.leaf 1656 [1698, 1776, 1848, 1920, 2022] [0x2f001a001c0018002]) (GTree.node (GTree.leaf 1680 [1698, 1776, 1848, 1920, 2022] [0x1a5000a000c0010002, 0x11c0028003000600080010002, 0x16001c0038003000400080010002, 0x7400280050006000c0010002]) (GTree.leaf 1704 [1776, 1848, 1920] [0x6aa00140018002]))) (GTree.node (GTree.node (GTree.leaf 1728 [1776, 1848, 1920, 2022] [0x482001c0018002, 0x3080070006000c0010002, 0x1240038003000400080010002, 0x13002200340018002, 0x1b1000a000c0010002, 0x1b40028003000400080010002, 0x3080050006000c0018002, 0xd000e000c0018002000400080010002]) (GTree.leaf 1764 [1776, 1848, 1920, 2304] [0x158007000e000c0010002])) (GTree.node (GTree.leaf 1782 [1848, 1920, 2022, 2304] [0x5c00380030006000c0018002]) (GTree.leaf 1800 [1848, 1920, 2022, 2304] [0x7c0058003000600080010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2028 [2304, 2412] [0x2a50006000c0010002]) (GTree.node (GTree.leaf 2048 [2304] [0x18002000400080010002000400080010002000400080010002]) (GTree.leaf 2064 [2304, 2412] [0xad000e00140010002]))) (GTree.node (GTree.leaf 2112 [2304, 2412, 2616] [0x2e001c0028002000400080010002]) (GTree.node (GTree.leaf 2140 [2304, 2412] [0x10ba000c0010002]) (GTree.leaf 2160 [2304, 2412, 2616] [0x2d40018003000400080010002])))) (GTree.node (GTree.node (GTree.leaf 2172 [2304, 2412] [0x43f000600080010002]) (GTree.node (GTree.leaf 2220 [2304, 2412, 2616, 2766] [0x1be002c0028002]) (GTree.leaf 2280 [2304, 2412, 2616, 2766, 2778] [0x1ca002c0028002]))) (GTree.node (GTree.node (GTree.leaf 2340 [2412, 2616, 2778] [0x9e007c0028002]) (GTree.leaf 2376 [2412, 2616, 2874] [0xb8013000e00080010002])) (GTree.node (GTree.leaf 2448 [2616, 2778, 2970] [0x11200340038002]) (GTree.leaf 2490 [2616, 2766, 2778, 2874, 2958, 2970, 3036] [0x3e600140028002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2496 [2616, 2766, 2778, 2874, 2958, 3036, 3042] [0x2740028002000400080010002]) (GTree.node (GTree.leaf 2610 [2616, 2766, 2778, 2874, 2958, 2970, 3042] [0x1b340038002, 0x76007c0038002]) (GTree.leaf 2646 [2766, 2778, 2874, 2958, 2970, 3042] [0x25000e001c0038002, 0x98007000e001c0010002]))) (GTree.node (GTree.leaf 2658 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x6ee001c0010002]) (GTree.node (GTree.leaf 2682 [2766, 2778, 2874, 2958, 2970, 3042] [0x1bf40038002]) (GTree.leaf 2718 [2766, 2778, 2874, 2958, 2970, 3042, 3240, 3258] [0x716001c0010002])))) (GTree.node (GTree.node (GTree.leaf 2730 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x71e001c0010002, 0x83000e001c0010002]) (GTree.node (GTree.leaf 2736 [2766, 2778, 2874, 2958, 3036, 3042, 3240, 3258] [0x13002600440010002]) (GTree.leaf 2754 [2766, 2778, 2874, 2958, 2970, 3036, 3042, 3240, 3258] [0x72e001c0010002]))) (GTree.node (GTree.node (GTree.leaf 2780 [2958, 2970, 3036, 3042, 3240, 3258] [0x45a002c0010002]) (GTree.leaf 2790 [2874, 2958, 2970, 3042, 3258] [0x1d140038002])) (GTree.node (GTree.leaf 2838 [2874, 2958, 2970, 3036, 3042, 3258, 3360] [0xecc0068002]) (GTree.leaf 2880 [2958, 3036, 3042, 3240, 3258, 3360] [0x61003e00080010002, 0x13002200140028003, 0x3e00340010002000400080010002, 0x4a002c0010002000400080010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2898 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360] [0xf1c0068002]) (GTree.node (GTree.leaf 2916 [2958, 2970, 3036, 3042, 3240, 3258, 3354] [0xe001400180030006000c0018003]) (GTree.leaf 2970 [3036, 3042, 3240, 3258, 3354, 3432] [0x87400b8002]))) (GTree.node (GTree.node (GTree.leaf 2988 [3036, 3042, 3240, 3258, 3354, 3360] [0xa7002600080010002]) (GTree.leaf 3000 [3036, 3042, 3240, 3360, 3432, 3540] [0x12e002c0028003, 0x1f001600140028003, 0xfb001a00080010002])) (GTree.node (GTree.leaf 3024 [3036, 3042, 3240, 3354, 3360, 3432] [0x1c40368002, 0x2b001a00140018003, 0xfc40068002]) (GTree.leaf 3042 [3240, 3258, 3354, 3540] [0xa940098002])))) (GTree.node (GTree.node (GTree.leaf 3056 [3240] [0x5fc0010002000400080010002]) (GTree.node (GTree.leaf 3060 [3240, 3258, 3354, 3360, 3432, 3540] [0x17e88002, 0x66400f8002]) (GTree.leaf 3066 [3258, 3354, 3360, 3432] [0x17f600080010002]))) (GTree.node (GTree.node (GTree.leaf 3072 [3240, 3354, 3360, 3432, 3540, 3594] [0xc200440028003]) (GTree.leaf 3080 [3240, 3258, 3360, 3432, 3540] [0x238017000400080010002])) (GTree.node (GTree.leaf 3096 [3240, 3258, 3360, 3432, 3594] [0x2b40248002]) (GTree.leaf 3110 [3240, 3258, 3360, 3540] [0x61340010002]))))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 3114 [3240, 3258, 3354, 3594] [0x61540010002]) (GTree.node (GTree.leaf 3120 [3240, 3258, 3360, 3432, 3540] [0x6a007c0028003, 0x10600340028003]) (GTree.leaf 3138 [3240, 3258, 3354, 3360, 3432, 3594] [0x62140010002]))) (GTree.node (GTree.leaf 3144 [3240, 3354, 3360, 3432, 3540] [0x18908002, 0x1898002000400080010002]) (GTree.node (GTree.leaf 3168 [3240, 3360, 3432, 3540] [0x63040010002, 0x18e00080010002000400080010002, 0xb201240010002]) (GTree.leaf 3192 [3240, 3258, 3354, 3360, 3432, 3540, 3732] [0x63d000400080010002])))) (GTree.node (GTree.node (GTree.leaf 3198 [3240, 3258, 3354, 3360, 3540, 3594] [0xa6013c0010002]) (GTree.node (GTree.leaf 3200 [3240, 3258, 3360, 3432] [0x65000400080010002000400080010002]) (GTree.leaf 3210 [3240, 3258, 3354, 3360, 3432, 3540, 3594, 3732] [0x19148002]))) (GTree.node (GTree.node (GTree.leaf 3216 [3240, 3258, 3354, 3360, 3432, 3540, 3594] [0x19240028003, 0x192200080010002, 0x649000400080010002]) (GTree.leaf 3240 [3258, 3360, 3432, 3540] [0xb5000a000c0018003, 0x13001a002c0018003, 0x6d000a00140018003, 0xda002c0038003, 0x65440010002, 0x655000400080010002, 0x1958002000400080010002])) (GTree.node (GTree.leaf 3252 [3258, 3354, 3360, 3432, 3540, 3594, 3732] [0x196c0028003, 0x19688002, 0x65b000400080010002]) (GTree.leaf 3288 [3354, 3360, 3432, 3540, 3594] [0x66c40010002, 0x19b8002000400080010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3312 [3354, 3360, 3432, 3540, 3594, 3732] [0x19e08002]) (GTree.node (GTree.leaf 3336 [3354, 3360, 3432, 3540, 3732] [0x1a140028003]) (GTree.leaf 3888 [3918, 4158, 4200, 4236, 4350] [0x9200940018003]))) (GTree.node (GTree.node (GTree.leaf 3930 [4158, 4200, 4236, 4278, 4290, 4350, 4416] [0xc4c0058003]) (GTree.leaf 3960 [4158, 4200, 4236, 4290, 4416] [0x8600a40018003])) (GTree.node (GTree.leaf 3984 [4200, 4236, 4278, 4290, 4350, 4416, 4530] [0x14e00440018003]) (GTree.leaf 4038 [4158, 4200, 4236, 4278, 4290, 4350, 4416] [0x2a140018003])))) (GTree.node (GTree.node (GTree.leaf 4050 [4158, 4200, 4278, 4290, 4350, 4416, 4530, 4554] [0xfd28003, 0x43c00f8003]) (GTree.node (GTree.leaf 4080 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4620] [0xff08003]) (GTree.leaf 4104 [4158, 4200, 4236, 4416] [0x3940128003]))) (GTree.node (GTree.node (GTree.leaf 4110 [4158, 4236, 4278, 4290, 4350, 4416, 4530] [0x100e8003, 0x2ad40018003]) (GTree.leaf 4116 [4158, 4200, 4236, 4278, 4416, 4554, 4620] [0x10148003])) (GTree.node (GTree.leaf 4122 [4158, 4200, 4278, 4290, 4350, 4416, 4530, 4554, 4620] [0x2af40018003]) (GTree.leaf 4128 [4158, 4200, 4236, 4278, 4290, 4350, 4416] [0x2b040018003])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 4134 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4530, 4554, 4620] [0x10268003, 0x6a00d40018003, 0x1ac0278003]) (GTree.node (GTree.leaf 4140 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4620] [0x22c01e8003, 0x2d40178003, 0x45400f8003, 0x7a00bc0018003]) (GTree.leaf 4146 [4158, 4200, 4278, 4290, 4350, 4416, 4530, 4554] [0x10328003]))) (GTree.node (GTree.leaf 4158 [4200, 4236, 4278, 4290, 4350, 4530, 4554, 4620] [0x103e8003, 0x1fc0218003, 0x8600ac0018003, 0x5ec00b8003]) (GTree.node (GTree.leaf 4164 [4200, 4236, 4290, 4416, 4530, 4620] [0x10448003]) (GTree.leaf 4182 [4200, 4236, 4278, 4290, 4350, 4530, 4554, 4620] [0x2b940018003, 0x19c0298003])))) (GTree.node (GTree.node (GTree.leaf 4194 [4200, 4236, 4278, 4290, 4350, 4416, 4530, 4554, 4740] [0x2bb40018003]) (GTree.node (GTree.leaf 4200 [4236, 4278, 4350, 4416, 4530, 4620, 4740] [0xaf40038005]) (GTree.leaf 4230 [4236, 4278, 4290, 4350, 4530, 4554] [0x10868003]))) (GTree.node (GTree.node (GTree.leaf 4254 [4278, 4290, 4350, 4416, 4530, 4554, 4620, 4740] [0x2c540018003]) (GTree.leaf 4266 [4278, 4290, 4350, 4416, 4530, 4554] [0x13d0006000c0018003])) (GTree.node (GTree.leaf 4290 [4350, 4416, 4530, 4554, 4620] [0x10c28003, 0x20c0218003]) (GTree.leaf 4320 [4350, 4416, 4530, 4620, 4740] [0x10e08003]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 4338 [4350, 4416, 4530, 4554, 4620] [0x10f28003]) (GTree.node (GTree.leaf 4376 [4416, 4554] [0x11188003]) (GTree.leaf 5076 [5106, 5544, 5580] [0x9ea8005]))) (GTree.node (GTree.node (GTree.leaf 5310 [5550, 5580, 5592, 5718, 5730] [0x6ea8007]) (GTree.leaf 5388 [5544, 5550, 5580, 5592, 5718, 5730, 5754, 5844] [0x7048007])) (GTree.node (GTree.leaf 5400 [5544, 5550, 5580, 5592, 5730] [0xf400f800d, 0xf4012800b, 0x194009800d, 0x2d4006800b]) (GTree.leaf 5490 [5544, 5550, 5592, 5718, 5730, 5754, 5994] [0xf401e8007])))) (GTree.node (GTree.node (GTree.leaf 5508 [5544, 5550, 5580, 5592, 5718, 5730, 5844, 5994] [0x19c009800d, 0x72c8007]) (GTree.node (GTree.leaf 5550 [5580, 5592, 5718, 5730, 5754, 5844] [0x456800b]) (GTree.leaf 5562 [5580, 5592, 5718, 5730, 5754, 5844, 5994] [0x73e8007]))) (GTree.node (GTree.node (GTree.leaf 5590 [5592, 5718, 5730, 5754] [0x45e800b]) (GTree.leaf 5610 [5718, 5730, 5754, 5994] [0x3a7800d, 0x19c00b800b])) (GTree.node (GTree.leaf 5634 [5718, 5730, 5754, 5844, 5994] [0x3ab800d]) (GTree.leaf 5874 [5994] [0x2168017]))))))))
theorem block12_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 24576 blockTree12 &&& mask2048 == mask2048) = true := rfl
def blockTree13 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1440 [1560, 1644, 1776, 1848, 1920] [0x16001c0028003000600080010002]) (GTree.node (GTree.leaf 1500 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x1c0028005000a00140018002]) (GTree.leaf 1512 [1560, 1644, 1776, 1848, 1920] [0x98007000e00140018002]))) (GTree.node (GTree.leaf 1536 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x440068005000600080010002, 0x1c0028003000400080010002000400080010002]) (GTree.node (GTree.leaf 1560 [1644, 1698, 1776, 1848, 1920, 2022] [0x83000e00140018002]) (GTree.leaf 1680 [1698, 1776, 1848, 1920, 2022] [0xe800b000e000c0010002, 0x47001a00140018002])))) (GTree.node (GTree.node (GTree.leaf 1728 [1776, 1848, 1920, 2022] [0x4a00140018003000400080010002, 0x98011000e000c0010002, 0x8800d000e000c0018002, 0x49001a00140018002]) (GTree.node (GTree.leaf 1760 [1776, 1848, 1920, 2022] [0x29002e00140018002]) (GTree.leaf 2160 [2304, 2412, 2616] [0x7a000c0018003000400080010002, 0x52000c0018003000600080010002, 0x3d004a000c0010002, 0x1f001a001c0028002]))) (GTree.node (GTree.node (GTree.leaf 2184 [2304, 2412, 2616] [0x13a00740018002]) (GTree.leaf 2256 [2304, 2412, 2616, 2778] [0x469000600080010002])) (GTree.node (GTree.leaf 2268 [2304, 2412, 2616, 2766] [0xda00ac0018002]) (GTree.leaf 2292 [2304, 2412, 2616, 2778] [0x2fe001c0028002, 0x11ea000c0010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2340 [2412, 2616, 2778] [0x4f000e00140028002, 0x124a000c0010002]) (GTree.node (GTree.leaf 2496 [2616, 2766, 2778, 2874, 2958, 3036, 3042] [0x13a00440028002, 0x1a800d000a00080010002]) (GTree.leaf 2592 [2616, 2874, 2958, 2970] [0x9200940028002]))) (GTree.node (GTree.node (GTree.leaf 2616 [2766, 2778, 2958, 3036] [0x28e40028002]) (GTree.leaf 2640 [2766, 2778, 2970, 3036] [0x16002c0038002000400080010002, 0x8600a40028002])) (GTree.node (GTree.leaf 2658 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x298c0028002]) (GTree.leaf 2682 [2766, 2778, 2874, 2958, 2970, 3042] [0x29ec0028002])))) (GTree.node (GTree.node (GTree.leaf 2706 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0xa6005c0038002, 0x2a4c0028002]) (GTree.node (GTree.leaf 2718 [2766, 2778, 2874, 2958, 2970, 3042, 3240, 3258] [0x2a7c0028002]) (GTree.leaf 2730 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x2aac0028002, 0x44600140028002]))) (GTree.node (GTree.node (GTree.leaf 2754 [2766, 2778, 2874, 2958, 2970, 3036, 3042, 3240, 3258] [0xce004c0038002]) (GTree.leaf 2760 [2766, 2778, 2958, 2970, 3036, 3042, 3240, 3258] [0xaca00140010002])) (GTree.node (GTree.leaf 2772 [2778, 2874, 2970, 3036, 3042, 3240, 3258] [0x8600740038002]) (GTree.leaf 2796 [2874, 2958, 3036, 3258] [0xaee00140010002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2802 [2874, 2958, 2970, 3042, 3240, 3258] [0x2bcc0028002]) (GTree.node (GTree.leaf 2814 [2874, 2958, 2970, 3036, 3042, 3354, 3360] [0x21a001c0038002]) (GTree.leaf 2832 [2874, 2958, 2970, 3036, 3042, 3240, 3354] [0x2c5000a00080010002]))) (GTree.node (GTree.leaf 2850 [2874, 2958, 2970, 3042, 3258, 3354] [0x1db40038002, 0x47600140028002]) (GTree.node (GTree.leaf 2862 [2874, 2958, 2970, 3042, 3240, 3258, 3360] [0xd6004c0038002]) (GTree.leaf 2880 [2958, 3036, 3042, 3240, 3258, 3360] [0x1f002200340010002])))) (GTree.node (GTree.node (GTree.leaf 2898 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360] [0x1e340038002, 0x78e001c0010002, 0x22a001c0038002, 0x8b000e001c0010002, 0x5e00ac0038002]) (GTree.node (GTree.leaf 2940 [2958, 2970, 3036, 3042, 3240, 3360] [0x238007000e00080010002]) (GTree.leaf 2946 [2958, 2970, 3042, 3240, 3258, 3354, 3432] [0x7ae001c0010002]))) (GTree.node (GTree.node (GTree.leaf 2952 [2958, 2970, 3036, 3240, 3258, 3360, 3432] [0x53000e00140018003]) (GTree.leaf 2970 [3036, 3042, 3240, 3258, 3354, 3432] [0x3e005c0098002])) (GTree.node (GTree.leaf 2988 [3036, 3042, 3240, 3258, 3354, 3360] [0x1f240038002]) (GTree.leaf 3000 [3036, 3042, 3240, 3360, 3432, 3540] [0x4b800b000400080010002, 0x7d8007000400080010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3036 [3042, 3240, 3258, 3360, 3432, 3540] [0x17002e00340010002]) (GTree.node (GTree.leaf 3048 [3240, 3258, 3354, 3360, 3432, 3594] [0x3fa00340010002]) (GTree.leaf 3072 [3240, 3354, 3360, 3432, 3540, 3594] [0x101001a00080010002]))) (GTree.node (GTree.node (GTree.leaf 3114 [3240, 3258, 3354, 3594] [0x2b6004c0010002, 0x103c0068002]) (GTree.leaf 3120 [3240, 3258, 3360, 3432, 3540] [0x41200340010002, 0x13840058002, 0x4e800b000400080010002, 0x29001a00340010002, 0x13c0058002000400080010002, 0x35000e00140028003])) (GTree.node (GTree.leaf 3144 [3240, 3354, 3360, 3432, 3540] [0xc4c0088002, 0x10640068002, 0x107001a00080010002, 0x20e001c0028003]) (GTree.leaf 3168 [3240, 3360, 3432, 3540] [0x9400b8002000400080010002, 0x59000e00140018003])))) (GTree.node (GTree.node (GTree.leaf 3180 [3240, 3258, 3360, 3432, 3540] [0x10940068002]) (GTree.node (GTree.leaf 3192 [3240, 3258, 3354, 3360, 3432, 3540, 3732] [0x72400e8002, 0x1ca00740010002]) (GTree.leaf 3200 [3240, 3258, 3360, 3432] [0x502002c0010002]))) (GTree.node (GTree.node (GTree.leaf 3216 [3240, 3258, 3354, 3360, 3432, 3540, 3594] [0x10d001a00080010002, 0x21a001c0028003]) (GTree.leaf 3222 [3240, 3258, 3354, 3360, 3432, 3594] [0x2ce004c0010002])) (GTree.node (GTree.leaf 3240 [3258, 3360, 3432, 3540] [0xda00f40010002, 0x16a00940010002, 0xb5002600080010002, 0x43a00340010002, 0x9800b000a000c0018003]) (GTree.leaf 3258 [3354, 3360, 3540, 3594] [0x10fc0068002]))))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 3264 [3360, 3432, 3540, 3594, 3732] [0x33200440010002, 0x338011000400080010002]) (GTree.node (GTree.leaf 3288 [3354, 3360, 3432, 3540, 3594] [0xcdc0088002]) (GTree.leaf 3300 [3354, 3360, 3432, 3540, 3594, 3732] [0x25c02c8002, 0xca010c0010002, 0x96400b8002]))) (GTree.node (GTree.leaf 3312 [3354, 3360, 3432, 3540, 3594, 3732] [0x19e08002, 0x679000400080010002, 0x22c0308002, 0x178025000400080010002, 0xcf40088002]) (GTree.node (GTree.leaf 3324 [3354, 3360, 3432, 3540, 3594, 3732] [0x67f000400080010002]) (GTree.leaf 3330 [3354, 3360, 3432, 3540, 3594] [0x68140010002, 0x1be007c0010002])))) (GTree.node (GTree.node (GTree.leaf 3336 [3354, 3360, 3432, 3540, 3732] [0x68440010002]) (GTree.node (GTree.leaf 3360 [3432, 3540, 3732] [0x5600a40028003]) (GTree.leaf 3420 [3432, 3540, 3732, 3918] [0x39401e8002]))) (GTree.node (GTree.node (GTree.leaf 3444 [3540, 3594, 3732] [0x6bb000400080010002]) (GTree.leaf 3460 [3540, 3732] [0x1b0a00080010002])) (GTree.node (GTree.leaf 3468 [3540, 3594, 3732] [0x2240338002]) (GTree.leaf 3480 [3540, 3732, 3918] [0x3c401d8002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3498 [3540, 3594, 3918] [0x6d540010002]) (GTree.node (GTree.leaf 3500 [3540, 3732, 3918] [0x47000a00140028003]) (GTree.leaf 3564 [3594, 3732] [0x5c00280030006000c0018003]))) (GTree.node (GTree.node (GTree.leaf 3846 [3918, 4158, 4278, 4350] [0x140c0038003]) (GTree.leaf 3960 [4158, 4200, 4236, 4290, 4416] [0x590016000c0018003])) (GTree.node (GTree.leaf 4110 [4158, 4236, 4278, 4290, 4350, 4416, 4530] [0xcdc0058003]) (GTree.leaf 4128 [4158, 4200, 4236, 4278, 4290, 4350, 4416] [0x15a00440018003])))) (GTree.node (GTree.node (GTree.leaf 4140 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4620] [0xacc0068003, 0xcf40058003]) (GTree.node (GTree.leaf 4158 [4200, 4236, 4278, 4290, 4350, 4530, 4554, 4620] [0x2b002e000c0018003]) (GTree.leaf 4194 [4200, 4236, 4278, 4290, 4350, 4416, 4530, 4554, 4740] [0x74c0098003]))) (GTree.node (GTree.node (GTree.leaf 4212 [4236, 4278, 4290, 4350, 4416, 4554, 4620] [0x350026000c0018003]) (GTree.leaf 4272 [4278, 4290, 4350, 4416, 4554, 4620, 4740] [0x16600440018003])) (GTree.node (GTree.leaf 4320 [4350, 4416, 4530, 4620, 4740] [0x3c40128003]) (GTree.leaf 4410 [4416, 4530, 4554, 4620, 4740, 4908] [0x113a8003, 0x34c0158003, 0x8e00ac0018003])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 4416 [4554, 4620, 4740] [0x5e00440038005]) (GTree.node (GTree.leaf 4488 [4530, 4554, 4620, 4740, 4908] [0x66400b8003, 0x112005c0018003]) (GTree.leaf 4500 [4530, 4554, 4620, 4740, 4908] [0x2ee40018003, 0x3ec0128003, 0xca007c0018003]))) (GTree.node (GTree.leaf 4592 [4620, 4740, 4908, 5070] [0x1c40298003]) (GTree.node (GTree.leaf 4716 [4740, 4908] [0x832000c0018003]) (GTree.leaf 5220 [5544, 5550, 5580, 5592, 5718] [0x76004c0028005])))) (GTree.node (GTree.node (GTree.leaf 5292 [5544, 5580, 5592, 5730, 5754] [0x1fc0158005]) (GTree.node (GTree.leaf 5322 [5544, 5550, 5592, 5718, 5730, 5754, 5844] [0xa658005]) (GTree.leaf 5376 [5544, 5580, 5592, 5718, 5754, 5844] [0x30400e8005]))) (GTree.node (GTree.node (GTree.leaf 5400 [5544, 5550, 5580, 5592, 5730] [0x25c0128005]) (GTree.leaf 5412 [5544, 5550, 5580, 5592, 5718, 5754, 5844] [0xa928005])) (GTree.node (GTree.leaf 5424 [5544, 5550, 5580, 5592, 5718, 5730, 5754, 5844] [0x38c0088007]) (GTree.leaf 5442 [5544, 5550, 5580, 5592, 5718, 5730, 5754] [0xaa18005]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 5478 [5544, 5550, 5580, 5718, 5730, 5754, 5844] [0x29c00b8007]) (GTree.node (GTree.leaf 5502 [5544, 5550, 5580, 5718, 5730, 5754, 5844] [0xabf8005]) (GTree.leaf 5508 [5544, 5550, 5580, 5592, 5718, 5730, 5844, 5994] [0x19c0128007, 0x4cc0068007]))) (GTree.node (GTree.node (GTree.leaf 5520 [5544, 5550, 5580, 5592, 5718, 5730, 5844] [0xac88005, 0x22c0148005]) (GTree.leaf 5530 [5550, 5730, 5754] [0xacd8005])) (GTree.node (GTree.leaf 5550 [5580, 5592, 5718, 5730, 5754, 5844] [0x1be00140028005]) (GTree.leaf 5562 [5580, 5592, 5718, 5730, 5754, 5844, 5994] [0xadd8005])))) (GTree.node (GTree.node (GTree.leaf 5568 [5580, 5592, 5718, 5730, 5844] [0xae08005]) (GTree.node (GTree.leaf 5646 [5718, 5730, 5754, 5844, 5994] [0xb078005]) (GTree.leaf 5658 [5718, 5730, 5754, 5994] [0xb0d8005]))) (GTree.node (GTree.node (GTree.leaf 5670 [5718, 5730, 5754, 5994] [0x34c0098007]) (GTree.leaf 5682 [5718, 5730, 5754, 5844, 5994] [0xb198005])) (GTree.node (GTree.leaf 5694 [5718, 5730, 5754, 5844, 5994] [0x76a8007]) (GTree.leaf 5850 [5994] [0x20c009800b]))))))))
theorem block13_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 26624 blockTree13 &&& mask2048 == mask2048) = true := rfl
def blockTree14 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1440 [1560, 1644, 1776, 1848, 1920] [0x6800b000e00140018002]) (GTree.node (GTree.leaf 1536 [1560, 1644, 1698, 1776, 1848, 1920, 2022] [0x22001c0028003000400080010002]) (GTree.leaf 1584 [1644, 1776, 1848, 1920, 2022] [0x5c00380050006000c0010002]))) (GTree.node (GTree.node (GTree.leaf 1632 [1644, 1698, 1776, 1848, 1920] [0x89000e00140018002]) (GTree.leaf 1656 [1698, 1776, 1848, 1920, 2022] [0x178007000a000c0018002])) (GTree.node (GTree.leaf 1680 [1698, 1776, 1848, 1920, 2022] [0x15800b000a000c0010002, 0xe800b000a000c0018002, 0xe001c0028005000600080010002, 0x238007000a000c0010002]) (GTree.leaf 1728 [1776, 1848, 1920, 2022] [0x12800d000a000c0010002, 0x98011000a000c0018002, 0x4c0068005000600080010002, 0x380050006000c0018002000400080010002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 1760 [1776, 1848, 1920, 2022] [0x59001600140018002, 0x5c0058005000600080010002]) (GTree.leaf 1800 [1848, 1920, 2022, 2304] [0xf800b000e000c0010002, 0x16001400280030006000c0010002])) (GTree.node (GTree.leaf 1872 [1920, 2022, 2304, 2412] [0x340068007000600080010002]) (GTree.leaf 1908 [1920, 2304, 2412] [0x3580050006000c0018002]))) (GTree.node (GTree.node (GTree.leaf 2160 [2304, 2412, 2616] [0xf80110006000c0018002, 0x580030006000c0018002000400080010002, 0x362002c0018002, 0x9800b000e00140010002]) (GTree.leaf 2220 [2304, 2412, 2616, 2766] [0xdf0016000c0010002])) (GTree.node (GTree.leaf 2268 [2304, 2412, 2616, 2766] [0x2b004a000c0018002, 0x2f600340018002, 0x7f001a000c0018002, 0x15800d0006000c0018002]) (GTree.leaf 2304 [2412, 2616, 2766] [0xc1001a000c0010002, 0x940088003000400080010002]))))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2340 [2412, 2616, 2778] [0x9e00f40018002]) (GTree.node (GTree.leaf 2376 [2412, 2616, 2874] [0x86000c0018003000400080010002]) (GTree.leaf 2400 [2412, 2616, 2766, 2778] [0x4b1000600080010002]))) (GTree.node (GTree.node (GTree.leaf 2430 [2766, 2778, 2970] [0x3e000c00180030006000c0010002]) (GTree.leaf 2456 [2616, 2766, 2874, 2958] [0x4cd000600080010002])) (GTree.node (GTree.leaf 2460 [2616, 2766, 2958] [0xa600f40018002]) (GTree.leaf 2472 [2616, 2766, 2778, 2958, 2970] [0x4d5000600080010002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2496 [2616, 2766, 2778, 2874, 2958, 3036, 3042] [0x11001a00340028002, 0x4e1000600080010002, 0x13a000c0010002000400080010002]) (GTree.leaf 2504 [2616, 2766, 2970] [0x4e440018002])) (GTree.node (GTree.leaf 2508 [2616, 2778, 2874, 2970] [0xd18003000600080010002]) (GTree.leaf 2520 [2616, 2958, 3042] [0x158007000a00140010002]))) (GTree.node (GTree.node (GTree.leaf 2736 [2766, 2778, 2874, 2958, 3036, 3042, 3240, 3258] [0x1ca00340028002]) (GTree.leaf 2750 [2766, 2778, 2958, 2970, 3042, 3240, 3258] [0xb8005000a00140028002])) (GTree.node (GTree.leaf 2842 [2874, 2958, 2970, 3042] [0x2c6c0028002]) (GTree.leaf 2850 [2874, 2958, 2970, 3042, 3258, 3354] [0x2c8c0028002, 0x47600140028002, 0x17e002c0038002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2856 [2874, 2958, 3036, 3240, 3354, 3360] [0xce00740028002]) (GTree.node (GTree.leaf 2880 [2958, 3036, 3042, 3240, 3258, 3360] [0x1240028005000400080010002, 0x4a00140028002000400080010002, 0x14800d000e00080010002, 0x610016001c0010002]) (GTree.leaf 2892 [2958, 2970, 3036, 3042, 3240, 3258, 3354, 3360, 3432] [0xb4e00140010002]))) (GTree.node (GTree.node (GTree.leaf 2900 [2958, 2970, 3036, 3258, 3360] [0x1d8005000a00140010002]) (GTree.leaf 2916 [2958, 2970, 3036, 3042, 3240, 3258, 3354] [0x14600340038002])) (GTree.node (GTree.leaf 2940 [2958, 2970, 3036, 3042, 3240, 3360] [0x8e00740038002, 0x2c0038007000e00080010002, 0x18a002c0038002]) (GTree.leaf 2952 [2958, 2970, 3036, 3240, 3258, 3360, 3432] [0x53001a001c0010002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2970 [3036, 3042, 3240, 3258, 3354, 3432] [0x2e6c0028002]) (GTree.leaf 2976 [3036, 3042, 3240, 3258, 3354, 3360, 3432] [0xba200140010002])) (GTree.node (GTree.leaf 3000 [3036, 3042, 3240, 3360, 3432, 3540] [0xca00340058002, 0x2ee40028002, 0x2ef000a00080010002, 0x4b200140028002, 0x4b8005000a00080010002, 0x1e8005000a00140010002]) (GTree.leaf 3024 [3036, 3042, 3240, 3354, 3360, 3432] [0x248007000e00080010002, 0xbd8005000400080010002]))) (GTree.node (GTree.node (GTree.leaf 3036 [3042, 3240, 3258, 3360, 3432, 3540] [0x7ea001c0010002, 0x2f002e001c0010002]) (GTree.leaf 3048 [3240, 3258, 3354, 3360, 3432, 3594] [0x1fd000e00080010002])) (GTree.node (GTree.leaf 3072 [3240, 3354, 3360, 3432, 3540, 3594] [0x7000400080010002000400080010002000400080010002]) (GTree.leaf 3114 [3240, 3258, 3354, 3594] [0x81e001c0010002]))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 3120 [3240, 3258, 3360, 3432, 3540] [0x20c0038002000400080010002, 0x9e00440058002, 0x34006800b000400080010002, 0x35001a002c0010002]) (GTree.leaf 3132 [3240, 3258, 3354, 3360, 3432, 3540, 3594] [0x20b000e00080010002])) (GTree.node (GTree.leaf 3144 [3240, 3354, 3360, 3432, 3540] [0x838007000400080010002]) (GTree.leaf 3168 [3240, 3360, 3432, 3540] [0x21040038002, 0x8600440068002, 0x86001c0010002000400080010002]))) (GTree.node (GTree.node (GTree.leaf 3192 [3240, 3258, 3354, 3360, 3432, 3540, 3732] [0x21440038002]) (GTree.leaf 3210 [3240, 3258, 3354, 3360, 3432, 3540, 3594, 3732] [0x506002c0010002, 0x21740038002])) (GTree.node (GTree.leaf 3216 [3240, 3258, 3354, 3360, 3432, 3540, 3594] [0x868007000400080010002]) (GTree.leaf 3228 [3240, 3258, 3354, 3360, 3432, 3540, 3594, 3732] [0x21a40038002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3240 [3258, 3360, 3432, 3540] [0x21e001c0028003, 0x14440058002, 0x51800b000400080010002, 0x7a004c0068002, 0x21c40038002, 0x878007000400080010002]) (GTree.leaf 3264 [3360, 3432, 3540, 3594, 3732] [0x44800d000400080010002, 0x88011001a00080010002, 0x110022001c0028003])) (GTree.node (GTree.leaf 3276 [3354, 3360, 3432, 3540, 3732] [0x11140068002]) (GTree.leaf 3300 [3354, 3360, 3432, 3540, 3594, 3732] [0x52a002c0010002, 0x3d0016002c0010002, 0xf800b001600080010002]))) (GTree.node (GTree.node (GTree.leaf 3312 [3354, 3360, 3432, 3540, 3594, 3732] [0xbc0098002000400080010002, 0x115001a00080010002, 0x45800d000400080010002, 0x22a001c0028003, 0x5e004c0088002]) (GTree.leaf 3320 [3360, 3432, 3540] [0x53800b000400080010002])) (GTree.node (GTree.leaf 3324 [3354, 3360, 3432, 3540, 3594, 3732] [0x11540068002]) (GTree.leaf 3330 [3354, 3360, 3432, 3540, 3594] [0x4a00940058002]))))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 3336 [3354, 3360, 3432, 3540, 3732] [0x45a00340010002]) (GTree.node (GTree.leaf 3360 [3432, 3540, 3732] [0x119001a00080010002, 0x11c0068002000400080010002, 0x56002c0010002000400080010002, 0x3e00740088002]) (GTree.leaf 3372 [3432, 3540, 3594, 3732, 3918] [0x46600340010002]))) (GTree.node (GTree.node (GTree.leaf 3408 [3432, 3540, 3732] [0xd540088002]) (GTree.leaf 3410 [3432, 3540, 3594, 3918] [0x556002c0010002])) (GTree.node (GTree.leaf 3420 [3432, 3540, 3732, 3918] [0xbf002600080010002]) (GTree.leaf 3432 [3540, 3594, 3732, 3918] [0x278017000400080010002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3450 [3594, 3732, 3918] [0x12e00bc0010002]) (GTree.leaf 3456 [3540, 3594, 3732, 3918] [0xc201240010002, 0xc1002600080010002])) (GTree.node (GTree.leaf 3480 [3540, 3732, 3918] [0x5740148002]) (GTree.leaf 3552 [3594, 3732, 3918] [0x12a00340028003]))) (GTree.node (GTree.node (GTree.leaf 3564 [3594, 3732] [0x6f7000400080010002, 0xc7002600080010002]) (GTree.leaf 3570 [3594, 3732, 3918] [0x1de007c0010002])) (GTree.node (GTree.leaf 3588 [3594, 3732, 3918] [0x45401a8002]) (GTree.leaf 3612 [3732, 3918, 4158] [0x1c388002]))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 3660 [3732, 4158, 4200] [0x5bc0148002]) (GTree.leaf 3696 [3732, 3918, 4158, 4200, 4236] [0x73840010002])) (GTree.node (GTree.leaf 3758 [3918, 4158, 4200, 4236, 4278] [0x75740010002]) (GTree.leaf 3774 [3918, 4158, 4236, 4278] [0x75f40010002]))) (GTree.node (GTree.node (GTree.leaf 3876 [3918, 4158, 4200, 4236, 4416] [0x50e00140018003]) (GTree.leaf 3888 [3918, 4158, 4200, 4236, 4350] [0x92004c0038003])) (GTree.node (GTree.leaf 3960 [4158, 4200, 4236, 4290, 4416] [0x7a005c0038003]) (GTree.leaf 3984 [4200, 4236, 4278, 4290, 4350, 4416, 4530] [0x1f240028003])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3996 [4158, 4200, 4236, 4278, 4290, 4416] [0x1f3c0028003]) (GTree.leaf 4056 [4158, 4200, 4236, 4278, 4350, 4416, 4554] [0x1fb40028003])) (GTree.node (GTree.leaf 4080 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4620] [0x110022002c0018003]) (GTree.leaf 4098 [4158, 4200, 4236, 4278, 4290, 4350, 4530, 4554, 4620] [0x155c0038003]))) (GTree.node (GTree.node (GTree.leaf 4116 [4158, 4200, 4236, 4278, 4416, 4554, 4620] [0x15740038003, 0x1d000e001c0038003]) (GTree.leaf 4140 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4620] [0x15940038003, 0x39a001c0018003, 0x5e004c0058003])) (GTree.node (GTree.leaf 4158 [4200, 4236, 4278, 4290, 4350, 4530, 4554, 4620] [0x39e001c0018003, 0x18e001c0038003, 0x43000e001c0018003]) (GTree.leaf 4194 [4200, 4236, 4278, 4290, 4350, 4416, 4530, 4554, 4740] [0x15dc0038003, 0x3a6001c0018003])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 4224 [4236, 4278, 4290, 4350, 4416, 4530, 4554, 4620] [0x16040038003]) (GTree.node (GTree.leaf 4260 [4278, 4290, 4416, 4530, 4554, 4620, 4740] [0xd540058003]) (GTree.leaf 4278 [4290, 4350, 4416, 4530, 4554, 4620, 4740] [0x164c0038003]))) (GTree.node (GTree.node (GTree.leaf 4290 [4350, 4416, 4530, 4554, 4620] [0xd6c0058003]) (GTree.leaf 4314 [4350, 4416, 4530, 4554, 4620] [0x167c0038003])) (GTree.node (GTree.leaf 4320 [4350, 4416, 4530, 4620, 4740] [0x610016000c0018003, 0x3e004c0088003]) (GTree.leaf 4374 [4416, 4530, 4554, 4740] [0x1a000c00180030006000c0018003])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 4380 [4416, 4530, 4620, 4740] [0xdb40058003, 0x24a002c0018003]) (GTree.leaf 4410 [4416, 4530, 4554, 4620, 4740, 4908] [0xdcc0058003])) (GTree.node (GTree.leaf 4428 [4530, 4554, 4620, 4740, 4908] [0xb8c0068003]) (GTree.leaf 4488 [4530, 4554, 4620, 4740, 4908] [0x66400b8003]))) (GTree.node (GTree.node (GTree.leaf 4500 [4530, 4554, 4620, 4740, 4908] [0x1f600340018003, 0x650016000c0018003]) (GTree.leaf 4518 [4530, 4554, 4620, 4740] [0x7dc0098003])) (GTree.node (GTree.leaf 4524 [4530, 4554, 4620, 4740, 4908, 5070] [0x7600340068003]) (GTree.leaf 4530 [4554, 4740, 4908, 5070] [0xe2c0058003]))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 4560 [4620, 4740, 4908, 5106] [0xbe40068003]) (GTree.leaf 4608 [4620, 4740, 4908, 5070, 5106] [0x20200340018003])) (GTree.node (GTree.leaf 4632 [4740, 4908, 5070] [0xc140068003]) (GTree.leaf 4814 [5070, 5106] [0x12ce8003]))) (GTree.node (GTree.node (GTree.leaf 4830 [4908, 5070, 5106] [0x8e00bc0018003]) (GTree.leaf 4860 [4908, 5070] [0x12fc8003])) (GTree.node (GTree.leaf 4950 [5070, 5106] [0x13568003]) (GTree.leaf 5376 [5544, 5580, 5592, 5718, 5754, 5844] [0x7040068005])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 5400 [5544, 5550, 5580, 5592, 5730] [0x4a007c0028005, 0x8740058005, 0xda002c0028005]) (GTree.leaf 5460 [5544, 5580, 5592, 5730, 5754, 5844] [0x6a002c0038007])) (GTree.node (GTree.leaf 5472 [5544, 5550, 5580, 5592, 5754, 5844, 5994] [0x7240068005]) (GTree.leaf 5500 [5544, 5580, 5592, 5844] [0x3ec00b8005]))) (GTree.node (GTree.node (GTree.leaf 5520 [5544, 5550, 5580, 5592, 5718, 5730, 5844] [0x7340068005]) (GTree.leaf 5700 [5718, 5730, 5754, 5844, 5994] [0x1ca00140028005])) (GTree.node (GTree.leaf 5850 [5994] [0x20c00f8007, 0xb6d8005, 0x124c0028005]) (GTree.leaf 5922 [5994] [0xb918005]))))))))
theorem block14_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 28672 blockTree14 &&& mask2048 == mask2048) = true := rfl
def blockTree15 : GTree := (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 1680 [1698, 1776, 1848, 1920, 2022] [0xe8007000a00140018002, 0x2c0038007000a000c0010002]) (GTree.node (GTree.leaf 1728 [1776, 1848, 1920, 2022] [0x248007000a000c0010002, 0x940038005000600080010002, 0x26001c0028003000400080010002, 0x4400380050006000c0018002]) (GTree.leaf 1760 [1776, 1848, 1920, 2022] [0x5c0058005000600080010002]))) (GTree.node (GTree.node (GTree.leaf 1764 [1776, 1848, 1920, 2304] [0x1c0038007000a000c0018002]) (GTree.leaf 1776 [1848, 1920] [0x95000e00140018002])) (GTree.node (GTree.leaf 1800 [1848, 1920, 2022, 2304] [0x97000e00140018002]) (GTree.leaf 2016 [2022, 2304, 2412] [0x7e200140018002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2096 [2304, 2412, 2616] [0x83200140018002, 0x838005000600080010002]) (GTree.leaf 2112 [2304, 2412, 2616] [0x17002200340018002, 0x8600140018002000400080010002])) (GTree.node (GTree.leaf 2124 [2304, 2412] [0x84e00140018002]) (GTree.leaf 2160 [2304, 2412, 2616] [0xf40038003000600080010002, 0x1a002c0018003000600080010002, 0x25001a002c0018002, 0x280050006000c0018003000400080010002]))) (GTree.node (GTree.node (GTree.leaf 2232 [2304, 2412, 2616, 2778] [0x175000e000c0010002]) (GTree.leaf 2268 [2304, 2412, 2616, 2766] [0x15800d0006000c0018002, 0x128007000e000c0018002])) (GTree.node (GTree.leaf 2304 [2412, 2616, 2766] [0x8800d000e00140010002, 0x602001c0018002]) (GTree.leaf 2340 [2412, 2616, 2778] [0x9d0016000c0018002, 0x1a800b0006000c0018002]))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2376 [2412, 2616, 2874] [0x21800d0006000c0010002]) (GTree.leaf 2400 [2412, 2616, 2766, 2778] [0x970022000c0010002])) (GTree.node (GTree.leaf 2496 [2616, 2766, 2778, 2874, 2958, 3036, 3042] [0x350006000c0010002000400080010002, 0x27200440018002, 0x9d0022000c0010002, 0x278011000600080010002, 0xd001a000c0010002000400080010002]) (GTree.leaf 2520 [2616, 2958, 3042] [0x8e000c0018003000400080010002, 0x92011c0018002, 0x3d0056000c0010002, 0x47004a000c0010002, 0x2b0052000c0018002, 0x68007000e00140028002]))) (GTree.node (GTree.node (GTree.leaf 2538 [2616, 2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x4f540018002, 0x8d80030006000c0010002]) (GTree.leaf 2550 [2616, 2766, 2778, 2874, 2958, 2970, 3036] [0x4fb40018002, 0x13ee000c0010002])) (GTree.node (GTree.leaf 2580 [2616, 2778, 2874, 2958, 3036, 3042] [0xd72000c0018002]) (GTree.leaf 2586 [2616, 2766, 2778, 2874, 2958, 2970, 3042] [0x35f0006000c0010002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 2592 [2616, 2874, 2958, 2970] [0x146000c0010002000400080010002, 0x92000c0018003000400080010002]) (GTree.leaf 2604 [2616, 2766, 2874, 2970, 3036, 3042] [0x51640018002])) (GTree.node (GTree.leaf 2610 [2616, 2766, 2778, 2874, 2958, 2970, 3042] [0xd9a000c0018002]) (GTree.leaf 2618 [2766, 2778, 2874, 2970, 3036, 3042] [0x51d40018002]))) (GTree.node (GTree.node (GTree.leaf 2658 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x14c6000c0010002, 0x3770006000c0010002]) (GTree.leaf 2670 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x14de000c0010002])) (GTree.node (GTree.leaf 2682 [2766, 2778, 2874, 2958, 2970, 3042] [0x14f6000c0010002, 0xdfa000c0018002]) (GTree.leaf 2686 [2766, 2778, 2958, 3042] [0x14fe000c0010002])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 2706 [2766, 2778, 2874, 2958, 2970, 3036, 3042] [0x54940018002, 0x1526000c0010002]) (GTree.node (GTree.leaf 2736 [2766, 2778, 2874, 2958, 3036, 3042, 3240, 3258] [0xe5000e00140010002]) (GTree.leaf 2820 [2874, 2958, 2970, 3036, 3042, 3240, 3258, 3360] [0x236002c0028002]))) (GTree.node (GTree.node (GTree.leaf 2880 [2958, 3036, 3042, 3240, 3258, 3360] [0x25002200140028002, 0x7c0068005000400080010002]) (GTree.leaf 2916 [2958, 2970, 3036, 3042, 3240, 3258, 3354] [0x146004c0028002])) (GTree.node (GTree.leaf 2970 [3036, 3042, 3240, 3258, 3354, 3432] [0x130016002c0038002]) (GTree.leaf 2988 [3036, 3042, 3240, 3258, 3354, 3360] [0x14e004c0028002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3000 [3036, 3042, 3240, 3360, 3432, 3540] [0xca007c0028002]) (GTree.leaf 3024 [3036, 3042, 3240, 3354, 3360, 3432] [0xda00740028002])) (GTree.node (GTree.leaf 3060 [3240, 3258, 3354, 3360, 3432, 3540] [0x2fd40028002, 0x133000a00140010002]) (GTree.leaf 3066 [3258, 3354, 3360, 3432] [0x2fec0028002]))) (GTree.node (GTree.node (GTree.leaf 3072 [3240, 3354, 3360, 3432, 3540, 3594] [0x3040028002000400080010002]) (GTree.leaf 3090 [3240, 3258, 3354, 3360, 3432, 3594] [0x4d600140028002])) (GTree.node (GTree.leaf 3096 [3240, 3258, 3360, 3432, 3594] [0xc1a00140010002, 0x15a00340038002]) (GTree.leaf 3120 [3240, 3258, 3360, 3432, 3540] [0x35001a002c0010002, 0x6a00a40038002, 0x10600440038002, 0x30c40028002, 0x139000a00140010002, 0x4e8005000a00080010002, 0x13c0028005000400080010002, 0x9e00a40028002]))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 3144 [3240, 3354, 3360, 3432, 3540] [0x313000a00080010002]) (GTree.leaf 3162 [3240, 3258, 3354, 3360, 3432, 3540, 3594] [0x316c0028002])) (GTree.node (GTree.leaf 3168 [3240, 3360, 3432, 3540] [0xc2005c0038002, 0x31840028002, 0x31c0028002000400080010002]) (GTree.leaf 3180 [3240, 3258, 3360, 3432, 3540] [0x31b40028002]))) (GTree.node (GTree.node (GTree.leaf 3192 [3240, 3258, 3354, 3360, 3432, 3540, 3732] [0xc7a00140010002]) (GTree.leaf 3200 [3240, 3258, 3360, 3432] [0x290022002c0010002])) (GTree.node (GTree.leaf 3210 [3240, 3258, 3354, 3360, 3432, 3540, 3594, 3732] [0x50600140028002]) (GTree.leaf 3216 [3240, 3258, 3354, 3360, 3432, 3540, 3594] [0x32440028002, 0xc9200140010002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3234 [3240, 3258, 3354, 3360, 3432, 3540, 3594, 3732] [0xb8007000e001c0010002]) (GTree.leaf 3240 [3258, 3360, 3432, 3540] [0x92004c0058002, 0x1f002600340010002, 0xda00340058002, 0x92007c0038002])) (GTree.node (GTree.leaf 3258 [3354, 3360, 3540, 3594] [0x87e001c0010002]) (GTree.leaf 3264 [3360, 3432, 3540, 3594, 3732] [0x2240038002000400080010002, 0x440088007000400080010002]))) (GTree.node (GTree.node (GTree.leaf 3276 [3354, 3360, 3432, 3540, 3732] [0x88a001c0010002, 0x278007000e00080010002, 0x6a00ac0038002]) (GTree.leaf 3288 [3354, 3360, 3432, 3540, 3594] [0x892001c0010002])) (GTree.node (GTree.leaf 3300 [3354, 3360, 3432, 3540, 3594, 3732] [0x7a005c0058002, 0x1f002e002c0010002]) (GTree.leaf 3312 [3354, 3360, 3432, 3540, 3594, 3732] [0x8a8007000400080010002, 0x22c0038002000400080010002]))))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 3318 [3354, 3360, 3540, 3594] [0x27a001c0038002]) (GTree.node (GTree.leaf 3336 [3354, 3360, 3432, 3540, 3732] [0x22d000e00080010002]) (GTree.leaf 3360 [3432, 3540, 3732] [0x8e00440068002, 0x8c8007000400080010002]))) (GTree.node (GTree.node (GTree.leaf 3420 [3432, 3540, 3732, 3918] [0x98013001600080010002, 0x23a40038002, 0x23b000e00080010002]) (GTree.leaf 3432 [3540, 3594, 3732, 3918] [0xb800d001a00080010002])) (GTree.node (GTree.leaf 3450 [3594, 3732, 3918] [0x566002c0010002, 0x5e007c0058002]) (GTree.leaf 3456 [3540, 3594, 3732, 3918] [0x4a00340010002000400080010002, 0x902001c0010002])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 3552 [3594, 3732, 3918] [0x4a200340010002]) (GTree.leaf 3558 [3594, 3918] [0x128c0068002])) (GTree.node (GTree.leaf 3726 [3732, 3918, 4158] [0x14600bc0010002, 0xcf40098002]) (GTree.leaf 3798 [3918, 4158, 4236, 4278] [0x1dac8002]))) (GTree.node (GTree.node (GTree.leaf 3822 [3918, 4158, 4200, 4278, 4290] [0x3140278002]) (GTree.leaf 3846 [3918, 4158, 4278, 4350] [0x1e0e00080010002])) (GTree.node (GTree.leaf 3876 [3918, 4158, 4200, 4236, 4416] [0x79240010002]) (GTree.leaf 3930 [4158, 4200, 4236, 4278, 4290, 4350, 4416] [0x41c01e8002]))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 3936 [4158, 4200, 4236, 4278, 4416] [0x7b040010002]) (GTree.leaf 3960 [4158, 4200, 4236, 4290, 4416] [0x2d402c8002, 0x3c40218002])) (GTree.node (GTree.leaf 3984 [4200, 4236, 4278, 4290, 4350, 4416, 4530] [0x7cc0010002000400080010002]) (GTree.leaf 4014 [4158, 4236, 4278, 4290, 4350, 4554] [0x1f5c8002]))) (GTree.node (GTree.node (GTree.leaf 4016 [4200, 4236, 4278, 4416] [0x7dc0010002000400080010002]) (GTree.leaf 4050 [4158, 4200, 4278, 4290, 4350, 4416, 4530, 4554] [0x1fa600080010002])) (GTree.node (GTree.leaf 4056 [4158, 4200, 4236, 4278, 4350, 4416, 4554] [0x1fb40028003, 0x54a00140018003]) (GTree.leaf 4068 [4200, 4236, 4278, 4290, 4350, 4416, 4530, 4554] [0xe3000a000c0018003])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 4080 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4620] [0x33200140028003, 0x89000a00140018003, 0x112002c0038003]) (GTree.leaf 4092 [4158, 4200, 4236, 4290, 4416, 4530, 4554] [0x55600140018003])) (GTree.node (GTree.leaf 4104 [4158, 4200, 4236, 4416] [0x20140028003]) (GTree.leaf 4140 [4158, 4200, 4236, 4278, 4290, 4350, 4416, 4620] [0x5e007c0038003, 0x56600140018003, 0x8b000a00140018003, 0x178005000a000c0018003, 0x116002c0038003, 0x2f0016001c0018003]))) (GTree.node (GTree.node (GTree.leaf 4158 [4200, 4236, 4278, 4290, 4350, 4530, 4554, 4620] [0xb8007000e000c0018003]) (GTree.leaf 4176 [4200, 4236, 4278, 4416, 4554] [0xe9000a000c0018003])) (GTree.node (GTree.leaf 4196 [4200, 4236, 4278, 4416, 4554, 4620] [0x20cc0028003]) (GTree.leaf 4200 [4236, 4278, 4350, 4416, 4530, 4620, 4740] [0x34a00140028003])))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 4212 [4236, 4278, 4290, 4350, 4416, 4554, 4620] [0x2780050006000c0018003]) (GTree.node (GTree.leaf 4220 [4236, 4278, 4290, 4350, 4416, 4530, 4620, 4740] [0x20fc0028003]) (GTree.leaf 4320 [4350, 4416, 4530, 4620, 4740] [0x52004c0068003, 0x5200940038003, 0x21c40028003, 0x36200140028003]))) (GTree.node (GTree.node (GTree.leaf 4374 [4416, 4530, 4554, 4740] [0x16cc0038003, 0x4c00380030006000c0018003]) (GTree.leaf 4410 [4416, 4530, 4554, 4620, 4740, 4908] [0x16fc0038003, 0x3d6001c0018003, 0x47000e001c0018003])) (GTree.node (GTree.leaf 4440 [4620, 4740, 4908] [0x17240038003]) (GTree.leaf 4458 [4530, 4554, 4620, 4740] [0x173c0038003])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 4476 [4530, 4554, 4620, 4740, 4908] [0x17540038003]) (GTree.leaf 4482 [4530, 4554, 4620] [0xa7000e000c0018003])) (GTree.node (GTree.leaf 4566 [4620, 4908, 5070, 5106] [0x17cc0038003]) (GTree.leaf 4620 [4740, 4908, 5106] [0x1d0016002c0018003]))) (GTree.node (GTree.node (GTree.leaf 4716 [4740, 4908] [0xc4c0068003]) (GTree.leaf 4850 [4908, 5070, 5106] [0xf2c0058003])) (GTree.node (GTree.leaf 4998 [5070, 5106, 5544] [0x3bc0158003]) (GTree.leaf 5058 [5070, 5106, 5544, 5580] [0x8cc0098003]))))) (GTree.node (GTree.node (GTree.node (GTree.node (GTree.leaf 5088 [5106, 5544, 5550, 5592] [0x13e08003]) (GTree.leaf 5148 [5544, 5580] [0x35a40018003])) (GTree.node (GTree.leaf 5160 [5544, 5580, 5592] [0x2b401e8003]) (GTree.leaf 5184 [5544, 5550, 5580, 5592, 5730] [0x14408003]))) (GTree.node (GTree.node (GTree.leaf 5250 [5544, 5550, 5580, 5592, 5718, 5730, 5754] [0x14828003]) (GTree.leaf 5256 [5544, 5550, 5580, 5592, 5718, 5754] [0xdb40038005])) (GTree.node (GTree.leaf 5280 [5544, 5550, 5580, 5592, 5718] [0xdc40038005]) (GTree.leaf 5310 [5550, 5580, 5592, 5718, 5730] [0x93a000c0018003])))) (GTree.node (GTree.node (GTree.node (GTree.leaf 5340 [5544, 5550, 5580, 5592, 5718, 5844] [0x166001c0028005]) (GTree.leaf 5364 [5544, 5580, 5592, 5730, 5844] [0x952000c0018003])) (GTree.node (GTree.leaf 5376 [5544, 5580, 5592, 5718, 5754, 5844] [0x15008003]) (GTree.leaf 5400 [5544, 5550, 5580, 5592, 5730] [0x13001a00140028005, 0x16a001c0028005]))) (GTree.node (GTree.node (GTree.leaf 5436 [5544, 5580, 5592, 5718, 5730, 5844] [0xe2c0038005]) (GTree.leaf 5460 [5544, 5580, 5592, 5730, 5754, 5844] [0xe3c0038005, 0x106001c0038005])) (GTree.node (GTree.leaf 5472 [5544, 5550, 5580, 5592, 5754, 5844, 5994] [0x26004c0088005]) (GTree.leaf 5700 [5718, 5730, 5754, 5844, 5994] [0x8ec0058005]))))))))
theorem block15_ok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal 30720 blockTree15 &&& mask2048 == mask2048) = true := rfl

lemma block_solve (base : ℕ) (t : GTree) (tgt : ℕ)
    (hok : (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal base t &&& tgt == tgt) = true)
    (i : ℕ) (htgt : tgt.testBit i = true) :
    ∃ k : ℕ, k ≤ 556 ∧ 0 < k ∧ k < base + i ∧ 4 ∣ Nat.totient (base + i - k) ∧
      let m := Nat.totient k + Nat.totient (base + i - k) / 4
      (prime m - m).Prime ∧ (prime m + m).Prime := by
  rw [← oddPrimeMask_eq] at hok
  exact evalGTree_sound goodMMaskVal kTreeVal goodMMaskVal_sound kTreeVal_sound base t i
    (target_cover_bit _ tgt i hok htgt)

lemma h1_proof : OMA.R_oeis_a233539_R1_H2_R1.H1 := by
  intro n h59 hlt
  set q := n / 2048
  set i := n % 2048
  have hi : i < 2048 := Nat.mod_lt n (by omega)
  have hq : q < 16 := by omega
  have hn : q * 2048 + i = n := by omega
  have hcase : ∀ base t tgt,
      base = q * 2048 →
      (evalGTree oddPrimeMaskVal goodMMaskVal kTreeVal base t &&& tgt == tgt) = true →
      tgt.testBit i = true →
      ∃ k : ℕ, k ≤ 556 ∧ 0 < k ∧ k < n ∧ 4 ∣ Nat.totient (n - k) ∧
        let m := Nat.totient k + Nat.totient (n - k) / 4
        (prime m - m).Prime ∧ (prime m + m).Prime := by
    intro base t tgt hbase hok htgt
    have hbi : base + i = n := by omega
    rw [← hbi]
    exact block_solve base t tgt hok i htgt
  by_cases h8 : q < 8
  · by_cases h4 : q < 4
    · by_cases h2 : q < 2
      · by_cases h1 : q = 0
        · exact hcase 0 blockTree0 target0 (by omega) block0_ok (target0_testBit i (by omega) hi)
        · exact hcase 2048 blockTree1 mask2048 (by omega) block1_ok (mask2048_testBit i hi)
      · by_cases h3 : q = 2
        · exact hcase 4096 blockTree2 mask2048 (by omega) block2_ok (mask2048_testBit i hi)
        · exact hcase 6144 blockTree3 mask2048 (by omega) block3_ok (mask2048_testBit i hi)
    · by_cases h6 : q < 6
      · by_cases h5 : q = 4
        · exact hcase 8192 blockTree4 mask2048 (by omega) block4_ok (mask2048_testBit i hi)
        · exact hcase 10240 blockTree5 mask2048 (by omega) block5_ok (mask2048_testBit i hi)
      · by_cases h7 : q = 6
        · exact hcase 12288 blockTree6 mask2048 (by omega) block6_ok (mask2048_testBit i hi)
        · exact hcase 14336 blockTree7 mask2048 (by omega) block7_ok (mask2048_testBit i hi)
  · by_cases h12 : q < 12
    · by_cases h10 : q < 10
      · by_cases h9 : q = 8
        · exact hcase 16384 blockTree8 mask2048 (by omega) block8_ok (mask2048_testBit i hi)
        · exact hcase 18432 blockTree9 mask2048 (by omega) block9_ok (mask2048_testBit i hi)
      · by_cases h11 : q = 10
        · exact hcase 20480 blockTree10 mask2048 (by omega) block10_ok (mask2048_testBit i hi)
        · exact hcase 22528 blockTree11 mask2048 (by omega) block11_ok (mask2048_testBit i hi)
    · by_cases h14 : q < 14
      · by_cases h13 : q = 12
        · exact hcase 24576 blockTree12 mask2048 (by omega) block12_ok (mask2048_testBit i hi)
        · exact hcase 26624 blockTree13 mask2048 (by omega) block13_ok (mask2048_testBit i hi)
      · by_cases h15 : q = 14
        · exact hcase 28672 blockTree14 mask2048 (by omega) block14_ok (mask2048_testBit i hi)
        · exact hcase 30720 blockTree15 mask2048 (by omega) block15_ok (mask2048_testBit i hi)

end OMA_A233539_H1

theorem OMA.solution : OMA.R_oeis_a233539_R1_H2_R1.H1 :=
  OMA_A233539_H1.h1_proof
