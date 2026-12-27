import OMAReductions.R_OeisA238224_conjecture_R1

/-!
A complete kernel certificate for 2 <= n <= 2000 in A238224.

Every n has positive j < k <= n with k = j*q+1, q positive, and pi(j*n)
dividing pi(k*n). The certificate verifies all required prime counts with two
sieve windows and checks all 1999 witnesses against the exact j/q ranges.
All computations use decide +kernel. The unbounded conjecture is not asserted.

Credit: @Dolcruz

Attribution. The sieve (`multMask`, `stepW`, `sieveW`, ...), the SWAR population count
(`dsum`, `swar`, `pc`, ...) and the certified-table checker (`Good`, `chk`, ...) are adapted
from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

(Double quotes in the license notice are written as single quotes because this
repository forbids the double-quote character.) The generic implementation is
adapted from the accepted proofs/oeis-a262999.lean and the complete windowed
A262446 certificate submitted by @Dolcruz in pending PR80358:
https://github.com/lefttosolve2/open-math-agents/pull/80358
(file proofs/OeisA262446.conjecture_1.R1.H1.lean).
Changes here: two sieve windows through 1844280, arbitrary sorted count
queries encoded in a 21-bit table, and 1999 independently generated divisibility
witnesses with their exact j/q bounds. The sorted query/count scaffolding is
adapted from this session's A238902 certificate. All certificate data are
untrusted until verified by the kernel.
-/

namespace A238224Certificate
/-! ## Bitmask of the multiples of `d` -/

/-- `m ||| (m <<< s)`. -/
def dbl (s m : ℕ) : ℕ := m ||| (m <<< s)

/-- The bitmask of the multiples of `d` below `d * 2 ^ t`, built by doubling. -/
def multMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 => dbl (d * 2 ^ t) (multMask d t)

theorem testBit_multMask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (multMask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [multMask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [multMask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

/-- The bits of `B` not in `M`. -/
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

/-- The least multiple of `d` that is at least `max lo (2 * d)`. -/
def firstMult (lo d : ℕ) : ℕ := (max lo (2 * d) + d - 1) / d * d

theorem dvd_firstMult (lo d : ℕ) : d ∣ firstMult lo d := Dvd.intro_left _ rfl

theorem le_firstMult {lo d : ℕ} (hd : 0 < d) : max lo (2 * d) ≤ firstMult lo d := by
  set m := max lo (2 * d)
  have hdm := Nat.div_add_mod (m + d - 1) d
  have hmod := Nat.mod_lt (m + d - 1) hd
  rw [firstMult, Nat.mul_comm]
  set q := (m + d - 1) / d
  set r := (m + d - 1) % d
  omega

theorem firstMult_le {lo d x : ℕ} (hd : 0 < d) (hdx : d ∣ x) (hx : max lo (2 * d) ≤ x) :
    firstMult lo d ≤ x := by
  obtain ⟨y, rfl⟩ := hdx
  rw [firstMult, Nat.mul_comm d y]
  apply Nat.mul_le_mul_right
  · rw [Nat.div_le_iff_le_mul_add_pred hd]
    set m := max lo (2 * d)
    set z := d * y
    omega

/-- One sieve step on the window `[lo, lo + S)`: clear the multiples `x` of `d` with
`2 * d ≤ x`. -/
def stepW (lo S d B : ℕ) : ℕ := clear B (multMask d (tB S d) <<< (firstMult lo d - lo))

theorem testBit_stepW {lo S d B i : ℕ} (hd : 0 < d) (hi : i < S) :
    (stepW lo S d B).testBit i = true ↔
      B.testBit i = true ∧ ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [stepW, testBit_clear, Bool.and_eq_true, Bool.not_eq_true', Nat.testBit_shiftLeft,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.eq_false_iff, ne_eq,
    testBit_multMask hd]
  have hc := le_firstMult (lo := lo) hd
  have hcd := dvd_firstMult lo d
  have hS := lt_mul_two_pow_tB (S := S) hd
  rw [max_le_iff] at hc
  apply and_congr_right
  intro _
  constructor
  · rintro (hlt | hnot) ⟨h2d, hdvd⟩
    · have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      omega
    · apply hnot
      have hle := firstMult_le (lo := lo) hd hdvd (max_le_iff.mpr ⟨by omega, h2d⟩)
      refine ⟨?_, by omega⟩
      have h := Nat.dvd_sub hdvd hcd
      rwa [show lo + i - firstMult lo d = i - (firstMult lo d - lo) by omega] at h
  · intro hnot
    by_cases hlt : i < firstMult lo d - lo
    · left; omega
    · right
      rintro ⟨hdvd, _⟩
      apply hnot
      refine ⟨by omega, ?_⟩
      have h := Nat.dvd_add hdvd hcd
      rwa [show i - (firstMult lo d - lo) + firstMult lo d = lo + i by omega] at h

/-- The window `[lo, lo + S)` with the integers below `2` removed. -/
def initW (lo S : ℕ) : ℕ := (2 ^ S - 1) ^^^ (2 ^ (2 - lo) - 1)

theorem testBit_initW {lo S i : ℕ} (hi : i < S) :
    (initW lo S).testBit i = true ↔ 2 ≤ lo + i := by
  rw [initW, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    decide_eq_true hi, Bool.true_xor, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- The sieve of the window `[lo, lo + S)` by the list `ds`: bit `i` stands for `lo + i`. -/
def sieveW (lo S : ℕ) (ds : List ℕ) : ℕ := ds.foldl (fun B d => stepW lo S d B) (initW lo S)

theorem testBit_foldl_stepW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    ∀ B : ℕ, (ds.foldl (fun B d => stepW lo S d B) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  induction ds with
  | nil => intro B; simp
  | cons d ds ih =>
    intro B
    rw [List.foldl_cons, ih (fun e he => hds e (List.mem_cons_of_mem d he)),
      testBit_stepW (hds d List.mem_cons_self) hi, List.forall_mem_cons, and_assoc]

theorem testBit_sieveW {lo S i : ℕ} (hi : i < S) (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (sieveW lo S ds).testBit i = true ↔
      2 ≤ lo + i ∧ ∀ d ∈ ds, ¬ (2 * d ≤ lo + i ∧ d ∣ lo + i) := by
  rw [sieveW, testBit_foldl_stepW hi ds hds, testBit_initW hi]

theorem sieve_cond_iff_prime {N x : ℕ} (hx : x < N) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d) :
    (2 ≤ x ∧ ∀ d ∈ ds, ¬ (2 * d ≤ x ∧ d ∣ x)) ↔ x.Prime := by
  constructor
  · rintro ⟨h2, hnone⟩
    by_contra hnp
    have hx1 : x ≠ 1 := by omega
    have hq := Nat.minFac_prime hx1
    have hsq : x.minFac ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega) hnp
    have hmem : x.minFac ∈ ds := hall _ hq (by nlinarith)
    apply hnone _ hmem
    refine ⟨?_, Nat.minFac_dvd x⟩
    obtain ⟨y, hy⟩ := Nat.minFac_dvd x
    have hy2 : 2 ≤ y := by
      by_contra hy2
      interval_cases y
      · omega
      · rw [mul_one] at hy
        exact hnp (hy ▸ hq)
    nlinarith
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h2d, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
    · have := hds d hd
      omega
    · have := hp.two_le
      omega

/-! ## Population count by SWAR -/

/-- The sum of the first `L` base-`2 ^ w` digits of `x`. -/
def dsum (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, x => x % 2 ^ w + dsum w L (x / 2 ^ w)

/-- `(q ^ L - 1) / (q - 1) = 1 + q + ... + q ^ (L - 1)`. -/
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

/-- The mask selecting the low `w` bits of each of `L` consecutive `2 * w`-bit fields,
in closed form. -/
def evenMask (w L : ℕ) : ℕ := (2 ^ w - 1) * (((2 ^ (2 * w)) ^ L - 1) / (2 ^ (2 * w) - 1))

theorem evenMask_succ (w L : ℕ) :
    evenMask w (L + 1) = 2 ^ (2 * w) * evenMask w L + (2 ^ w - 1) := by
  have hq : 2 ≤ 2 ^ (2 * w) ∨ w = 0 := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exact Or.inr h
    · left
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases hq with hq | rfl
  · rw [evenMask, evenMask, geo_succ hq]
    ring
  · simp [evenMask]

/-- One SWAR step: add adjacent `w`-bit fields into `2 * w`-bit fields. -/
def swar (w L x : ℕ) : ℕ := (x &&& evenMask w L) + ((x >>> w) &&& evenMask w L)

theorem land_evenMask_succ (w L x : ℕ) :
    x &&& evenMask w (L + 1) = 2 ^ (2 * w) * ((x / 2 ^ (2 * w)) &&& evenMask w L) + x % 2 ^ w := by
  have hpow : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : 2 ^ w - 1 < 2 ^ (2 * w) := by have := Nat.one_le_two_pow (n := w); omega
  have h2 : x % 2 ^ w < 2 ^ (2 * w) := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) hpow
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_land, evenMask_succ, Nat.testBit_two_pow_mul_add _ h1,
    Nat.testBit_two_pow_mul_add _ h2]
  split_ifs with hj
  · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Bool.and_comm]
  · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem swar_succ (w L x : ℕ) :
    swar w (L + 1) x =
      2 ^ (2 * w) * swar w L (x / 2 ^ (2 * w)) + (x % 2 ^ w + x / 2 ^ w % 2 ^ w) := by
  have hshift : x >>> w / 2 ^ (2 * w) = (x / 2 ^ (2 * w)) >>> w := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      Nat.div_div_eq_div_mul, Nat.mul_comm]
  rw [swar, swar, land_evenMask_succ, land_evenMask_succ, hshift, Nat.shiftRight_eq_div_pow x w]
  ring

theorem dsum_swar {w : ℕ} (hw : 0 < w) (L : ℕ) :
    ∀ x : ℕ, dsum (2 * w) L (swar w L x) = dsum w (2 * L) x := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    have hd0 : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hd1 : x / 2 ^ w % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hr : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by omega
    have hdiv : x / 2 ^ w / 2 ^ w = x / 2 ^ (2 * w) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, two_mul]
    rw [swar_succ, show 2 * (L + 1) = 2 * L + 1 + 1 by ring, dsum, dsum, dsum,
      Nat.add_comm (2 ^ (2 * w) * _), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add, ih, hdiv, add_assoc]

theorem dsum_swar' {w w2 L L2 : ℕ} (hw : 0 < w) (hw2 : w2 = 2 * w) (hL2 : L2 = 2 * L)
    (x : ℕ) : dsum w2 L (swar w L x) = dsum w L2 x := by
  rw [hw2, hL2, dsum_swar hw]

/-- Population count of the low `32768` bits, by fifteen SWAR steps. -/
def pc (x : ℕ) : ℕ :=
  swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8 (swar 1024 16 (swar 512 32
    (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512 (swar 16 1024 (swar 8 2048
      (swar 4 4096 (swar 2 8192 (swar 1 16384 x)))))))))))))) % 2 ^ 32768

theorem pc_eq_dsum (x : ℕ) : pc x = dsum 1 32768 x := by
  have h : pc x = dsum 32768 1 (swar 16384 1 (swar 8192 2 (swar 4096 4 (swar 2048 8
      (swar 1024 16 (swar 512 32 (swar 256 64 (swar 128 128 (swar 64 256 (swar 32 512
        (swar 16 1024 (swar 8 2048 (swar 4 4096 (swar 2 8192 (swar 1 16384 x))))))))))))))) := by
    rw [pc, dsum, dsum, add_zero]
  rw [h, dsum_swar' (w := 16384) (w2 := 32768) (L := 1) (L2 := 2) (by norm_num) rfl rfl,
    dsum_swar' (w := 8192) (w2 := 16384) (L := 2) (L2 := 4) (by norm_num) rfl rfl,
    dsum_swar' (w := 4096) (w2 := 8192) (L := 4) (L2 := 8) (by norm_num) rfl rfl,
    dsum_swar' (w := 2048) (w2 := 4096) (L := 8) (L2 := 16) (by norm_num) rfl rfl,
    dsum_swar' (w := 1024) (w2 := 2048) (L := 16) (L2 := 32) (by norm_num) rfl rfl,
    dsum_swar' (w := 512) (w2 := 1024) (L := 32) (L2 := 64) (by norm_num) rfl rfl,
    dsum_swar' (w := 256) (w2 := 512) (L := 64) (L2 := 128) (by norm_num) rfl rfl,
    dsum_swar' (w := 128) (w2 := 256) (L := 128) (L2 := 256) (by norm_num) rfl rfl,
    dsum_swar' (w := 64) (w2 := 128) (L := 256) (L2 := 512) (by norm_num) rfl rfl,
    dsum_swar' (w := 32) (w2 := 64) (L := 512) (L2 := 1024) (by norm_num) rfl rfl,
    dsum_swar' (w := 16) (w2 := 32) (L := 1024) (L2 := 2048) (by norm_num) rfl rfl,
    dsum_swar' (w := 8) (w2 := 16) (L := 2048) (L2 := 4096) (by norm_num) rfl rfl,
    dsum_swar' (w := 4) (w2 := 8) (L := 4096) (L2 := 8192) (by norm_num) rfl rfl,
    dsum_swar' (w := 2) (w2 := 4) (L := 8192) (L2 := 16384) (by norm_num) rfl rfl,
    dsum_swar' (w := 1) (w2 := 2) (L := 16384) (L2 := 32768) (by norm_num) rfl rfl]

theorem dsum_one_eq_count (L : ℕ) :
    ∀ x : ℕ, dsum 1 L x = Nat.count (fun i => x.testBit i = true) L := by
  induction L with
  | zero => intro x; rfl
  | succ L ih =>
    intro x
    rw [dsum, Nat.count_succ', ih, pow_one]
    simp only [Nat.testBit_div_two]
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

theorem count_lt_and {len M : ℕ} (q : ℕ → Prop) [DecidablePred q] (h : len ≤ M) :
    Nat.count (fun i => i < len ∧ q i) M = Nat.count q len := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    simp [hi]
  | succ M hM ih =>
    rw [Nat.count_succ, ih]
    simp only [show ¬ M < len by omega, false_and, if_false, add_zero]

/-- The number of set bits of `B` at positions `a, ..., a + len - 1`, for `len ≤ 32768`. -/
def segCount (B a len : ℕ) : ℕ := pc ((B >>> a) % 2 ^ len)

theorem segCount_eq {len : ℕ} (B a : ℕ) (hlen : len ≤ 32768) :
    segCount B a len = Nat.count (fun i => B.testBit (a + i) = true) len := by
  rw [segCount, pc_eq_dsum, dsum_one_eq_count, ← count_lt_and _ hlen]
  congr 1
  funext i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_iff]

/-! ## Certified tables of prime counts -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {n : ℕ}
    (h : ∀ i < n, p i ↔ q i) : Nat.count p n = Nat.count q n := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  apply Finset.filter_congr
  intro i hi
  exact h i (Finset.mem_range.mp hi)

/-- The list `L` records the number of primes below `f (j + i)` at its index `i`. -/
def Good (f : ℕ → ℕ) (j : ℕ) (L : List ℕ) : Prop :=
  ∀ i < L.length, Nat.count Nat.Prime (f (j + i)) = L.getD i 0

theorem Good.append {f : ℕ → ℕ} {j j' : ℕ} {L1 L2 : List ℕ} (h1 : Good f j L1)
    (h2 : Good f j' L2) (hj : j + L1.length = j') : Good f j (L1 ++ L2) := by
  intro i hi
  rw [List.length_append] at hi
  by_cases hlt : i < L1.length
  · rw [List.getD_append _ _ _ _ hlt]
    exact h1 i hlt
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    have h := h2 (i - L1.length) (by omega)
    rwa [show j' + (i - L1.length) = j + i by omega] at h

theorem Good.count_eq {f : ℕ → ℕ} {j : ℕ} {L : List ℕ} (h : Good f j L) {i c : ℕ}
    (hi : i < L.length) (hc : L.getD i 0 = c) : Nat.count Nat.Prime (f (j + i)) = c :=
  (h i hi).trans hc

/-- Checker for claimed prime counts along `f j, f (j + 1), ...`, starting from the count `c`
below `f j`, using the bitmask `B` of the primes in the window `[lo, lo + S)`. -/
def chk (f : ℕ → ℕ) (B lo S : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | j, c, v :: l =>
      (lo ≤ f j && f j ≤ f (j + 1) && f (j + 1) - f j ≤ 32768 && f (j + 1) ≤ lo + S &&
        v == c + segCount B (f j - lo) (f (j + 1) - f j)) && chk f B lo S (j + 1) v l

theorem chk_sound (f : ℕ → ℕ) (B lo S : ℕ)
    (hB : ∀ i < S, B.testBit i = true ↔ (lo + i).Prime) (l : List ℕ) :
    ∀ j c : ℕ, chk f B lo S j c l = true → Nat.count Nat.Prime (f j) = c →
      Good f (j + 1) l := by
  induction l with
  | nil => intro j c _ _ i hi; simp at hi
  | cons v l ih =>
    intro j c hchk hc
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hlo, hmono⟩, hgap⟩, hS⟩, hv⟩, hrest⟩ := hchk
    have hcount : Nat.count Nat.Prime (f (j + 1)) = v := by
      have hsplit : f (j + 1) = f j + (f (j + 1) - f j) := by omega
      rw [hsplit, Nat.count_add, hc, hv, segCount_eq _ _ hgap]
      congr 1
      apply count_congr_lt
      intro i hi
      rw [hB _ (by omega), show lo + (f j - lo + i) = f j + i by omega]
    have hgood := ih (j + 1) v hrest hcount
    intro i hi
    rcases i with _ | i
    · simpa using hcount
    · have h := hgood i (by simpa using hi)
      rw [List.getD_cons_succ, ← h, show j + 1 + (i + 1) = j + 1 + 1 + i by omega]

/-! ## The sieving primes: the primes below `2300` -/

/-- The prime bitmask of `[0, 2300)`, sieved by `2, ..., 47`. -/
def smallSieve : ℕ := sieveW 0 2300 (List.range' 2 46)

theorem testBit_smallSieve {i : ℕ} (hi : i < 2300) : smallSieve.testBit i = true ↔ i.Prime := by
  have hpos : ∀ d ∈ List.range' 2 46, 0 < d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  have hall : ∀ p : ℕ, p.Prime → p * p < 2300 → p ∈ List.range' 2 46 := by
    intro p hp hpp
    have h2 := hp.two_le
    rw [List.mem_range'_1]
    constructor
    · exact h2
    · nlinarith
  have h2 : ∀ d ∈ List.range' 2 46, 2 ≤ d := by
    intro d hd
    rw [List.mem_range'_1] at hd
    omega
  rw [smallSieve, testBit_sieveW hi _ hpos,
    sieve_cond_iff_prime (by omega : 0 + i < 2300) _ hall h2, zero_add]


/-- The primes below `2300`. -/
def ds : List ℕ := (List.range 2300).filter (fun p => smallSieve.testBit p)

theorem ds_eq : ds = (List.range 2300).filter (fun p => smallSieve.testBit p) := rfl

theorem mem_ds {p : ℕ} : p ∈ ds ↔ p < 2300 ∧ p.Prime := by
  rw [ds_eq, List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hp, hbit⟩
    exact ⟨hp, (testBit_smallSieve hp).mp hbit⟩
  · rintro ⟨hp, hprime⟩
    exact ⟨hp, (testBit_smallSieve hp).mpr hprime⟩

/-- Sieving by `ds` is exact below `2300 ^ 2`. -/
def NMax : ℕ := 2300 * 2300

theorem testBit_sieveW_ds {lo S : ℕ} (hN : lo + S ≤ NMax) :
    ∀ i < S, (sieveW lo S ds).testBit i = true ↔ (lo + i).Prime := by
  intro i hi
  have hpos : ∀ d ∈ ds, 0 < d := fun d hd => (mem_ds.mp hd).2.pos
  have h2 : ∀ d ∈ ds, 2 ≤ d := fun d hd => (mem_ds.mp hd).2.two_le
  have hall : ∀ p : ℕ, p.Prime → p * p < NMax → p ∈ ds := by
    intro p hp hpp
    refine mem_ds.mpr ⟨?_, hp⟩
    by_contra hbig
    unfold NMax at hpp
    nlinarith
  rw [testBit_sieveW hi _ hpos, sieve_cond_iff_prime (by omega : lo + i < NMax) _ hall h2]


def packedPoints : ℕ := 0x1c2439e00006e000360001a8000d00006600032000188000c00005e0002e507b70000b4000596772c000158000ab74754000290001400009e598ce477a70001307f5980004b2c665000123da290000476eaa3000110000840004185c600000fdb497d4633e09c1f0000f7ca37aaa3bc8345e3fbef000076f98ba0001cebd6e591772b6939597dc8cf4e36357000037fed1b0000d41ad6800033f8459c592c8d096400031efad8de76c40c5614f13074d982572c00005f56baf9e857cc74bde615ebb32ef1c970752b80005b5fdad6db568d5eb2f0258b04ac168960000af67b575c2ab5cad5483ea800052bef28ca45453dea0f33501fba800013d1e69df994ed25a7418136fca99cc64cd86a640ad3000097cd04b876a5bf352d95e962a6496b3a4960d241a29180d487f5a400011d9ba8e2bd46f95a376f91b0ba8d19645319a2873d1000087b4543cf8a1e0d50e55a863ce43125a14cfd07c2283aa640eda2061dd000fe800003ff001fd0bcfdf6a7e95e3f3909f57ccfa6c27c4c73da909eceb4f61467b07f3d5181e2e54f000077bae3bbd01dd338ee2e076b9a3b4c09da1f4ec9207645d3b0cc1d675cea482748c039f709ccad0e31167171138a031c2100e00006ff9137d7f9bea78def6e6eee9374559b8ad0da24a6ca813632c9af690d79126afe73576c9a71a0d2ba268be4343c61a0000cf058676ff334ae998c34cc2aa6609a322b718eb64c6e5a6244131153185540c29fa60f283072098181cc036c600002fd0097ddecbe5485f2a12f20d177fdcbbb765dd242eb9c975cd0ba2ca5cf082e14f16fe30b72625b50f2d6de16a278b2a7a595352c886964404b1dca58b462c475960000afb6a56e9c2b74b95b340ac92e55fe72af90157560ab6965593f2ac301538cca5ed8528b528ed2944da4a249650c3f285dd14288ca117a506b9282009400009e8244f2822791693c64c9d7ba4e1a426f799366849b0d64d83f26b6613324c98f824c50c25a8592a9cc94f9e4a0dd24dbc926b7490bc248346240409200008f77e476862371591b6d48cfde46282231049184548bbca45907229c5913a9089bdc44de1225fa912990893ba449052200910e3c086652433212182210bdc48528c4245720ff81075e4834b240d89205d890274880fc2401ff200a89000007faba3fc941fce38fd4847ea2e3f0ee1f81a0fc0c47e04a3eecd1f7618fb9047dbb83eab41f4f08f9c987cca63e3811ee0d8f5c147aaf23d45f1e7858f36a079a983cab51e3500f1468786a43c2dd1dfbd0ef734776f63b9dd1dafb8ecf68765c23b00b1d8038ebe7c75bc23acb11d6140eaf04752883a8b81d3090e952473d3239d511cd978e6950731fc3986b1cbd10e5794723443904f1c6748e3318718e2389291c3328e0f5470442380201c0000df6ec6f95c375af1b94a8dc5046dafc368451b4098d9d5c6cb12361701af4a8d78546b7aa35b171ad5d8d61c46af22356eb1a7640d36386962e349031a38e8d0c006830a3417519f7e0cfa18676ca337a419ac08cd57c666ea33259198488cc07c65c7a32d6d1962c8ca1346491a32477191d88c7ef463b8c31bba18d280c5d6862624313091897e8c4b1061c8230cc91863d0c28486110230435182138c0fa46029a3000017f668bf3745f2d62f8fb17b910bc9745e2aa2f0fe178688bc0645d86a2e709172908b93645c5f02e22c170e38b84085bb502daab16cfe0b67645b2c62d87116bc68b5a445aa662d4a116a1c8b47545a0aa2cfc9167a68b38d4596c22ca91164eb8b1be058c9e2c5891613c8b055c57faa2bdbe15e7b0aee24576562b857158c98ac56455f702ae34156e48ab38c553ca2a8dd153390a867853ef829d4514d0c8a67bc5303429816149608a4244520c028f1a145f78a2cb8513a2287dd143348a17ac50a26281cf140768a00004f5262770913a9689d0104e63826fda137ce89a87c4cf7226626132f70995104c2ce25f6d12ebb8974e04b4da25543129f5894d5849f5e24e2d12677092724491bc2487a1237289171c489522437f121bc8903704801423fdd11f9988fb6447d7a236b9118f188be0445e4222f0c1173688b32045602228d0113ca889cbc4497822462110d088846843e2621efd10f700879cc43be22197f10c730851d442842213fd109df0846ac4234221197107df8839e4419d220c59105e5882efc4167820b101054e0829dc4141a2091910400881f7c40c8e204d5101e8880984400001ff010ff3707f3283e9381f3f50f99c87cc1c3e37a1f1880f80007bdd83ddfa1ea240f418879bfc3c8d81e1790f0b987839c3bbc41d7730eb940757f83a8ac1d3860e903073c3c39cb21cda40e598872bfc3954e1ca7a0e52f8728d43912c1c8270e38786f73c37b321baf20dce686e6b43700a1b7890db5e86d5f4369ec1b4070d80486ae1c355941aa410d4e706a3c034e1a1a5370d1f4868dd4341661a0a70cfd3867e7c33f0219e9d0cef086771033a8e19c3f0cd9086660432ef4195cd0cad086562c32ace193b70c90c064684321f218fef0c7af863a2831cd218dd50c5d2062e383150218a660c4e08625743129c1894a0c411861c6c30d821866c0c2d3861534309481839a0c1448601cc3008c180000bf9985f9f82fcc217e010bee185f4ac2f4721794a0bc6b85e18c2f0001778b0bba885d5f42e7aa172df0b89c85c2b82e062170010b7d705be682dba816cc00b57485a3382cfda166c60b233858f242c5be162b30b1088582042bc3a15e180ada6056b042b3e2159a60aca68564fc2b04e157630aba985533c2a98a152620a9038546742a2cc1515f0a8548541cc2a00a14abd0a5110527282919a147db0a32f850344280b213ec109e9384f30c278c813b0109d2884e558272361389209bb884dc8c26e141362409ae284d704269d8134e809a6084d10426702133210997f04c93c2635c131290986904c04425f8812faf097c084bc1025d5e12e6b0970184b7b425b9e12dab096ba84b25c258da12b2a0956b84a6d425362129180943e84a1ec24dd8126d10931c8497f424b82123ff091db048d342460a122ab09036847d0423c3e11d1008e3e8470002355211a3108ce4046504230fa1187008c0384600422dce116d408b2084539c224a61125108817843a98219aa10cbf0865e843104216ba10a4008500842714210b0107c1083db041e1c20efe107110834f8417f020b761051f082748410f820862103fc081fc040f202071a1023a0800003fdc41feaa0fe2c07e8783f4341f8c60fbde07de383ef081f6220fa9c07d4883dda41ee120f60a07aa283d5041e8020f3380788d83bc501ddaa0ee710772203b56c1d8de0ea01074ef0395941cabe0e4670722e0390641c66e0e31e070f88387b01c3d60e16f070a083823c1bea80df4106f90837b881bd820dd9506e738373541b9660dc8f06e0a836a3c1b46a0da3206d1703688c1b0da0d85906bd8835d101ae200d6c306b1a0357041aa100d3dd069a8834d3c1a5e20d2b5069078345e81a2b80d12f068770342781a0ba0d01f06800833dc819d720cd010667b8330941953e0c9be0648a032380191560c88306382831a8c18c9a0c649062cd030ec4186fe0c33d0616e030a881845a0c1440604082ff2c17ed20bf2705f6602fa9417c420bdea05ee002f474178be0bbeb05dde82ec7c175ca0ba7f05d3782e8dc1731a0b8e205c2402dc1416af60b54b05a9082d1441673a0b3910599c02ccc4166020b2c10593a82c854163aa0b1770585282c284161240b0700580c82bdf415dce0ae910573582b68c15ab20acef0560582af24157760abb70559d82abac155a80aa1e054d282a5e4152c60a95c054ab82a2741505c0a7610536c029b2414b100a55905247828fe4146160a26d051130287a4140420a01b04f99827b6013d6609ea104f3482797c13c7a09e0204ef98276c413b5809d2704e920273281398209c7904e13826b0c134c20993104c878262e013064097e104bea825ee812f1a0977504ba0025c6412e26096f104b4a8259e412b1c0949704a24824cdc12662092a10490c82485c1239809179048a1024204120ce08ec704752023a5411c9808e390471c02370411a1e08cb30462d0230701180808b7a045b90229bc112ee089290443002206010ee8086e104370021b2810d64085d70426c8211bc108800834f041360209081041e080ee0400d0200000ff1207f3103f7481f7480f9f207c3f03de481ee640f68207b0103d7501eab00f51a079d203cb481e36c0f1400789d03c1e81e0940f02e0780f03bd681de940ef320779203b9281d9700ebd20759a03abb81d5580ea720748903a2c81ceac0e74207357038e401c4a40e226070810380181be080dedc06f550374201b99c0db2e06d3b0367501b16c0d7ea06bf2035a081a8a40d3a406961034a981a0200cd8606660033030197e40cb8606499032328190cc0c81a063e0031d9818e740c6720633503169818ae40c52206263030b18184bc0c1f8060fa030668183200c15e060ad030468180c40c0500601902fe7017f1c0bec205efa02f78817b8c0bca205ddf02ee081748c0ba3805cf202e688173040b8e805c7102e288170e00b86205c0502dd2816e740b73605b3f02d8f016afc0b54c05a7902d288168f40b43a059e302cd381650c0b26c0592d02c950163e40b0f60579d02bc7015e2c0ae760573602b96815c840ae24056d702b5c815a140acfa0566e02b050157240ab72055a602ab08153780a9b0054bd02a548151200a80e053f7029f6014f580a7960534e0295c0149140a476051e7028d78146a40a2ec051580288b01438c0a192050a90284a81412409fee04fe3027f0013f2409eda04f6902796013c4409df004ec10275b8139b409cd804e590271381388c09c4204dc7026de8136e009b6c04d91026c581356409a1c04cf50266f013118097f604bf9025e4812ec0096f204b65025a1812cf8095e604aef02571812b040953a04a61024cb01245c0921a048850243b8120c40904a047c302371011b2408d52046a50233801193408c4804621023040117ac08b62045ad022be01149008a22044d70226981133408982044bc022400111e40889204417021fc810f6c0878804395021c9010d940866c0433302198810cb00862a042f102166810b1c085820428202132810990084b204255021280109380845a042220210b810828083ce041e3020df8106d008306040df0206781028408100040750202d0100f80807803f8501fa080fd0007e6203e0501ed000f40c079de03ce401e3b00f1540786403c1e01df900edac0768203b0101d6880e99c074cc03a5f01d2e80e96807462039f801ceb80e758073420398901cb980e5c8072820391d01c8d00e464072280390601c4600e1c4070ac0384901c0e80def806f2c0374301b6c80db5406d54036a301b5080da7006d2a0369101b3900d89406c340360901af780d7b406bd2035a101acb00d60c06a920352801a8880d40c069b6034bf01a4e80d238068ae0344101a1880cf64067a6033b9019cb00cdec066de0335a019a880cd3c06672033370198500cbb006582032b20195500ca8406512032870194200c8d40644c03223018f780c71806362031ab018cc80c630063020316f018aa80c4580622a0310f0188700c3c80615c0309f0184f00c21406108030790183180c0d80605e030150180600c02c0600c03005017f800bf5805eb602f410179d00bccc05e5802f100178200bb9c05d8602eab0173a00b94405c9402e27016e380b64c05b1602d5b0169680b49805a4a02cf30167400b39c0595e02ca40163180b1300582e02bf9015fb00afac057c802bc8015e080aec40572002b75015a880acb80564002a9f0154400aa000540c029e1014e480a6e405370029b4014d880a6900532202989014c180a5f4052b402957014a580a4f405256028f40147400a3780517a028b50145380a24c0510e028720143800a194050520282101400809fdc04fc2027aa013d3809e1404e84026fe01368809b0c04d82026ad01351009a5c04d28026850133b0098a404c38026170130980982c04b4402599012bb8095d404ab20253b01294809470049f4024f10127580934404954024a90124c809244048fe024640123080913404886024290121380908404840023c1011c1808de4046b6023320117b808bc804580022b401155008a40044ea022670113300895c04490022350111a008890044420222001103808808043d2021d9010e3008704043460219c010c28086000425802104010808083b4041ca020d7010430082040409a0204a0101a8080a403fe401fcd00fd8807e5c03f2201f8900fc0807d8c03eba01f5600fa8807d4003e9601f4100f9e007c7c03e3201f0100f7b007bc403ddc01ece00f64807b1403d7601eba00f5a807ac003d4201e9d00f4c807a5c03d0a01e8000f3b80799403cba01e5b00f208078b803c5201e2400f1000785403c2001e0b00efc8077bc03bd001de300eef00777403baa01dc500ee08076c403b4e01d9c00ec980764403b1e01d8e00ebd0075d403adc01d6200ea680750403a6801d2700e8a807410039f001ccb00e40807200038da01c6800e208070e40385601bef00df2006f400379201bb300dd7006e880371801b7c00dbb006dac036b201b5400da5006d000367201b3400d96806ca40362201afd00d6f006b140353201a9000d46006a14034d601a5a00d2800692c0346a01a1400cf600679c03386019bb00cb2806544032980192e00c94806490032220190900c808063dc031b2018c000c53806288031300188400c408061c4030b80185000c1c8060d4030540182400c03805ff402ff2017f800bfa805f9002fbe017da00bea805f4802fa2017cb00be0805ef002f5a0179e00bc2005d6002ea60173f00b9e005ce802e6c0173500b79805b6c02da4016cf00b66005acc02d3e0169900b43005a0402ce40166d00b328058fc02c720163600b0c00584802c1c0160900aff8057d402b82015b500ad680567402b2c0158b00abf8055cc02a8c0153700a9a0054ac02a3c0150400a7f0053ec029ea014e900a698053440299c014a100a490051e4028de0146a00a3200517c028980143500a13005014027f8013e3009ea004f2802780013bd009ce804e60026fe01375009b4804d98026ae01354009a9004d34026660132a00983804c0402600012fd0097a004bcc025dc012d500968004adc0253c0129400948804a34024c401261009228049100246a012210090d0048340241001203008f780475c0236c011aa008d200467c0232a01190008c580460c022f801159008a780442402204011010086f004294020f20106d0082b8041540209601049008210041040206e010110080480400001ff200ff1007f4003f8401fa600fba007d0803e7c01f3a00f9b007cc803e5401f0a00f7d007bc803dd401ed600f67007b1803d7801eb200f55007a3803cf401e6e00f3300798803c8801e3200f0d00782003c0401dfa00efb0077c803bdc01de200ee900769803b3801d9a00ec900763803b1401d8200eb300754803a9c01d4600ea10074e803a5401d1a00e86007418039fc01cfa00e7b0073c8039d001ce600e6d0073300396c01cb200e490072300391401c8600e3d0071d8038bc01c4600e1b0070d00386401c1a00e05007018037d801bea00ded006f080377c01bb600dd3006e880374001b9200dc7006e280370401b7600db9006da8036cc01b6400da5006ce00366401b2600d81006bf8035f401af600d77006bb0035cc01ae200d66006ae80356401aaa00d420069e8034ec01a6c00d350069a0034cc01a5a00d210068c80345401a2600d0c006818033f8019f200cea006748033a0019ce00cdf0066e80336c019aa00cd1006668033300199600cc9006618033080198200cb9006598032b80193a00c9b0064c8032500192000c8d0064400321c0190c00c83006408031f0018f600c790063b8031cc018da00c6900634003194018c200c5e0062d803164018ae00c55006288031000186c00c330061280307c0182a00c100060680300c017ba00bda005ec802f5c017a200bc5005da002ecc0176000ba7005ce802e540171200b82005be802de4016ee00b75005b9802db8016ca00b5f005ae002d240168600b370059a802cc80164200b200058f802c740163200b0d00585802c240160600af90057b802b90015bc00add0056a802b340159200ac60055f802af40157200ab700558802a940154200a9f0054e802a700152c00a83005408029cc014c000a5d0052a80294c0149a00a2d005138028540142200a09005008027cc013dc009eb004f48027640139a009c5004dc8026d40134600995004c2802608013020097f004b6802584012b600955004a900254401286009370049a8024cc012620092e004968024a401242009130048880242801208008f80047b8023cc011e2008ed00473802398011ca008e10046e802368011a2008ce0046580231401182008bd0045c8022bc01158008a9004538022940114600895004498022440111200886004418021ec010f200871004368021ac010d0008620042880211401064008290041300204c0101e0080b0040380200800ff2007f3003f0801f7c00fbc007db003ea801f3000f94007c9003e4001f1800f8a007c4003e1801f0800f82007c0003df801ef800f7a007bc003dd001ee400f6e007b5003da001ec400f60007af003d7001eb000f54007a9003d3001e9400f46007a1003cf001e7400f3600799003cb801e5800f2a00794003c9801e4800f220078f003c7001e3400f180078b003c5001e2400f1000787003c2801e1000f0600782003c0801e0000efc0077b003bd001de000eee00776003ba801dd000ee200770003b7801db800eda0076c003b5801da800ec600762003b0801d8000ebe0075d003ac801d6000eae00755003a8801d3800e9a0074c003a5001d2400e9000745003a2001d0c00e820073c0039d801ce400e70007360039a001ccc00e620073000396801cb000e540072900394001c9c00e4c0072400391801c8400e400071e0038e801c7000e360071a0038c801c6000e2e007160038a001c4800e200070f00387001c3000e160070900384001c1800e0a007010037f801bf800dfa006fc0037d801be800df0006f60037a801bc800de0006ef00377001bb400dd8006eb00374001b9c00dcc006e500371801b8800dc2006e00036f801b6c00db2006d70036b001b5400da8006d300369001b4400da0006ce00364801b2000d8e006c600362001b0c00d84006c10035f801af400d76006b70035b001ad400d68006b300358801ac000d5c006ad00356001aac00d54006a900354001a9800d4a006a400351801a8400d400069f0034e801a7000d36006990034c001a5c00d2a0069400349801a4800d220069000347801a3800d180068b00344801a2000d0e0068600342801a1000d060068200340801a0000cfe0067e0033e8019f000cf60067a0033c8019dc00cec00675003388019c000cdc0066d003360019a800cd0006650033200198c00cc2006600032f80197800cba0065c0032d80196400cb0006570032a80195000ca6006520032880194000c9e0064d0032600192800c92006480032380191800c8a006430031f8018f400c780063b0031c8018e000c6a00634003190018c400c600062d003158018a400c50006270031300189400c48006230031100188000c3e0061e0030e80187000c36006170030b00185400c24006110030800183c00c1a0060c0030480181800c0200600002ff8017f800bfa005f9002fc0017dc00be8005f2002f88017c000bdc005ed002f58017a800bd2005e7002f300179400bc6005e1002f000177c00bbc005dd002ee00176c00bb2005d8002eb00175400ba8005d3002e900174400ba0005cf002e700173400b98005cb002e500172000b8e005c6002e200170c00b84005c1002e00016fc00b7c005bd002dc8016e000b6e005b6002da8016c800b62005af002d70016ac00b54005a9002d400169c00b48005a3002d080167c00b3c0059d002cd80166400b3000595002ca00164c00b2400591002c780163800b1800589002c400161800b0800583002c08015fc00af60057a002bc8015dc00aec00575002b90015c400ae00056e002b68015ac00ad400569002b400159800aca00563002b100158400abc0055a002ac80156000aac00555002aa00154c00aa40054f002a680153000a960054a002a480152000a8a00544002a100150400a800053f0029f0014f400a780053b0029c8014e000a6e005360029a8014d000a6600531002970014b000a52005280029300149400a48005220029080148000a3e0051e0028e80147000a360051a0028c80146000a2c005150028980144800a22005100028780143400a14005080028380141000a06005000027f8013f4009f8004fb0027c0013dc009e6004f2002788013bc009dc004ed002758013a8009d2004e800273801398009ca004e400271001384009be004de0026e801370009ae004d50026a00134c009a4004d10026800133400998004ca0026480131c0098c004c40026100130400980004bd0025e0012ec00974004b90025c0012dc0096a004b4002598012c800962004b0002578012b80095a004aa002548012a00094e004a60025280128c00944004a10025000127c0093c0049d0024e00126400930004970024a00124c0091e0048e002468012300091600489002440012180090a0048400241801204009000047f0023f0011ec008f2004760023a8011c8008e00046f002370011b4008d80046b0023400119c008c80046300231001180008bc0045c0022c80115c008a80045300229001144008a00044f002270011340089000447002230011140088400441002200010f80087a0043c0021d8010e400870004370021a8010d0008600042f002168010b000856004280021280109000846004200020f001074008360041a0020c8010600082e004150020a001048008220040f00207001034008180040b0020480101c0080c0040500201001000007fa003fc001fd800fe8007f2003f8001fb800fd4007e8003f3001f9000fc4007de003ed001f6000fac007d0003e5001f2000f84007ba003da001eb800f54007a8003d3001e8800f3c0079c003cd001e5800f2400790003c7001e2800f1000780003bd001dd800edc0076a003b4001d9800ec800762003b0001d7800eb400756003aa001d4800ea00074e003a5001d2000e8c0073e0039e001cd800e680072e00396001ca800e4c007220038f001c7000e300071600389001c4000e08007020037d001be000dec006f400378001bb000dd4006e80036f001b6800db0006d60036a001b4800da0006ce00366001b2800d90006c600362001af800d78006ba0035c001ad800d68006b000355001aa000d4c006a400351001a7800d380069a00349001a4000d1c0068c00345001a1800d0800682003400019f000cf4006780033a0019c800ce00066c003350019a000cc4006600032d00195800ca8006520032800193000c8c006440032100190000c74006380031a0018c000c4c006240031100187800c34006180030a00184000c1800600002ff0017f000bec005f4002f90017b000bd4005e8002f100177800bb8005da002ec00175800ba8005d2002e700172800b90005c6002e00016e800b70005b6002da0016b800b54005a6002d100167800b380059a002cc00165800b2800592002c600162800b1000586002c200160000afc0057a002bc0015d800adc0056c002b100158000abc0055c002ad00154000a9400548002a20014f000a6c00534002990014c000a5c0052a0029300149000a440051e0028d00146000a240050c0028500141800a04004f0002770013b0009d4004e00026f001370009b4004d20026800133000990004c6002620012e80096c004a800253001290009400049e0024b00124800918004880024300121000904004800023f0011e8008f000476002390011b8008d80046600231001180008bc0045c0022d001160008ac0045400229001138008980044a0022400111800884004400021e0010d00086400430002170010b000854004200020f00105800828004100020700103000810004060020200100800800003fc001fa000fc8007e0003ea001f2000f88007c0003dc001ed000f400079c003ca001e4000f0800780003be001de000ed800768003ae001d5000e98007440039e001ce000e680073000390001c7000e200070c00384001c0000df0006f400378001bb000dc0006dc0036c001b5000da0006cc00362001ae000d380069400348001a2000d0000674003380019a000cc00065c0032c00195000c88006400031e0018d000c60006280031200187000c30006100030600182000c0800600002fe0017e000bd8005e4002f000173000b90005c4002de0016d000b60005a8002d200168000b3800594002c800163000b1000584002c00015f000ae800570002b60015a000ac000558002a600150000a7800538002980014b000a50005240028e00145000a180050800282001400009f8004f80027a0013c0009d0004e40026a00134000998004c80026200130000970004b4002580012b000950004a00024e0012500092000484002400011e0008e00046c00232001180008b8004580022a0011400089800448002220011000087000434002180010b000848004180020a0010300080800400001fe000fe0007e8003f0001f6000fa0007c8003e0001ee000f60007a8003d0001e6000f2000778003b8001da000ec000758003a0001ce000e600072800390001c6000e20007080037c001bc000dd0006e00036c001b4000d90006c000358001aa000d400069800348001a0000cf0006600032c00194000c80006380031800188000c30006100030400180000bf0005e8002ec00174000b90005c0002dc0016c000b5000590002c400160000af000570002b400158000ab000550002a40014e000a60005280028c00144000a10005000027c0013c0009d0004e00026c00134000990004c00025c0012c000950004a00024c00124000900004700023400118000880004280020c00104000810003f8001f8000fa0007c0003d8001e4000f0000770003b0001d4000e800073000388001c0000de0006d000358001a8000d20006800033800198000ca0006400031000184000c00005d0002e00016c000b00005500029800148000a20004f0002700012c000940004900023800114000880004300021000104000800003f0001f0000f4000780003a0001c8000e00006e000360001a0000cc0006200030000178000b80005a0002b000150000a400050000270001280008c0003e0001e0000e80006c00032000180000b8000580002a0001400009800044000200000f00007000034000160000a000048000200000e00006000028000100000600000

def f (i : ℕ) : ℕ := (packedPoints >>> (21 * i)) % 2097152

theorem hc0 : Nat.count Nat.Prime (f 0) = 0 := by decide +kernel

theorem base0 : Good f 0 [0] := by
  intro i hi
  obtain rfl : i = 0 := by simpa using hi
  simpa using hc0


def unpack (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, p => p % 2 ^ w :: unpack w n (p >>> w)

theorem unpack_getD (w n : ℕ) : ∀ p i : ℕ, i < n →
    (unpack w n p).getD i 0 = (p >>> (w * i)) % 2 ^ w := by
  induction n with
  | zero => intro p i hi; omega
  | succ n ih =>
    intro p i hi
    cases i with
    | zero => simp [unpack]
    | succ i =>
      rw [unpack, List.getD_cons_succ, ih (p >>> w) i (by omega)]
      rw [← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm (w * i) w]

def packedCounts : ℕ := 0x21b9e864d2103b81d25fe6a7d675ecb178f05dace74791c8ed70b85c00c6dbadb4406b7a1a4da68e919bbf64b1589b2617d181e66027178025ddc573c45b98969c45952562a856fe952e45266d4756501a53dcb4e8bd37644dccd36f54d02930384c0a52ddf4ae5524b048fd521e2486d921b04824d1f6046d8d1b5e448650d88422cd089041a5500433fd10ff003f858faac3e41cf80c3dd10f5e23d130f4103cfe0f3603cb70f0e63b2b0ec5d3ab78e9b53a0e8e67839280e36438bc0e241385e8dff637098d978359acd3ad34c40d104340c4cfec338b0cd7833450cc4f32a54c88932190c7a2319d4c6393156cc54831420c43c300e8bfa02fd28bea02f7f8bcd42ed54ba952e940ba302e730b9482d7e4b5a92cc88b2be2caa8b28c2c880b1002c380afbc2b89caded2aef8ab5e2a620a97e2a558a8932a0f8a7c229e50a64029820a4f028f08a3a028da0a36328bc4a09227ecc9f5c27c309ed627a389e13277c09ddf276909d9e275a09ccd270d89b7c26ad899c825ef0979825d6496782578095d825620957e2551094962509093b62496891e82464090d4243008fc623ed88e47236e48ceb232608c0b22dc08b592292089cb226a8899821df886ac2197884f62136083dc20f58835e20d2482b02096c8237206c081802046081181fff87fab1fe007f751fbe47ef91fa1c7e5d1f59c7d2b1f29c7c501ef007b601e7b079ec1e65879951e5a0791d1e3c078451e07c76f81dbe076d41d89475c61d6d875941d5a4753c1d4b4745e1c7d071701c2506fc71bec46f361bca86f0c1bbb06ec41ba386e3f1b5106d231b4686d0e1b2886bd01ae586b251ac206b061aba06a181a6bc69781a0e0676a19cc86698198bc6620191e4644119050640718ec0634e18a88629d1887861c0186d0619e18590610818234603018090602217fd05fd217f245fb417bfc5e74177e45df9176f85db1174dc5cd0171d85c45170005af016b205aa0169f45a02167c859d81669859941657859011640458aa162605898162605880161fc5874161b858321608057ea15f5c579615c1856a0159f05661157fc55e01576055a01551855281540054f5152c4549015180543814fa853c314eb0537014dc0536614d00532614c6c531214b8052d414a7852901482051ec1470851b3146605190145f851601440450e9142a850a8142805064140a84ff613f384f9e13e6c4f6813d484ec013a044e66138604dad1369c4d98135c04d1c133804cd5132a04c98132404c5a131284c3c12e404b7812d204b2012c004aa412a204a88129484a4a1284449bf126544992125884949124884917123c448df12318486e1207048181203447b811e40476811d30470e11ac046b011abc46ab119544638118c045fe11774458211600457b1150c45281144844e8112804494111cc441010fe043f010fb043da10e28431e10be442f310b1842b810ac0429a1096842181083442091080041ee1077041c41068041921062c4158104dc412d1048c410a1034040c0102c0406c10178404d1006040060ff883fb20fe7c3f7e0fddc3f360fab03ea60f9f83e580f9443e400f81c3df40f6f03d5c0f4b03cfb0f2e03cb40f2283c8a0f0643bf00efb03bd40ee383b7d0ed803b3b0ec703b100ec003ac20eab83a970e88039dc0e6dc399e0e61439420e4f038cb0e26838770e1c038610e05437e90df0037bc0de0037150dbd836e80da5036740d95836150d80035fa0d75035b80d67435840d61035520d500353d0d4ac35230d48034760d05433dd0cf6033d80cf3033a80ce2033540cce033300cbe832f00cad032aa0c9fc327e0c9f432730c9a8320a0c7f431920c63031870c60c31560c55031530c4a8310e0c3d030e40c36430d60c32430c80c30030be0c2cc30a20c22430840c180303f0c0a8300a0bf6c2fc80bef82f940bb742ed20bb082ec00ba782e9b0b9f02e720b9a02dff0b7482db80b6102d3f0b4fc2d340b3d02c5d0b1542c3f0b0702c060afa82ba70ae602b8c0ad502b4e0ad202b440ad082b3e0ac642b0f0abf02a300a8ac29f80a76829d60a6cc29a80a668297b0a5c029590a41028a40a24c28860a1f828640a100281209fe827f509ed827b409e7c279f09e70278409dd0277209da8275609ce0271a09ba826c009af426bc09ae02696099e8267009990264c09900262a0989426180979025e00972025c6096e425b2096c025b0096582580095e825740958825580952825350947024ea0939424df0934424c20930824b7092cc24a8091a824540912c2442090dc242d090ac240008f5823c008e68238e08e08237f08de8237608d48233a08c4022d808b0422ab089dc2266089542250089102224087a021e708694219308610217f085e021780859c21560855821160845820e50837c20d50834020ce082ec20b4082b0203a080bc2024080301ff907f641f5c07d4c1f2c07c281f0207bd41ed207b0c1eae07aa01e9d07a081e7b079e01e64079681e5a079181e46079101e3c078a81e23078801e0f078101df6077c41de2077701dd90774c1dc7076ec1db5076ac1dab076981da1076781d8c076201d6d075941d4c075301d40074c81d320742c1d0a073f01cf8073c41ccb073081cbb072cc1cab071dc1c5c071101c30070801c1606fe41bee06f901bd806f041bc106edc1bb706e781b9c06e281b6a06cc01b3006bf41ae006ae01ab606ad81aa906a501a81069f01a77069501a46069141a40069001a34068ac1a1a0684c1a040680019f2067c419ec067ac19e60678019c80663819820660019640652c194a064f41932064c819300648c191a0646018c90630018ae06270189c061f818700610818100603018050600417ed05f5817a205e80173405cd0172005c80171705c0416fe05b9016e305b8c16d505b4016c105a9416a405a80169905a581677059a0166605980165b059401630058981626058981624057e815f9057a415e00576c15d40572415bf056b0158e056101584055f0157805598155905550155005530154505500153a054e0152a0546014ee053b814df052ec14a50524c148c0521c14820518014580514014500510c141705040140a0500813fd04fc013db04f2413b504eac13a604e78139a04e34138804e14137404d90135904d58134704d10133a04ce0133204c7c131004c0c12e804b0812bc04ae812a704a60129604a40129004a281284049f81275049bc126804950125404950125004920123b048b4122504884120c0481c1200047a011e00477411dc0475011cc0472c11b9046c011aa046a811aa046a8119c046501180045c8116e045341148044cc11250443410fb043d010ef0430810c2042a810a40428410a00426c109a0425c109004240108b0422c1080042001078041dc1070041a01045040f8102004074101204020100003ffc0ffc03fe00ff603fc00feb03fa80fe603f700fdb03f200fb203eac0f9603e580f8503de00f7803dc00f6803d8c0f5203d400f2203c780f1e03c540f1503c540f0a03bf00ef403ba00ee203b800ed303b4c0ebe03a9c0ea003a340e85039dc0e69039a40e66039880e4c038d80e2e038a40e10037dc0df2037b00dd2036f00db8036c00da4036740d7f035a00d5b035400d4a035100d3c034e40d39034d00d20034500d07034080d02033d80cf3033cc0cf30339c0ce6033980ce6033740ccb033000cb7032c80cb0032b40c9e0326c0c8d032340c84031700c50031380c40030d00c20030780c1c030240c0502fd00bec02f880bd002f1c0bc702ee00ba002e680b8e02e380b6702d280b4002cdc0b3402cc40b1302c380b0902c140afe02be80afa02bc00af002b900ae402b7c0adc02b0c0abe02ae40ab902ad00ab402ac80ab102ac00aa802a9c0aa602a800aa002a580a8c02a300a8c02a000a71029b00a5c029700a56029480a50029200a48029180a42029040a3a028cc0a32028c80a2c028a00a20028780a18028540a14028400a050280009f6027d809f6027d809f00278809cc0273009cc0271009c40271009c30270409ba026e409b3026c809b002688099c0267009990264c0984026100982026000975025b4096b025a0096602598095b025300940024fc0936024c00930024a4092802488091a024600917024540910024180906024180903023dc08f7023c808f0023b408e8023a008de0237808dc0235808d60235808ca0232808ca0232808c60231408c0022e008b6022c808a602274089d02250089002238088b02220088802200087f021f8087a021e4087302188085702158084d02130084402110083802080081b0206008180204408100202408090201c080201ff807fc01fe007f001fb807e901fa407e901fa007e601f8007e001f6807d401f4407cc01f2807c501f1007c101ef407bc01ef007bc01ee407b601ecc07b201ec407aa01ea007a801e9807a501e9007a401e8807a001e78079e01e60079801e58079401e48078001dfc077a01de0077801dd0077101dc4076101d68075a01d5c073801cc0071c01c68071a01c40070c01c20070601c0006ef01bac06e401b7806d601b5806d501b5406d401b4406ca01b1806c601afc06bb01ae006b801ad006ae01ab806ae01ab806ae01a80069e01a68069801a4c068b01a200680019e00678019c80672019c80672019c80672019c00665019900663019800660019800658019580654019300648019180645019080640018f0063a018d00632018c40629018a0062501888062001878061a01868061a0186006180185006100182c06090182006070181006040181005fb017e805fa017d005f0017b805ee017ac05ea017a805e80179005dc0177005dc0177005d80173c05cd0173405ca0172805c80171805c10170405bf016f805be016f805be016ec05b7016b005a60169805a60169805a301680059e0166c059801640058d016340588015f80578015e00574015c00570015c0056c015a8056a0158c056201570055a01550055001540054e01534054c01530054b01518054401500053a014e4052f014ac052a0147c051a0146005160145805160145805140144805110143c050f01428050a014280508014200502014040500013ec04fa013e804f8013e004f6013d804f5013b404ec0139804e60139004de0137404da0134404cd0132404c60131804c40131004c20130804c1012f804b4012cc04b3012c804b00129804a40128004a00127c049b01268049901250049201248048e01220048801218048601210048001200047e011f4047a011e8047a011e8046e0119c046701194045f01160045801150045201148044e011280448011200447011140444011100441011000440010f4043c010e00436010d00433010c0042f010b0042c0108c042101084041d01070041b01050041401030040c0102c04080100803fe00ff003f700fd803f600fd403f200fc803f200fc403f100fc003ef00fbc03ee00fb403ea00fa003e800f9c03e500f9003e200f8003e000f8003e000f7803de00f7803de00f6c03db00f6c03d900f6403d900f5803d400f4c03d200f4803d100f4003cf00f3003cb00f2c03cb00f2803ca00f2003c700f1c03c500f1003c200f0003c000f0003c000ef003bb00ee803b800ed803b400ec403b100eb803ad00eb003aa00e8403a100e8003a000e70039b00e60039200e48038f00e3c038d00e34038c00e28038800e20038600e10038300e08038000dfc037e00df0037c00de8037800dd4037100db0036b00dac036900d98036500d90036300d84035c00d5c035700d50035400d28034800d20034400d10034400d08034200d08034100cf0033800cd0033400cc8033000cc0032c00cac032a00c98032400c90032400c84032000c80032000c7c031d00c70031c00c6c031b00c6c031a00c64031800c58031400c44030d00c34030c00c30030c00c30030c00c14030000bf802fd00bf402fa00bdc02f700bd402f500bd002f200bc402ee00bb002ec00ba002e600b9402e400b8c02e200b7802dc00b7002dc00b6802d800b5802d500b4002cc00b3002cb00b2002c400b1002c400b1002c400b0402c100b0402bc00ae802b900ad802b500ad402b500acc02b100abc02ad00ab002a800a9402a500a9002a400a8002a000a6c029a00a60029700a54029500a54029400a40028f00a2c028b00a2c028a00a28028a00a28028900a20028400a04028000a00027f009ec027b009e00278009d80272009c0026f009bc026f009b0026a0099c02660099002630098802620098402600097c025a00968025300948025200938024800900023f008f8023e008f4023d008f4023d008e80236008d40234008c80232008c00230008b8022c0089802260089802260089802250089402240089002240088c022200888022200880022000870021b0086c021b0086802180086002160085002140085002140084c02130084c02110083c020e00838020e00838020e00834020b00828020a00828020a0082802080081c02060081802060081402050081402040081002030080802010080001fe007f801fe007f801fe007f401fb007e801f8007e001f8007dc01f6007d801f4007d001f3007c401f1007c001ee007b801ee007b001eb007ac01eb007a801ea007a401e9007a401e80079c01e70079c01e20078801e20078801e10078401e10078401e00078001e00077c01de0077001dc0077001dc0077001dc0076c01d90076001d80075c01d60075401d40074c01d00074001d00074001ce0073801ce0073801ce0073801ce0073801ce0073401cd0073401cb0072401c90072001c80072001c70071801c60071401c50071401c40071001c40071001c40070c01c20070401c10070401c10070001bf006f801be006f801be006f801bd006f401bd006e801ba006e801b9006e401b7006c801b2006c801b2006c801b0006b401ad006b401ad006b401ab006a001a8006a001a70069c01a70069c01a60069401a50069001a20068401a00068001a000674019d00674019d00670019a00668019a0066401990066401940065001940064c01920064801920064401900064001900063c018d00634018c00630018c006280187006180183005fc017f005f8017e005f8017a005e80178005dc0177005dc0174005cc0172005c80170005c0016f005bc016f005b0016b005a00168005a0016800598016500590016200588016200578015e00574015d00574015c00570015b00564015800560015800558015500554015400550015300548015200548015100540014f0053c014f00538014e00534014b0052c014b00528014a0052801490052401470051c01470051c0147005180146005180145005140145005100144004fc013f004f0013b004e80137004d80136004d80135004d40134004c40131004c40130004c0012d004b4012c004b0012c004b0012c004ac012b004ac012b004ac012b004ac012b004a8012a004a80129004a40129004a40129004a40129004a40129004a40129004a40129004a001270049c01270049c01270049c01270049c01270049c01270049c01260049801250049401250049401250049401250049401250049401250049401250049401240049001240049001240048c01230048c012300488012200488012200488012200484012100484012100484012100480011f00478011d00474011d00470011c00470011b0046c011b0046c011b0046c011b0046c011a00468011a00468011a00468011a00468011a0046801190046401190046401190046401180046001180046001180046001180046001180046001170045c01170045c01170045c01160045801160045801160045801160045401150045001140045001130044c011300448011200448011200448011200448011200448011200448011200448011200444011100440011000440011000440010f0043c010f0043c010f00438010e00438010e00434010d00434010d00434010d00430010b0042c010b0042c010b0042c010b0042c010a00428010a00428010a00428010a00428010a0042401080042001080041c01070041c01070041c01070041c01070041c01070041c01070041c01070041c01070041c01070041c01070041801060041401050041401050041001040041001040041001040040c01030040c01030040c01030040c01030040c01030040c0102004080102004080102004080102004080102004040101004040101004000100003fc00ff003fc00ff003fc00fe003f800fe003f400fd003f000fc003f000fc003ec00fa003e800fa003e800fa003e800fa003e800fa003e800f9003e000f8003e000f8003e000f8003e000f7003dc00f7003d800f6003d800f6003d800f5003d400f5003d400f4003d000f4003cc00f3003cc00f2003c800f2003c800f2003c800f1003c400f1003c400f0003c000f0003c000f0003c000f0003c000ef003bc00ef003bc00ef003bc00ef003bc00ef003bc00ee003b800ee003b800ed003b400ed003b400ec003b000eb003ac00eb003ac00ea003a800e9003a400e9003a400e9003a400e9003a400e8003a000e8003a000e8003a000e8003a000e70039c00e70039c00e50039400e50039400e40039000e40039000e30038c00e30038c00e20038800e10038400e00038000e00037c00df0037c00df0037c00df0037c00df0037800de0037800de0037800dd0037400dd0037400dd0037400dd0037400dd0037400dd0037400dd0037000dc0037000dc0037000db0036c00db0036800da0036800da0036800d90036400d90036400d90036400d90036400d90036400d90036400d90036400d90036400d90036400d90036400d90036400d90036400d90036000d80035c00d70035800d60035800d60035800d60035800d60035800d60035400d50035400d50035000d30034c00d30034800d20034800d20034400d00034000d00033c00cf0033800cd0033400cd0033400cd0033400cd0033400cd0033400cd0033000cc0033000cc0033000cc0033000cc0033000cb0032c00cb0032c00cb0032c00ca0032800ca0032800ca0032800c80032000c80032000c70031c00c70031c00c60031800c50031400c50031400c50031400c50031400c50031400c50031000c40031000c40031000c40030c00c30030c00c30030c00c20030800c20030800c20030800c10030400c10030400c10030400c00030000c00030000c0002fc00bf002fc00bf002fc00bf002fc00be002f800bd002f400bd002f400bd002f400bd002f400bd002f400bd002f400bd002f000bc002f000bb002ec00bb002ec00ba002e800ba002e400b9002e400b9002e400b8002e000b8002dc00b7002dc00b6002d400b5002d400b4002d000b4002d000b4002d000b4002d000b4002d000b4002cc00b3002cc00b3002c400b1002c400b1002c400b1002c000b0002bc00af002bc00af002bc00af002bc00ae002b800ae002b800ae002b400ac002b000ac002b000ac002ac00ab002a800aa002a800aa002a800a9002a400a9002a400a8002a000a8002a000a8002a000a70029c00a70029800a60029400a50029400a50029000a40029000a40028c00a30028c00a20028800a20028800a20028800a10028400a10028000a00028000a000280009f0027c009f00278009e00278009e00278009e00274009d00274009d00270009c00270009c00270009b0026c009b00268009a00268009a00268009a00268009a00268009a0026400990026400970025800960025800960025800960025800960025800960025800960025400950025400950025000940024c009200248009200248009200248009200248009200248009100244009100244009100244009100244009000240008f0023c008f00238008d00234008d00234008d00230008c0022c008b0022c008b0022c008b0022c008a00228008a0022800890022400890022400890022400890022400890021c00870021c00870021c00860021800850021400850021000840021000840021000840021000830020c0083002080082002040081002040081002000080002000080001fc007f001fc007f001fc007f001fc007f001f8007e001f8007e001f8007e001f4007d001f4007d001f4007c001f0007c001f0007c001ec007a001e8007a001e40079001e40079001e40079001e00077001dc0077001dc0076001d80076001d40075001d00073001cc0072001c80072001c80072001c80072001c00070001c0006f001bc006f001b8006e001b0006c001b0006b001ac006a001a8006a001a8006a001a80069001a40069001a40069001a000670019c00670019800660019800660019800650019400650019400650019400650019400650019000640019000640018c00630018c00630018c00630018c00630018800620018400610018400610018400610018400610018400600018000600017c005e00178005e00178005e00174005c00170005c00170005c0016c005b0016c005b0016c005b00168005a0016400590016000580015c00570015c00570015c00560015800560015800550015400540015000540015000540014c00520014800510014400500014000500014000500013c004f0013c004f00138004e00138004d00134004d00134004d00134004c00130004c00130004c0012c004b00128004a0012800490012400490012000480012000480012000480011c00470011c00470011c00460011800460011400450011000440011000440011000430010c00430010c0042001080042001080042001080042001080042001080042001040041001040040000fc003f000f8003e000f8003e000f8003e000f8003e000f8003e000f8003d000f4003d000f4003d000f4003c000ec003b000ec003b000e8003a000e8003a000e8003a000e40038000e00038000e00037000dc0037000d80036000d80036000d80036000d40035000d40035000d40035000d40035000d40035000cc0033000cc0033000cc0032000c80032000c40031000c00030000c0002f000bc002f000bc002f000bc002f000bc002f000bc002f000b8002e000b8002e000b8002e000b8002e000b4002d000b0002c000b0002b000ac002a000a8002a000a8002a000a8002a000a80029000a00028000a00028000a000270009c00270009c00270009800260009800250009400250009400250009400240009000240009000240009000230008c002200088002200088002200088002200088002000080001f0007c001f00078001e00078001e00078001e00078001e00078001e00078001e00074001d00074001c0006c001b0006c001b00068001a0006400190006400180006000180006000180005c00170005800160005800150005400150005400140004c00130004c00120004800120004800120004800110004400100004000100004000100003c000f0003c000f00038000e00038000d00034000c00030000c0002c000b00028000a0002400090002400090002000080002000080001c00060001800060001800050001000040001000040000c0003000080002000040000

def L0 : List ℕ := unpack 18 3641 (packedCounts >>> 18)

def L1 : List ℕ := unpack 18 35 (packedCounts >>> (18 * 3642))

def table : List ℕ := 0 :: (L0 ++ L1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem good_table : Good f 0 table := by
  have ck0 : chk f (sieveW 0 1048576 ds) 0 1048576 0 0 L0 = true := by decide +kernel
  have g0 : Good f 1 L0 :=
    chk_sound f _ 0 1048576 (testBit_sieveW_ds (by norm_num [NMax])) L0 0 0 ck0 hc0
  have ck1 : chk f (sieveW 1048576 795705 ds) 1048576 795705
      3641 82025 L1 = true := by decide +kernel
  have g1 : Good f 3642 L1 :=
    chk_sound f _ 1048576 795705 (testBit_sieveW_ds (by norm_num [NMax]))
      L1 3641 82025 ck1
      (g0.count_eq (i := 3640) (by decide +kernel) (by decide +kernel))
  have gt : Good f 1 (L0 ++ L1) := Good.append g0 g1 (by decide +kernel)
  exact Good.append base0 gt rfl

set_option maxRecDepth 20000 in
theorem table_length : table.length = 3677 := by decide +kernel

def countValue (i : ℕ) : ℕ := (packedCounts >>> (18 * i)) % 262144

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem table_packed : table = unpack 18 3677 packedCounts := by decide +kernel

theorem count_lookup (i : ℕ) (hi : i < 3677) :
    Nat.count Nat.Prime (f i) = countValue i := by
  have h := good_table i (by rw [table_length]; exact hi)
  rw [zero_add, table_packed, unpack_getD 18 3677 packedCounts i hi] at h
  exact h

def packedWitnesses : ℕ := 0x550b3b80d0a2559d80185128cea00c28926740061448b398030b19d4982b83c68ce43f82a825250300ee7a921030753148c4e03ad8f220b04cc35220d60f0ca9098d0755148050039d6a3e1d81e3751e4080e5da8e869074994704383814a3610c1da651a1bc0ef63f803c16a014600c03860cdc0942c895170bc0d9fa8b02706539fb4010b810a2a10c1c5866d05414a63f6002172d944c34838ccf160584c2e66b04a159ea89027074a14444483a5aa2022c1cff50f0f80ee53348800b25d4383103c3ccd03402d3e50d1260f08a8618007705e101f09a9adf60d43d6750b1640eefa8511b078ce3c01c93c5b2900b0bdc078107c269628408c06519fa4010b28afd00085ac850703a0ee8a8310a078299945c8566cdf00343e2977e0f027192821fd07609df41889b7ca063e41c445020a00e0da808470738d4003b83c2e9fe6481c4a4fe0a40ef6a7e9340793a0d03f0dac49f82ac1d444fb1300ea433084e0b3813e43b83bf29f052419e34f70200d61a7b01d076e93d47c838829e81401ba677601a2639a7985d0754d3c85283bd69e24d01d2f4f01200edfb2f07e0b4d53b849037d4cba0802e3a4ed45e0ec0b2d8630b6f59683f05bbc9d84841b554eb0560e3a32c82f0ae8ddb8068998a9d21c01dee4e82720ec7c70817278d93990a03280fc00085ba076c01a26bebb5831138f93913303c429c66ec1bf04e20840dcf3b500d137f5380aa8360a9be0901ca265706815bbb768100f189bb00f077cccaa080293c7dd0042eccb2a06e0b1c194c1785c1a9ba6181c614dc0b40ea2a6d89c06f193681c83af29b23041cc76eb04c1d1b26c01506c7dba80687c3b1660d88cfa650080172e26bbd4066953580683a149aa2141d227d90382e5a26a06e0770d9384105b111a005c9c1d64d04a15d9269837072324280515917212028ae514d26560efba6895006ce93401483be2c942942ab24cf03a0ceda6701006f613341f036e6c920602e1375b0d02717a6620b06e6d32c1a8397a9941c41daa6470f214eca64810075659182b856e2c8a0602c1764404a16f2b2189c0acd13201483bb698e4a01c4364105416d1a630ec071093142a03c54c803f82d7a4c41900ea1b710350f65d30c6f038249841241e1b8a806c4723a60ac0078ad300ff03b98dc01703e0363e17016f9c330301f5bd2f860838aedbe0783d0b4bd1120e87a5e08b073412ec3c037709740e41c184b90960e9d31e04e0b3092e03a0390696e1941dd363911e1512a5b0150666d2d40683b0ac701a42dce4b42320ed82598fb073192c83b03a9c9622b01a234b002a0e91a578910703d8d8128533095a0341c9a4ac0d60ecd4810172b1a12ac3003248f920085a7b4aa0340eda3a98401357d2a45b03620db40343bf54a708c0db3b190180b3c12984203c0a94a6081e1589c06c46ae2520b60665128c06836cac620602c9f4a20da0dc0a5083407892168228f6c8c600602c3a62f05415fc25004807771b5c3306f8e93e01017c649e0080e52a4e86f077212708c8357893607c1dbb49a21c0f0a36a0910f7692649883872c580a82a1f49802a0d39a4b81a06f65f14068bc1ee9a1a4499249601a0ed0b158790b4112544583aa29282c81be54930880d38a4901a07901245510331e9200341d6b6280c616d63138800ade523c1a0385e91c14c1b4f48d05a0e7f3128450a139890018509ac4600c27bf48a0080ee5a4491e077812209d83c0090e5d8184b62100614243100030b121b3c0f0770ec3e06c284761e00617112429e506449eec010b7e49081201d014831180ed3a410fd05ee12040203bce9005301d3947f1460cc2a3f00d077e91f4b803c62e8223847b647c0080de7b0d0200b011cfc09899aed940ac3d2961909c13daa3d804066091e80683aaa8f22e41cb34780ee0e6f39e82112bdd1dc13039c88ec21817b34750080c2230c0030a10d85c0185084c2c00c284161500616de239118076818503e04f628e20101840612006169db088530b419b1c18075e28e00981d3346f1460bd7a3700405eb91b402039f08d82301e1273a0e026ada358bf06de91a81b0389ac1e0bc2c6f4690d00f03a341a20754119c5c83aae8cc2f41bc446507e0df9a3204a076d918c8a03961264028cc764620d40da823082f077bd180b083c708be98c1bf773602624bd22f00d06ba1174130392c8b81c41bef60a04a152fa2d81a06db11681a03c888b2b841cd560608414bba2c00d0787115ced83a70fec0706d6e6c108c1bd4a2a804075b51506883bc74540398cb54520f60da622882f0749d140500360089e0a01d8044e1c40ef93018b80a9dd1340e033b88980481bec60104a16fe22598206d4d12818832088920281a2444802e0eb1a238c8076a511885838d888a1a817a74440080bd3221804075fd10871037728820fc1cb14400f60e3221f8680789a1e8229186687a1641d2e43c14c0db921d836075f1ae82587c1c87470417a44390080c19afd8030a0c97e40185a7ad720e83df06b80f81e3c21b86e06f290d821839b4bee1142c8d4350e40c8021a00a076290cc768305cbea00c2d4743216e0f212fa1770b6610c47f03b1cd6a1403b4a5f1030147f21800a07789ad0398744085c05c1b485ef03016dca1692506e550b01e039748562001d8742a1d80e3721486d073710a046038a884e1941c875eb072165c213080072f9094410358c84808c1d1a6b106a1d0e21181707145088328339a84204818f74200140e7ca0f895077d1078c003a3a83a2841d365e80ae14e520e0120672106c0903930e4e07848f641a0140e5ba0c881077d9060c28392682e1dc1dc94162720df6bf200d1aed5e58068af2a82801018245e00061411aef8030aed1e4c068b6c68260d81b395dd03015c9a0903d0657504406832b682003418215da0061676a0789407869038f903758bb20802cf197d0147ec8a068fa06b910301403c10bac388278f40b0080bc720500407831024e7039a52ac028ed405d30b8157120402806079744018574280e0fc18e978c0042f05a031cc06a71014108376080810417884030080bc3a0100405e1900402039228001e41dd73ff2a40e47b520280ea60ff810838fc7fa1d41c3e3fc0c40dac9fd83606e64fe81f83b6e7f24bc1dae5cc12416d2beb02f1b2b64bc051b59c7f00981c863f70ee0ec1bbf031172b24b4051b1bcef80085ca13f50fe0e3c9fa075075a0fcc70839047e41dc1b9d71602026351f887107808fc0d78377ab9208828da77a0042c6cbbc80216359de0010b774b8e08829ea3ee02a0c6abbb00216351dd4010b1a6ee80085c635c607015661f682606d58fb01b039207d61ec1de43ea2f00d8b1f482f06fa5dc4080b19eee000858ce76f0042dc61f403f07024f9c2b837b47cc1301e469c7054a63eb8481e12f88f942703abcd341203ddd3e42d60e709f1898075ecf887a03816b8a0b02b9a3e10820e732e184d0af81f2c068cece7be01017643de0080dd51ee843076cda64330772c7b810417633db0080e0a9ed05b07805a604987b487b24881d896970ac1d8e9ec03107400f5c5183bfe7ac6d018c93d50140c641ea00a070f0f4c32836cc7a40e81d655be0e215231e881c06910f400e03a8cd2410c3bbf3cf08e0e329e707407094f342f836327980c419b33cb0240ded9e504e07164f2438038f87901ec1cea3c713c0d839e302f05d64f1402039ecb741442db53c32720e373480280e4e8f080683bd07826241c603c00e60dd22dc8220b5a4efc768357c77c0981dad3bd26a0dbe1de03f07394eec4f038be7741cc1d4b3b91a20c9b1dc00d073bd6d42885aacb681b82d705b30f216d41db92f06c10ed8178350276a0841c953b41060e541d988906f71d58080b81cb620b82dcd3b22be0eec9d8972071a56c01e05a6e7603081c9e3af10e0e5749800a3aed9a340c07800fee0347ca63ad1140d769d602d07574eac7183b38de81244ce296b01487142d71420a874ea40d037507501181d585ad0e014961d380d0766da2c3087c4074c8ec1cdd3a513e0d0c1d201a06c916b00d052547460341dc26ef0aa25309d101f06f5ce8428839eef5e0706ca992701475899d003206b5ce7c15839b073c2781bc139d0960d902d481a0b71d69c580587e7361b01b7639a0800d8f2d281a0b548e646f8317ae9800858bc74b0042da91cc039070a8e5c3383c58b485302d3239618c0e1c2d10350b334e544d839ac72827c1b1b5a103416861c98b4062edd20010ba927243601c5c6e603c26082d00300b67d67c4c0587a7221b41d753902060e891c78b7062e1d10010b39c71c05419cc38d02a0ef49c61a2062ddd08010b990d0e0d03b5c38b07a0e7a37282b13634e248d038d6d0a0a83dc63882c60e671c389e06da9a0c0a878e270c2041bf13850b60ecb1c212606f14e0c270362ab340682bc93820a00eb21c08f40774a3ec0e9b4d47000841bc237f09c0f0b1bf23606d8165c0f858eef460586d4137d1aa0d44aca8120ad756500f859eafc60647b3737c0700dadac981f0b580de8788399929e0290a683790420e401bc0870764cddc930355c6ec0a01e063754120e8fac88600a2c5cdc010b6da6e81041c757de0263d971b983806dd4dc821839406e22441d4a3701c20e649b78a107710db8b503a36cf210038ac7340042cce9b681205cccdb00203156e640085ac236b0540e791b50b2072f0da44e0374a6d012c1c463670ea0d889b3035068dcd940f03a7ef320906c1c81701a46579b189906058d8803830266c201c1b2f3600720e989af8d207754d78c483a326ba3081c1a81001a44f81ae01906281cbc010afa2b1000c2c3535b0e00eca3388650ea54d681382f9eb0e00c27cd58600616774bd80a4ac9cd601c83864b0a0e02a8535704a0e761ab0b307290d544b83b2acd819c3db23542bc0e9a1a98d6070dcd483903bac6a26501e4b3508600cf59a7819072a8d384d0379669a1541c2d34c0e00e1b1a587207440d2862038a4b080fc2cc03491460e4db9581e16ac160c0a8575e68e13c1c6d3461120b951a280405ca4d100203bf66867c81d746c808c26229a1079074159882007910b0412027283410080d562c08150a824d000e0313067e0281d187fd032468abfe01922e00cf8248377667a1481dd86c60d226bb2bf88e0b030cf03483444e440185d7e772062366a19d0ae06f58ce42d8382c6701b01db857e176162632c02a0ed78cdc2183a4266c33c1d0357c0c2163d2bd8480a23dc80010b65866a0f01c073340d20e951998d8072adb001408e3e664010171e3310080da63290150e235c74010b54465e0a81ae532e0660d2d19682305c70cb002038466561c41d7832a2460d5999482c06e28ca02683804af00d42a1732703c0c4419300a0621dc64010bb0c64a4d01af332406a0e202bb83e0b13cc884183996fe60588ca39200148442b8b80216d099200a8761a6420e418847150042e53b228360e844c7c0f0397263c2a41b3e64202a1ddb98e05506c24c6c1c83102e260085bce7b001a3b8918d00405c40c640203778ae80ac2b453180800ec598b93f061f9c38010ae1a62c010170c3150080e67ca900a4b09cc503a830fae100085d0d3131a20c3e38380215c18c440203666c6e0543d617ad04e3ebb98812c06eacc3c2a03a2661c350170430d0080e4718609c066e8c2c0b830f26140281bd56ac03026bb98492e07740c20d70389660e2141b8330609e0cdc18281706908c1011830ec6060281cfc3021960dd9b1801d0e1d1c08010b0e4e020085d1c3001b40c3897f80a06a74bf81602e005fa01016fe2fc0080b7e17d80407689a982d8947c5f408c186e2f90140e1097c07707648bdca8038a65ec22c1d9d2f52cc0ddf17a05a061acbcc0503856ace0f82a4856602415e8b520181334cbc45e839245e028c1ce9973014a58bab101f09f5cbbc0382df45dc0101bd06a303025f5ab08350a195bdc010b7045da1441a502ec04a0be997580706bd4ba81c830c6dec0085d8461b0dc1de62af8300a93cb9c1283b571d4068f7d02e600e0be71728070704cb903b034cc5c609c185e6f30042c2eb7900217640b84ac036385c010016f12df0080c2db780021743956c3785a105bc3681b0f55a03e13e616e807073f5840238759aab00682c5d2dc1280d5896d830074ad55c3c054f8f240187d172da1c40e652aa0600a9b8b6414835825b00c8197c2d70280e8b16b0e306ca4b5421833b45a806c18516e90042c28374002165e4b4c0a0309edce0085b7854f052162ab028310ee60b442c031f85a003c1abd2cf0640d853020150f098b383f83acca9826c2a1e2cd0440e6faa58670a3e4b3007834e4efe0187b0760002a1dbf9658540779952882853a659406c1acf7f400c4d652a401a0b178b244c83606a8c07c296d2c70280d0a16302206b1cb141a03a4a5883cc1d3c2c32080c7896100f068c9cb4030d692a880902ac45430341517aa10120b39cb046b036e05801481c312bf10e0dd495f05d06bae0700315a0ed1c0e44c052bd0f40e2d95e09a066c8aec0c83078db800857b52ba00e0d45a9e8170b424ae073837fc56e1e8183b6d90042d4429e0170a6c4ad40c8371ea760b429e753a01e15ee95986d0638cac80783070dac0085afe5e602a1d7340c0062ac4cac42183ae65605481cbf5e30841c6e95780f06ff0ab83d8356a55a0d01c9490f014957daee0150ec60ab022835c701c018abe175a0203e689558d106eb4aa8308360ca6c0842ae080b00c5608bd581022be0aa01f8374ed120604c2c2a71160e8a1530f4073cda201c8953854a0c81c852a41620cefb6700616e48a882e83060d9a008582f6cc0042e9815010c06f34a7c3583342d080184b6829e0a80dff94e87f06779b24030b9d053838819a729b0320e4214d0b3076bca64dc8319453003c1d4f5321321528ba90061f2294c42d856de52c15c17a229500e0ccfb4000612d014bc130533ccfe0184d6a2932ac0d6abfd8062a51ca480a03a40cfa1004df8a5601d64cd33e00612b44a401d82d8851e0101a4974e00c3cccb3d0061275db0c030af3e51601c19d66c200c2cea94501e05b04a240202f3a51001c179c28700e0c0f94300a069b14a80b8530250a05c1b4486f00c6b5f94200405af8a0c02034fcf2e0188aa97c800c4d3ebca00623268a0461833a4d7a0185aa75bd0241ce835e00616b009fc1c837d0b780a4399067100c23c813f007066399c003096b4a320ac281a6b70042d3b13e83007091f1008137cea280f8278b27c00e0d002890120b089f0808136164f6120198766800c23c293d00705e0c9e4038365a4f01381b6b50905a15312840170aa79ef403134de4ec0c019972750320ccb13a01906a69ee80313386d5c01858126ad0042ce0a7e80f0a8589c413835464e00dc19f86f500c357e93784605aac9b802035bf018018ba584f102e155327781c09dcc9b40383012d540085bb14ec06c15272d580f0e40d6a8030769c4d615018086a90042e9227288b0a019aa0010b72e9c20d028ff5a800c1c5a93480f075c49a0bd82ecc4ce01c19d42660400cbab28806126189900c831f4b4601837ff6a50042e609310e206a41eb003132e2c9e018491b2600280baf12f80705a88978020351af50018996f64a00c257d41100632e2496c33838504b426c1ba259e0481bfcb5000216be608003193d8dc80186a6b2580640d23a6301709fe1a74010b1524ae03c1c562561680c76acc8060f0ed6601b872cec7a018497e2540320c5292980f067a5b78030d2ccc78018496363a00c252a3ab80622ba98e00909a324a04701b4124f0ac0c732c90060f12493858032e849a06418e258e00c1ba99260070627892c0782fe4d2c0085b284a505413f834a80215fbda50010afdcd260085bdf24a1080d3fbcd80625fada44010b7c893a10c295c62d00c26069240970744491c900326a48c058193324502c0bf534800216b489102203988fce058bb462430b20c9892101606d7c9043083932f82058a95348b018162d24485f0b081ef808157a84802101950486018159311f85605d148f8038312647a03c189023c01e0d6b11d84706b7c8e824835184720e81a2323805a0cc191b81b06c4c8d8298364a46a15c192223402c0d9e4350063e5291cc060549a8e40642c1f2321460e4e9188e406f788c0448375c45e1e01af022e09a0da5ac001f0f0d08b4570380c8d0138294460d00c234511600405ce48ac03834868c2064288322901e0d5f9140430650d82c03094ea44e0e01bc32261000d6d91284b06a391580f052828aa03029ed453028148a91201606a9488c20034264440b41c7b2211b60d8211005306d361ec032122043e0581bc821e10a0d303af0062664c8700e839f6bfa1244bee21b1300ce5abb00c0ef4886444834768700642cd92182280d6e90b84d06fe88584f8317caea018387321501e0d4a10a03f059f884c0203268be00184a9642e0401470109014066d484411030188520182b918c400ca56d10804d062e55c80306e5441e01c1bf620e1400d4310683d066988301003256bce018467820b0080e14c1400d3a4a57900308e4a41401c172420900e0b919040070706481c5683378ada0303a7841003c1491a0780c09c84814038323ebb00184a592040700c8f2ea80612ba480c2983902ad2138391d407018148e2e7806128990100c857f640429c19fd20105a0c56ab28060e7f159007874183fe0bc191a3f901815490ff042068b47f419832327ec0302c011fc1560c8b9fa00c0a4587ec0c0314eac001837f51fa0180c8a1f780c0ae3a308032b6a911c01928a155d00c1cec1f68140a5a07e40e831e63f005819f555c01e1c869f400c0acecf9819855a63ec14018861f50220c768fa0160627555803075ec7c00b02b9c1f31080d7fb2901216a1c7c4210356e7b40942b7b3d907c15180f803506269540030761c3de17c1afc82500c7d058f6831065787b00e8388e3d63541a281ea06a0cee8f482a067fd6ec06097a63d02701ad83c405414ab8f381d0671879814036d23ca1dc1af263f0242dc6c618065a3487900b034aab6c03c4b2185500c8d7a0f185b06cc478834834043c20c41bfd1e016a0c462a08060f14150025875de3be16c1a8f3ae046158d4260064657cea807851983ba0581b083a8062150e0ee03506564e9807854e83b610819491da03a0e590ec920063187600b035503ae1301b851d610c0ce48ea82a067c969806095c2c540485a4c1d407a0d959cc0360aabc74827033723a20a01adc1d00b40bbdb110021617073c088383c39c320177761d0042de38e689d068b87301c830b23960441b0c83900c8cd029a00c0e1dd4cc03076b03941e41ade59b02e24741c200c0a6716680488ed2c2a00857686130042c719bf00c0a5c071c10833d0b2a0304b881c51180c6f9bd80c0a1b14b803073606f005028dc37601814862968090edf870c45035146e609429ef37103215320e104306ca870438837171820198ab61c00a60d1aac580f126454a40606f6e6cc01829c436402c14c5a9380c0ec4a0f803256c437c20818fd1bd0340cca8de02506cc86ec3a030f037404c17545fc0042cb51ac8110b1c945c2d8737c3700b01a451b70820cad0db0210614d43c03074e069e0902bf45ee04e2d5c1a582b0ace06cc3b82ea0bd6008574f5ea0042d5c8d905706124d0c04858286841a82be31b11740d2b8d804505d29794010b06235e04417495e10042db70d708c05d1d778010ae8cbb600858f84ea0121d0ca738140dd0d75c010b42a9c605037405d40042b9f2e9002162fc6b40c0307a66002427a11ab0180d068d503b06ae9738090b1dc9aa0243a6d5cd01e2c1d1930090a5806a41182f3c64601828521a70260d808d306e068fcc841104f34640018279831e00c140f8d2811064fc690108306c63402429c21a30600c7025f8090e7d86881c83686342204178d1a00180d109890200a36d2d0048740a9620503a654ae0321da38cf88305b6d5bc010905a6120242a83307052163fab704d129756fc078b05660202426d756c004236aab50021296d2680c874685f6088298419b0500cf017c01b0ad5c668470310433205819fb5b80182d3d1790290a53558c04894563301101b748b600cd4b10cb8260689cbb41104eca5d6018281d2e901213b11740060a27c6540c0340c3280fc18021930220c9617101109d746440602eb8320030181b2de012148c0c78210683863820830e031a05819af55501822d28c600406e52314033b1b03160741a3d18a0940cd6aa880c12a6cb4817853503120bc193b54e01225683020121a33461c0e830c830c05819651850500ace0c20040681c60c210364430422018cb18103a0c2f8c001606b50b101c056462fe224197617e0540dbe8be8ab066245f016030b02f60581a0342f02c1d5d95e0340b4085e4e30341457208827e61780220b5829e00211abd4ec0109318b1802459e517707a0da88bb098068485d423833002e80b019a31730600c4d8b901a05be5624010b20e556044273b2a900c14d5a050110eb645c43b83780ba00886b142a508a152f15182b09ce0a8403054d22de160180416e0260d07b41009226d85b41b035682d81b0193916b04e0b9894b8060a7b85a82102ffa2d204c1aad1680d60d4b8b3867060985980a82e5c5220182a391650a20d4c94683409f94a2c0485660514130296e16405a0c0f8b18150660458817833447b204438ef28202213af8b080e068056f8060d1d85000442a333cd0361bf88af81306a4c57834832b04fa058297815d05e0cc40ae031067e59a4049141077406439f727804814a913b81609acc56c048320a2b409418d7273022144b0ac81c06cd53e814091a24de044287f3a90121cbf8ab83105aa85580482fc22aa04c1b861541920c791d000c0e7c49a812054362a6144180315202a0b889328060aaa898c1d054a62a2178170a26100c153c8a806705f0c9740484d4229e02418e54cc01224369c50090dc0c9640304d3c29a024169c14c0120c970a582b062645280f0358abc404876fd25200c14fa1288260aa4452438830ea29007019ac5520182db09260600a5c851c198373e28c37c16931450120cff1248280ac085104d030d0490038273014301c0b480a100905a3c50404832102800a41b845c803e3b37a44802125904fc1982ddc47e0182acb13d1100c9409e02d06bb04ec4c03496a7c050585723501c1331a3a002127cc8cc14054084620a828ba1380460b302358021197d1a00108cb88c800846e122a00c14f09140260a7455f0060d2a226e0cc1656455004232922880212bb84d44f03420d0c024aa2c1340c00b26221802120fc4cc0e0335c43408426484380042520099067061884c40f02da6428018271013001c0cdfaf6809228f04bc338355625c21c19cf12d0960b8289600e067e90700b08c6a83200846334150042492895831066ed7700490f78252054162e40d004251d0940690611849c0f02c5280c0084b621261ba0c34892820060a87fc0704ccc24802416641230120b0e1fa0021252c4881b832d82420ec1a5c1200ea0b2f08f809062b8478130326e23a0d41a4111c0e00b079f18021300cf802c0906e236078160c3da004237408d00e0663446420835923da1382a631eb07a13011e500211800f180108f4023005419551170760d33a60819157e8ee001094623c60dc280d1e101c12f99d880211b7444c07032223bc06826341120120c4b888826066904402402f1421e05418001d701c149c1578130d8a8434048336e21814018e710b0600b6808500e067984242f034a42101f819211cb0381475883831060644180f02faa20a068188910404e0cd50e40270a71440c2b82f1238802c28271020400c5214880e0e700a380e86c1020202415c436d00422e09b500211d604000a834941fe20815ff0fe0120bb68de00b0a4f43f41f02ff41f807815f60fb0120afa07d00905d806d405850c01f209815b2348004246007c030056bcd08010953e1ee2981a1a0f60f00bfd87a81f061143d012830c21e609c15490f200c0cb49348180df6c3c00e831004c603836ff0ef0240bdc87701b0628c6a00b84ff434c040259d320004251c07688605b2c3b00802d361d603818140ea0440cc5074850057083a004832c233e094258d30900424da07305e064383941f835481c82d418290e304a0cdeaf60092e5503882502a601c2018182c19802613718700120587037c058354075c09458c7194038129586f00606790374390309431e05427750dc0340b200c60060a01c36c12031c81b40f0163b18900c140886c825058083600582a0a1ae01815000d600c0bec06a82106538350270324c1a6120190b0d20880b8d068816053783400302ae056c00845e90cf0160c9f06704d05e543340e8320219810c156b2ab00422ea86580b066a45c01984ad054600847820ca03a0b5b06481205f007f00586db4190050155e294004234606381006a1031861830a83ec040355628a00422a9943002117003080582f2818207c18af0c00760bed05f825060042f81482b7217a02c15b70bc0160b8585d81805d842e80f02a7e4e400848b00b807a0c830ab826094e49b0010911416e0e418050b60560c5a0e98150e2a82d01f031161660e8153525c00424510a701f09abc2c80a0316416210015960b00160bda05782505f282b81382a5849800846fa0ac0320b8d85581b068a46fc1e06da415405c15450a90120bff05402e05c3c29c0d82c8814c04017810a50460b5d89c80b0960828c0582eaa35e02c36d10a203009e305080605e002801202af413e02c157909e0160c7a90e81511f508680588ea213808814c4214004225f9090021202826c1982fa41340b416350990220a521040021081826001831e812e16017dc09605e0a4610000211c982541002b1e12803418670930840bd904902c056282440682c6812004814621f200423f108d0190a158b40058cb0811c034134408d00c0b9c88b012097e022c0882be6114044181508907409980440060506c7640108e5821c048267b08702c0b5384301a04c602140302ae610803418a60830a80bd5041030059a82040b025fa100018191307f0e20ac583f00f05c503fc0904d020fa06016c507c03c0bef83d83905b606d004092840f4204180f0790820aa683c00d05e941dc19825900ec018173c075056095f0a80020cae81cc03025680e401812b107100c0ab883800f056401bc0882c9c28c020329f06d00c0ae5836014058241ac0b0290a0d402c128c06900c09a28c9002115641a0078267631800845ca06702a08c403300304ca01940402e6a1aa060231d17d004218b8bd00210998190030306a19c0ac25fe12a0101aea831817057c849804064a00c401814a806101a0b5903002505c603140c047ba0be02c123e05e00c091b82e8060551c1700882c1c0b606c157d0b9014115b02d00804ac41640402bb40b006813e405701808a702b0030599c1541082c1e0a8074169f0ad028129b829812051101480702c960a208416071b500a325f852008087b83d801064d609e020113604e006096e82680a04b5c13005024aa096020162604a04408e682480604724120030238c1c2008323c0470100a1684900808f8c1140782bec11e04421b30d8004190d0220080445010c018222208400c139c0cd00a18d28658020c41c104018233c190008319d0c60041abd02001d0465830001061f407e00c10f803e006087a81e803050f83c4028839c07802010ed03b00608e207480211014398028865e0d8020213e03900a095b01c00e04580288010635806e020115809d004194881b00e054a00d40e82338068020153803304008638190030430c0c4018227411c008311502f00a08dc82d005082d40b401824720ac01c212a08100418558158030435014401042360f400832ed02802a088a03a0020c7dc09c07022100dc008310306b00418c901280b04368090028211804600c10ac04200410658108050439c18401060fc04000c11e501f022088880f008041d007401820e003800c108d03a004107c00d808044800dc02843da03405410b204800418558230020c1cc0c001040b403200c1056018006086180b808041900a4010409a02c00c105e026004102d0128020831005005020c602601410f002000e10330170020c0b004001020a001e014105902700418190070030410803402820be018020101d00b0040812805003040a804c0104022012004102200f004100f00380404048018010202a00a00c100d00400408038018010402000801020060020041

def witnessField (n field : ℕ) : ℕ :=
  match field with
  | 0 => (packedWitnesses >>> (41 * (n - 2))) % 64
  | 1 => (packedWitnesses >>> (41 * (n - 2) + 6)) % 2048
  | 2 => (packedWitnesses >>> (41 * (n - 2) + 17)) % 4096
  | _ => (packedWitnesses >>> (41 * (n - 2) + 29)) % 4096

def jVal (n : ℕ) : ℕ := witnessField n 0
def qVal (n : ℕ) : ℕ := witnessField n 1
def ijVal (n : ℕ) : ℕ := witnessField n 2
def ikVal (n : ℕ) : ℕ := witnessField n 3

def checkWitness (n : ℕ) : Bool :=
  decide (0 < jVal n ∧ jVal n < n ∧ 0 < qVal n ∧ qVal n ≤ (n - 1) / jVal n ∧
    ijVal n < 3677 ∧ ikVal n < 3677 ∧
    f (ijVal n) = jVal n * n + 1 ∧
    f (ikVal n) = (jVal n * qVal n + 1) * n + 1 ∧
    countValue (ijVal n) ∣ countValue (ikVal n))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 400000000 in
theorem witness_checked (n : ℕ) (hn : 1 < n) (hN : n ≤ 2000) : checkWitness n = true := by
  have checked00 : (List.range' 2 50).all checkWitness = true := by decide +kernel
  have checked01 : (List.range' 52 50).all checkWitness = true := by decide +kernel
  have checked02 : (List.range' 102 50).all checkWitness = true := by decide +kernel
  have checked03 : (List.range' 152 50).all checkWitness = true := by decide +kernel
  have checked04 : (List.range' 202 50).all checkWitness = true := by decide +kernel
  have checked05 : (List.range' 252 50).all checkWitness = true := by decide +kernel
  have checked06 : (List.range' 302 50).all checkWitness = true := by decide +kernel
  have checked07 : (List.range' 352 50).all checkWitness = true := by decide +kernel
  have checked08 : (List.range' 402 50).all checkWitness = true := by decide +kernel
  have checked09 : (List.range' 452 50).all checkWitness = true := by decide +kernel
  have checked10 : (List.range' 502 50).all checkWitness = true := by decide +kernel
  have checked11 : (List.range' 552 50).all checkWitness = true := by decide +kernel
  have checked12 : (List.range' 602 50).all checkWitness = true := by decide +kernel
  have checked13 : (List.range' 652 50).all checkWitness = true := by decide +kernel
  have checked14 : (List.range' 702 50).all checkWitness = true := by decide +kernel
  have checked15 : (List.range' 752 50).all checkWitness = true := by decide +kernel
  have checked16 : (List.range' 802 50).all checkWitness = true := by decide +kernel
  have checked17 : (List.range' 852 50).all checkWitness = true := by decide +kernel
  have checked18 : (List.range' 902 50).all checkWitness = true := by decide +kernel
  have checked19 : (List.range' 952 50).all checkWitness = true := by decide +kernel
  have checked20 : (List.range' 1002 50).all checkWitness = true := by decide +kernel
  have checked21 : (List.range' 1052 50).all checkWitness = true := by decide +kernel
  have checked22 : (List.range' 1102 50).all checkWitness = true := by decide +kernel
  have checked23 : (List.range' 1152 50).all checkWitness = true := by decide +kernel
  have checked24 : (List.range' 1202 50).all checkWitness = true := by decide +kernel
  have checked25 : (List.range' 1252 50).all checkWitness = true := by decide +kernel
  have checked26 : (List.range' 1302 50).all checkWitness = true := by decide +kernel
  have checked27 : (List.range' 1352 50).all checkWitness = true := by decide +kernel
  have checked28 : (List.range' 1402 50).all checkWitness = true := by decide +kernel
  have checked29 : (List.range' 1452 50).all checkWitness = true := by decide +kernel
  have checked30 : (List.range' 1502 50).all checkWitness = true := by decide +kernel
  have checked31 : (List.range' 1552 50).all checkWitness = true := by decide +kernel
  have checked32 : (List.range' 1602 50).all checkWitness = true := by decide +kernel
  have checked33 : (List.range' 1652 50).all checkWitness = true := by decide +kernel
  have checked34 : (List.range' 1702 50).all checkWitness = true := by decide +kernel
  have checked35 : (List.range' 1752 50).all checkWitness = true := by decide +kernel
  have checked36 : (List.range' 1802 50).all checkWitness = true := by decide +kernel
  have checked37 : (List.range' 1852 50).all checkWitness = true := by decide +kernel
  have checked38 : (List.range' 1902 50).all checkWitness = true := by decide +kernel
  have checked39 : (List.range' 1952 49).all checkWitness = true := by decide +kernel
  by_cases h00 : n < 52
  · exact List.all_eq_true.mp checked00 n (by rw [List.mem_range'_1]; omega)
  by_cases h01 : n < 102
  · exact List.all_eq_true.mp checked01 n (by rw [List.mem_range'_1]; omega)
  by_cases h02 : n < 152
  · exact List.all_eq_true.mp checked02 n (by rw [List.mem_range'_1]; omega)
  by_cases h03 : n < 202
  · exact List.all_eq_true.mp checked03 n (by rw [List.mem_range'_1]; omega)
  by_cases h04 : n < 252
  · exact List.all_eq_true.mp checked04 n (by rw [List.mem_range'_1]; omega)
  by_cases h05 : n < 302
  · exact List.all_eq_true.mp checked05 n (by rw [List.mem_range'_1]; omega)
  by_cases h06 : n < 352
  · exact List.all_eq_true.mp checked06 n (by rw [List.mem_range'_1]; omega)
  by_cases h07 : n < 402
  · exact List.all_eq_true.mp checked07 n (by rw [List.mem_range'_1]; omega)
  by_cases h08 : n < 452
  · exact List.all_eq_true.mp checked08 n (by rw [List.mem_range'_1]; omega)
  by_cases h09 : n < 502
  · exact List.all_eq_true.mp checked09 n (by rw [List.mem_range'_1]; omega)
  by_cases h10 : n < 552
  · exact List.all_eq_true.mp checked10 n (by rw [List.mem_range'_1]; omega)
  by_cases h11 : n < 602
  · exact List.all_eq_true.mp checked11 n (by rw [List.mem_range'_1]; omega)
  by_cases h12 : n < 652
  · exact List.all_eq_true.mp checked12 n (by rw [List.mem_range'_1]; omega)
  by_cases h13 : n < 702
  · exact List.all_eq_true.mp checked13 n (by rw [List.mem_range'_1]; omega)
  by_cases h14 : n < 752
  · exact List.all_eq_true.mp checked14 n (by rw [List.mem_range'_1]; omega)
  by_cases h15 : n < 802
  · exact List.all_eq_true.mp checked15 n (by rw [List.mem_range'_1]; omega)
  by_cases h16 : n < 852
  · exact List.all_eq_true.mp checked16 n (by rw [List.mem_range'_1]; omega)
  by_cases h17 : n < 902
  · exact List.all_eq_true.mp checked17 n (by rw [List.mem_range'_1]; omega)
  by_cases h18 : n < 952
  · exact List.all_eq_true.mp checked18 n (by rw [List.mem_range'_1]; omega)
  by_cases h19 : n < 1002
  · exact List.all_eq_true.mp checked19 n (by rw [List.mem_range'_1]; omega)
  by_cases h20 : n < 1052
  · exact List.all_eq_true.mp checked20 n (by rw [List.mem_range'_1]; omega)
  by_cases h21 : n < 1102
  · exact List.all_eq_true.mp checked21 n (by rw [List.mem_range'_1]; omega)
  by_cases h22 : n < 1152
  · exact List.all_eq_true.mp checked22 n (by rw [List.mem_range'_1]; omega)
  by_cases h23 : n < 1202
  · exact List.all_eq_true.mp checked23 n (by rw [List.mem_range'_1]; omega)
  by_cases h24 : n < 1252
  · exact List.all_eq_true.mp checked24 n (by rw [List.mem_range'_1]; omega)
  by_cases h25 : n < 1302
  · exact List.all_eq_true.mp checked25 n (by rw [List.mem_range'_1]; omega)
  by_cases h26 : n < 1352
  · exact List.all_eq_true.mp checked26 n (by rw [List.mem_range'_1]; omega)
  by_cases h27 : n < 1402
  · exact List.all_eq_true.mp checked27 n (by rw [List.mem_range'_1]; omega)
  by_cases h28 : n < 1452
  · exact List.all_eq_true.mp checked28 n (by rw [List.mem_range'_1]; omega)
  by_cases h29 : n < 1502
  · exact List.all_eq_true.mp checked29 n (by rw [List.mem_range'_1]; omega)
  by_cases h30 : n < 1552
  · exact List.all_eq_true.mp checked30 n (by rw [List.mem_range'_1]; omega)
  by_cases h31 : n < 1602
  · exact List.all_eq_true.mp checked31 n (by rw [List.mem_range'_1]; omega)
  by_cases h32 : n < 1652
  · exact List.all_eq_true.mp checked32 n (by rw [List.mem_range'_1]; omega)
  by_cases h33 : n < 1702
  · exact List.all_eq_true.mp checked33 n (by rw [List.mem_range'_1]; omega)
  by_cases h34 : n < 1752
  · exact List.all_eq_true.mp checked34 n (by rw [List.mem_range'_1]; omega)
  by_cases h35 : n < 1802
  · exact List.all_eq_true.mp checked35 n (by rw [List.mem_range'_1]; omega)
  by_cases h36 : n < 1852
  · exact List.all_eq_true.mp checked36 n (by rw [List.mem_range'_1]; omega)
  by_cases h37 : n < 1902
  · exact List.all_eq_true.mp checked37 n (by rw [List.mem_range'_1]; omega)
  by_cases h38 : n < 1952
  · exact List.all_eq_true.mp checked38 n (by rw [List.mem_range'_1]; omega)
  exact List.all_eq_true.mp checked39 n (by rw [List.mem_range'_1]; omega)

theorem finite_case (n : ℕ) (hn : 1 < n) (hN : n ≤ 2000) :
    ∃ j q : ℕ, 0 < j ∧ j < n ∧ 0 < q ∧ q ≤ (n - 1) / j ∧
      Nat.primeCounting (j * n) ∣ Nat.primeCounting ((j * q + 1) * n) := by
  have hc := witness_checked n hn hN
  have h : 0 < jVal n ∧ jVal n < n ∧ 0 < qVal n ∧ qVal n ≤ (n - 1) / jVal n ∧
      ijVal n < 3677 ∧ ikVal n < 3677 ∧
      f (ijVal n) = jVal n * n + 1 ∧
      f (ikVal n) = (jVal n * qVal n + 1) * n + 1 ∧
      countValue (ijVal n) ∣ countValue (ikVal n) := of_decide_eq_true hc
  obtain ⟨hj, hjn, hq, hqn, hij, hik, hfj, hfk, hdiv⟩ := h
  have hcj : Nat.primeCounting (jVal n * n) = countValue (ijVal n) := by
    change Nat.count Nat.Prime (jVal n * n + 1) = _
    rw [← hfj]
    exact count_lookup (ijVal n) hij
  have hck : Nat.primeCounting ((jVal n * qVal n + 1) * n) = countValue (ikVal n) := by
    change Nat.count Nat.Prime ((jVal n * qVal n + 1) * n + 1) = _
    rw [← hfk]
    exact count_lookup (ikVal n) hik
  refine ⟨jVal n, qVal n, hj, hjn, hq, hqn, ?_⟩
  rw [hcj, hck]
  exact hdiv

end A238224Certificate

theorem OMA.solution : OMA.R_OeisA238224_conjecture_R1.H1 := by
  intro n hn hN
  obtain ⟨j, q, hj, hjn, hq, hqn, hdiv⟩ := A238224Certificate.finite_case n hn hN
  have hjmem : j ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hj, hjn⟩
  have hqmem : q ∈ Finset.Icc 1 ((n - 1) / j) := Finset.mem_Icc.mpr ⟨hq, hqn⟩
  have hinner := Finset.single_le_sum
    (f := fun r => if Nat.primeCounting (j * n) ∣ Nat.primeCounting ((j * r + 1) * n)
      then 1 else 0) (fun r _ => Nat.zero_le _) hqmem
  rw [if_pos hdiv] at hinner
  have houter := Finset.single_le_sum
    (f := fun i => ∑ r ∈ Finset.Icc 1 ((n - 1) / i),
      if Nat.primeCounting (i * n) ∣ Nat.primeCounting ((i * r + 1) * n) then 1 else 0)
    (fun i _ => Nat.zero_le _) hjmem
  exact Nat.lt_of_lt_of_le (by decide : 0 < 1) (hinner.trans houter)

