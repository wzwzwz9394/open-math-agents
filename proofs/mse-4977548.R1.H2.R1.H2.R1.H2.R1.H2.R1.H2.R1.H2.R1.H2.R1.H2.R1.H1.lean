import OMAReductions.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The finite range `9880463 < k ≤ 16171919` by windowed bitmask sieves in the kernel.

The range is cut into chunks of `2 ^ 17` values of `k` (the last chunk overshoots). For a chunk starting at `k0`, put
`L = 6 k0 + 1`.

* `sieveTo L W n` has bit `i` set for each `i ≤ W` such that `L + i` has a divisor `d`,
  `5 ≤ d ≤ n + 1`, `d` prime to `6`.
* A number `L + i` with `i ≤ W`, `(L + i) % 6 = 5` and `L + i < (n + 2) ^ 2` is prime when
  bit `i` of the sieve is clear.
* `mults 6 17` has bit `6 j` set for each `j < 2 ^ 17`: the values `6 (k0 + j) + 1`.
* `uncovered` is this mask and the shifted sieves over the primes `q` of the chunk list.
  It is zero, so each `k` in the chunk has a prime `q` with `2 q + 6 k + 1` prime.
-/

namespace OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

/-- Bits at the multiples `q * j`, `j < 2 ^ t`, by doubling. -/
def mults (q t : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1 (fun i d => Nat.lor d (Nat.shiftLeft d (q * 2 ^ i))) t

def width (W q : Nat) : Nat := Nat.log2 (W / q) + 1

/-- Offset of the first multiple of `d` at or above `L`. -/
def off (L d : Nat) : Nat := (d - L % d) % d

def good (d : Nat) : Bool := decide (d % 2 = 1) && decide (d % 3 ≠ 0)

/-- Union, in the window above `L`, of the multiples of the `d ≤ n + 1` prime to `6`. -/
def sieveTo (L W n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0
    (fun i a => cond (good (i + 2))
      (Nat.lor a (Nat.shiftLeft (mults (i + 2) (width W (i + 2))) (off L (i + 2)))) a) n

def uncovered (M S : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) M
    (fun p _ a => Nat.land a (Nat.shiftRight S (2 * p))) l

def isZero (n : Nat) : Bool := Nat.beq n 0

theorem eq_zero_of (n : Nat) (h : isZero n = true) : n = 0 := Nat.eq_of_beq_eq_true h

/-- Trial division by `2, ..., 35`, enough for `p < 1296`. -/
def qPr (p : Nat) : Bool :=
  Nat.beq (p % 6) 5 && Nat.blt 2 p && Nat.blt p 1200 &&
    (List.range 36).all (fun m => Nat.blt m 2 || Nat.ble p m || !(Nat.beq (p % m) 0))

theorem mults_bit (q t : Nat) : ∀ j, j < 2 ^ t → (mults q t).testBit (q * j) = true := by
  induction t with
  | zero =>
    intro j hj
    have : j = 0 := by simpa using hj
    subst this
    simp [mults]
  | succ t ih =>
    intro j hj
    have e : mults q (t + 1) = mults q t ||| (mults q t <<< (q * 2 ^ t)) := rfl
    rw [e, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h : j < 2 ^ t
    · simp [ih j h]
    · have h1 : 2 ^ t ≤ j := by omega
      have h2 : q * 2 ^ t ≤ q * j := Nat.mul_le_mul_left q h1
      have h3 : j - 2 ^ t < 2 ^ t := by rw [pow_succ] at hj; omega
      have h4 : q * j - q * 2 ^ t = q * (j - 2 ^ t) := (Nat.mul_sub q j (2 ^ t)).symm
      simp [h2, h4, ih _ h3]

theorem off_spec (L d i : Nat) (hd : 0 < d) (h : d ∣ L + i) : i = off L d + d * (i / d) := by
  have hb : L % d < d := Nat.mod_lt _ hd
  have he : i % d < d := Nat.mod_lt _ hd
  have hdiv := Nat.div_add_mod i d
  have hm : (L % d + i % d) % d = 0 := by
    rw [← Nat.add_mod]; exact Nat.mod_eq_zero_of_dvd h
  have hsum : L % d + i % d = 0 ∨ L % d + i % d = d := by
    by_cases hlt : L % d + i % d < d
    · left; rwa [Nat.mod_eq_of_lt hlt] at hm
    · right
      have h2 : L % d + i % d - d < d := by omega
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h2] at hm
      omega
  have hoff : off L d = i % d := by
    unfold off
    rcases hsum with hs | hs
    · have h0 : L % d = 0 := by omega
      have h0' : i % d = 0 := by omega
      rw [h0, h0', Nat.sub_zero, Nat.mod_self]
    · have hpos : 0 < L % d := by omega
      have : d - L % d = i % d := by omega
      rw [this, Nat.mod_eq_of_lt he]
  rw [hoff]; omega

theorem sieveTo_bit (L W n : Nat) : ∀ q i, 2 ≤ q → q < n + 2 → q % 2 = 1 → q % 3 ≠ 0 →
    q ∣ L + i → i ≤ W → (sieveTo L W n).testBit i = true := by
  induction n with
  | zero => intro q i h1 h2; omega
  | succ n ih =>
    intro q i h1 h2 hq2 hq3 hd hi
    have e : sieveTo L W (n + 1) =
        cond (good (n + 2))
          (sieveTo L W n ||| (mults (n + 2) (width W (n + 2)) <<< off L (n + 2)))
          (sieveTo L W n) := rfl
    rw [e]
    by_cases h : q < n + 2
    · have hb := ih q i h1 h hq2 hq3 hd hi
      cases good (n + 2) with
      | false => exact hb
      | true => simp [Nat.testBit_or, hb]
    · have hq : q = n + 2 := by omega
      subst hq
      have hg : good (n + 2) = true := by simp [good, hq2, hq3]
      rw [hg]
      have hsp := off_spec L (n + 2) i (by omega) hd
      have hj : i / (n + 2) ≤ W / (n + 2) := Nat.div_le_div_right hi
      have hj' : i / (n + 2) < 2 ^ width W (n + 2) := lt_of_le_of_lt hj Nat.lt_log2_self
      have hb := mults_bit (n + 2) _ _ hj'
      have hge : off L (n + 2) ≤ i := by omega
      have hsub : i - off L (n + 2) = (n + 2) * (i / (n + 2)) := by omega
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, hge, hsub, hb]

theorem prime_of_clear (L W n i : Nat) (h6 : (L + i) % 6 = 5) (hi : i ≤ W)
    (hsq : L + i < (n + 2) ^ 2) (h : (sieveTo L W n).testBit i = false) :
    (L + i).Prime := by
  by_contra hp
  have hs1 : 2 ≤ L + i := by omega
  have hsq' := Nat.minFac_sq_le_self (by omega : 0 < L + i) hp
  have hm : (Nat.minFac (L + i)).Prime := Nat.minFac_prime (by omega)
  have hdv := Nat.minFac_dvd (L + i)
  have hle : Nat.minFac (L + i) < n + 2 := by
    by_contra hc
    have : (n + 2) ^ 2 ≤ Nat.minFac (L + i) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hm2 : Nat.minFac (L + i) % 2 = 1 := by
    by_contra hc
    have h2 : 2 ∣ L + i := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) hdv
    omega
  have hm3 : Nat.minFac (L + i) % 3 ≠ 0 := by
    intro hc
    have h3 : 3 ∣ L + i := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero hc) hdv
    omega
  have hb := sieveTo_bit L W n _ i hm.two_le hle hm2 hm3 hdv hi
  rw [h] at hb
  exact Bool.noConfusion hb

theorem uncovered_bit (M S i : Nat) (hi : M.testBit i = true) : ∀ l : List Nat,
    (uncovered M S l).testBit i = false →
      ∃ p ∈ l, S.testBit (2 * p + i) = false := by
  intro l
  induction l with
  | nil =>
    intro h
    have h' : M.testBit i = false := h
    rw [hi] at h'
    exact Bool.noConfusion h'
  | cons p l ih =>
    intro h
    have h' : (uncovered M S l &&& (S >>> (2 * p))).testBit i = false := h
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_false_iff] at h'
    rcases h' with h' | h'
    · obtain ⟨r, hr, hb⟩ := ih h'
      exact ⟨r, List.mem_cons_of_mem _ hr, hb⟩
    · exact ⟨p, List.mem_cons_self, h'⟩

theorem qPr_sound (p : Nat) (h : qPr p = true) : p.Prime ∧ p % 6 = 5 ∧ p < 1200 := by
  simp only [qPr, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨?_, h1, h3⟩
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hp
  have hm : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
  have hle : Nat.minFac p < 36 := by
    by_contra hc
    have : 36 ^ 2 ≤ Nat.minFac p ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hlt : Nat.minFac p < p := (Nat.not_prime_iff_minFac_lt (by omega)).1 hp
  have h2' := hm.two_le
  have hmod : p % Nat.minFac p = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  have h5 := List.all_eq_true.1 h4 _ (List.mem_range.2 hle)
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq, hmod] at h5
  rcases h5 with (h5 | h5) | h5
  · omega
  · omega
  · exact absurd h5 (by decide)

theorem cover_chunk (k0 W n : Nat) (pl : List Nat) (hW : 6 * (2 ^ 17 - 1) + 2 * 1199 ≤ W)
    (hsq : 6 * k0 + 1 + W < (n + 2) ^ 2) (hpl : pl.all qPr = true)
    (hz : isZero (uncovered (mults 6 17) (sieveTo (6 * k0 + 1) W n) pl) = true)
    (k : Nat) (h1 : k0 ≤ k) (h2 : k < k0 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime := by
  have h0 := eq_zero_of _ hz
  have hj : k - k0 < 2 ^ 17 := by omega
  have hm := mults_bit 6 17 (k - k0) hj
  obtain ⟨p, hp, hb⟩ := uncovered_bit _ _ _ hm pl (by rw [h0]; exact Nat.zero_testBit _)
  obtain ⟨hpp, h6, hlt⟩ := qPr_sound p (List.all_eq_true.1 hpl p hp)
  have hle : 2 * p + 6 * (k - k0) ≤ W := by omega
  have hc := prime_of_clear (6 * k0 + 1) W n _ (by omega) hle (by omega) hb
  have e : 6 * k0 + 1 + (2 * p + 6 * (k - k0)) = 2 * p + (6 * k + 1) := by omega
  rw [e] at hc
  exact ⟨p, hpp, h6, hc⟩

def plist0 : List Nat := [11, 17, 23, 29, 53, 59, 71, 83, 89, 107, 113, 131, 137, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 281, 311, 317, 347, 353, 359, 383, 389, 401, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 569, 647, 659]

theorem plist0_ok : plist0.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc0 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 59282785 788832 7749) plist0) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover0 (k : Nat) (h1 : 9880464 ≤ k) (h2 : k < 9880464 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 9880464 788832 7749 plist0 (by norm_num) (by norm_num) plist0_ok unc0.2 k h1 h2

def plist1 : List Nat := [11, 17, 23, 41, 47, 53, 59, 71, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 311, 317, 347, 353, 383, 389, 419, 431, 443, 449, 461, 467, 479, 503, 509, 557, 563, 647]

theorem plist1_ok : plist1.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc1 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 60069217 788832 7800) plist1) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover1 (k : Nat) (h1 : 10011536 ≤ k) (h2 : k < 10011536 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 10011536 788832 7800 plist1 (by norm_num) (by norm_num) plist1_ok unc1.2 k h1 h2

def plist2 : List Nat := [5, 29, 47, 53, 59, 83, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 569, 593, 599]

theorem plist2_ok : plist2.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc2 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 60855649 788832 7850) plist2) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover2 (k : Nat) (h1 : 10142608 ≤ k) (h2 : k < 10142608 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 10142608 788832 7850 plist2 (by norm_num) (by norm_num) plist2_ok unc2.2 k h1 h2

def plist3 : List Nat := [41, 47, 53, 83, 101, 107, 113, 131, 137, 149, 167, 173, 179, 197, 227, 233, 251, 257, 263, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 563, 569, 587, 617, 641, 653, 659, 677]

theorem plist3_ok : plist3.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc3 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 61642081 788832 7900) plist3) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover3 (k : Nat) (h1 : 10273680 ≤ k) (h2 : k < 10273680 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 10273680 788832 7900 plist3 (by norm_num) (by norm_num) plist3_ok unc3.2 k h1 h2

def plist4 : List Nat := [5, 11, 17, 23, 29, 41, 47, 59, 83, 89, 107, 137, 167, 179, 191, 197, 227, 233, 239, 251, 257, 263, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 557, 563, 593, 677, 743]

theorem plist4_ok : plist4.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc4 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 62428513 788832 7949) plist4) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover4 (k : Nat) (h1 : 10404752 ≤ k) (h2 : k < 10404752 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 10404752 788832 7949 plist4 (by norm_num) (by norm_num) plist4_ok unc4.2 k h1 h2

def plist5 : List Nat := [17, 23, 29, 41, 53, 83, 101, 107, 113, 137, 149, 179, 197, 227, 233, 239, 251, 257, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599, 641, 647]

theorem plist5_ok : plist5.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc5 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 63214945 788832 7999) plist5) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover5 (k : Nat) (h1 : 10535824 ≤ k) (h2 : k < 10535824 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 10535824 788832 7999 plist5 (by norm_num) (by norm_num) plist5_ok unc5.2 k h1 h2

def plist6 : List Nat := [5, 11, 17, 23, 47, 59, 89, 101, 107, 113, 131, 149, 167, 173, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 491, 503, 509, 521, 563, 599, 641, 653, 683]

theorem plist6_ok : plist6.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc6 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 64001377 788832 8048) plist6) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover6 (k : Nat) (h1 : 10666896 ≤ k) (h2 : k < 10666896 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 10666896 788832 8048 plist6 (by norm_num) (by norm_num) plist6_ok unc6.2 k h1 h2

def plist7 : List Nat := [11, 17, 29, 41, 47, 53, 71, 83, 89, 101, 107, 113, 137, 149, 167, 173, 179, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 509, 521, 563, 593, 701]

theorem plist7_ok : plist7.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc7 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 64787809 788832 8096) plist7) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover7 (k : Nat) (h1 : 10797968 ≤ k) (h2 : k < 10797968 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 10797968 788832 8096 plist7 (by norm_num) (by norm_num) plist7_ok unc7.2 k h1 h2

def plist8 : List Nat := [11, 23, 29, 41, 47, 53, 59, 71, 89, 101, 107, 113, 137, 149, 167, 179, 191, 197, 227, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 503, 509, 521, 563, 593, 617, 641]

theorem plist8_ok : plist8.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc8 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 65574241 788832 8145) plist8) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover8 (k : Nat) (h1 : 10929040 ≤ k) (h2 : k < 10929040 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 10929040 788832 8145 plist8 (by norm_num) (by norm_num) plist8_ok unc8.2 k h1 h2

def plist9 : List Nat := [5, 11, 17, 29, 47, 53, 59, 71, 83, 89, 101, 107, 131, 137, 149, 167, 173, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 503, 521, 593, 647]

theorem plist9_ok : plist9.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc9 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 66360673 788832 8193) plist9) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover9 (k : Nat) (h1 : 11060112 ≤ k) (h2 : k < 11060112 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 11060112 788832 8193 plist9 (by norm_num) (by norm_num) plist9_ok unc9.2 k h1 h2

def plist10 : List Nat := [5, 11, 17, 23, 29, 47, 53, 71, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 257, 263, 269, 281, 293, 311, 317, 347, 353, 383, 389, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 563, 569, 593, 617]

theorem plist10_ok : plist10.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc10 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 67147105 788832 8241) plist10) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover10 (k : Nat) (h1 : 11191184 ≤ k) (h2 : k < 11191184 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 11191184 788832 8241 plist10 (by norm_num) (by norm_num) plist10_ok unc10.2 k h1 h2

def plist11 : List Nat := [11, 23, 29, 41, 47, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 227, 233, 239, 257, 263, 269, 281, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 491, 503, 509, 569, 593, 617, 641, 653]

theorem plist11_ok : plist11.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc11 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 67933537 788832 8288) plist11) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover11 (k : Nat) (h1 : 11322256 ≤ k) (h2 : k < 11322256 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 11322256 788832 8288 plist11 (by norm_num) (by norm_num) plist11_ok unc11.2 k h1 h2

def plist12 : List Nat := [17, 23, 29, 41, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 269, 281, 311, 317, 353, 359, 383, 389, 401, 419, 431, 443, 449, 467, 479, 491, 503, 509, 521, 557, 587, 761]

theorem plist12_ok : plist12.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc12 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 68719969 788832 8336) plist12) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover12 (k : Nat) (h1 : 11453328 ≤ k) (h2 : k < 11453328 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 11453328 788832 8336 plist12 (by norm_num) (by norm_num) plist12_ok unc12.2 k h1 h2

def plist13 : List Nat := [5, 17, 23, 47, 53, 59, 71, 83, 89, 101, 107, 131, 137, 167, 173, 191, 197, 227, 233, 251, 257, 263, 269, 281, 293, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 557, 563, 569, 587, 593]

theorem plist13_ok : plist13.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc13 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 69506401 788832 8383) plist13) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover13 (k : Nat) (h1 : 11584400 ≤ k) (h2 : k < 11584400 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 11584400 788832 8383 plist13 (by norm_num) (by norm_num) plist13_ok unc13.2 k h1 h2

def plist14 : List Nat := [11, 17, 23, 29, 41, 47, 59, 71, 101, 107, 113, 137, 149, 167, 173, 179, 191, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 587, 599, 617]

theorem plist14_ok : plist14.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc14 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 70292833 788832 8429) plist14) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover14 (k : Nat) (h1 : 11715472 ≤ k) (h2 : k < 11715472 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 11715472 788832 8429 plist14 (by norm_num) (by norm_num) plist14_ok unc14.2 k h1 h2

def plist15 : List Nat := [5, 11, 23, 53, 59, 83, 89, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 383, 389, 401, 419, 431, 443, 449, 461, 479, 491, 503, 509, 521, 557, 569, 587, 593]

theorem plist15_ok : plist15.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc15 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 71079265 788832 8476) plist15) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover15 (k : Nat) (h1 : 11846544 ≤ k) (h2 : k < 11846544 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 11846544 788832 8476 plist15 (by norm_num) (by norm_num) plist15_ok unc15.2 k h1 h2

def plist16 : List Nat := [5, 17, 23, 41, 47, 53, 71, 83, 89, 101, 107, 113, 131, 137, 167, 173, 191, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 419, 431, 443, 449, 461, 467, 479, 503, 509, 521, 569, 587, 653]

theorem plist16_ok : plist16.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc16 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 71865697 788832 8522) plist16) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover16 (k : Nat) (h1 : 11977616 ≤ k) (h2 : k < 11977616 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 11977616 788832 8522 plist16 (by norm_num) (by norm_num) plist16_ok unc16.2 k h1 h2

def plist17 : List Nat := [5, 11, 17, 29, 41, 47, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 317, 347, 353, 359, 383, 389, 401, 419, 431, 449, 461, 467, 479, 491, 503, 509, 593, 659, 743]

theorem plist17_ok : plist17.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc17 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 72652129 788832 8568) plist17) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover17 (k : Nat) (h1 : 12108688 ≤ k) (h2 : k < 12108688 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 12108688 788832 8568 plist17 (by norm_num) (by norm_num) plist17_ok unc17.2 k h1 h2

def plist18 : List Nat := [5, 17, 41, 53, 71, 101, 113, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 389, 401, 419, 431, 443, 449, 461, 467, 479, 503, 509, 521, 557, 563, 569, 587, 593, 599, 617, 647, 719]

theorem plist18_ok : plist18.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc18 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 73438561 788832 8614) plist18) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover18 (k : Nat) (h1 : 12239760 ≤ k) (h2 : k < 12239760 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 12239760 788832 8614 plist18 (by norm_num) (by norm_num) plist18_ok unc18.2 k h1 h2

def plist19 : List Nat := [5, 59, 83, 89, 101, 107, 113, 137, 149, 167, 173, 191, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 569, 587, 599, 641, 647, 653, 677, 683, 773]

theorem plist19_ok : plist19.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc19 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 74224993 788832 8660) plist19) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover19 (k : Nat) (h1 : 12370832 ≤ k) (h2 : k < 12370832 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 12370832 788832 8660 plist19 (by norm_num) (by norm_num) plist19_ok unc19.2 k h1 h2

def plist20 : List Nat := [5, 11, 17, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 131, 137, 149, 167, 173, 191, 197, 227, 233, 239, 251, 257, 269, 281, 293, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 521, 563, 569, 593, 653]

theorem plist20_ok : plist20.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc20 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 75011425 788832 8705) plist20) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover20 (k : Nat) (h1 : 12501904 ≤ k) (h2 : k < 12501904 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 12501904 788832 8705 plist20 (by norm_num) (by norm_num) plist20_ok unc20.2 k h1 h2

def plist21 : List Nat := [5, 11, 53, 59, 71, 83, 89, 107, 113, 131, 137, 149, 167, 173, 179, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 557, 563, 587, 599, 653]

theorem plist21_ok : plist21.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc21 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 75797857 788832 8750) plist21) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover21 (k : Nat) (h1 : 12632976 ≤ k) (h2 : k < 12632976 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 12632976 788832 8750 plist21 (by norm_num) (by norm_num) plist21_ok unc21.2 k h1 h2

def plist22 : List Nat := [5, 11, 17, 29, 41, 47, 59, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 509, 521, 569, 593]

theorem plist22_ok : plist22.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc22 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 76584289 788832 8795) plist22) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover22 (k : Nat) (h1 : 12764048 ≤ k) (h2 : k < 12764048 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 12764048 788832 8795 plist22 (by norm_num) (by norm_num) plist22_ok unc22.2 k h1 h2

def plist23 : List Nat := [5, 17, 47, 71, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 461, 467, 479, 491, 503, 521, 557, 563, 569, 593, 599, 641, 659, 719]

theorem plist23_ok : plist23.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc23 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 77370721 788832 8839) plist23) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover23 (k : Nat) (h1 : 12895120 ≤ k) (h2 : k < 12895120 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 12895120 788832 8839 plist23 (by norm_num) (by norm_num) plist23_ok unc23.2 k h1 h2

def plist24 : List Nat := [23, 41, 53, 59, 71, 83, 89, 107, 113, 131, 137, 167, 173, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 557, 563, 569, 587, 599, 641, 683, 773]

theorem plist24_ok : plist24.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc24 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 78157153 788832 8884) plist24) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover24 (k : Nat) (h1 : 13026192 ≤ k) (h2 : k < 13026192 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 13026192 788832 8884 plist24 (by norm_num) (by norm_num) plist24_ok unc24.2 k h1 h2

def plist25 : List Nat := [5, 29, 53, 59, 71, 83, 89, 101, 107, 113, 131, 149, 167, 173, 191, 197, 227, 233, 251, 257, 263, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 599, 617, 701]

theorem plist25_ok : plist25.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc25 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 78943585 788832 8928) plist25) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover25 (k : Nat) (h1 : 13157264 ≤ k) (h2 : k < 13157264 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 13157264 788832 8928 plist25 (by norm_num) (by norm_num) plist25_ok unc25.2 k h1 h2

def plist26 : List Nat := [5, 11, 29, 47, 59, 71, 83, 89, 107, 113, 131, 137, 149, 167, 173, 191, 227, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 557, 563, 587, 593, 617, 653, 659, 677, 911]

theorem plist26_ok : plist26.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc26 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 79730017 788832 8972) plist26) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover26 (k : Nat) (h1 : 13288336 ≤ k) (h2 : k < 13288336 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 13288336 788832 8972 plist26 (by norm_num) (by norm_num) plist26_ok unc26.2 k h1 h2

def plist27 : List Nat := [5, 17, 23, 29, 41, 53, 71, 83, 101, 107, 113, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 557, 587, 599, 647, 653, 821]

theorem plist27_ok : plist27.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc27 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 80516449 788832 9015) plist27) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover27 (k : Nat) (h1 : 13419408 ≤ k) (h2 : k < 13419408 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 13419408 788832 9015 plist27 (by norm_num) (by norm_num) plist27_ok unc27.2 k h1 h2

def plist28 : List Nat := [5, 11, 17, 29, 41, 47, 53, 71, 101, 107, 131, 137, 179, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 587, 593, 617, 653, 677]

theorem plist28_ok : plist28.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc28 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 81302881 788832 9059) plist28) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover28 (k : Nat) (h1 : 13550480 ≤ k) (h2 : k < 13550480 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 13550480 788832 9059 plist28 (by norm_num) (by norm_num) plist28_ok unc28.2 k h1 h2

def plist29 : List Nat := [11, 23, 29, 41, 59, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 461, 467, 479, 491, 503, 509, 521, 569, 587, 599, 641, 647]

theorem plist29_ok : plist29.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc29 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 82089313 788832 9102) plist29) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover29 (k : Nat) (h1 : 13681552 ≤ k) (h2 : k < 13681552 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 13681552 788832 9102 plist29 (by norm_num) (by norm_num) plist29_ok unc29.2 k h1 h2

def plist30 : List Nat := [5, 11, 17, 23, 41, 53, 59, 83, 89, 101, 107, 113, 131, 137, 149, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 419, 431, 443, 449, 461, 467, 479, 503, 509, 521, 569, 587, 593, 599, 617, 653]

theorem plist30_ok : plist30.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc30 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 82875745 788832 9145) plist30) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover30 (k : Nat) (h1 : 13812624 ≤ k) (h2 : k < 13812624 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 13812624 788832 9145 plist30 (by norm_num) (by norm_num) plist30_ok unc30.2 k h1 h2

def plist31 : List Nat := [11, 23, 29, 47, 59, 71, 107, 113, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 263, 269, 281, 293, 311, 317, 359, 383, 389, 401, 419, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 593, 599, 641, 647, 659, 701, 941]

theorem plist31_ok : plist31.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc31 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 83662177 788832 9188) plist31) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover31 (k : Nat) (h1 : 13943696 ≤ k) (h2 : k < 13943696 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 13943696 788832 9188 plist31 (by norm_num) (by norm_num) plist31_ok unc31.2 k h1 h2

def plist32 : List Nat := [5, 11, 17, 23, 29, 41, 47, 53, 71, 89, 101, 107, 113, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 293, 311, 317, 347, 353, 359, 383, 389, 419, 431, 449, 461, 467, 479, 491, 503, 509, 521, 563, 587, 593, 599, 641]

theorem plist32_ok : plist32.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc32 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 84448609 788832 9231) plist32) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover32 (k : Nat) (h1 : 14074768 ≤ k) (h2 : k < 14074768 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 14074768 788832 9231 plist32 (by norm_num) (by norm_num) plist32_ok unc32.2 k h1 h2

def plist33 : List Nat := [5, 11, 23, 29, 71, 83, 89, 107, 113, 149, 167, 173, 179, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 317, 347, 353, 359, 383, 389, 401, 419, 431, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 617, 641, 659, 743, 821, 857]

theorem plist33_ok : plist33.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc33 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 85235041 788832 9273) plist33) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover33 (k : Nat) (h1 : 14205840 ≤ k) (h2 : k < 14205840 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 14205840 788832 9273 plist33 (by norm_num) (by norm_num) plist33_ok unc33.2 k h1 h2

def plist34 : List Nat := [17, 23, 29, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 167, 173, 179, 191, 197, 233, 239, 251, 257, 263, 269, 281, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 587, 599]

theorem plist34_ok : plist34.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc34 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 86021473 788832 9316) plist34) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover34 (k : Nat) (h1 : 14336912 ≤ k) (h2 : k < 14336912 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 14336912 788832 9316 plist34 (by norm_num) (by norm_num) plist34_ok unc34.2 k h1 h2

def plist35 : List Nat := [23, 41, 53, 59, 71, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 557, 563, 569, 587, 593]

theorem plist35_ok : plist35.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc35 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 86807905 788832 9358) plist35) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover35 (k : Nat) (h1 : 14467984 ≤ k) (h2 : k < 14467984 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 14467984 788832 9358 plist35 (by norm_num) (by norm_num) plist35_ok unc35.2 k h1 h2

def plist36 : List Nat := [5, 11, 17, 23, 29, 71, 83, 89, 101, 107, 113, 131, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 281, 293, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 509, 557, 563, 569, 599, 617, 641, 647, 863]

theorem plist36_ok : plist36.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc36 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 87594337 788832 9400) plist36) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover36 (k : Nat) (h1 : 14599056 ≤ k) (h2 : k < 14599056 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 14599056 788832 9400 plist36 (by norm_num) (by norm_num) plist36_ok unc36.2 k h1 h2

def plist37 : List Nat := [11, 17, 23, 41, 47, 53, 59, 71, 83, 89, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 251, 257, 263, 269, 281, 293, 311, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 563, 587, 617, 641]

theorem plist37_ok : plist37.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc37 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 88380769 788832 9441) plist37) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover37 (k : Nat) (h1 : 14730128 ≤ k) (h2 : k < 14730128 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 14730128 788832 9441 plist37 (by norm_num) (by norm_num) plist37_ok unc37.2 k h1 h2

def plist38 : List Nat := [5, 23, 29, 41, 59, 71, 83, 89, 113, 137, 149, 167, 173, 179, 191, 197, 233, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 587, 593, 599, 641, 647, 683, 743]

theorem plist38_ok : plist38.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc38 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 89167201 788832 9483) plist38) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover38 (k : Nat) (h1 : 14861200 ≤ k) (h2 : k < 14861200 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 14861200 788832 9483 plist38 (by norm_num) (by norm_num) plist38_ok unc38.2 k h1 h2

def plist39 : List Nat := [5, 17, 23, 29, 41, 53, 59, 71, 83, 89, 101, 107, 137, 167, 173, 179, 191, 197, 233, 239, 251, 257, 269, 281, 293, 311, 317, 347, 353, 383, 389, 419, 431, 443, 449, 461, 467, 491, 503, 509, 521, 557, 563, 569, 599, 647, 683]

theorem plist39_ok : plist39.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc39 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 89953633 788832 9524) plist39) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover39 (k : Nat) (h1 : 14992272 ≤ k) (h2 : k < 14992272 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 14992272 788832 9524 plist39 (by norm_num) (by norm_num) plist39_ok unc39.2 k h1 h2

def plist40 : List Nat := [11, 17, 29, 41, 47, 71, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 563, 593, 617, 683]

theorem plist40_ok : plist40.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc40 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 90740065 788832 9566) plist40) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover40 (k : Nat) (h1 : 15123344 ≤ k) (h2 : k < 15123344 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 15123344 788832 9566 plist40 (by norm_num) (by norm_num) plist40_ok unc40.2 k h1 h2

def plist41 : List Nat := [47, 53, 83, 89, 101, 107, 113, 131, 149, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 593, 617, 641, 677, 761, 839]

theorem plist41_ok : plist41.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc41 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 91526497 788832 9607) plist41) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover41 (k : Nat) (h1 : 15254416 ≤ k) (h2 : k < 15254416 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 15254416 788832 9607 plist41 (by norm_num) (by norm_num) plist41_ok unc41.2 k h1 h2

def plist42 : List Nat := [11, 29, 41, 47, 53, 59, 71, 83, 89, 107, 113, 137, 149, 167, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 521, 557, 587, 593, 599, 653]

theorem plist42_ok : plist42.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc42 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 92312929 788832 9647) plist42) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover42 (k : Nat) (h1 : 15385488 ≤ k) (h2 : k < 15385488 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 15385488 788832 9647 plist42 (by norm_num) (by norm_num) plist42_ok unc42.2 k h1 h2

def plist43 : List Nat := [11, 17, 29, 47, 59, 83, 89, 101, 107, 113, 137, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 491, 503, 509, 521, 557, 563, 593, 599, 659, 761, 929]

theorem plist43_ok : plist43.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc43 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 93099361 788832 9688) plist43) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover43 (k : Nat) (h1 : 15516560 ≤ k) (h2 : k < 15516560 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 15516560 788832 9688 plist43 (by norm_num) (by norm_num) plist43_ok unc43.2 k h1 h2

def plist44 : List Nat := [5, 17, 29, 41, 47, 53, 71, 83, 89, 101, 107, 113, 137, 149, 167, 173, 179, 191, 197, 227, 239, 251, 263, 269, 281, 293, 311, 317, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 653, 827]

theorem plist44_ok : plist44.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc44 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 93885793 788832 9729) plist44) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover44 (k : Nat) (h1 : 15647632 ≤ k) (h2 : k < 15647632 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 15647632 788832 9729 plist44 (by norm_num) (by norm_num) plist44_ok unc44.2 k h1 h2

def plist45 : List Nat := [17, 23, 41, 47, 59, 71, 89, 101, 107, 131, 137, 149, 167, 173, 179, 197, 227, 233, 239, 251, 257, 263, 269, 281, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599, 719]

theorem plist45_ok : plist45.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc45 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 94672225 788832 9769) plist45) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover45 (k : Nat) (h1 : 15778704 ≤ k) (h2 : k < 15778704 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 15778704 788832 9769 plist45 (by norm_num) (by norm_num) plist45_ok unc45.2 k h1 h2

def plist46 : List Nat := [11, 17, 29, 41, 53, 59, 71, 89, 101, 107, 113, 131, 137, 167, 173, 179, 191, 197, 227, 233, 239, 257, 263, 269, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 509, 521, 557, 563, 569, 587, 593, 617]

theorem plist46_ok : plist46.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc46 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 95458657 788832 9809) plist46) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover46 (k : Nat) (h1 : 15909776 ≤ k) (h2 : k < 15909776 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 15909776 788832 9809 plist46 (by norm_num) (by norm_num) plist46_ok unc46.2 k h1 h2

def plist47 : List Nat := [17, 23, 41, 47, 83, 89, 101, 107, 113, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 419, 431, 443, 461, 467, 479, 491, 503, 509, 557, 563, 569, 587, 593, 599, 641, 743]

theorem plist47_ok : plist47.all qPr = true := by decide +kernel

set_option maxHeartbeats 0 in
def unc47 : {_u : Unit // isZero (uncovered (mults 6 17) (sieveTo 96245089 788832 9849) plist47) = true} :=
  ⟨(), by decide +kernel⟩

theorem cover47 (k : Nat) (h1 : 16040848 ≤ k) (h2 : k < 16040848 + 2 ^ 17) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime :=
  cover_chunk 16040848 788832 9849 plist47 (by norm_num) (by norm_num) plist47_ok unc47.2 k h1 h2

theorem cover (k : Nat) (h1 : 9880463 < k) (h2 : k ≤ 16171919) :
    ∃ q : ℕ, q.Prime ∧ q % 6 = 5 ∧ (2 * q + (6 * k + 1)).Prime := by
  by_cases c0 : k < 9880464 + 2 ^ 17
  · exact cover0 k (by omega) c0
  by_cases c1 : k < 10011536 + 2 ^ 17
  · exact cover1 k (by omega) c1
  by_cases c2 : k < 10142608 + 2 ^ 17
  · exact cover2 k (by omega) c2
  by_cases c3 : k < 10273680 + 2 ^ 17
  · exact cover3 k (by omega) c3
  by_cases c4 : k < 10404752 + 2 ^ 17
  · exact cover4 k (by omega) c4
  by_cases c5 : k < 10535824 + 2 ^ 17
  · exact cover5 k (by omega) c5
  by_cases c6 : k < 10666896 + 2 ^ 17
  · exact cover6 k (by omega) c6
  by_cases c7 : k < 10797968 + 2 ^ 17
  · exact cover7 k (by omega) c7
  by_cases c8 : k < 10929040 + 2 ^ 17
  · exact cover8 k (by omega) c8
  by_cases c9 : k < 11060112 + 2 ^ 17
  · exact cover9 k (by omega) c9
  by_cases c10 : k < 11191184 + 2 ^ 17
  · exact cover10 k (by omega) c10
  by_cases c11 : k < 11322256 + 2 ^ 17
  · exact cover11 k (by omega) c11
  by_cases c12 : k < 11453328 + 2 ^ 17
  · exact cover12 k (by omega) c12
  by_cases c13 : k < 11584400 + 2 ^ 17
  · exact cover13 k (by omega) c13
  by_cases c14 : k < 11715472 + 2 ^ 17
  · exact cover14 k (by omega) c14
  by_cases c15 : k < 11846544 + 2 ^ 17
  · exact cover15 k (by omega) c15
  by_cases c16 : k < 11977616 + 2 ^ 17
  · exact cover16 k (by omega) c16
  by_cases c17 : k < 12108688 + 2 ^ 17
  · exact cover17 k (by omega) c17
  by_cases c18 : k < 12239760 + 2 ^ 17
  · exact cover18 k (by omega) c18
  by_cases c19 : k < 12370832 + 2 ^ 17
  · exact cover19 k (by omega) c19
  by_cases c20 : k < 12501904 + 2 ^ 17
  · exact cover20 k (by omega) c20
  by_cases c21 : k < 12632976 + 2 ^ 17
  · exact cover21 k (by omega) c21
  by_cases c22 : k < 12764048 + 2 ^ 17
  · exact cover22 k (by omega) c22
  by_cases c23 : k < 12895120 + 2 ^ 17
  · exact cover23 k (by omega) c23
  by_cases c24 : k < 13026192 + 2 ^ 17
  · exact cover24 k (by omega) c24
  by_cases c25 : k < 13157264 + 2 ^ 17
  · exact cover25 k (by omega) c25
  by_cases c26 : k < 13288336 + 2 ^ 17
  · exact cover26 k (by omega) c26
  by_cases c27 : k < 13419408 + 2 ^ 17
  · exact cover27 k (by omega) c27
  by_cases c28 : k < 13550480 + 2 ^ 17
  · exact cover28 k (by omega) c28
  by_cases c29 : k < 13681552 + 2 ^ 17
  · exact cover29 k (by omega) c29
  by_cases c30 : k < 13812624 + 2 ^ 17
  · exact cover30 k (by omega) c30
  by_cases c31 : k < 13943696 + 2 ^ 17
  · exact cover31 k (by omega) c31
  by_cases c32 : k < 14074768 + 2 ^ 17
  · exact cover32 k (by omega) c32
  by_cases c33 : k < 14205840 + 2 ^ 17
  · exact cover33 k (by omega) c33
  by_cases c34 : k < 14336912 + 2 ^ 17
  · exact cover34 k (by omega) c34
  by_cases c35 : k < 14467984 + 2 ^ 17
  · exact cover35 k (by omega) c35
  by_cases c36 : k < 14599056 + 2 ^ 17
  · exact cover36 k (by omega) c36
  by_cases c37 : k < 14730128 + 2 ^ 17
  · exact cover37 k (by omega) c37
  by_cases c38 : k < 14861200 + 2 ^ 17
  · exact cover38 k (by omega) c38
  by_cases c39 : k < 14992272 + 2 ^ 17
  · exact cover39 k (by omega) c39
  by_cases c40 : k < 15123344 + 2 ^ 17
  · exact cover40 k (by omega) c40
  by_cases c41 : k < 15254416 + 2 ^ 17
  · exact cover41 k (by omega) c41
  by_cases c42 : k < 15385488 + 2 ^ 17
  · exact cover42 k (by omega) c42
  by_cases c43 : k < 15516560 + 2 ^ 17
  · exact cover43 k (by omega) c43
  by_cases c44 : k < 15647632 + 2 ^ 17
  · exact cover44 k (by omega) c44
  by_cases c45 : k < 15778704 + 2 ^ 17
  · exact cover45 k (by omega) c45
  by_cases c46 : k < 15909776 + 2 ^ 17
  · exact cover46 k (by omega) c46
  exact cover47 k (by omega) (by omega)

end OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k h1 h2 _ _
  exact OMA.P_mse_4977548_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.cover k h1 h2

