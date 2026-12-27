import OMAReductions.R_oeis_a205727_R2

-- Credit: @maymeridian

namespace OddPrimeSums

/-- Positions d*k for k < 2^r, omitting shifts beyond the required interval. -/
def multiples (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 =>
    let y := multiples d r
    let s := d * 2^r
    if s < 100000 then y ||| (y <<< s) else y

/-- Cross off 0, 1, 2, and multiples starting at 2*d for 2 ≤ d ≤ r+1. -/
def crossed : ℕ → ℕ
  | 0 => 7
  | r + 1 => crossed r ||| (multiples (r+2) 17 <<< (2*(r+2)))

def primes : ℕ := ((2^100000 - 1) ^^^ crossed 315) % 2^100000

/-- Shift the prime positions by each surviving first addend up to r. -/
def sums : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    let y := sums r
    if primes.testBit (r+1) then y ||| (primes <<< (r+1)) else y

def required : ℕ := (multiples 2 16 <<< 6) % 2^100000

theorem multipleBit (d r k : ℕ) (hk : k < 2^r) (h : d*k < 100000) :
    (multiples d r).testBit (d*k) = true := by
  induction r generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    rw [this, mul_zero, multiples]
    rfl
  | succ r ih =>
    rw [multiples]
    by_cases hshift : d * 2^r < 100000
    · rw [if_pos hshift, Nat.testBit_or, Bool.or_eq_true]
      by_cases hlow : k < 2^r
      · exact Or.inl (ih k hlow h)
      right
      have hle := Nat.mul_le_mul_left d (le_of_not_gt hlow)
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ← Nat.mul_sub]
      rw [pow_succ] at hk
      exact ⟨hle, ih _ (by omega) (by rw [Nat.mul_sub]; omega)⟩
    · rw [if_neg hshift]
      apply ih k _ h
      by_contra! hle
      exact hshift ((Nat.mul_le_mul_left d hle).trans_lt h)

theorem crossedMono (r b i : ℕ) (h : r ≤ b) (hbit : (crossed r).testBit i = true) :
    (crossed b).testBit i = true := by
  induction b, h using Nat.le_induction with
  | base => exact hbit
  | succ b _ ih =>
    rw [crossed, Nat.testBit_or, Bool.or_eq_true]
    exact Or.inl ih

theorem compositeBit (d k : ℕ) (hd : 2 ≤ d) (hb : d ≤ 316)
    (hk : 2 ≤ k) (hn : d * k < 100000) :
    (crossed 315).testBit (d*k) = true := by
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, d = a+2 := ⟨d-2, by omega⟩
  apply crossedMono (a+1) _ _ (by omega)
  rw [crossed, Nat.testBit_or, Bool.or_eq_true]
  right
  have hle := Nat.mul_le_mul_left (a+2) hk
  have hkn := Nat.le_mul_of_pos_left k (by omega : 0 < a + 2)
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, mul_comm 2, ← Nat.mul_sub]
  exact ⟨hle, multipleBit _ 17 _ (by norm_num; omega) (by rw [Nat.mul_sub]; omega)⟩

theorem clearBit (x b i : ℕ)
    (hi : (((2^b - 1) ^^^ x) % 2^b).testBit i = true) :
    i < b ∧ x.testBit i ≠ true := by
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨hb, hi⟩ := hi
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hb] at hi
  refine ⟨hb, ?_⟩
  intro h
  rw [h] at hi
  contradiction

theorem primeBit (i : ℕ) (hi : primes.testBit i = true) : i.Prime ∧ Odd i := by
  obtain ⟨hb, hclear⟩ := clearBit (crossed 315) 100000 i hi
  have h3 : 3 ≤ i := by
    by_contra! h
    apply hclear
    apply crossedMono 0 _ _ (Nat.zero_le _)
    rw [crossed, show 7 = 2^3 - (1:ℕ) by rfl, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true h
  have hp : i.Prime := by
    by_contra hnp
    have hd := (Nat.minFac_prime (by omega : i ≠ 1)).two_le
    have hq := Nat.minFac_le_div (by omega : 0 < i) hnp
    have he := Nat.mul_div_cancel' (Nat.minFac_dvd i)
    have hs : i.minFac ≤ 316 := by
      by_contra! hl
      have := Nat.mul_le_mul (show 317 ≤ i.minFac by omega) (show 317 ≤ i / i.minFac by omega)
      omega
    have hbit := compositeBit i.minFac (i / i.minFac) hd hs (hd.trans hq) (by rwa [he])
    rw [he] at hbit
    exact hclear hbit
  exact ⟨hp, hp.odd_of_ne_two (by omega)⟩

theorem sumBit (r i : ℕ) (h : (sums r).testBit i = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Odd p ∧ Odd q ∧ i = p+q := by
  induction r with
  | zero => simp [sums] at h
  | succ r ih =>
    rw [sums] at h
    by_cases hp : primes.testBit (r+1) = true
    · rw [if_pos hp, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact ih h
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨ha, hb⟩ := primeBit _ hp
      obtain ⟨hc, hd⟩ := primeBit _ h.2
      exact ⟨r+1, i-(r+1), ha, hc, hb, hd, Nat.add_sub_of_le h.1 |>.symm⟩
    · rw [if_neg hp] at h
      exact ih h

theorem truncateBit (x b i : ℕ) (hb : i < b) (hx : x.testBit i = true) :
    (x % 2^b).testBit i = true := by
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hb, hx⟩

theorem needs (j : ℕ) (hj : 2 < j) (hb : 2*j < 100000) :
    required.testBit (2*j) = true := by
  have h := multipleBit 2 16 (j-3) (by norm_num; omega) (by omega)
  have hs : (multiples 2 16 <<< 6).testBit (2*j) = true := by
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      show 2*j - 6 = 2*(j-3) by omega]
    exact ⟨by omega, h⟩
  exact truncateBit _ _ _ hb hs

theorem transfer (x y i : ℕ) (h : x &&& y = x) (hx : x.testBit i = true) :
    y.testBit i = true := by
  have he := congrArg (fun z : ℕ => z.testBit i) h
  change (x &&& y).testBit i = x.testBit i at he
  rw [Nat.testBit_and, hx, Bool.true_and] at he
  exact he

theorem cover : required &&& sums 293 = required := by
  decide +kernel

end OddPrimeSums

theorem OMA.solution : OMA.R_oeis_a205727_R2.H3 := by
  intro j hj hb
  have h := OddPrimeSums.transfer _ _ _ OddPrimeSums.cover (OddPrimeSums.needs j hj hb)
  obtain ⟨p, q, hp, hq, hpo, hqo, he⟩ := OddPrimeSums.sumBit 293 (2*j) h
  let k := max p q - j
  refine ⟨k, by unfold k; omega, p, q, hp, hq, hpo, hqo, ?_⟩
  have hsum : j^2 = p*q + k^2 := by
    rcases le_total p q with h | h
    · rw [show j = p + k by unfold k; omega, show q = p + 2*k by unfold k; omega]
      ring
    · rw [show j = q + k by unfold k; omega, show p = q + 2*k by unfold k; omega]
      ring
  rw [hsum, Nat.add_sub_cancel]
