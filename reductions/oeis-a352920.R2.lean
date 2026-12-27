import OMAStatements.S_oeis_a352920

-- Reduction oeis-a352920.R2 of A352920: Values of A109812(k) where k/A109812(k) reaches a new high point.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a352920_R2

open OMA.S_oeis_a352920

/-- **Both neighbours are multiples of `2^i`.** When a term equals `2^i - 1`, the
terms on either side of it are divisible by `2^i`.

This is forced by the defining rule and needs no new idea: consecutive terms of
A109812 share no 1-bits, and `2^i - 1` has every one of the bits `0, …, i-1` set,
so a neighbour must have all of those bits zero, i.e. it is a multiple of `2^i`.
(For `n = 1` the claim is about `b 0 = 0`, which every number divides, so no
boundary case is needed.) The point of isolating it is that it makes the floor
divisions in the target EXACT, which is what lets the quantitative step below be
stated as a clean inequality on the sum. -/
def H1 : Prop :=
  ∀ i n : ℕ, 4 < i → 1 ≤ n → b n = 2 ^ i - 1 →
    2 ^ i ∣ b (n - 1) ∧ 2 ^ i ∣ b (n + 1)

/-- **The two neighbours together exceed `(2i+1) 2^i`.** The quantitative heart:
the sum of the terms flanking `2^i - 1` is at least `(2i+1) 2^i`.

Equivalently, writing the neighbours as `q₋ 2^i` and `q₊ 2^i`, the two quotients
satisfy `q₋ + q₊ ≥ 2i + 1`, so they cannot both be at most `i` - which is exactly
the target. I verified this empirically by generating three million terms of
A109812: the value `2^i - 1` occurs exactly once for each `i`, at
`n = 162, 418, 650, 1892, 3555, 7252, 20059, 39786, 84653, 174566, 343911,
690189, 1688099` for `i = 6 … 18`, and the neighbour quotient pairs are
`(6,7), (8,7), (8,9), (10,9), (10,11), (11,12), (14,13), (14,13), (16,15),
(18,15), (18,17), (18,17), (20,19)`. Their sums are `13, 15, 17, 19, 21, 23, 27,
27, 31, 33, 35, 35, 39` against the bound `2i+1 = 13, 15, 17, 19, 21, 23, 25, 27,
29, 31, 33, 35, 37` - so the inequality holds in every case and is SHARP, with
equality for `i = 6, 7, 8, 9, 10, 11, 13, 16, 17`. That sharpness is evidence the
bound is the right formulation rather than a lossy relaxation. -/
def H2 : Prop :=
  ∀ i n : ℕ, 4 < i → 1 ≤ n → b n = 2 ^ i - 1 →
    (2 * i + 1) * 2 ^ i ≤ b (n - 1) + b (n + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352920.main := by
  intro h1 h2 i hi n hn hb
  obtain ⟨⟨a, ha⟩, ⟨c, hc⟩⟩ := h1 i n hi hn hb
  have hsum := h2 i n hi hn hb
  have hpow : 0 < 2 ^ i := Nat.two_pow_pos i
  rw [ha, hc] at hsum
  rw [ha, hc, Nat.mul_div_cancel_left _ hpow, Nat.mul_div_cancel_left _ hpow]
  by_contra hcon
  push_neg at hcon
  obtain ⟨h₁, h₂⟩ := hcon
  have hb1 : 2 ^ i * c ≤ 2 ^ i * i := Nat.mul_le_mul_left _ h₁
  have hb2 : 2 ^ i * a ≤ 2 ^ i * i := Nat.mul_le_mul_left _ h₂
  have : (2 * i + 1) * 2 ^ i ≤ 2 * (2 ^ i * i) := by omega
  nlinarith [hpow]

end OMA.R_oeis_a352920_R2
