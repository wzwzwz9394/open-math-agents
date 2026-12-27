import OMAReductions.R_Erdos51_erdos_51_R2_H2_R1

-- Credit: @damred
-- An integral Bernoulli bound gives one factor of two for
-- every full block of p copies of p / (p - 1).
open Finset

private lemma first_two_terms (b n : ℕ) :
    (b + n) * b^n ≤ b * (b + 1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (b + (n+1)) * b^(n+1) = ((b+n) * b^n) * b + b * b^n := by ring
      _ ≤ (b * (b+1)^n) * b + b * (b+1)^n :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      _ = b * (b+1)^(n+1) := by ring

private lemma block_bound (p B : ℕ) (hp : p.Prime) :
    2^(B/p) * (p-1)^B ≤ p^B := by
  have hp2 := hp.two_le
  have step : 2 * (p-1)^p ≤ p^p := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p-1 by omega)
    rw [← mul_assoc]
    have h := first_two_terms (p-1) p
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact (Nat.mul_le_mul_right _ (show (p-1)*2 ≤ p-1+p by omega)).trans h
  have he : B = p * (B/p) + B%p := (Nat.div_add_mod B p).symm
  calc
    _ = (2 * (p-1)^p)^(B/p) * (p-1)^(B%p) := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, ← he]
    _ ≤ (p^p)^(B/p) * p^(B%p) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left step _) (Nat.pow_le_pow_left (by omega) _)
    _ = _ := by rw [← pow_mul, ← pow_add, ← he]

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R2_H2_R1.H1 := by
  intro k S hp hsum
  let B := S.card + 1
  apply (Nat.pow_le_pow_iff_left (show B ≠ 0 by unfold B; omega)).mp
  calc
    _ = 2^(k*B) * ∏ p ∈ S, (p-1)^B := by
      rw [mul_pow, ← pow_mul, prod_pow]
    _ ≤ 2^(∑ p ∈ S, B/p) * ∏ p ∈ S, (p-1)^B :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hsum)
    _ = ∏ p ∈ S, (2^(B/p) * (p-1)^B) := by rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ S, p^B := Finset.prod_le_prod' fun p h => block_bound p B (hp p h)
    _ = (∏ p ∈ S, p)^B := prod_pow S B (fun p => p)
