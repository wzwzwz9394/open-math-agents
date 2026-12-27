import OMAReductions.R_oeis_a357506_R1_H1_R1

/-!
Alternating Apéry sum, step oeis-a357506.R1.H1.R1.H1, by @manolosake.
The formula is recorded by Peter Bala in https://oeis.org/A005258.
We prove a version with an extra independent shift a. Expand one factor by
Vandermonde, then evaluate the inner sum as a forward difference of a
binomial polynomial. The Apéry identity is the diagonal a = n.
-/

open Finset OMA.S_oeis_a357506

private theorem expand_factor (n k : ℕ) :
    ((n+k).choose k : ℤ) =
      ∑ i ∈ range (n+1), (n.choose i : ℤ) * (k.choose i : ℤ) := by
  rw [← Nat.choose_symm_add, Nat.add_comm n k, Nat.add_choose_eq,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
  refine sum_congr rfl (fun i hi => ?_)
  dsimp
  rw [Nat.choose_symm (mem_range_succ_iff.mp hi), mul_comm]

private theorem shifted_difference (a n i : ℕ) (hi : i ≤ n) :
    (∑ k ∈ range (n+1), (-1 : ℤ)^(n+k) * (n.choose k : ℤ) *
      (k.choose i : ℤ) * ((a+k).choose n : ℤ)) =
      (n.choose i : ℤ) * ((a+i).choose i : ℤ) := by
  have hd := congrFun (fwdDiff_iter_choose i (n-i)) (a+i)
  rw [fwdDiff_iter_eq_sum_shift, Nat.sub_add_cancel hi] at hd
  simp only [smul_eq_mul, mul_one] at hd
  rw [show n+1 = i+(n-i+1) by omega, sum_range_add]
  have hz : (∑ k ∈ range i, (-1 : ℤ)^(n+k) * (n.choose k : ℤ) *
      (k.choose i : ℤ) * ((a+k).choose n : ℤ)) = 0 := by
    apply sum_eq_zero
    intro k hk
    simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]
  rw [hz, zero_add, ← hd, mul_sum]
  refine sum_congr rfl (fun j hj => ?_)
  have hj' := mem_range.mp hj
  have sign : (-1 : ℤ)^(n+(i+j)) = (-1 : ℤ)^(n-i-j) := by
    rw [neg_one_pow_eq_pow_mod_two (n+(i+j)), neg_one_pow_eq_pow_mod_two (n-i-j),
      show (n+(i+j))%2 = (n-i-j)%2 by omega]
  have factor : (n.choose (i+j) : ℤ) * ((i+j).choose i : ℤ) =
      (n.choose i : ℤ) * ((n-i).choose j : ℤ) := by
    exact_mod_cast (show n.choose (i+j) * (i+j).choose i = n.choose i * (n-i).choose j by
      rw [Nat.choose_mul (show i ≤ i+j by omega), Nat.add_sub_cancel_left])
  rw [sign, mul_assoc ((-1 : ℤ)^(n-i-j)) _ _, factor, Nat.add_assoc a i j]
  ring

private theorem shifted_apery (n a : ℕ) :
    (∑ i ∈ range (n+1), (n.choose i : ℤ)^2 * ((a+i).choose i : ℤ)) =
    ∑ k ∈ range (n+1), (-1 : ℤ)^(n+k) * (n.choose k : ℤ) *
      ((n+k).choose k : ℤ) * ((a+k).choose n : ℤ) := by
  calc
    _ = ∑ i ∈ range (n+1), ∑ k ∈ range (n+1),
          (n.choose i : ℤ) * ((-1 : ℤ)^(n+k) * (n.choose k : ℤ) *
            (k.choose i : ℤ) * ((a+k).choose n : ℤ)) := by
      refine sum_congr rfl (fun i hi => ?_)
      rw [← mul_sum, shifted_difference a n i (mem_range_succ_iff.mp hi)]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun k _ => ?_)
      rw [expand_factor n k, mul_sum, sum_mul]
      refine sum_congr rfl (fun i _ => ?_)
      ring

theorem OMA.solution : OMA.R_oeis_a357506_R1_H1_R1.H1 := by
  intro n
  unfold aperyB
  push_cast
  rw [shifted_apery n n]
  refine sum_congr rfl (fun k _ => ?_)
  rw [Nat.choose_symm_add (a := n) (b := k)]
  ring
