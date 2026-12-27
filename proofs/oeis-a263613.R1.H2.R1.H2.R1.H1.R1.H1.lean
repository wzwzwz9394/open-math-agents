import OMAReductions.R_oeis_a263613_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a263613.R1.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a263613.R1.H2.R1.H2.R1.H1.R1
-- Credit: @huurou
-- H1 := ∀ r n m : ℕ, r ≤ 300 → (Nat.digits 4 r).length = n → IsBase4Palindrome r →     21 < n → 5 ≤ m → 3*m < n → n ≤ 4*m+2 →     r%4^(m+1)+1 = 3*4^m →     (∀ a ∈ (Nat.digits 4 r).take (2*m), 2 ≤ a) →     r%4^(2*m+1) = r%4^(2*m)+4^(2*m)*2 →     r^3%4^(2*m+1) = r^3%4^(2*m)+4^(2*m) →     Nat.ofDigits 4 (Nat.digitsAppend 4 n (r^3%4^n)).reverse ≠ r^3/(4^n)^2

theorem OMA.solution : OMA.R_oeis_a263613_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro r n m hr hlen _ hn
  have hshort : (Nat.digits 4 r).length ≤ 5 :=
    (Nat.digits_length_le_iff (by decide : 1 < 4) r).2
      (Nat.lt_of_le_of_lt hr (by decide : 300 < 4 ^ 5))
  omega
