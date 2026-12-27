import OMAReductions.R_oeis_a177356_R1_H2_R2_H1_R2

-- Reduction oeis-a177356.R1.H2.R2.H1.R2.H1.R1 of step oeis-a177356.R1.H2.R2.H1.R2.H1
-- Credit: @Schnuffel356

namespace OMA.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1

open OMA.S_oeis_a177356

-- A wrap-free block on the square-root scale.
def H1 : Prop :=
  ∀ (b p s : ℕ), 3 ≤ b → b ≤ 256 → 257 ≤ b^(p+1) →
    0 < s → s ≤ b^(p+1) → b ∣ s →
    ∃ t L : ℕ, t > 0 ∧ (t+L+b^(p+1))^2 ≤ (t+b^(p+1))*(b^L)^2 ∧
      ∀ i < L, b * rumorSeq b (b^(p+1)) s (t+i) < t+i+1+b^(p+1)

-- Only sparse seeds are needed. Find a multiple just below a scaled orbit value.
def H2 : Prop :=
  ∀ (b m x : ℕ), 3 ≤ b → b ≤ 256 → 257 ≤ m → 2 ≤ x →
    x^2 < m → Nat.gcd b m ∣ x →
    ∃ j q : ℕ, 0 < q ∧ (j+1+m)*q ≤ b * rumorSeq b m x j ∧
      b * rumorSeq b m x j < (j+1+m)*q + x

lemma shift (b n s t i : ℕ) :
    rumorSeq b n s (t+i) = rumorSeq b (t+n) (rumorSeq b n s t) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← Nat.add_assoc, rumorSeq, ih, rumorSeq, show t+i+1+n = i+1+(t+n) by omega]

lemma factor (b n s t : ℕ) (ht : 0 < t) :
    Nat.gcd b (t+n) ∣ rumorSeq b n s t := by
  cases t with
  | zero => omega
  | succ t =>
    rw [rumorSeq]
    exact (Nat.dvd_mod_iff (Nat.gcd_dvd_right _ _)).mpr
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)

lemma descend (h : H2) (b : ℕ) (hb : 3 ≤ b) (hu : b ≤ 256)
    (x m : ℕ) (hm : 257 ≤ m) (hx : x^2 < m) (hd : Nat.gcd b m ∣ x) :
    ∃ k, rumorSeq b m x k ≤ 1 := by
  induction x using Nat.strong_induction_on generalizing m with
  | h x ih =>
    by_cases small : x ≤ 1
    · exact ⟨0, by simpa [rumorSeq] using small⟩
    obtain ⟨j,q,_,lo,hi⟩ := h b m x hb hu hm (by omega) hx hd
    have lt : rumorSeq b m x (j+1) < x := by
      rw [rumorSeq]
      have hq := (Nat.le_div_iff_mul_le (by omega : 0 < j+1+m)).mpr
        (show q*(j+1+m) ≤ b * rumorSeq b m x j by rwa [Nat.mul_comm])
      have hmul := Nat.mul_le_mul_left (j+1+m) hq
      have := Nat.mod_add_div (b * rumorSeq b m x j) (j+1+m)
      omega
    obtain ⟨k,hk⟩ := ih _ lt (j+1+m) (by omega)
      (lt_of_le_of_lt (Nat.pow_le_pow_left lt.le 2) (by omega)) (factor _ _ _ _ (by omega))
    exact ⟨j+1+k, by rwa [shift]⟩

lemma digits (b n s k : ℕ) (hb : 3 ≤ b) (hs : s ≤ n) :
    ∃ d : ℕ → ℕ, (∀ i < k, d i < b) ∧
      s*b^k = (∑ i ∈ Finset.range k, (n+i+1)*d i*b^(k-1-i)) + rumorSeq b n s k := by
  let d := fun i => b * rumorSeq b n s i / (i+1+n)
  refine ⟨d, ?_, ?_⟩
  · intro i _
    have bound : rumorSeq b n s i < i+1+n := by
      cases i with
      | zero => simp [rumorSeq]; omega
      | succ i =>
        rw [rumorSeq]
        exact lt_trans (Nat.mod_lt _ (by omega)) (by omega)
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < i+1+n)).mpr
      (Nat.mul_lt_mul_of_pos_left bound (by omega))
  · induction k with
    | zero => simp [rumorSeq]
    | succ k ih =>
      rw [pow_succ, ← Nat.mul_assoc, ih, Nat.add_mul, Finset.sum_mul, Finset.sum_range_succ]
      have sums : (∑ i ∈ Finset.range k, (n+i+1)*d i*b^(k-1-i)*b) =
          ∑ i ∈ Finset.range k, (n+i+1)*d i*b^(k+1-1-i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have := Finset.mem_range.mp hi
        rw [Nat.mul_assoc, ← pow_succ, show k-1-i+1 = k+1-1-i by omega]
      rw [sums, Nat.add_assoc, show k+1-1-k = 0 by omega, pow_zero, mul_one,
        show n+k+1 = k+1+n by omega, rumorSeq, Nat.mul_comm (rumorSeq b n s k) b]
      exact congrArg (_ + ·) (Nat.div_add_mod (b * rumorSeq b n s k) (k+1+n)).symm

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1_H2_R2_H1_R2.H1 := by
  intro h₁ h₂ b p s hb hu hn hs hsn hd
  obtain ⟨t,L,ht,scale,block⟩ := h₁ b p s hb hu hn hs hsn hd
  let n := b^(p+1)
  have grow (i : ℕ) (hi : i ≤ L) :
      rumorSeq b n s (t+i) = rumorSeq b n s t * b^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← Nat.add_assoc, rumorSeq, Nat.mod_eq_of_lt (block i hi), ih (by omega),
        pow_succ, Nat.mul_comm b (rumorSeq b n s t * b^i), Nat.mul_assoc]
  have bd : rumorSeq b n s (t+L) < t+L+n := by
    cases he : t+L with
    | zero => omega
    | succ j => rw [rumorSeq]; exact Nat.mod_lt _ (by omega)
  rw [grow L le_rfl] at bd
  have sq := Nat.pow_lt_pow_left bd (by decide : 2 ≠ 0)
  rw [mul_pow] at sq
  have small : (rumorSeq b n s t)^2 < t+n := by
    exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le sq scale)

  obtain ⟨k,hk⟩ := descend h₂ b hb hu _ (t+n) (by unfold n; omega) small (factor _ _ _ _ ht)
  obtain ⟨d,hdi,eq⟩ := digits b n s (t+k) hb hsn
  exact ⟨t+k,rumorSeq b n s (t+k),d,by rwa [shift],hdi,eq⟩

end OMA.R_oeis_a177356_R1_H2_R2_H1_R2_H1_R1
