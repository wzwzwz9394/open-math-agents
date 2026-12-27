import OMAStatements.S_oeis_a075786

/-!
# A carry-free obstruction

The first five digits of 1001^5 match the reversed last five,
but the middle six are 100100.

For m = 10^d + 1, suppose every binomial coefficient fits in d
decimal positions. H1 asks for the block description from the
binomial expansion, indexed from the units. Take the last
multi-digit coefficient. Its nonzero upper digit reflects strictly
above the units in the block symmetric to the next coefficient,
where every such digit must be zero.

H2 concerns the complementary bases and powers with carries.

Credit: @TheBeems
-/

namespace OMA.R_oeis_a075786_R2
open OMA.S_oeis_a075786

private lemma lastLarge (p : ℕ) (hp : 5 ≤ p) :
    ∃ i : ℕ, i < p ∧ 10 ≤ p.choose i ∧ p.choose (p - i - 1) < 10 := by
  by_cases h : 10 ≤ p
  · refine ⟨p - 1, by omega, ?_, ?_⟩
    · rw [Nat.choose_symm (show 1 ≤ p by omega), Nat.choose_one_right]
      exact h
    · rw [show p - (p - 1) - 1 = 0 by omega, Nat.choose_zero_right]
      decide
  · refine ⟨p - 2, by omega, ?_, ?_⟩
    · have lt : p < 10 := by omega
      interval_cases p <;> decide
    · rw [show p - (p - 2) - 1 = 1 by omega, Nat.choose_one_right]
      omega

def H1 : Prop :=
  ∀ p d : ℕ, 5 ≤ p → 0 < d → (∀ i ≤ p, p.choose i < 10 ^ d) →
    let l := Nat.digits 10 ((10 ^ d + 1) ^ p)
    l.length = p*d + 1 ∧
      ∀ i < p, (10 ≤ p.choose i ↔
        ∃ j : ℕ, 0 < j ∧ j < d ∧ l.getD (i*d+j) 0 ≠ 0)

def H2 : Prop :=
  ∀ m p : ℕ, 2 ≤ m → p.Prime → 3 < p →
    (¬ ∃ d : ℕ, 0 < d ∧ m = 10 ^ d + 1 ∧ ∀ i ≤ p, p.choose i < 10 ^ d) →
    ¬ IsPalindrome (m ^ p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075786.main := by
  intro h1 h2 m p hm hp h3
  by_cases h : ∃ d : ℕ, 0 < d ∧ m = 10 ^ d + 1 ∧ ∀ i ≤ p, p.choose i < 10 ^ d
  · obtain ⟨d, hd, rfl, fit⟩ := h
    have hp5 : 5 ≤ p := by
      have h4 : p ≠ 4 := by
        intro he
        rw [he] at hp
        exact (by decide : ¬ Nat.Prime 4) hp
      omega
    intro pal
    let l := Nat.digits 10 ((10 ^ d + 1) ^ p)
    change l.reverse = l at pal
    obtain ⟨hlen, block⟩ := h1 p d hp5 hd fit
    change l.length = p*d + 1 at hlen
    obtain ⟨i, hi, big, small⟩ := lastLarge p hp5
    obtain ⟨j, hj, hjd, nz⟩ := (block i hi).mp big
    have split : p = i + 1 + (p - i - 1) := by omega
    have mul : p*d = i*d + d + (p-i-1)*d := by
      calc
        _ = (i + 1 + (p-i-1))*d := congrArg (fun n => n*d) split
        _ = _ := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have idx : i*d+j < l.length := by omega
    have mir : l.length - 1 - (i*d+j) = (p-i-1)*d+(d-j) := by omega
    have eq : l.getD (i*d+j) 0 = l.getD ((p-i-1)*d+(d-j)) 0 := by
      calc
        _ = l.reverse.getD (i*d+j) 0 := by rw [pal]
        _ = _ := by rw [List.getD_reverse (i*d+j) idx, mir]
    apply (not_le.mpr small)
    apply (block (p-i-1) (by omega)).mpr
    refine ⟨d-j, by omega, by omega, ?_⟩
    exact fun he => nz (eq.trans he)
  · exact h2 m p hm hp h3 h

end OMA.R_oeis_a075786_R2
