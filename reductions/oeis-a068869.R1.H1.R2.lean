import OMAReductions.R_oeis_a068869_R1

-- Reduction oeis-a068869.R1.H1.R2 of step oeis-a068869.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a068869_R1_H1_R2

/-- Wilson's quotient at a prime successor gives an exact two-stage square test. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → (n+1).Prime →
  let p := n+1
  let W := (n.factorial+1)/p
  IsSquare (n.factorial+n^2) ↔ W % p = 2 ∧ IsSquare ((W+p-2)/p)

/-- Only prime successors with Wilson residue 2 survive the first test. -/
def H2 : Prop := ∀ n : ℕ, 6 ≤ n → Even n → (n+1).Prime →
  let p := n+1
  let W := (n.factorial+1)/p
  W % p = 2 → ¬ IsSquare ((W+p-2)/p)

/-- A square produces consecutive factors with a bounded prime support and large upper member. -/
def H3 : Prop := ∀ n : ℕ, 10 ≤ n → Even n → IsSquare (n.factorial+n^2) →
  ∃ a : ℕ, 0<a ∧ n.factorial=4*n^2*a*(a+1) ∧
    UniqueFactorizationMonoid.radical (a*(a+1)) ∣ primorial n ∧
    ∀ C K : ℕ, 2 * max C (4^(4*K+4)) ≤ n →
      C * UniqueFactorizationMonoid.radical (a*(a+1))^K < a+1

/-- Exclude the remaining consecutive-factor pairs at composite successors. -/
def H4 : Prop := ∀ n : ℕ, 10 ≤ n → Even n → ¬ (n+1).Prime → ∀ a : ℕ, 0<a →
  UniqueFactorizationMonoid.radical (a*(a+1)) ∣ primorial n →
  (∀ C K : ℕ, 2 * max C (4^(4*K+4)) ≤ n →
    C * UniqueFactorizationMonoid.radical (a*(a+1))^K < a+1) →
  n.factorial ≠ 4*n^2*a*(a+1)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a068869_R1.H1 := by
  intro test primeCase factors compositeCase n hn he hs
  by_cases hp : (n+1).Prime
  · obtain ⟨hr,hq⟩ := (test n hn hp).mp hs
    exact primeCase n hn he hp hr hq
  · by_cases h10 : 10 ≤ n
    · obtain ⟨a,ha,heq,hd,hbig⟩ := factors n h10 he hs
      exact compositeCase n h10 he hp a ha hd hbig heq
    · obtain ⟨k,hk⟩ := he
      have hsmall : n=6 ∨ n=8 := by omega
      rcases hsmall with rfl|rfl
      · exact hp (by decide)
      · obtain ⟨y,hy⟩ := hs
        norm_num [Nat.factorial] at hy
        rcases le_or_gt y 200 with h|h
        · have := Nat.mul_le_mul h h
          omega
        · have := Nat.mul_le_mul (show 201 ≤ y by omega) (show 201 ≤ y by omega)
          omega

end OMA.R_oeis_a068869_R1_H1_R2
