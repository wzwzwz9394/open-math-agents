import OMAReductions.R_arxiv_1801_04770_R1_H2_R1_H3_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_arxiv_1801_04770_R1_H2_R1_H3_R1_H1_R1

open Polynomial Chebyshev

def H1 : Prop :=
  ∀ a b n x : ℕ, a ≤ 300 → 2 < a → 3*a < b → 6 < n →
    (Even n ∨ IsSquare (a*b)) → ¬ a.Coprime b →
    (Odd n ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ Odd ((a^n-2).factorization q) ∧
      Odd ((b^n-2).factorization q)) →
    (a+b)%2=0 → (Odd n → Odd a → a%8=b%8) →
    (∀ p s : ℕ, p.Prime → 0 < s → p^s ∣ a → p^s ∣ b →
      ((p^s)^2)^n < (if p=2 then 16 else 2)*(a^n+b^n) ∧
      ((if p=2 then (2:ℤ)^(s*n-1) else (p:ℤ)^(s*n))-3)^2*(a:ℤ)^n < (b:ℤ)^n) →
    ((a:ℤ)^n-2)*((b:ℤ)^n-2) ≠ (x:ℤ)^2

def H2 : Prop :=
  ∀ a b n x : ℕ, 300 < a → 2 < a → 3*a < b → 6 < n →
    (Even n ∨ IsSquare (a*b)) → ¬ a.Coprime b →
    (Odd n ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ Odd ((a^n-2).factorization q) ∧
      Odd ((b^n-2).factorization q)) →
    (a+b)%2=0 → (Odd n → Odd a → a%8=b%8) →
    (∀ p s : ℕ, p.Prime → 0 < s → p^s ∣ a → p^s ∣ b →
      ((p^s)^2)^n < (if p=2 then 16 else 2)*(a^n+b^n) ∧
      ((if p=2 then (2:ℤ)^(s*n-1) else (p:ℤ)^(s*n))-3)^2*(a:ℤ)^n < (b:ℤ)^n) →
    ((a:ℤ)^n-2)*((b:ℤ)^n-2) ≠ (x:ℤ)^2

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 a b n x
  by_cases h : a ≤ 300
  · exact h1 a b n x h
  · exact h2 a b n x (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1801_04770_R1_H2_R1_H3_R1_H1_R1
