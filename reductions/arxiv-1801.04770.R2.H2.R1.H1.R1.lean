import OMAReductions.R_arxiv_1801_04770_R2_H2_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_arxiv_1801_04770_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ d e a b u v : ℕ, d ≤ 300 → Squarefree d → (e = 9 ∨ e = 15 ∨ e = 25) →
    2 < a → 2 < b → d % 2 = 1 →
    a % 8 = (d+2) % 8 → b % 8 = (d+2) % 8 →
    a.Coprime u → b.Coprime v →
    d*u^2 + 2 = a^e → d*v^2 + 2 = b^e → a = b

def H2 : Prop :=
  ∀ d e a b u v : ℕ, 300 < d → Squarefree d → (e = 9 ∨ e = 15 ∨ e = 25) →
    2 < a → 2 < b → d % 2 = 1 →
    a % 8 = (d+2) % 8 → b % 8 = (d+2) % 8 →
    a.Coprime u → b.Coprime v →
    d*u^2 + 2 = a^e → d*v^2 + 2 = b^e → a = b

theorem main : H1 → H2 → OMA.R_arxiv_1801_04770_R2_H2_R1.H1 := by
  intro h1 h2 d e a b u v
  by_cases h : d ≤ 300
  · exact h1 d e a b u v h
  · exact h2 d e a b u v (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1801_04770_R2_H2_R1_H1_R1
