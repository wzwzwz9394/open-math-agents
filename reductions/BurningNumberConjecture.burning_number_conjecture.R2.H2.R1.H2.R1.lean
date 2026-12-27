import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1

namespace OMA.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1_H2_R1

open BurningNumberConjecture

def H1 : Prop := ∀ {V : Type} [Fintype V] (T : SimpleGraph V), T.IsTree →
    (4 ≤ Fintype.card V ∧ ∃ c : V, ∀ v : V, v ≠ c → T.Adj c v) →
    (¬ ∃ f : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), (i : ℕ) + 1 = j → T.Adj (f i) (f j)) →
    ∀ o : V, let k := ⌈Real.sqrt (Fintype.card V)⌉₊
    ∃ (time : Fin k ≃ Fin k) (stage : V → Fin k) (pivot : Fin k → V),
      ∀ i : Fin k,
        (∀ y, i ≤ stage y → T.dist o y ≤ T.dist o (pivot i)) ∧
        ((∃ y, i ≤ stage y) → stage (pivot i) = i) ∧
        (∀ y, i ≤ stage y →
          (stage y = i ↔ T.dist (pivot i) y ≤ 2*(k-1-(time i : ℕ))))

def H2 : Prop := ∀ {V : Type} [Fintype V] (T : SimpleGraph V), T.IsTree →
    ¬ (4 ≤ Fintype.card V ∧ ∃ c : V, ∀ v : V, v ≠ c → T.Adj c v) →
    (¬ ∃ f : Fin (Fintype.card V) ≃ V,
      ∀ i j : Fin (Fintype.card V), (i : ℕ) + 1 = j → T.Adj (f i) (f j)) →
    ∀ o : V, let k := ⌈Real.sqrt (Fintype.card V)⌉₊
    ∃ (time : Fin k ≃ Fin k) (stage : V → Fin k) (pivot : Fin k → V),
      ∀ i : Fin k,
        (∀ y, i ≤ stage y → T.dist o y ≤ T.dist o (pivot i)) ∧
        ((∃ y, i ≤ stage y) → stage (pivot i) = i) ∧
        (∀ y, i ≤ stage y →
          (stage y = i ↔ T.dist (pivot i) y ≤ 2*(k-1-(time i : ℕ))))

theorem main :
    H1 → H2 → OMA.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 V _ T htree hnotpath o
  by_cases hstar : 4 ≤ Fintype.card V ∧ ∃ c : V, ∀ v : V, v ≠ c → T.Adj c v
  · exact h1 T htree hstar hnotpath o
  · exact h2 T htree hstar hnotpath o

end OMA.R_BurningNumberConjecture_burning_number_conjecture_R2_H2_R1_H2_R1
