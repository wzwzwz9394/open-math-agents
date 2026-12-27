import OMAReductions.R_Constant14_c14_lower_bound_improved_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Constant14_c14_lower_bound_improved_R1_H1_R1_H2_R1

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → ∀ [NeZero n] (M : Machine (Fin 2) (Fin n)), n < 6 → ¬ M.IsHalting →
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → ∀ [NeZero n] (M : Machine (Fin 2) (Fin n)), n < 6 → ¬ M.IsHalting →
    FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

theorem main : H1 → H2 → OMA.R_Constant14_c14_lower_bound_improved_R1_H1_R1.H2 := by
  intro h1 h2 n
  by_cases h : n ≤ 300
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Constant14_c14_lower_bound_improved_R1_H1_R1_H2_R1
