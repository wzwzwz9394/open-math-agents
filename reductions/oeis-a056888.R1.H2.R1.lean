import OMAReductions.R_oeis_a056888_R1

/-!
Split H2 at k = 1500.
-/

namespace OMA.R_oeis_a056888_R1_H2_R1

open OMA.S_oeis_a056888

def H1 : Prop :=
  ∀ k : ℕ, 1200 ≤ k → k ≤ 1500 → 891 < ((Nat.digits 10 (9 ^ k)).filter (fun x => x != 0)).length

def H2 : Prop :=
  ∀ k : ℕ, 1500 < k → 891 < ((Nat.digits 10 (9 ^ k)).filter (fun x => x != 0)).length

theorem main : H1 → H2 → OMA.R_oeis_a056888_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 1500
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a056888_R1_H2_R1
