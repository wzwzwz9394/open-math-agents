import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1

/-!
Split the two-branch first-red case of Green14.W_3_15 into independent leaf goals
so each certificate fits comfortably within the runner memory limit.
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    c 56 = true →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    (c 56 = false ∧ c 58 = false ∧ c 60 = true) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 c e108 e110 e97 e103 e109 e217 hcase
  rcases hcase with c0 | c1
  · exact h1 c e108 e110 e97 e103 e109 e217 c0
  · exact h2 c e108 e110 e97 e103 e109 e217 c1

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
