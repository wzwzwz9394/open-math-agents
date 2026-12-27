import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1

/-!
Split the four-branch fourth case of Green14.W_3_15 into independent leaf goals
so each certificate fits comfortably within the runner memory limit.
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1

def H1 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = true) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H2 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = true) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H3 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = true) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

def H4 : Prop :=
  ∀ c : Nat → Bool,
    c 108 = true → c 110 = true → c 97 = false → c 103 = false → c 109 = false → c 217 = false →
    (c 56 = false ∧ c 58 = false ∧ c 60 = false ∧ c 62 = false ∧ c 64 = false ∧ c 66 = false ∧ c 68 = false ∧ c 70 = false ∧ c 72 = false ∧ c 74 = false ∧ c 76 = true) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 c e108 e110 e97 e103 e109 e217 hcase
  rcases hcase with c0 | c1 | c2 | c3
  · exact h1 c e108 e110 e97 e103 e109 e217 c0
  · exact h2 c e108 e110 e97 e103 e109 e217 c1
  · exact h3 c e108 e110 e97 e103 e109 e217 c2
  · exact h4 c e108 e110 e97 e103 e109 e217 c3

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
