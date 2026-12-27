import OMAReductions.R_Green14_W_3_14_R2_H2_R1

/-!
Split H4 by c 50 = true vs c 50 = false.
-/

namespace OMA.R_Green14_W_3_14_R2_H2_R1_H4_R1

open scoped Classical

def H1 : Prop :=
  ∀ (c : Nat → Bool), c 50 = true → (∀ n o : Nat, n = 175 ∨ n = 184 → o + n ≤ 186 →
      (∃ a d : Nat, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : Nat, 0 < d ∧ a + 13 * d < n ∧ ∀ t ≤ 13,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    13 ≤ ((Finset.range 186).filter (fun k => c k = true)).card →
    ((Finset.range 186).filter (fun k => c k = true)).card ≤ 94 →
    (∃ (a d : Nat) (A B : Finset (Fin 14)),
      0 < a ∧ a + 13 * d ≤ 184 ∧ 7 ≤ d ∧ d ≤ 14 ∧
      (∀ i : Fin 14, i ∈ A ↔ c (a + i.val * d) = true) ∧
      (∀ i : Fin 14, i ∈ B ↔ c (185 - (a + i.val * d)) = true) ∧
      Disjoint A B ∧ A.card = 6 ∧ B.card = 6 ∧
      (∀ i j k : Fin 14, i.val < j.val → i.val + k.val = 2 * j.val →
        ¬ (i ∈ A ∧ j ∈ A ∧ k ∈ A) ∧ ¬ (i ∈ B ∧ j ∈ B ∧ k ∈ B)) ∧
      (∀ i j : Fin 14, 2 * a + (i.val + j.val) * d = 185 → d % 2 = 1 ∧ (i ∈ A ↔ j ∈ B)) ∧
      (∃ h₁ h₂ : Fin 14, h₁ < h₂ ∧ h₁.val ≤ 8 ∧ 5 ≤ h₂.val ∧ h₂.val ≤ h₁.val + 9 ∧
        ∀ i : Fin 14, (i ∉ A ∧ i ∉ B) ↔ (i = h₁ ∨ i = h₂))) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13) * d < 186 ∧
      ∀ t ≤ (if b then 2 else 13), c (a + t * d) = b

def H2 : Prop :=
  ∀ (c : Nat → Bool), c 50 = false → (∀ n o : Nat, n = 175 ∨ n = 184 → o + n ≤ 186 →
      (∃ a d : Nat, 0 < d ∧ a + 2 * d < n ∧ ∀ t ≤ 2,
        c (o + (a + t * d)) = true ∨ c (o + (n - 1 - (a + t * d))) = true) ∧
      (∃ a d : Nat, 0 < d ∧ a + 13 * d < n ∧ ∀ t ≤ 13,
        c (o + (a + t * d)) = false ∨ c (o + (n - 1 - (a + t * d))) = false)) →
    13 ≤ ((Finset.range 186).filter (fun k => c k = true)).card →
    ((Finset.range 186).filter (fun k => c k = true)).card ≤ 94 →
    (∃ (a d : Nat) (A B : Finset (Fin 14)),
      0 < a ∧ a + 13 * d ≤ 184 ∧ 7 ≤ d ∧ d ≤ 14 ∧
      (∀ i : Fin 14, i ∈ A ↔ c (a + i.val * d) = true) ∧
      (∀ i : Fin 14, i ∈ B ↔ c (185 - (a + i.val * d)) = true) ∧
      Disjoint A B ∧ A.card = 6 ∧ B.card = 6 ∧
      (∀ i j k : Fin 14, i.val < j.val → i.val + k.val = 2 * j.val →
        ¬ (i ∈ A ∧ j ∈ A ∧ k ∈ A) ∧ ¬ (i ∈ B ∧ j ∈ B ∧ k ∈ B)) ∧
      (∀ i j : Fin 14, 2 * a + (i.val + j.val) * d = 185 → d % 2 = 1 ∧ (i ∈ A ↔ j ∈ B)) ∧
      (∃ h₁ h₂ : Fin 14, h₁ < h₂ ∧ h₁.val ≤ 8 ∧ 5 ≤ h₂.val ∧ h₂.val ≤ h₁.val + 9 ∧
        ∀ i : Fin 14, (i ∉ A ∧ i ∉ B) ↔ (i = h₁ ∨ i = h₂))) →
    ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 13) * d < 186 ∧
      ∀ t ≤ (if b then 2 else 13), c (a + t * d) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_14_R2_H2_R1.H4 := by
  intro h1 h2 c
  by_cases h : c 50 = true
  · exact h1 c h
  · exact h2 c (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_14_R2_H2_R1_H4_R1
