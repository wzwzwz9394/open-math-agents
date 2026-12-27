import OMAReductions.R_Green14_W_3_17_R1_H2_R1

/-!
Split H2 by r (Fin.ofNat 278 1) = true vs r (Fin.ofNat 278 1) = false.
-/

namespace OMA.R_Green14_W_3_17_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (r : Fin 278 → Bool), r (Fin.ofNat 278 1) = true → (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    (∃ k : ℕ, 270 ≤ k ∧ k ≤ 273 ∧ r (Fin.ofNat 278 k) = true ∧
      ∀ j : ℕ, k < j → j < 278 → r (Fin.ofNat 278 j) = false) →
    ∃ d : Fin 18, 2 ≤ d.val ∧ ∀ t : Fin 16,
      r (Fin.ofNat 278 (278 - (16 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ (r : Fin 278 → Bool), r (Fin.ofNat 278 1) = false → (∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
      ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false) →
    16 ≤ ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card →
    ((Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)).card ≤ 140 →
    (∃ k : ℕ, 270 ≤ k ∧ k ≤ 273 ∧ r (Fin.ofNat 278 k) = true ∧
      ∀ j : ℕ, k < j → j < 278 → r (Fin.ofNat 278 j) = false) →
    ∃ d : Fin 18, 2 ≤ d.val ∧ ∀ t : Fin 16,
      r (Fin.ofNat 278 (278 - (16 - t.val) * d.val)) = false

theorem main : H1 → H2 → OMA.R_Green14_W_3_17_R1_H2_R1.H2 := by
  intro h1 h2 r
  by_cases h : r (Fin.ofNat 278 1) = true
  · exact h1 r h
  · exact h2 r (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_17_R1_H2_R1_H2_R1
