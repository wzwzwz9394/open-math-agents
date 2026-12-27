import OMAReductions.R_Green14_W_3_16_R1

/-!
Split H2 by r (Fin.ofNat 237 1) = true vs r (Fin.ofNat 237 1) = false.
-/

namespace OMA.R_Green14_W_3_16_R1_H2_R1

open Set Green14
open scoped Classical

def H1 : Prop :=
  ∀ (r : Fin 237 → Bool), r (Fin.ofNat 237 1) = true → (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 15,
      r (Fin.ofNat 237 (237 - (15 - t.val) * d.val)) = false

def H2 : Prop :=
  ∀ (r : Fin 237 → Bool), r (Fin.ofNat 237 1) = false → (∀ a d : Fin 237, 0 < d.val → a.val + 2 * d.val < 237 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 237 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 237, 0 < d.val → a.val + 15 * d.val < 237 →
      ¬ ∀ t : Fin 16, r (Fin.ofNat 237 (a.val + t.val * d.val)) = false) →
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 15,
      r (Fin.ofNat 237 (237 - (15 - t.val) * d.val)) = false

theorem main : H1 → H2 → OMA.R_Green14_W_3_16_R1.H2 := by
  intro h1 h2 r
  by_cases h : r (Fin.ofNat 237 1) = true
  · exact h1 r h
  · exact h2 r (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_16_R1_H2_R1
