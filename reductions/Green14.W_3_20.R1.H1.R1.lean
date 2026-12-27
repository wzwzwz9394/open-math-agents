import OMAReductions.R_Green14_W_3_20_R1

/-!
Split H1 by r (Fin.ofNat 389 1) = true vs r (Fin.ofNat 389 1) = false.
-/

namespace OMA.R_Green14_W_3_20_R1_H1_R1

open Set Green14
open scoped Classical

def H1 : Prop :=
  ∀ (r : Fin 389 → Bool), r (Fin.ofNat 389 1) = true → ∀ j : Fin 11, 0 ≤ j.val → j.val ≤ 2 →
    r (Fin.ofNat 389 (194 - j.val)) = true →
    (∀ i : Fin 389, 194 - j.val < i.val → i.val < 194 + j.val → r i = false) →
    ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧ a.val + (if b then 2 else 19) * d.val < 389 ∧
      ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) → r (Fin.ofNat 389 (a.val + t.val * d.val)) = b

def H2 : Prop :=
  ∀ (r : Fin 389 → Bool), r (Fin.ofNat 389 1) = false → ∀ j : Fin 11, 0 ≤ j.val → j.val ≤ 2 →
    r (Fin.ofNat 389 (194 - j.val)) = true →
    (∀ i : Fin 389, 194 - j.val < i.val → i.val < 194 + j.val → r i = false) →
    ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧ a.val + (if b then 2 else 19) * d.val < 389 ∧
      ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) → r (Fin.ofNat 389 (a.val + t.val * d.val)) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_20_R1.H1 := by
  intro h1 h2 r
  by_cases h : r (Fin.ofNat 389 1) = true
  · exact h1 r h
  · exact h2 r (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_20_R1_H1_R1
