import OMAReductions.R_Green14_W_3_19_R4

/-!
Split H2 by r (Fin.ofNat 349 1) = true vs r (Fin.ofNat 349 1) = false.
-/

namespace OMA.R_Green14_W_3_19_R4_H2_R1

open Set Green14
open scoped Classical

def H1 : Prop :=
  ∀ (r : Fin 349 → Bool), r (Fin.ofNat 349 1) = true → ∀ j : Fin 10, 3 ≤ j.val → j.val ≤ 5 →
    r (Fin.ofNat 349 (174 - j.val)) = true →
    r (Fin.ofNat 349 (174 + j.val)) = true →
    r (Fin.ofNat 349 (174 - 3 * j.val)) = false →
    r (Fin.ofNat 349 (174 + 3 * j.val)) = false →
    (∀ i : Fin 349, 174 - j.val < i.val → i.val < 174 + j.val → r i = false) →
    ∃ (b : Bool) (a d : Fin 349), 0 < d.val ∧ a.val + (if b then 2 else 18) * d.val < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → r (Fin.ofNat 349 (a.val + t.val * d.val)) = b

def H2 : Prop :=
  ∀ (r : Fin 349 → Bool), r (Fin.ofNat 349 1) = false → ∀ j : Fin 10, 3 ≤ j.val → j.val ≤ 5 →
    r (Fin.ofNat 349 (174 - j.val)) = true →
    r (Fin.ofNat 349 (174 + j.val)) = true →
    r (Fin.ofNat 349 (174 - 3 * j.val)) = false →
    r (Fin.ofNat 349 (174 + 3 * j.val)) = false →
    (∀ i : Fin 349, 174 - j.val < i.val → i.val < 174 + j.val → r i = false) →
    ∃ (b : Bool) (a d : Fin 349), 0 < d.val ∧ a.val + (if b then 2 else 18) * d.val < 349 ∧
      ∀ t : Fin 19, t.val ≤ (if b then 2 else 18) → r (Fin.ofNat 349 (a.val + t.val * d.val)) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_19_R4.H2 := by
  intro h1 h2 r
  by_cases h : r (Fin.ofNat 349 1) = true
  · exact h1 r h
  · exact h2 r (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_19_R4_H2_R1
