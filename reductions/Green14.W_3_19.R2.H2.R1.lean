import OMAReductions.R_Green14_W_3_19_R2

/-!
Split H2 by w 50 = true vs w 50 = false.
-/

namespace OMA.R_Green14_W_3_19_R2_H2_R1

open Set Green14
open scoped Classical

def H1 : Prop :=
  ∀ (w : ℕ → Bool), w 50 = true → (∀ a d : ℕ, 0<d → a+2*d<348 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
    (∀ a d : ℕ, 0<d → a+18*d<348 → ∃ t : Fin 19, w (a+t.val*d)=true) →
    (∃ i : ℕ, i<348 ∧ w i=true ∧ i%19=8) →
    ∀ k ∈ ([9,11,12,13,14,15,16] : List ℕ), ¬ ∃ i : ℕ, i<348 ∧ w i=true ∧ i%19=k

def H2 : Prop :=
  ∀ (w : ℕ → Bool), w 50 = false → (∀ a d : ℕ, 0<d → a+2*d<348 → ¬(w a=true ∧ w (a+d)=true ∧ w (a+2*d)=true)) →
    (∀ a d : ℕ, 0<d → a+18*d<348 → ∃ t : Fin 19, w (a+t.val*d)=true) →
    (∃ i : ℕ, i<348 ∧ w i=true ∧ i%19=8) →
    ∀ k ∈ ([9,11,12,13,14,15,16] : List ℕ), ¬ ∃ i : ℕ, i<348 ∧ w i=true ∧ i%19=k

theorem main : H1 → H2 → OMA.R_Green14_W_3_19_R2.H2 := by
  intro h1 h2 w
  by_cases h : w 50 = true
  · exact h1 w h
  · exact h2 w (Bool.eq_false_iff.mpr h)

end OMA.R_Green14_W_3_19_R2_H2_R1
