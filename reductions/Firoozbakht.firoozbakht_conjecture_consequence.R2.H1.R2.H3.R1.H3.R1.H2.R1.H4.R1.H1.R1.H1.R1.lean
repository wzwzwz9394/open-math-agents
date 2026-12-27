import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib

/-! Transfer the finite zeta zero count to simple critical-line ordinates. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1

open scoped BigOperators

private def stripZeros : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < 3000175332800 ∧ riemannZeta z = 0}

private theorem order_one {z : ℂ} (hz : z ∈ stripZeros)
    (hsimple : deriv riemannZeta z ≠ 0) : analyticOrderNatAt riemannZeta z = 1 := by
  have hz1 : z ≠ 1 := fun he => by simpa [he] using hz.2.2.1
  have ha := analyticOn_riemannZeta z (by simpa using hz1)
  have ho := ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz.2.2.2.2 hsimple
  simp [analyticOrderNatAt, ho]

-- The zero count in the open strip, with each zero counted by its multiplicity.
def H1 : Prop :=
  ∃ zeros : Finset ℂ, (∀ z ∈ zeros, z ∈ stripZeros) ∧
    12363153437138 ≤ ∑ z ∈ zeros, analyticOrderNatAt riemannZeta z

-- The finite critical-line assertion of Platt and Trudgian.
def H2 : Prop :=
  ∀ z ∈ stripZeros, z.re = 1 / 2

-- Simplicity is needed only for zeros already on the critical line.
def H3 : Prop :=
  ∀ z ∈ stripZeros, z.re = 1 / 2 → deriv riemannZeta z ≠ 0

theorem main : H1 → H2 → H3 → OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
  classical
  intro hcount hline hsimple
  obtain ⟨zeros, hmem, hsum⟩ := hcount
  have horders (z : ℂ) (hz : z ∈ zeros) :
      analyticOrderNatAt riemannZeta z = 1 :=
    order_one (hmem z hz) (hsimple z (hmem z hz) (hline z (hmem z hz)))
  rw [Finset.sum_congr rfl horders] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hsum
  have him : Set.InjOn Complex.im (↑s : Set ℂ) := by
    intro z hz w hw him
    apply Complex.ext
    · exact (hline z (hmem z (hs hz))).trans (hline w (hmem w (hs hw))).symm
    · exact him
  refine ⟨s.image Complex.im, (Finset.card_image_of_injOn him).trans hcard, ?_⟩
  intro t ht
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
  have hm := hmem z (hs hz)
  have hr := hline z hm
  have he : 1 / 2 + (z.im : ℂ) * Complex.I = z := by
    apply Complex.ext <;> simp [hr]
  rw [he]
  exact ⟨hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, hsimple z hm hr⟩

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
