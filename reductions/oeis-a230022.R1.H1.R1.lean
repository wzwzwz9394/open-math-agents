import OMAReductions.R_oeis_a230022_R1
import Mathlib

-- Credit: @Zihanbubu
namespace OMA.R_oeis_a230022_R1_H1_R1
open Finset OMA.S_oeis_a230022
open scoped Classical
noncomputable section


-- Related to the collision approach in the step notes, but with linear
-- loss above a frequency cap instead of a quadratic moment.
/-- The initial range: exhibit distinct counts at selected indices. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 80 →
    ∃ s : Finset ℕ, s ⊆ range n ∧ n-1 ≤ s.card^2 ∧
      Set.InjOn (fun k => Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)) s

/-- A concentration inequality. Each value gets L copies for free;
charge one for each additional block reporting that count. -/
def H2 : Prop :=
  ∀ n : ℕ, 80 < n → ∀ S : Finset ℕ,
    let t := (n-2).sqrt
    let L := max 2 (t/4)
    let c := fun u : ℕ => ((range n).filter fun k =>
      Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n) = u).card
    L*t + (∑ u ∈ S, (c u - L)) < n

theorem main : H1 → H2 → OMA.R_oeis_a230022_R1.H1 := by
  intro small large n hn
  let f := fun k : ℕ => Nat.primeCounting ((k+1)*n) - Nat.primeCounting (k*n)
  let R := (range n).image f
  change n-1 ≤ R.card^2
  by_cases h : n ≤ 80
  · obtain ⟨s,sub,lo,inj⟩ := small n hn h
    have size : (s.image f).card = s.card := card_image_of_injOn inj
    exact lo.trans (Nat.pow_le_pow_left (size ▸ card_le_card (image_mono (f:=f) sub)) 2)
  let t := (n-2).sqrt
  let L := max 2 (t/4)
  let c := fun u => ((range n).filter fun k => f k = u).card
  have lim : L*t + (∑ u ∈ R, (c u - L)) < n := large n (by omega) R
  have total : n = ∑ u ∈ R, c u := by
    simpa only [card_range] using card_eq_sum_card_fiberwise
      (show ((range n : Finset ℕ) : Set ℕ).MapsTo f R from fun x hx => mem_image_of_mem f hx)
  by_contra! bad
  have short : R.card ≤ t := Nat.le_sqrt.mpr (by rw [← pow_two]; omega)
  apply lim.not_ge
  calc
    n = _ := total
    _ ≤ ∑ u ∈ R, (L+(c u-L)) := sum_le_sum fun u _ => by omega
    _ = L*R.card + ∑ u ∈ R, (c u-L) := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm R.card]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ short) _

end
end OMA.R_oeis_a230022_R1_H1_R1
