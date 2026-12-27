import OMAReductions.R_oeis_a078605_R1_H2_R1
import Mathlib

/-!
# Removing the power normalization from the two-step test
Credit: @Zihanbubu. Sources: https://oeis.org/A078605 and
https://oeis.org/A078717. We use the walk definitions by @saladasa.

Write D for the unnormalized mean square displacement. The raw
relative increment should have leading term 4 times the exponent
divided by n. H3 allows signed cancellation of its residual, and H2
does not use the exponent. Apply the same quadratic error estimate
to both D(n+2)/D(n) and (n+2)/n. No separate nonzero assumption
on the walk counts or the displacements is needed.
-/

namespace OMA.R_oeis_a078605_R1_H2_R1_H2_R1
open Filter Finset OMA.S_oeis_a078605
open scoped Topology

def H1 : Prop :=
  ∀ r : ℕ → ℝ, Summable (fun n => r n ^ 2) →
    Summable (fun n => Real.log (1+r n) - r n) ∧ ∀ᶠ n in atTop, 0 < 1+r n

def H2 : Prop :=
  let D := fun n : ℕ => (totalSquaredDisplacement n : ℝ) / ((walks n).card : ℝ)
  Summable (fun n => (D (n+2) / D n - 1)^2)

def H3 : Prop :=
  let D := fun n : ℕ => (totalSquaredDisplacement n : ℝ) / ((walks n).card : ℝ)
  ∀ ν : ℝ, Tendsto (fun n : ℕ => Real.log (D n) / (2 * Real.log (n : ℝ))) atTop (𝓝 ν) →
    Summable (fun n : ℕ => (D (n+2) / D n - 1) - 4*ν/n)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a078605_R1_H2_R1.H2 := by
  intro approx sq drift ν slope
  let D := fun n : ℕ => (totalSquaredDisplacement n : ℝ) / ((walks n).card : ℝ)
  let r := fun n : ℕ => D (n+2) / D n - 1
  let b := fun n : ℕ => 2 / (n:ℝ)
  let Y := fun n : ℕ => (totalSquaredDisplacement n : ℝ) /
    ((walks n).card * Real.rpow (n : ℝ) (2 * ν))
  have hs : Summable (fun n => b n ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (4:ℝ)
    refine h.congr fun n => ?_
    dsimp [b]
    rw [div_pow]
    ring
  obtain ⟨hr,hpos⟩ := approx r sq
  have hb := (approx b hs).1
  have hu : Summable (fun n : ℕ => r n - 4*ν/n) := drift ν slope
  have hu' := (hu.add hr).sub (hb.mul_left (2*ν))
  change Summable (fun n => Real.log (Y (n+2)) - Real.log (Y n))
  refine (summable_congr_atTop ?_).mp hu'
  filter_upwards [hpos,eventually_gt_atTop 0] with n hp hn
  have pos : 0 < D (n+2) / D n := by dsimp [r] at hp; linarith
  have dn : D n ≠ 0 := by intro h; rw [h,div_zero] at pos; exact lt_irrefl _ pos
  have dp : D (n+2) ≠ 0 := by intro h; rw [h,zero_div] at pos; exact lt_irrefl _ pos
  have logY (m : ℕ) (hm : 0 < m) (hd : D m ≠ 0) :
      Real.log (Y m) = Real.log (D m) - 2*ν*Real.log m := by
    have pm : 0 < (m:ℝ) := by exact_mod_cast hm
    have eq : Y m = D m / (m:ℝ) ^ (2*ν) := by
      change (totalSquaredDisplacement m : ℝ) / ((walks m).card * ((m:ℝ) ^ (2*ν))) = _
      dsimp [D]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    rw [eq,Real.log_div hd (Real.rpow_pos_of_pos pm _).ne',Real.log_rpow pm]
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have t : 1+b n = ((↑(n+2:ℕ):ℝ)/n) := by
    unfold b
    push_cast
    field_simp
  have v : 1+r n = D (n+2) / D n := by unfold r; ring
  change (r n - 4*ν/n + (Real.log (1+r n) - r n)) -
    2*ν*(Real.log (1+b n) - b n) = _
  rw [v,t,Real.log_div dp dn,Real.log_div (by positivity : (↑(n+2:ℕ):ℝ) ≠ 0) pn.ne',
    logY (n+2) (by omega) dp,logY n hn dn]
  unfold b
  ring

end OMA.R_oeis_a078605_R1_H2_R1_H2_R1
