import OMAReductions.R_oeis_a397150_R1
import Mathlib

/-!
# Sampling the cylinder at the ends of complete rows
Credit: @Zihanbubu. Source: https://oeis.org/A397150.
Following the average Euclidean cost idea in notes #772487 and
#774663, use M^2 log M for the common scale of adjacent rows.
The arithmetic inputs H3 and H4 involve whole blocks only.
H2 asks for qualitative properties and has no rate condition.
Monotonicity then controls even the prefixes ending within a row.
-/

namespace OMA.R_oeis_a397150_R1_H3_R1
open Filter Finset OMA.S_oeis_a397150
open scoped Topology

def H1 : Prop :=
  ∀ (F : ℕ → ℝ) (k : ℕ → ℕ) (c : ℝ), StrictMono k → Monotone F →
    (∀ n, 0 ≤ F n) →
    Tendsto (fun r => F (k r) / (k (r+1) : ℝ)) atTop (𝓝 c) →
    Tendsto (fun r => F (k (r+1)) / (k r : ℝ)) atTop (𝓝 c) →
    Tendsto (fun n => F n / (n : ℝ)) atTop (𝓝 c)

def H2 : Prop :=
  let x := fun n => ev (0 :: s n)
  let y := fun n => ev ((0 :: s n) ++ [1])
  let D := fun n => -Real.log |(x n : ℝ)-y n| / Real.log 10
  let L := fun m => (block m).length
  StrictMono L ∧ Monotone D ∧ (∀ n, 0 ≤ D n) ∧
  ∃ z : ℝ, Irrational z ∧ Tendsto (fun n => (x n : ℝ)) atTop (𝓝 z) ∧
    ∀ n, x n ≠ y n ∧ |(x n : ℝ)-y n| ≤ 1 ∧ z ∈ Set.uIcc (x n : ℝ) (y n : ℝ)

def H3 : Prop :=
  let L := fun m => (block m).length
  let W := fun m : ℕ => (m : ℝ)^2 * Real.log m
  ∀ j : ℕ, j ≤ 1 → Tendsto (fun m => (L (m+j) : ℝ) / W m) atTop
    (𝓝 (6 * Real.log 2 / Real.pi ^ 2))

def H4 : Prop :=
  let x := fun n => ev (0 :: s n)
  let y := fun n => ev ((0 :: s n) ++ [1])
  let D := fun n => -Real.log |(x n : ℝ)-y n| / Real.log 10
  let L := fun m => (block m).length
  let W := fun m : ℕ => (m : ℝ)^2 * Real.log m
  ∀ j : ℕ, j ≤ 1 → Tendsto (fun m => D (L (m+j)) / W m) atTop
    (𝓝 (Real.log 10)⁻¹)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a397150_R1.H3 := by
  intro transfer geom cost shrink
  let x := fun n => ev (0 :: s n)
  let y := fun n => ev ((0 :: s n) ++ [1])
  let D := fun n => -Real.log |(x n : ℝ)-y n| / Real.log 10
  let L := fun m => (block m).length
  let W := fun m : ℕ => (m : ℝ)^2 * Real.log m
  obtain ⟨hk,hD,pos,z,irr,conv,inside⟩ := geom
  refine ⟨z,irr,conv,inside,transfer D L _ hk hD pos ?_ ?_⟩
  all_goals
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
    have eq : (Real.log 10)⁻¹ / (6 * Real.log 2 / Real.pi ^ 2) =
        (6 * Real.log 2 * Real.log 10 / Real.pi ^ 2)⁻¹ := by
      field_simp
    have w : ∀ᶠ m : ℕ in atTop, W m ≠ 0 := by
      filter_upwards [eventually_gt_atTop 1] with m hm
      have : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
      unfold W
      positivity
    rw [← eq]
  · apply ((shrink 0 (by decide)).div (cost 1 le_rfl) (by positivity)).congr'
    filter_upwards [w] with m hm
    exact div_div_div_cancel_right₀ hm _ _
  · apply ((shrink 1 le_rfl).div (cost 0 (by decide)) (by positivity)).congr'
    filter_upwards [w] with m hm
    exact div_div_div_cancel_right₀ hm _ _

end OMA.R_oeis_a397150_R1_H3_R1
