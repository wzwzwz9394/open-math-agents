import OMAReductions.R_oeis_a256963_R1_H3_R1
import Mathlib

/-!
# Block collisions as a prediction test
Credit: @Zihanbubu. Sources: https://oeis.org/A005210 and
https://oeis.org/A256963. See also the normality discussion in R1.

Replace all finite-history weights by one second moment per block
length. H2 counts ordered pairs of equal sign blocks, including
overlaps. H1 comes from centering the empirical frequencies at the
uniform distribution. To use it, extend the predictor arbitrarily
on unseen histories. The final sign makes the complete table sum
to zero even if some blocks never occur.
-/

namespace OMA.R_oeis_a256963_R1_H3_R1_H2_R1
open Filter Finset OMA.S_oeis_a256963
open scoped Topology

open scoped Classical

def H1 : Prop :=
  ∀ (d : ℕ) (X : ℕ → (Fin d → Bool) × Bool) (w : (Fin d → Bool) × Bool → ℝ),
    (∑ p, w p) = 0 → ∀ n : ℕ, 0 < n →
    ((∑ i ∈ range n, w (X i)) / (n:ℝ))^2 ≤ (∑ p, (w p)^2) *
      ((∑ p : (Fin d → Bool) × Bool,
          ((∑ i ∈ range n, if X i = p then (1:ℝ) else 0) / n)^2) -
        1 / (Fintype.card ((Fin d → Bool) × Bool):ℝ))

def H2 : Prop :=
  let b := fun i : ℕ => decide (0 ≤ f (i+1) + 2*f i - ((i:ℤ)+3))
  ∀ d : ℕ, let X := fun i : ℕ => ((fun a : Fin d => b (i+a.val)), b (i+d))
           Tendsto (fun n : ℕ => ∑ p : (Fin d → Bool) × Bool,
             ((∑ i ∈ range n, if X i = p then (1:ℝ) else 0) / n)^2)
             atTop (𝓝 (1 / (Fintype.card ((Fin d → Bool) × Bool):ℝ)))

theorem main : H1 → H2 → OMA.R_oeis_a256963_R1_H3_R1.H2 := by
  intro bound moment d u memory
  let b := fun i : ℕ => decide (0 ≤ f (i+1) + 2*f i - ((i:ℤ)+3))
  let sign := fun v : Bool => if v then (1:ℝ) else -1
  let hist := fun i : ℕ => fun a : Fin d => b (i+a.val)
  let X := fun i : ℕ => (hist i,b (i+d))
  let U := fun h : Fin d → Bool => if e : ∃ i, hist i = h then u e.choose else 0
  let w := fun p : (Fin d → Bool) × Bool => sign p.2 * U p.1
  have bal : ∑ p, w p = 0 := by
    rw [Fintype.sum_prod_type]
    simp [w,sign]
  have rep (i : ℕ) : U (hist i) = u i := by
    have e : ∃ j, hist j = hist i := ⟨i,rfl⟩
    dsimp only [U]
    rw [dif_pos e]
    apply memory
    intro a ha
    have eq : b (e.choose+a) = b (i+a) := congrFun e.choose_spec ⟨a,ha⟩
    simpa [sign,b] using congrArg sign eq
  let P := fun n : ℕ => ∑ p : (Fin d → Bool) × Bool,
    ((∑ i ∈ range n, if X i = p then (1:ℝ) else 0) / n)^2
  let c : ℝ := 1 / (Fintype.card ((Fin d → Bool) × Bool):ℝ)
  let A := ∑ p, (w p)^2
  let z := fun n : ℕ => (∑ i ∈ range n, w (X i)) / (n:ℝ)
  have hp : Tendsto P atTop (𝓝 c) := moment d
  have top : Tendsto (fun n => A * (P n - c)) atTop (𝓝 0) := by
    simpa using (hp.sub_const c).const_mul A
  have small : Tendsto (fun n => (z n)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact bound d X w bal n hn
  have hz : Tendsto z atTop (𝓝 0) := by
    have ha : Tendsto (fun n => |z n|) atTop (𝓝 0) := by
      simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using small.sqrt
    have hneg : Tendsto (fun n => - |z n|) atTop (𝓝 0) := by simpa using ha.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hneg ha
      (fun n => neg_abs_le (z n)) (fun n => le_abs_self (z n))
  refine hz.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [z]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [w,X,rep,sign,b]

end OMA.R_oeis_a256963_R1_H3_R1_H2_R1
