import OMAReductions.R_oeis_a284187_R1_H2_R1
import Mathlib

/-!
# Regularized fibre weights for the truncated fifth aliquot image
Credit: @Zihanbubu. Source: https://oeis.org/A284187 (Anton Mosunov).

Count witnesses with reciprocal weight 1/(w+t), where w is the
full truncated multiplicity. R counts paths satisfying every ratio
bound. In H3 each remaining path makes at least one exceptional jump
from an input with at most four divisors. Both types contribute even
when they have the same endpoint. We need only fixed positive t limits,
with no uniformity as t decreases, nor any bound on multiplicities.
-/

namespace OMA.R_oeis_a284187_R1_H2_R1_H1_R1
open Filter Finset OMA.S_oeis_a284187
open scoped Topology

open scoped Classical

def H1 : Prop :=
  ∀ (w : ℕ → ℕ) (x : ℕ) (t : ℝ), 0 < t →
    |(((range (x+1)).filter (fun m => 0 < w m)).card : ℝ) -
      (∑ m ∈ range (x+1), (w m:ℝ) / ((w m:ℝ) + t))| ≤ ((x:ℝ)+1)*t

def H2 : Prop :=
  let W := fun K m : ℕ => (range ((K+m+2)^32 + 1)).filter fun n =>
    s^[5] n = m ∧ ∀ j : ℕ, j < 5 →
      s^[j] n ≤ K*(s^[j+1] n + 1) ∨ (s^[j] n).divisors.card ≤ 4
  let R := fun K m : ℕ => (W K m).filter fun n =>
    ∀ j : ℕ, j < 5 → s^[j] n ≤ K*(s^[j+1] n + 1)
  ∀ K : ℕ, ∀ t : ℝ, 0 < t → ∃ d : ℝ, Tendsto
    (fun x : ℕ => (∑ m ∈ range (x+1), ((R K m).card:ℝ) / ((W K m).card + t)) / x)
    atTop (𝓝 d)

def H3 : Prop :=
  let W := fun K m : ℕ => (range ((K+m+2)^32 + 1)).filter fun n =>
    s^[5] n = m ∧ ∀ j : ℕ, j < 5 →
      s^[j] n ≤ K*(s^[j+1] n + 1) ∨ (s^[j] n).divisors.card ≤ 4
  let R := fun K m : ℕ => (W K m).filter fun n =>
    ∀ j : ℕ, j < 5 → s^[j] n ≤ K*(s^[j+1] n + 1)
  ∀ K : ℕ, ∀ t : ℝ, 0 < t → ∃ d : ℝ, Tendsto
    (fun x : ℕ => (∑ m ∈ range (x+1),
      (((W K m).card:ℝ) - (R K m).card) / ((W K m).card + t)) / x)
    atTop (𝓝 d)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a284187_R1_H2_R1.H1 := by
  intro loss reg jump K
  let W := fun K m : ℕ => (range ((K+m+2)^32 + 1)).filter fun n =>
    s^[5] n = m ∧ ∀ j : ℕ, j < 5 →
      s^[j] n ≤ K*(s^[j+1] n + 1) ∨ (s^[j] n).divisors.card ≤ 4
  let R := fun K m : ℕ => (W K m).filter fun n =>
    ∀ j : ℕ, j < 5 → s^[j] n ≤ K*(s^[j+1] n + 1)
  let T := fun x : ℕ => {m : ℕ | m ≤ x ∧ ∃ n ≤ (K + m + 2)^32, s^[5] n = m ∧
    ∀ j : ℕ, j < 5 → s^[j] n ≤ K * (s^[j+1] n + 1) ∨ (s^[j] n).divisors.card ≤ 4}
  let w := fun m : ℕ => (W K m).card
  let f := fun x : ℕ => ((T x).ncard : ℝ) / x
  have count (x : ℕ) : (T x).ncard = ((range (x+1)).filter fun m => 0 < w m).card := by
    have eq : T x = ↑((range (x+1)).filter fun m => 0 < w m) := by
      ext m
      simp only [T,Set.mem_setOf_eq,mem_coe,mem_filter,mem_range,Nat.lt_succ_iff,
        w,card_pos,Finset.Nonempty,W]
    rw [eq,Set.ncard_coe_finset]
  change ∃ d : ℝ, Tendsto f atTop (𝓝 d)
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let t := ε/12
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨a,ha⟩ := reg K t ht
  obtain ⟨b,hb⟩ := jump K t ht
  let g := fun x : ℕ => (∑ m ∈ range (x+1), (w m : ℝ) / ((w m:ℝ)+t)) / x
  have hg : Tendsto g atTop (𝓝 (a+b)) := by
    refine (ha.add hb).congr' (Eventually.of_forall fun x => ?_)
    dsimp only [g,w,W,R]
    rw [← add_div,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro m _
    rw [← add_div]
    ring
  have close : ∀ᶠ x in atTop, dist (f x) (a+b) < ε/2 := by
    filter_upwards [Metric.tendsto_nhds.mp hg (ε/4) (by positivity),
      eventually_gt_atTop 0] with x hx hp
    have xp : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
    have near : dist (f x) (g x) ≤ 2*t := by
      rw [Real.dist_eq]
      dsimp only [f,g]
      rw [count,← sub_div,abs_div,abs_of_pos (by linarith : 0 < (x:ℝ))]
      exact (div_le_iff₀ (by linarith : 0 < (x:ℝ))).mpr
        ((loss w x t ht).trans (by nlinarith))
    have eq : 12*t = ε := by unfold t; ring
    linarith [dist_triangle (f x) (g x) (a+b)]
  obtain ⟨N,hN⟩ := eventually_atTop.1 close
  exact ⟨N,fun m hm n hn => by
    linarith [hN m hm,hN n hn,dist_triangle_right (f m) (f n) (a+b)]⟩

end OMA.R_oeis_a284187_R1_H2_R1_H1_R1
