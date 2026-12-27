import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @xterLeVrai
-- Step H3 of the reduction by @bigdegenenergy (#376880).

open Finset MeasureTheory
open scoped Classical

private theorem transfer {Ω : Type} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A S : Set Ω) {ι : Type} [Fintype ι] (C : ι → Set Ω)
    (sub : ∀ i, C i ⊆ A) (c ε : ℝ) (he : 0 < ε) :
    let m := ∑ i, μ.real (C i)
    μ.real A * (∑ i, ∑ j, μ.real (C i ∩ C j)) - m ^ 2 ≤ (ε * m) ^ 2 →
    c * μ.real A ≤ μ.real (A ∩ S) →
    (c - ε) * m ≤ ∑ i, μ.real (C i ∩ S) := by
  intro m hv hc
  let a := μ.real A
  let t := ∑ i, μ.real (C i ∩ S)
  have hm : 0 ≤ m := sum_nonneg fun i _ => measureReal_nonneg
  have ht : 0 ≤ t := sum_nonneg fun i _ => measureReal_nonneg
  rcases hm.eq_or_lt with hz | hm'
  · rw [← hz, mul_zero]; exact ht
  have ha : 0 < a := by
    by_contra! h
    exact hm'.not_ge (sum_nonpos fun i _ => (measureReal_mono (sub i)).trans h)
  let I (U : Set Ω) : Ω → ℝ := fun x => if x ∈ U then 1 else 0
  let E : (Ω → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ x, μ.real {x} * f x
      map_add' := by intros; simp [mul_add, sum_add_distrib]
      map_smul' := by intros; simp [Finset.mul_sum, mul_left_comm] }
  have EI (U : Set Ω) : E (I U) = μ.real U := by
    change (∑ x, μ.real {x} * (if x ∈ U then 1 else 0)) = _
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter]
    rw [sum_measureReal_singleton]
    congr 1
    ext; simp
  have inter (U V : Set Ω) : I U * I V = I (U ∩ V) := by
    ext x
    by_cases hx : x ∈ U <;> simp [I,hx]
  let F := ∑ i, I (C i)
  have EF : E F = m := by simp only [F, map_sum, EI, m]
  have ET : E (F * I S) = t := by simp only [F, sum_mul, inter, map_sum, EI, t]
  have EV : E (F * F) = ∑ i, ∑ j, μ.real (C i ∩ C j) := by
    unfold F
    rw [Finset.sum_mul, map_sum]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum, map_sum]
    exact sum_congr rfl fun j _ => by rw [inter, EI]
  -- On A the integrand is (a F - m + ε m 1_S)^2, and it vanishes off A.
  let r := ε * m
  have hr : 0 < r := mul_pos he hm'
  have bound : 0 ≤ E ((a^2) • (F * F) - (2*a*m) • F + (m^2) • I A +
      (2*r*a) • (F * I S) - (2*r*m) • I (A ∩ S) + (r^2) • I (A ∩ S)) := by
    apply sum_nonneg
    intro x _
    apply mul_nonneg measureReal_nonneg
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    by_cases hA : x ∈ A
    · by_cases hS : x ∈ S
      · simp [I,hA,hS]
        nlinarith [sq_nonneg (a * F x - m + r)]
      · simp [I,hA,hS]
        nlinarith [sq_nonneg (a * F x - m)]
    · have hF : F x = 0 := by
        rw [show F x = ∑ i, I (C i) x by simp [F, Finset.sum_apply]]
        exact sum_eq_zero fun i _ => if_neg (fun hi => hA (sub i hi))
      simp [I,hF,hA]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, EF, ET, EV, EI] at bound
  have hB : μ.real (A ∩ S) ≤ a := measureReal_mono Set.inter_subset_left
  change a * _ - m ^ 2 ≤ r ^ 2 at hv
  change c * a ≤ _ at hc
  change (c - ε) * m ≤ t
  by_contra! h
  have lt : a * t < m * μ.real (A ∩ S) - a * r := by
    calc
      a * t < a * ((c - ε) * m) := mul_lt_mul_of_pos_left h ha
      _ = m * (c * a) - a * r := by dsimp [r]; ring
      _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left hc hm) le_rfl
  change 0 ≤ a^2 * _ - 2*a*m*m + m^2*a + 2*r*a*t - 2*r*m*μ.real (A ∩ S) +
    r^2*μ.real (A ∩ S) at bound
  linarith only [bound, mul_le_mul_of_nonneg_left hv ha.le,
    mul_le_mul_of_nonneg_left hB (sq_nonneg r), mul_lt_mul_of_pos_left lt hr]

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro n p A S ι inst C sub c ε he
  letI : MeasurableSingletonClass (SimpleGraph (Fin n)) := by
    constructor
    intro G
    have h := SimpleGraph.measurable_edgeSet (measurableSet_singleton G.edgeSet)
    simpa [Set.preimage, SimpleGraph.edgeSet_inj] using h
  exact transfer (SimpleGraph.binomialRandom (Fin n) p) A S C sub c ε he
