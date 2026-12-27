import OMAReductions.R_mo_429783_R1_H1_R1
import Mathlib

-- Reduction mo-429783.R1.H1.R1.H2.R1 of step mo-429783.R1.H1.R1.H2
-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/184278
-- Source: https://arxiv.org/abs/2212.10867

/-!
# Squared gaps from exceptional short intervals

Following the exceptional-set method of Stadlmann, section 1.2, we use
additive intervals (y,y+h] and count integer starts up to 2n globally.
H1 handles the long lengths. H2 is the remaining uniform estimate on
shorter lengths, stated with exponent 1.24 to allow a harmonic loss.
These are analytic inputs, not proved here.

For each length h the half-open gaps contribute disjoint intervals
of starts. Bertrand's postulate bounds even the last right endpoint.
-/

namespace OMA.R_mo_429783_R1_H1_R1_H2_R1
open Filter Finset

/-- A prime in each long interval, uniformly for starts below 2n. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (n:ℝ) ^ (3/5:ℝ) ≤ h →
    ∀ y < 2*n, Nat.primeCounting y < Nat.primeCounting (y+h)

/-- Exceptional starts for shorter lengths. The shift by one includes h = 0. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, (h:ℝ) < (n:ℝ) ^ (3/5:ℝ) →
    ((h:ℝ)+1) * (((range (2*n)).filter fun y =>
      Nat.primeCounting y = Nat.primeCounting (y+h)).card : ℝ) ≤
      B * (n:ℝ) ^ (31/25:ℝ)

lemma pair_count (d : ℕ) : d^2 ≤ 2 * ∑ h ∈ range d, (d-h) := by
  have he : (∑ h ∈ range d, (d-h)) + (∑ h ∈ range d, h) = d^2 := by
    rw [← sum_add_distrib]
    exact (sum_congr rfl fun h hh => Nat.sub_add_cancel
      (mem_range.mp hh).le).trans (by simp [sq])
  have hb := (sum_range_id_mul_two d).trans_le
    (Nat.mul_le_mul_left d (Nat.sub_le d 1))
  rw [← sq] at hb
  omega

lemma count_gap (i y : ℕ) (ha : Nat.nth Nat.Prime i ≤ y)
    (hb : y < Nat.nth Nat.Prime (i+1)) : y.primeCounting = i+1 := by
  change Nat.count Nat.Prime (y+1) = i+1
  apply le_antisymm
  · exact (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mpr hb
  · exact Nat.succ_le_of_lt (lt_of_not_ge fun h =>
      (Nat.not_succ_le_self y) (((Nat.count_le_iff_le_nth
        Nat.infinite_setOfPred_prime).mp h).trans ha))

lemma right_bound (n i : ℕ) (hn : 0 < n) (hi : i < n.primeCounting) :
    Nat.nth Nat.Prime (i+1) ≤ 2*n := by
  obtain ⟨q,hq,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
  have hm : i+1 ≤ Nat.count Nat.Prime q :=
    le_trans hi (Nat.count_monotone Nat.Prime hlo)
  exact ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hm).trans
    ((Nat.nth_count hq).le.trans hhi)

lemma fixed_length (n h : ℕ) (hn : 0 < n) :
    let p := Nat.nth Nat.Prime
    (∑ i ∈ range n.primeCounting, (p (i+1)-p i-h)) ≤
      ((range (2*n)).filter fun y => Nat.primeCounting y = Nat.primeCounting (y+h)).card := by
  intro p
  let T := fun i => Ico (p i) (p (i+1)-h)
  have hv {i y : ℕ} (hy : y ∈ T i) :
      y.primeCounting = i+1 ∧ (y+h).primeCounting = i+1 ∧ y < p (i+1) := by
    obtain ⟨ha,hb⟩ := mem_Ico.mp hy
    exact ⟨count_gap i y ha (by change y < p (i+1); omega),
      count_gap i (y+h) (ha.trans (Nat.le_add_right _ _)) (by change y+h < p (i+1); omega),
      by omega⟩
  have hd : (↑(range n.primeCounting) : Set ℕ).PairwiseDisjoint T := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun y hi hj => hij ?_
    exact Nat.succ.inj ((hv hi).1.symm.trans (hv hj).1)
  calc
    _ = ((range n.primeCounting).biUnion T).card := by
      rw [card_biUnion hd]
      refine sum_congr rfl fun i _ => ?_
      simp only [T,Nat.card_Ico]
      omega
    _ ≤ _ := by
      apply card_le_card
      intro y hy
      obtain ⟨i,hi,hyi⟩ := mem_biUnion.mp hy
      obtain ⟨ha,hb,hc⟩ := hv hyi
      exact mem_filter.mpr ⟨mem_range.mpr (hc.trans_le
        (right_bound n i hn (mem_range.mp hi))),ha.trans hb.symm⟩

lemma square_count (n : ℕ) (hn : 0 < n) :
    let p := Nat.nth Nat.Prime
    (∑ i ∈ range n.primeCounting, (p (i+1)-p i)^2) ≤
      2 * ∑ h ∈ range (2*n), ((range (2*n)).filter fun y =>
        Nat.primeCounting y = Nat.primeCounting (y+h)).card := by
  intro p
  let d := fun i => p (i+1)-p i
  calc
    _ ≤ ∑ i ∈ range n.primeCounting, 2 * ∑ h ∈ range (2*n), (d i-h) := by
      refine sum_le_sum fun i hi => (pair_count (d i)).trans (Nat.mul_le_mul_left _ ?_)
      have hd : d i ≤ 2*n :=
        (Nat.sub_le _ _).trans (right_bound n i hn (mem_range.mp hi))
      exact sum_le_sum_of_subset (range_mono hd)
    _ ≤ _ := by
      rw [← mul_sum,sum_comm]
      exact Nat.mul_le_mul_left _ (sum_le_sum fun h _ => fixed_length n h hn)

lemma harmonic_loss (n : ℕ) (hn : 0 < n) :
    (∑ h ∈ range (2*n), ((h:ℝ)+1)⁻¹) ≤ 102 * (n:ℝ) ^ (1/100:ℝ) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he : (∑ h ∈ range (2*n), ((h:ℝ)+1)⁻¹) = (harmonic (2*n) : ℝ) := by
    simp [harmonic]
  refine he.le.trans ((harmonic_le_one_add_log (2*n)).trans ?_)
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity)]
  have h₀ := Real.one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/100)
  have h₁ := Real.log_le_rpow_div (by positivity : (0:ℝ) ≤ n) (by norm_num : (0:ℝ) < 1/100)
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith

theorem main : H1 → H2 → OMA.R_mo_429783_R1_H1_R1.H2 := by
  intro hlong hshort
  obtain ⟨B,hB,hsmall⟩ := hshort
  refine ⟨204 * B, ?_⟩
  filter_upwards [hlong,hsmall,eventually_gt_atTop 0] with n hl hs hn
  let E := fun h : ℕ => ((range (2*n)).filter fun y =>
    Nat.primeCounting y = Nat.primeCounting (y+h)).card
  have he (h : ℕ) : (E h : ℝ) ≤ B * (n:ℝ) ^ (31/25:ℝ) * ((h:ℝ)+1)⁻¹ := by
    by_cases lt : (h:ℝ) < (n:ℝ) ^ (3/5:ℝ)
    · rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
      exact hs h lt
    · have hz : E h = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_of_forall_notMem
        intro y hy
        obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
        exact (hl h (le_of_not_gt lt) y (mem_range.mp hy₁)).ne hy₂
      rw [hz,Nat.cast_zero]
      positivity
  calc
    _ ≤ 2 * ∑ h ∈ range (2*n), (E h : ℝ) := by
      exact_mod_cast square_count n hn
    _ ≤ 2 * ∑ h ∈ range (2*n), B * (n:ℝ) ^ (31/25:ℝ) * ((h:ℝ)+1)⁻¹ :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => he h) (by norm_num)
    _ ≤ 2 * (B * (n:ℝ) ^ (31/25:ℝ) * (102 * (n:ℝ) ^ (1/100:ℝ))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (harmonic_loss n hn) (by positivity)) (by norm_num)
    _ = _ := by
      rw [show (5/4:ℝ) = 31/25 + 1/100 by norm_num,Real.rpow_add (by positivity : (0:ℝ) < n)]
      ring

end OMA.R_mo_429783_R1_H1_R1_H2_R1
