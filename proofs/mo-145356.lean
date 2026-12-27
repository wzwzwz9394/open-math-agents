import OMAStatements.S_mo_145356
import Mathlib.Tactic

open OMA.S_mo_145356 Finset

private instance (k : ℕ) : Decidable (Fits k) := by unfold Fits; infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_fit : (List.finRange 33).all (fun k => decide (Fits k.val)) = true := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem check_ratios : (List.finRange 32).all
    (fun k => decide (2*20^k.val*weight (k.val+1) = 5*17^k.val*weight k.val)) = true := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_145356.main := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_,?_,?_⟩
  · simpa [List.all_eq_true] using check_fit
  · unfold FitLowerBound
    decide +kernel
  · simpa [List.all_eq_true] using check_ratios
  · intro p hp
    have h0 : moment 0 = 144161 := by decide +kernel
    have h1 : moment 1 = 887180 := by decide +kernel
    have h2 : moment 2 = 6344264 := by decide +kernel
    have hm : mean = (887180 : ℝ)/144161 := by norm_num [mean,h0,h1]
    have hv : variance = (6344264 : ℝ)/144161 - ((887180 : ℝ)/144161)^2 := by
      norm_num [variance,hm,h0,h2]
    have hs : 0 ≤ ∑ i : Fin 32, (p i - (1:ℝ)/5)^2 := sum_nonneg fun _ _ => sq_nonneg _
    have hex (i : Fin 32) : (p i - (1:ℝ)/5)^2 =
        -(p i*(1-p i)) + 3/5*p i + 1/25 := by ring
    simp_rw [hex] at hs
    rw [sum_add_distrib,sum_add_distrib,sum_neg_distrib,← mul_sum,hp,hm] at hs
    norm_num at hs
    rw [hv]
    linarith
