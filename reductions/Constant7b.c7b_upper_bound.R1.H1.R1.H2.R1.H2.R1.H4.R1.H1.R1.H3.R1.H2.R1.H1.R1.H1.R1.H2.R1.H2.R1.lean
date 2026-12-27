import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

open MeasureTheory

noncomputable section

private theorem extend_convergent_bound {x C : ℝ} (hC : 0 < C)
    (hconv : ∀ n : ℕ, let r := Real.convergent x n
      C / (r.den : ℝ) ^ 3 ≤ |x - (r : ℝ)|) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q →
      (q : ℝ) ^ (-(8 * (10 : ℝ) ^ 9 - 1)) < |x - (p : ℝ) / (q : ℝ)| := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / C)
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro p q hQ
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (le_max_left 2 N).trans hQ
  have hq : (0 : ℝ) < q := by linarith
  have hCN : 1 / C < (q : ℝ) :=
    hN.trans_le (by exact_mod_cast (le_max_right 2 N).trans hQ)
  have hCq : 1 / (q : ℝ) < C := by
    apply (div_lt_iff₀ hq).2
    simpa [mul_comm] using (div_lt_iff₀ hC).1 hCN
  let r : ℚ := Rat.divInt p (q : ℤ)
  have hr : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    change (Rat.divInt p (q : ℤ) : ℝ) = _
    rw [Rat.cast_divInt, Int.cast_natCast]
  have hd : r.den ≤ q :=
    Nat.le_of_dvd (by exact_mod_cast hq) (Int.natCast_dvd_natCast.mp (Rat.den_dvd p q))
  have hdq : (r.den : ℝ) ≤ q := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hpow : (q : ℝ) ^ (-(8 * (10 : ℝ) ^ 9 - 1)) ≤ 1 / (q : ℝ) ^ 4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ q by linarith)
      (show -(8 * (10 : ℝ) ^ 9 - 1) ≤ -(4 : ℝ) by norm_num)
    refine h.trans_eq ?_
    rw [Real.rpow_neg hq.le, one_div]
    exact congrArg Inv.inv (by simpa only [Nat.cast_ofNat] using Real.rpow_natCast (q : ℝ) 4)
  have hLegendre : 1 / (q : ℝ) ^ 4 < 1 / (2 * (r.den : ℝ) ^ 2) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    calc
      2 * (r.den : ℝ) ^ 2 ≤ 2 * (q : ℝ) ^ 2 := by gcongr
      _ < (q : ℝ) ^ 4 := by
        have h : (0 : ℝ) < (q : ℝ) ^ 2 - 2 := by nlinarith
        nlinarith [mul_pos h (pow_pos hq 2)]
  rw [← hr]
  by_contra! h
  obtain ⟨n, hn⟩ := Real.exists_rat_eq_convergent ((h.trans hpow).trans_lt hLegendre)
  have hbound := hconv n
  change C / ((Real.convergent x n).den : ℝ) ^ 3 ≤ _ at hbound
  rw [← hn] at hbound
  have hscale : 1 / (q : ℝ) ^ 4 < C / (r.den : ℝ) ^ 3 := by
    calc
      1 / (q : ℝ) ^ 4 = (1 / (q : ℝ)) / (q : ℝ) ^ 3 := by
        rw [div_div, ← pow_succ']
      _ < C / (q : ℝ) ^ 3 := div_lt_div_of_pos_right hCq (by positivity)
      _ ≤ C / (r.den : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left hC.le (by positivity) (by gcongr)
  exact (h.trans hpow).not_gt (hscale.trans_le hbound)

def H1 : Prop :=
  (2 * Real.sqrt 2) * (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 + t ^ 4)) =
    2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))

-- The eventual estimate at exponent 3 in arXiv:2610.26539 gives this bound on
-- convergents by multiplying the numerator and denominator by its threshold Q.
def H2 : Prop :=
  let period : ℝ := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    let r := Real.convergent period n
    C / (r.den : ℝ) ^ 3 ≤ |period - (r : ℝ)|

theorem main : H1 → H2 → OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hnorm
  let period : ℝ := 2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))
  change (2 * Real.sqrt 2) * (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 + t ^ 4)) =
    period at hnorm
  rintro ⟨C, hC, hconv⟩
  obtain ⟨Q, hQ, hgap⟩ := extend_convergent_bound (x := period) hC hconv
  exact ⟨Q, hQ, fun p q h => hnorm.symm ▸ hgap p q h⟩

end

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
