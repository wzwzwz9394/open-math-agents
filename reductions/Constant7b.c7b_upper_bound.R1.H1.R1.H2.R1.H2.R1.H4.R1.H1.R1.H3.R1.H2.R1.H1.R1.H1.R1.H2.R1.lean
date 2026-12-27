import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

open MeasureTheory Filter
open scoped Topology

noncomputable section

def H1 : Prop :=
  let halfPeriod : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  let fullPeriod : ℝ := (2 * Real.sqrt 2) * (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 + t ^ 4))
  fullPeriod = 2 * halfPeriod

-- A fixed-exponent case of Chudnovsky, arXiv:2610.26539, Theorem 1.1.
-- H1 and the equality of the interval and open-set integrals identify fullPeriod
-- with QuadraticPi.Lemniscate.Omega.
-- The external declaration is QuadraticPi.Omega_eventual_rational_lower_bound.
def H2 : Prop :=
  let fullPeriod : ℝ := (2 * Real.sqrt 2) * (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 + t ^ 4))
  ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q →
    (q : ℝ) ^ (-(8 * (10 : ℝ) ^ 9 - 1)) < |fullPeriod - (p : ℝ) / (q : ℝ)|

private theorem gap_irrational {x exponent : ℝ} {Q : ℕ} (hQ : 2 ≤ Q)
    (hgap : ∀ (p : ℤ) (q : ℕ), Q ≤ q →
      (q : ℝ) ^ (-exponent) < |x - (p : ℝ) / (q : ℝ)|) : Irrational x := by
  apply (irrational_iff_ne_rational x).mpr
  intro a b hb hx
  have hbabs : 0 < b.natAbs := Int.natAbs_pos.mpr hb
  let q := Q * b.natAbs
  let p : ℤ := (Q : ℤ) * b.sign * a
  have hQq : Q ≤ q := Nat.le_mul_of_pos_right Q hbabs
  have hq : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hsign : b.sign * b = (b.natAbs : ℤ) := Int.sign_mul_self_eq_natAbs b
  have hpq : (p : ℝ) / (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    apply (div_eq_div_iff hq.ne' (by exact_mod_cast hb)).mpr
    dsimp [p, q]
    push_cast
    have hs : (b.sign : ℝ) * (b : ℝ) = (b.natAbs : ℝ) := by
      simpa only [Int.cast_mul, Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℝ)) hsign
    calc
      (Q : ℝ) * (b.sign : ℝ) * (a : ℝ) * (b : ℝ) =
          (a : ℝ) * ((Q : ℝ) * ((b.sign : ℝ) * (b : ℝ))) := by ring
      _ = _ := by rw [hs]
  have hbad := hgap p q hQq
  rw [hpq, hx, sub_self, abs_zero] at hbad
  exact (not_lt_of_ge (Real.rpow_nonneg hq.le _)) hbad

theorem main : H1 → H2 → OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hnorm
  rintro ⟨Q, hQ, hgap⟩
  let halfPeriod : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  let fullPeriod : ℝ := (2 * Real.sqrt 2) * (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 + t ^ 4))
  change fullPeriod = 2 * halfPeriod at hnorm
  change ∀ (p : ℤ) (q : ℕ), Q ≤ q →
    (q : ℝ) ^ (-(8 * (10 : ℝ) ^ 9 - 1)) < |fullPeriod - (p : ℝ) / (q : ℝ)| at hgap
  change Irrational halfPeriod ∧ ¬ LiouvilleWith (8 * (10 : ℝ) ^ 9) halfPeriod
  constructor
  · have hirr := gap_irrational hQ hgap
    rw [hnorm] at hirr
    have hirr' : Irrational (((2 : ℕ) : ℝ) * halfPeriod) := hirr
    exact (irrational_natCast_mul_iff.mp hirr').2
  · intro hl
    have hfull : LiouvilleWith (8 * (10 : ℝ) ^ 9) fullPeriod := by
      rw [hnorm]
      exact hl.nat_mul (n := 2) (by decide)
    have hf := hfull.frequently_lt_rpow_neg (q := 8 * (10 : ℝ) ^ 9 - 1) (by norm_num)
    obtain ⟨q, ⟨p, _, hlt⟩, hq⟩ := (hf.and_eventually (eventually_ge_atTop Q)).exists
    exact (not_lt_of_ge hlt.le) (hgap p q hq)

end

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
