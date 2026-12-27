import OMAReductions.R_mo_50672_R1_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.R_mo_50672_R1_H3_R1_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_mo_50672_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro a b c start ha hb hc
  obtain ⟨na, da, hda, ea⟩ := ha
  obtain ⟨nb, db, hdb, eb⟩ := hb
  obtain ⟨nc, dc, hdc, ec⟩ := hc
  let A := PowerSeries.mk (fun n => a (start + n))
  let B := PowerSeries.mk (fun n => b (start + n))
  let C := PowerSeries.mk (fun n => c (start + n))
  have hSeries :
      PowerSeries.mk (fun n => a (start + n) + b (start + n) - c (start + n)) =
        A + B - C := by
    ext n
    simp [A, B, C]
  refine ⟨na * db * dc + da * nb * dc - da * db * nc, da * db * dc, ?_, ?_⟩
  · simpa only [Polynomial.mul_coeff_zero] using mul_ne_zero (mul_ne_zero hda hdb) hdc
  · change ((da * db * dc : Polynomial ℚ) : PowerSeries ℚ) *
      PowerSeries.mk (fun n => a (start + n) + b (start + n) - c (start + n)) =
      ((na * db * dc + da * nb * dc - da * db * nc : Polynomial ℚ) : PowerSeries ℚ)
    rw [hSeries]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub]
    calc
      (da.toPowerSeries * db.toPowerSeries * dc.toPowerSeries) * (A + B - C) =
          (da.toPowerSeries * A) * db.toPowerSeries * dc.toPowerSeries +
            da.toPowerSeries * (db.toPowerSeries * B) * dc.toPowerSeries -
            da.toPowerSeries * db.toPowerSeries * (dc.toPowerSeries * C) := by ring
      _ = _ := by rw [show da.toPowerSeries * A = na.toPowerSeries from ea,
        show db.toPowerSeries * B = nb.toPowerSeries from eb,
        show dc.toPowerSeries * C = nc.toPowerSeries from ec]

