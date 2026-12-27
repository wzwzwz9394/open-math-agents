import OMAStatements.S_oeis_a337950
import Mathlib.Algebra.Ring.GeomSum

open PowerSeries Finset Nat Dvd.dvd OMA.S_oeis_a337950

theorem OMA.solution : type_of% @OMA.S_oeis_a337950.main := by
  intro A h n k _
  have t j (d : ¬4 ∣ j) : 5 ∣ coeff j thetaF := by
    simp [thetaF]
    split_ifs <;> simp_all
    exact .mul_left (by simpa using (not_even_iff_odd.1 fun ⟨q, c⟩ => d ⟨q ^ 2, by grind⟩).add_dvd_pow_add_pow (4 : ℤ) 1) _
  rw [Int.modEq_zero_iff_dvd]
  have d : ¬4 ∣ 4 * n + k := by lia
  generalize 4 * n + k = m at d
  induction m using Nat.strongRecOn with | _ m i =>
  obtain _ | m := m; · lia
  have e : 5 ∣ coeff (m + 1) (thetaF * A) := by simp [h.2, negXDeriv, (t _ d).mul_left]
  rw [coeff_mul, sum_antidiagonal_succ, dvd_add_left] at e
  · simpa [thetaF] using e
  apply dvd_sum;intro p q
  simp at q
  grind [mul_left,mul_right]
