import OMAReductions.R_Erdos357_erdos_357_variants_monotone_parts_i_R3_H2_R1

open Finset
open scoped ComplexConjugate

theorem OMA.solution : OMA.R_Erdos357_erdos_357_variants_monotone_parts_i_R3_H2_R1.H1 := by
  intro q hq u v
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((u - v : ℤ) : ℂ) / (q : ℂ))
  have hterm : ∀ r : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (u : ℂ) / (q : ℂ)) *
        conj (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (v : ℂ) / (q : ℂ))) = ζ ^ r := by
    intro r
    rw [← Complex.exp_conj]
    have hconj : conj (2 * Real.pi * Complex.I * (r : ℂ) * (v : ℂ) / (q : ℂ)) =
        -(2 * Real.pi * Complex.I * (r : ℂ) * (v : ℂ) / (q : ℂ)) := by
      simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    rw [hconj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum : (∑ r ∈ range q,
      (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (u : ℂ) / (q : ℂ)) *
        conj (Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (v : ℂ) / (q : ℂ)))).re) =
      (∑ r ∈ range q, ζ ^ r).re := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hterm r]
  rw [hsum]
  by_cases hζ : ζ = 1
  · rw [hζ]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, Complex.natCast_re]
    split_ifs
    · exact le_rfl
    · positivity
  · have huv : u ≠ v := by
      intro h
      apply hζ
      simp [ζ, h]
    rw [if_neg huv]
    have hpow : ζ ^ q = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (q : ℂ) * (2 * Real.pi * Complex.I * ((u - v : ℤ) : ℂ) / (q : ℂ)) =
          ((u - v : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hqC]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (u - v)
    rw [geom_sum_eq hζ, hpow, sub_self, zero_div, Complex.zero_re]
