import OMAReductions.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H2_R1_H2_R1

open OMA.S_minimum_symmetric_qubit_code_three_errors
open OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_minimum_symmetric_qubit_code_three_errors_R1_H2_R1_H2_R1_H2_R1.H1 := by
  rintro ⟨U, hnorm, hkl⟩
  have hsqrt_ne : ∀ k : ℕ, k ≤ 33 → ((Real.sqrt ((33 : ℕ).choose k : ℝ) : ℝ) : ℂ) ≠ 0 := by
    intro k hk
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.choose_pos hk)))
  refine ⟨fun a k => ((Real.sqrt ((33 : ℕ).choose k.1 : ℝ) : ℝ) : ℂ) * U a k.1, ?_, ?_⟩
  · intro a b
    have hsum :
        (∑ k : Fin 34,
          star (((Real.sqrt ((33 : ℕ).choose k.1 : ℝ) : ℝ) : ℂ) * U a k.1) *
            (((Real.sqrt ((33 : ℕ).choose k.1 : ℝ) : ℝ) : ℂ) * U b k.1)) =
        ∑ k ∈ Finset.range 34, ((33 : ℕ).choose k : ℂ) * (star (U a k) * U b k) := by
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        star (((Real.sqrt ((33 : ℕ).choose k : ℝ) : ℝ) : ℂ) * U a k) *
          (((Real.sqrt ((33 : ℕ).choose k : ℝ) : ℝ) : ℂ) * U b k)) 34]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal]
      have hsq : ((Real.sqrt ((33 : ℕ).choose k : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt ((33 : ℕ).choose k : ℝ) : ℝ) : ℂ) = ((33 : ℕ).choose k : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      calc
        star (U a k) * ((Real.sqrt ((33 : ℕ).choose k : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt ((33 : ℕ).choose k : ℝ) : ℝ) : ℂ) * U b k)
            = (((Real.sqrt ((33 : ℕ).choose k : ℝ) : ℝ) : ℂ) *
                ((Real.sqrt ((33 : ℕ).choose k : ℝ) : ℝ) : ℂ)) * (star (U a k) * U b k) := by ring
        _ = ((33 : ℕ).choose k : ℂ) * (star (U a k) * U b k) := by rw [hsq]
    rw [hsum]
    exact hnorm a b
  · intro P hP
    obtain ⟨lam, hlam⟩ := hkl P hP
    refine ⟨lam, fun a b => ?_⟩
    have hfun : ∀ c : Fin 2,
        (fun x : Fin 33 → Bool =>
          let k := (Finset.univ.filter (fun i : Fin 33 => x i = true)).card
          (((Real.sqrt ((33 : ℕ).choose k : ℝ) : ℝ) : ℂ) * U c k) /
            ((Real.sqrt ((33 : ℕ).choose k : ℝ) : ℝ) : ℂ)) =
        (fun x : Fin 33 → Bool =>
          U c (Finset.univ.filter (fun i : Fin 33 => x i = true)).card) := by
      intro c
      funext x
      dsimp only
      have hk : (Finset.univ.filter (fun i : Fin 33 => x i = true)).card ≤ 33 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin 33)
      exact mul_div_cancel_left₀ _ (hsqrt_ne _ hk)
    simpa only [hfun] using hlam a b
