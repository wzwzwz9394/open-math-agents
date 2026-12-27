import OMAReductions.R_rational_matrix_zero_word_polynomial_R1_H2_R1

-- Credit: @damred

open OMA.S_rational_matrix_zero_word_polynomial

namespace SingularLetter

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/110fdc13a451cf31f9803b581f046768d070b4ba/reductions/rational-matrix-zero-word-polynomial.R1.lean (via LTS Wiki)
-- Credit: @ywb10150011 for the three conversion lemmas.
private lemma fin_foldl_add_eq_sum :
    ∀ {d : ℕ} (f : Fin d → ℚ) (acc : ℚ),
      Fin.foldl d (fun s k => s + f k) acc = acc + ∑ k : Fin d, f k
  | 0, _, acc => by simp
  | d + 1, f, acc => by
    rw [Fin.foldl_succ, fin_foldl_add_eq_sum (fun k => f k.succ) (acc + f 0), Fin.sum_univ_succ]
    ring

private lemma mul_eq_matrix_mul {d : ℕ} (A B : M d) :
    Matrix.of (mul A B) = Matrix.of A * Matrix.of B := by
  ext i j
  simp only [Matrix.of_apply, mul, Matrix.mul_apply, fin_foldl_add_eq_sum, zero_add]

private lemma one_eq_matrix_one (d : ℕ) :
    Matrix.of (one d) = (1 : Matrix (Fin d) (Fin d) ℚ) := by
  ext i j
  simp [one, Matrix.one_apply]

/-- A zero determinant at the end of the left fold, starting with a
nonsingular accumulator, must come from a singular letter. -/
theorem singular_factor {d m : ℕ} (A : Fin m → M d)
    (w : List (Fin m)) (P : M d) (hp : (Matrix.of P).det ≠ 0)
    (hz : (Matrix.of (w.foldl (fun Q a => mul Q (A a)) P)).det = 0) :
    ∃ a : Fin m, (Matrix.of (A a)).det = 0 := by
  induction w generalizing P with
  | nil => exact (hp hz).elim
  | cons a w ih =>
    by_cases h : (Matrix.of (A a)).det = 0
    · exact ⟨a, h⟩
    · refine ih (mul P (A a)) ?_ hz
      rw [mul_eq_matrix_mul, Matrix.det_mul]
      exact mul_ne_zero hp h

theorem short {d m : ℕ} (hd : 2 ≤ d) (A : Fin m → M d) (w : List (Fin m))
    (hw : IsZero (word A w)) :
    ∃ a : Fin m, (Matrix.of (word A [a])).det = 0 := by
  letI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hw0 : Matrix.of (word A w) = (0 : Matrix (Fin d) (Fin d) ℚ) := by
    ext i j
    exact hw i j
  have hz : (Matrix.of (word A w)).det = 0 := by rw [hw0, Matrix.det_zero]
  have hi : (Matrix.of (one d)).det ≠ 0 := by rw [one_eq_matrix_one, Matrix.det_one]; exact one_ne_zero
  obtain ⟨a, ha⟩ := singular_factor A w (one d) hi hz
  refine ⟨a, ?_⟩
  change (Matrix.of (mul (one d) (A a))).det = 0
  rw [mul_eq_matrix_mul, one_eq_matrix_one, one_mul, ha]

end SingularLetter

theorem OMA.solution : OMA.R_rational_matrix_zero_word_polynomial_R1_H2_R1.H2 := by
  refine ⟨1, 0, ?_⟩
  rintro d m A hd _ _ ⟨w, hw⟩
  obtain ⟨a, ha⟩ := SingularLetter.short hd A w hw
  exact ⟨[a], by simp, ha⟩
