import OMAReductions.R_oeis_a330411_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A negative value in the first half would violate the lower bound
after t more doublings. A zero start would then force U to double at
least t times, violating its upper bound. -/

theorem OMA.solution : OMA.R_oeis_a330411_R1_H1_R1.H2 := by
  intro p t c D U hp bounds step
  have decay (i j : ℕ) (h : i+j ≤ 2*t) : D (i+j) ≤ 2^j * D i := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨hc, hD, _⟩ := step (i+j) (by omega)
      rw [← Nat.add_assoc, hD, pow_succ]
      have hpc : 0 ≤ (p:ℤ)*c (i+j) := mul_nonneg (by positivity) hc
      linarith [ih (by omega)]
  have first (i : ℕ) (hi : i ≤ t) : 0 ≤ D i := by
    by_contra! hn
    have hlt := (bounds (i+t) (by omega)).1
    have hle := mul_le_mul_of_nonneg_left (show D i ≤ -1 by omega)
      (by positivity : (0:ℤ) ≤ 2^t)
    linarith [decay i t (by omega)]
  by_contra! h0
  have grow (i : ℕ) (hi : i ≤ t) : 2^i ≤ U i := by
    induction i with
    | zero =>
      have := (bounds 0 (by omega)).2.1
      rw [pow_zero]
      omega
    | succ i ih =>
      obtain ⟨hc, hD, hU⟩ := step i (by omega)
      have hle : D i ≤ 0 := by
        simpa using (decay 0 i (by omega)).trans
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0)
      have hz : c i = 0 := by
        by_contra hn
        have hpos : 0 < (p:ℤ)*c i := mul_pos (by positivity) (by omega)
        linarith [first (i+1) hi]
      rw [pow_succ]
      linarith [hU hz, ih (by omega)]
  exact (bounds t (by omega)).2.2.not_ge (grow t le_rfl)
