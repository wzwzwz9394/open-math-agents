import OMAReductions.R_hartree_fock_binds_a_negative_atomic_ion_R1_H3_R1_H1_R1

/-! A weighted square bound on the coherence makes the quartic estimate
coefficientwise nonnegative in the three populations. -/

-- Step hartree-fock-binds-a-negative-atomic-ion.R1.H3.R1.H1.R1.H2
-- Credit: @qwe75983 with OpenAI Codex

private lemma coherence (x y : ℂ) :
    -(144 * Complex.normSq x + Complex.normSq y) ≤ 24 * (starRingEnd ℂ x * y).re ∧
    24 * (starRingEnd ℂ x * y).re ≤ 144 * Complex.normSq x + Complex.normSq y := by
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  constructor
  · nlinarith [sq_nonneg (12*x.re + y.re), sq_nonneg (12*x.im + y.im)]
  · nlinarith [sq_nonneg (12*x.re - y.re), sq_nonneg (12*x.im - y.im)]

private lemma lower (a b p d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (ht : a+b+p = 1) (hneg : -(144*a+b) ≤ 24*d) (hpos : 24*d ≤ 144*a+b) :
    4134560000200 ≤ 3889642828539612*a^2+46283300273064*b^2+4057749426871216*a*b
      -30889925371872*a*d+39213712672704*b*d+4159963027992*p^2
      +2*p*(2013286304090392*a+28614282053336*d+5599270502264*b) := by
  calc
    (4134560000200 : ℝ) = 4134560000200*(a+b+p)^2 := by rw [ht]; ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hpos ha, mul_le_mul_of_nonneg_left hneg hb,
        mul_le_mul_of_nonneg_left hneg hp, sq_nonneg a, sq_nonneg b, sq_nonneg p,
        mul_nonneg ha hb, mul_nonneg ha hp, mul_nonneg hb hp]

theorem OMA.solution : OMA.R_hartree_fock_binds_a_negative_atomic_ion_R1_H3_R1_H1_R1.H2 := by
  intro q h a b p d
  have hab : a + b ≤ 1 := by
    unfold a b
    rw [← h, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact add_le_add le_rfl (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
  refine lower a b p d (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (by unfold p; linarith)
    (by unfold p; ring) ?_ ?_
  · simpa only [a, b, d, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.mul_sum] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => (coherence (q (i,0)) (q (i,1))).1)
  · simpa only [a, b, d, Finset.sum_add_distrib, Finset.mul_sum] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => (coherence (q (i,0)) (q (i,1))).2)
