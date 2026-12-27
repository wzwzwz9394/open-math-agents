import OMAReductions.R_mo_504306_R2_H1_R1_H1_R1_H1_R1

-- Credit: @damred. The discriminant is homogeneous of degree four.
-- Its five coefficients have absolute values summing to 54.
private lemma discr_bound (P : Cubic ℤ) (M : ℕ)
    (ha : P.a.natAbs ≤ M) (hb : P.b.natAbs ≤ M)
    (hc : P.c.natAbs ≤ M) (hd : P.d.natAbs ≤ M) :
    P.discr.natAbs ≤ 54 * M ^ 4 := by
  have triangle (x y z w v : ℤ) :
      (x - y - z - w + v).natAbs ≤
        x.natAbs + y.natAbs + z.natAbs + w.natAbs + v.natAbs := by
    have h₁ := Int.natAbs_sub_le x y
    have h₂ := Int.natAbs_sub_le (x - y) z
    have h₃ := Int.natAbs_sub_le (x - y - z) w
    have h₄ := Int.natAbs_add_le (x - y - z - w) v
    omega
  unfold Cubic.discr
  refine (triangle _ _ _ _ _).trans ?_
  simp only [Int.natAbs_mul, Int.natAbs_pow,
    show (4 : ℤ).natAbs = 4 from rfl, show (27 : ℤ).natAbs = 27 from rfl,
    show (18 : ℤ).natAbs = 18 from rfl]
  calc
    _ ≤ M ^ 2 * M ^ 2 + 4 * M * M ^ 3 + 4 * M ^ 3 * M +
        27 * M ^ 2 * M ^ 2 + 18 * M * M * M * M := by gcongr
    _ = 54 * M ^ 4 := by ring

theorem OMA.solution : OMA.R_mo_504306_R2_H1_R1_H1_R1_H1_R1.H4 := by
  intro P hp
  apply discr_bound
  · rw [hp, Int.natAbs_one]
    exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
