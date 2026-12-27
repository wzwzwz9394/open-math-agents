import OMAReductions.R_oeis_a342843_R1_H2_R1


open OMA.S_oeis_a342843

private lemma convex_unitDisk : Convex ℝ {p : Point | distSq p (0, 0) ≤ 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq, distSq, sub_zero] at hx hy ⊢
  change (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 ≤ 1
  have h1 : (a * x.1 + b * y.1) ^ 2 + (a * x.2 + b * y.2) ^ 2 ≤
      (a + b) * (a * (x.1 ^ 2 + x.2 ^ 2) + b * (y.1 ^ 2 + y.2 ^ 2)) := by
    nlinarith [sq_nonneg (x.1 - y.1), sq_nonneg (x.2 - y.2), mul_nonneg ha hb]
  rw [hab, one_mul] at h1
  nlinarith

private lemma container_sub_unitDisk (m : ℕ) : container m ⊆ {p : Point | distSq p (0, 0) ≤ 1} := by
  unfold container
  split_ifs with hm
  · exact Set.Subset.rfl
  · apply convexHull_min _ convex_unitDisk
    rintro p ⟨j, rfl⟩
    simp only [Set.mem_setOf_eq, vertex, distSq, sub_zero]
    exact (Real.cos_sq_add_sin_sq _).le

theorem OMA.solution : OMA.R_oeis_a342843_R1_H2_R1.H1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold containerArea
    rw [if_neg (by decide : (3 : ℕ) ≠ 0)]
    have hangle : (2 * Real.pi / (3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
    rw [hangle, Real.sin_pi_sub, Real.sin_pi_div_three]
    push_cast
    ring
  · unfold containerArea
    rw [if_neg (by decide : (6 : ℕ) ≠ 0)]
    have hangle : (2 * Real.pi / (6 : ℕ) : ℝ) = Real.pi / 3 := by push_cast; ring
    rw [hangle, Real.sin_pi_div_three]
    push_cast
    ring
  · intro m hm
    unfold containerArea
    rcases hm with rfl | hm3
    · simp [Real.pi_pos]
    · rw [if_neg (by omega : m ≠ 0)]
      have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
      have hsin : 0 < Real.sin (2 * Real.pi / (m : ℝ)) := by
        apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
        rw [div_lt_iff₀ (by linarith)]
        nlinarith [Real.pi_pos]
      positivity
  · intro n hn2 m _ r c hc
    have hcenter : ∀ i : Fin n, distSq (c i) (0, 0) ≤ 1 := by
      intro i
      have hself : distSq (c i) (c i) ≤ r ^ 2 := by
        have hr0 : 0 < r := hc.1
        simp only [distSq, sub_self]
        nlinarith
      exact container_sub_unitDisk m (hc.2.1 i (c i) hself)
    refine ⟨?_, hcenter⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by intro h; have hv : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hsep := hc.2.2 i0 i1 hne
    have hc0 := hcenter i0
    have hc1 := hcenter i1
    simp only [distSq, sub_zero] at hsep hc0 hc1
    have h4 : 4 * r ^ 2 ≤ 4 := by
      nlinarith [sq_nonneg ((c i0).1 + (c i1).1), sq_nonneg ((c i0).2 + (c i1).2)]
    have hr0 : 0 < r := hc.1
    nlinarith

