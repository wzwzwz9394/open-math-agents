import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private lemma parseval_of_orthonormal_cols {n d : ℕ} (Q : Fin n → Fin d → ℝ)
    (horth : ∀ i j : Fin d, ∑ x : Fin n, Q x i * Q x j = if i = j then 1 else 0)
    (w : Fin d → ℝ) :
    ∑ x : Fin n, (∑ i : Fin d, Q x i * w i) ^ 2 = ∑ i : Fin d, w i ^ 2 := by
  calc
    ∑ x : Fin n, (∑ i : Fin d, Q x i * w i) ^ 2
        = ∑ x : Fin n, ∑ i : Fin d, ∑ j : Fin d, (Q x i * Q x j) * (w i * w j) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ = ∑ i : Fin d, ∑ j : Fin d, (∑ x : Fin n, Q x i * Q x j) * (w i * w j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_mul]
    _ = ∑ i : Fin d, ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * (w i * w j) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [horth i j]
    _ = ∑ i : Fin d, w i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          simp [sq]

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n d q Q hq hn hd horth hnorm hip hasym
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hq1_ne : (q : ℝ) + 1 ≠ 0 := ne_of_gt hq1_pos
  let c : ℝ := ((q : ℝ) + 1) / Real.sqrt (q : ℝ)
  have hc2 : c ^ 2 = ((q : ℝ) + 1) ^ 2 / (q : ℝ) := by
    dsimp [c]
    rw [div_pow, Real.sq_sqrt (le_of_lt hq_pos)]
  let v : Fin n → Fin d → ℝ := fun x i => c * Q x i
  have hunit : ∀ x : Fin n, ∑ i : Fin d, v x i ^ 2 = 1 := by
    intro x
    have h1 : ∑ i : Fin d, v x i ^ 2 = c ^ 2 * ∑ i : Fin d, Q x i ^ 2 := by
      dsimp [v]
      simp_rw [mul_pow, ← Finset.mul_sum]
    rw [h1, hc2, hnorm x]
    field_simp
  have hdist_eq : ∀ x y : Fin n,
      ∑ i : Fin d, (v x i - v y i) ^ 2 = 2 - 2 * c ^ 2 * ∑ i : Fin d, Q x i * Q y i := by
    intro x y
    have h1 : ∑ i : Fin d, (v x i - v y i) ^ 2 =
        ∑ i : Fin d, ((v x i ^ 2 + v y i ^ 2) - (2 * c ^ 2) * (Q x i * Q y i)) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp [v]
      ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hunit x, hunit y]
    ring
  have hdist : ∀ x y : Fin n, x ≠ y →
      (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 - 2 / (q : ℝ) ^ 2) ∨
      (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 + 2 / (q : ℝ)) := by
    intro x y hxy
    rcases hip x y hxy with h1 | h2
    · left
      rw [hdist_eq x y, h1, hc2]
      field_simp
    · right
      rw [hdist_eq x y, h2, hc2]
      field_simp
      ring
  have hparseval : ∀ w : Fin d → ℝ,
      ∑ x : Fin n, (∑ i : Fin d, v x i * w i) ^ 2 =
        (((q : ℝ) + 1) ^ 2 / (q : ℝ)) * ∑ i : Fin d, w i ^ 2 := by
    intro w
    have h1 : ∑ x : Fin n, (∑ i : Fin d, v x i * w i) ^ 2 =
        c ^ 2 * ∑ x : Fin n, (∑ i : Fin d, Q x i * w i) ^ 2 := by
      calc
        ∑ x : Fin n, (∑ i : Fin d, v x i * w i) ^ 2
            = ∑ x : Fin n, (c * ∑ i : Fin d, Q x i * w i) ^ 2 := by
              apply Finset.sum_congr rfl
              intro x _
              congr 1
              dsimp [v]
              simp_rw [mul_assoc, ← Finset.mul_sum]
        _ = c ^ 2 * ∑ x : Fin n, (∑ i : Fin d, Q x i * w i) ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum]
    rw [h1, hc2,
      OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.parseval_of_orthonormal_cols
        Q horth w]
  have hiff : ∀ x y : Fin n,
      (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 + 2 / (q : ℝ)) ↔
        (∑ i : Fin d, Q x i * Q y i < 0) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      have h0 : ∑ i : Fin d, (v x i - v x i) ^ 2 = 0 := by simp
      have hgt : (0 : ℝ) < 2 + 2 / (q : ℝ) := by positivity
      have hqpos_norm : (0 : ℝ) < ∑ i : Fin d, Q x i * Q x i := by
        have hsq : ∑ i : Fin d, Q x i * Q x i = ∑ i : Fin d, Q x i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hsq, hnorm x]
        positivity
      constructor
      · intro h
        rw [h0] at h
        linarith
      · intro h
        linarith
    · rcases hip x y hxy with hpos | hneg
      · have hval : ∑ i : Fin d, (v x i - v y i) ^ 2 = 2 - 2 / (q : ℝ) ^ 2 := by
          rw [hdist_eq x y, hpos, hc2]
          field_simp
        have h1 : (0 : ℝ) < 2 / (q : ℝ) ^ 2 := by positivity
        have h2 : (0 : ℝ) < 2 / (q : ℝ) := by positivity
        have h3 : (0 : ℝ) < 1 / ((q : ℝ) * ((q : ℝ) + 1) ^ 2) := by positivity
        constructor
        · intro h
          rw [hval] at h
          linarith
        · intro h
          rw [hpos] at h
          linarith
      · have hval : ∑ i : Fin d, (v x i - v y i) ^ 2 = 2 + 2 / (q : ℝ) := by
          rw [hdist_eq x y, hneg, hc2]
          field_simp
          ring
        have h3 : (0 : ℝ) < 1 / ((q : ℝ) + 1) ^ 2 := by positivity
        constructor
        · intro _
          rw [hneg]
          linarith
        · intro _
          exact hval
  have hasym_v : ∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n,
        (∑ i : Fin d, (v (σ x) i - v (σ y) i) ^ 2 = 2 + 2 / (q : ℝ)) ↔
          (∑ i : Fin d, (v x i - v y i) ^ 2 = 2 + 2 / (q : ℝ))) →
      ∀ x : Fin n, σ x = x := by
    intro σ hσ
    apply hasym σ
    intro x y
    rw [← hiff (σ x) (σ y), ← hiff x y]
    exact hσ x y
  exact ⟨v, hq, hn, hd, hunit, hdist, hparseval, hasym_v⟩
