import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

private lemma pow_three_eq_one_of_braid {n : ℕ} (U D : Matrix (Fin n) (Fin n) ℚ)
    (hU2 : U * U = 1) (hD2 : D * D = 1) (hbraid : U * D * U = D * U * D) :
    (U * D) ^ 3 = 1 := by
  have h1 : (U * D) ^ 3 = (U * D * U) * (D * U * D) := by
    simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  rw [h1, hbraid]
  calc
    D * U * D * (D * U * D)
        = D * U * ((D * D) * U) * D := by simp only [Matrix.mul_assoc]
    _ = D * ((U * U) * D) := by rw [hD2, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = D * D := by rw [hU2, Matrix.one_mul]
    _ = 1 := hD2

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n m E hm h3m hn hsym hidem hdiag hoff heig hasym
  have hm_ne : m ≠ 0 := by omega
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm_ne
  have h4mq : (4 * (m : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) hmq
  have h8mq : (8 * (m : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) hmq
  let U : Matrix (Fin n) (Fin n) ℚ := (2 : ℚ) • E - 1
  have hU_apply : ∀ x y : Fin n, U x y = 2 * E x y - if x = y then 1 else 0 := by
    intro x y
    simp [U, Matrix.one_apply]
  have hEsym : ∀ x y : Fin n, E y x = E x y := by
    intro x y
    have := congr_fun (congr_fun hsym x) y
    simpa [Matrix.transpose_apply] using this
  have hUsym : U.transpose = U := by
    ext x y
    simp only [Matrix.transpose_apply, hU_apply, hEsym x y, eq_comm]
  have hUinv : U * U = 1 := by
    have hmul : U * U = (4 : ℚ) • (E * E) - (4 : ℚ) • E + 1 := by
      dsimp [U]
      rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
      ext i j
      simp
      ring
    rw [hmul, hidem]
    ext i j
    simp
  have hUdiag : ∀ x : Fin n, U x x = 1 / (4 * (m : ℚ)) := by
    intro x
    rw [hU_apply, if_pos rfl, hdiag x]
    field_simp [hmq]
    ring
  have hUpm : ∀ x y : Fin n,
      U x y = 1 / (4 * (m : ℚ)) ∨ U x y = -(1 / (4 * (m : ℚ))) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact Or.inl (hUdiag x)
    · rw [hU_apply, if_neg hxy, sub_zero]
      rcases hoff x y hxy with h1 | h2
      · left
        rw [h1]
        field_simp [hmq]
        ring
      · right
        rw [h2]
        field_simp [hmq]
        ring
  let s : Fin n → Fin n → ℚ :=
    fun x v => 8 * (m : ℚ) * E x v - if x = v then 4 * (m : ℚ) else 0
  have hs_eq : ∀ x v : Fin n, s x v = (4 * (m : ℚ)) * U x v := by
    intro x v
    rw [hU_apply]
    dsimp [s]
    split_ifs <;> ring
  have hs_pm : ∀ x v : Fin n, s x v = 1 ∨ s x v = -1 := by
    intro x v
    rw [hs_eq x v]
    rcases hUpm x v with h1 | h2
    · left
      rw [h1]
      field_simp [hmq]
    · right
      rw [h2]
      field_simp [hmq]
  have hs_sq : ∀ x v : Fin n, s x v * s x v = 1 := by
    intro x v
    rcases hs_pm x v with h | h <;> rw [h] <;> norm_num
  have hbraid : ∀ x : Fin n,
      (U * Matrix.diagonal (fun v : Fin n => (4 * (m : ℚ)) * U x v)) ^ 3 = 1 := by
    intro x
    let D : Matrix (Fin n) (Fin n) ℚ :=
      Matrix.diagonal (fun v : Fin n => (4 * (m : ℚ)) * U x v)
    have hD2 : D * D = 1 := by
      ext i j
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · rw [← hs_eq x i]
        exact hs_sq x i
      · rfl
    have hUDU : U * D * U = D * U * D := by
      ext y z
      have hscale : (4 * (m : ℚ)) * (U * D * U) y z = (4 * (m : ℚ)) * (D * U * D) y z := by
        have hL : (4 * (m : ℚ)) * (U * D * U) y z =
            ∑ v : Fin n, U z v * (s x v * s y v) := by
          rw [Matrix.mul_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro v _
          have hUvz : U v z = U z v := by
            have := congr_fun (congr_fun hUsym z) v
            simpa [Matrix.transpose_apply] using this
          simp only [D, Matrix.mul_diagonal]
          rw [← hs_eq x v, hUvz]
          have hy : (4 * (m : ℚ)) * U y v = s y v := (hs_eq y v).symm
          calc
            4 * (m : ℚ) * (U y v * (s x v) * U z v)
                = U z v * (s x v * ((4 * (m : ℚ)) * U y v)) := by ring
            _ = U z v * (s x v * s y v) := by rw [hy]
        have hEsum : ∑ v : Fin n, U z v * (s x v * s y v) =
            s x y * (s x z * s y z) := by
          have hexp : ∑ v : Fin n, U z v * (s x v * s y v) =
              2 * (∑ v : Fin n, E z v * (s x v * s y v)) - s x z * s y z := by
            have h1 : ∀ v : Fin n, U z v * (s x v * s y v) =
                2 * (E z v * (s x v * s y v)) -
                  (if z = v then s x v * s y v else 0) := by
              intro v
              rw [hU_apply z v]
              split_ifs <;> ring
            simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
            simp
          rw [hexp]
          have hE := heig x y z
          change ∑ v : Fin n, E z v * (s x v * s y v) =
              if s x y = 1 then s x z * s y z else 0 at hE
          rw [hE]
          rcases hs_pm x y with h1 | h2
          · rw [if_pos h1, h1]
            ring
          · have hne : s x y ≠ 1 := by rw [h2]; norm_num
            rw [if_neg hne, h2]
            ring
        have hR : (4 * (m : ℚ)) * (D * U * D) y z = s x y * (s x z * s y z) := by
          simp only [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
          rw [← hs_eq x y, ← hs_eq x z]
          have hyz : (4 * (m : ℚ)) * U y z = s y z := (hs_eq y z).symm
          calc
            4 * (m : ℚ) * (s x y * U y z * s x z)
                = s x y * (s x z * ((4 * (m : ℚ)) * U y z)) := by ring
            _ = s x y * (s x z * s y z) := by rw [hyz]
        rw [hL, hEsum, hR]
      exact mul_left_cancel₀ h4mq hscale
    exact
      OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.pow_three_eq_one_of_braid
        U D hUinv hD2 hUDU
  have hUasym : ∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, U (σ x) (σ y) = U x y) → ∀ x : Fin n, σ x = x := by
    intro σ hσ
    apply hasym σ
    intro x y
    have hxy := hσ x y
    rw [hU_apply (σ x) (σ y), hU_apply x y] at hxy
    have heq : (σ x = σ y) ↔ (x = y) := σ.injective.eq_iff
    by_cases h : x = y
    · have h' : σ x = σ y := heq.mpr h
      rw [if_pos h', if_pos h] at hxy
      linarith
    · have h' : σ x ≠ σ y := fun hc => h (heq.mp hc)
      rw [if_neg h', if_neg h] at hxy
      linarith
  exact ⟨U, hm_ne, h3m, hn, hUsym, hUinv, hUdiag, hUpm, hbraid, hUasym⟩
