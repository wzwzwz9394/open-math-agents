import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

lemma menon_design_to_projection
    {n : ℕ} (m : ℤ) (A : Matrix (Fin n) (Fin n) ℤ)
    (hm : 4 ≤ |m|)
    (h3m : ¬ (3 ∣ m))
    (hn : (n : ℤ) = 16 * m ^ 2)
    (h01 : ∀ x y : Fin n, A x y = 0 ∨ A x y = 1)
    (hdiag : ∀ x : Fin n, A x x = 0)
    (hsym : A.transpose = A)
    (hsq : A * A = (4 * m ^ 2) • (1 : Matrix (Fin n) (Fin n) ℤ) +
      (4 * m ^ 2 - 2 * m) • Matrix.of (fun _ _ => (1 : ℤ)))
    (htri : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z →
      2 * (∑ v : Fin n, A x v * A y v * A z v) =
        4 * m ^ 2 - 3 * m - m * (1 - 2 * A x y) * (1 - 2 * A y z) * (1 - 2 * A z x))
    (hasym : ∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, A (σ x) (σ y) = A x y) → ∀ x : Fin n, σ x = x) :
    ∃ E : Matrix (Fin n) (Fin n) ℚ,
      4 ≤ |m| ∧
      ¬ (3 ∣ m) ∧
      (n : ℤ) = 16 * m ^ 2 ∧
      E.transpose = E ∧
      E * E = E ∧
      (∀ x : Fin n, E x x = (4 * (m : ℚ) + 1) / (8 * (m : ℚ))) ∧
      (∀ x y : Fin n, x ≠ y →
        E x y = 1 / (8 * (m : ℚ)) ∨ E x y = -(1 / (8 * (m : ℚ)))) ∧
      (∀ x y z : Fin n,
        (∑ v : Fin n, E z v *
          ((8 * (m : ℚ) * E x v - if x = v then 4 * (m : ℚ) else 0) *
           (8 * (m : ℚ) * E y v - if y = v then 4 * (m : ℚ) else 0))) =
        if 8 * (m : ℚ) * E x y - (if x = y then 4 * (m : ℚ) else 0) = 1 then
          (8 * (m : ℚ) * E x z - if x = z then 4 * (m : ℚ) else 0) *
          (8 * (m : ℚ) * E y z - if y = z then 4 * (m : ℚ) else 0)
        else 0) ∧
      (∀ σ : Equiv.Perm (Fin n), (∀ x y : Fin n, E (σ x) (σ y) = E x y) → ∀ x : Fin n, σ x = x) := by
  have hmne_int : m ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hm
    omega
  have hmne : (m : ℚ) ≠ 0 := by exact_mod_cast hmne_int
  have hAsym : ∀ x y : Fin n, A x y = A y x := by
    intro x y
    have h := congr_fun (congr_fun hsym y) x
    simpa [Matrix.transpose_apply] using h
  have hArow : ∀ x : Fin n, ∑ v : Fin n, A x v = 8 * m ^ 2 - 2 * m := by
    intro x
    have h := congr_fun (congr_fun hsq x) x
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.of_apply, smul_eq_mul, mul_one] at h
    have hterm : ∀ v : Fin n, A x v * A v x = A x v := by
      intro v
      rw [hAsym v x]
      rcases h01 x v with h | h <;> simp [h]
    simp_rw [hterm] at h
    linarith
  have hApair : ∀ x y : Fin n, x ≠ y → ∑ v : Fin n, A x v * A y v = 4 * m ^ 2 - 2 * m := by
    intro x y hxy
    have h := congr_fun (congr_fun hsq x) y
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy,
      Matrix.of_apply, smul_eq_mul, mul_zero, zero_add, mul_one] at h
    have hterm : ∀ v : Fin n, A x v * A v y = A x v * A y v := by
      intro v
      rw [hAsym v y]
    simp_rw [hterm] at h
    exact h
  let H : Fin n → Fin n → ℤ := fun x y => 1 - 2 * A x y
  have hHsym : ∀ x y : Fin n, H x y = H y x := by
    intro x y
    simp only [H, hAsym x y]
  have hHdiag : ∀ x : Fin n, H x x = 1 := by
    intro x
    simp only [H, hdiag x]
    ring
  have hHsq_entry : ∀ x y : Fin n, H x y * H x y = 1 := by
    intro x y
    dsimp only [H]
    rcases h01 x y with h | h <;> simp [h]
  have hHrow : ∀ x : Fin n, ∑ v : Fin n, H x v = 4 * m := by
    intro x
    have hsum : ∑ v : Fin n, (1 - 2 * A x v) = (n : ℤ) - 2 * ∑ v : Fin n, A x v := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    dsimp only [H]
    rw [hsum, hn, hArow x]
    ring
  have hHorth : ∀ x y : Fin n, ∑ v : Fin n, H x v * H y v = if x = y then 16 * m ^ 2 else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp_rw [hHsq_entry x]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hn]
    · rw [if_neg hxy]
      have hexp : ∀ v : Fin n, H x v * H y v = 1 - 2 * A x v - 2 * A y v + 4 * (A x v * A y v) := by
        intro v
        dsimp only [H]
        ring
      simp_rw [hexp]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [hn, hArow x, hArow y, hApair x y hxy]
      ring
  have hHst : ∀ x y z : Fin n,
      ∑ v : Fin n, H x v * H y v * H z v = 4 * m * H x y * H y z * H z x := by
    intro x y z
    by_cases hxy : x = y
    · subst hxy
      simp_rw [hHsq_entry x, one_mul]
      rw [hHrow z, hHdiag x, hHsym z x]
      linear_combination -4 * m * hHsq_entry x z
    · by_cases hyz : y = z
      · subst hyz
        have hterm : ∀ v : Fin n, H x v * H y v * H y v = H x v := by
          intro v
          rw [mul_assoc, hHsq_entry y v, mul_one]
        simp_rw [hterm]
        rw [hHrow x, hHdiag y, hHsym y x]
        linear_combination -4 * m * hHsq_entry x y
      · by_cases hxz : x = z
        · subst hxz
          have hterm : ∀ v : Fin n, H x v * H y v * H x v = H y v := by
            intro v
            rw [mul_comm (H x v) (H y v), mul_assoc, hHsq_entry x v, mul_one]
          simp_rw [hterm]
          rw [hHrow y, hHdiag x, hHsym y x]
          linear_combination -4 * m * hHsq_entry x y
        · have hexp : ∀ v : Fin n,
              H x v * H y v * H z v =
                1 - 2 * A x v - 2 * A y v - 2 * A z v +
                4 * (A x v * A y v) + 4 * (A y v * A z v) + 4 * (A z v * A x v) -
                8 * (A x v * A y v * A z v) := by
            intro v
            dsimp only [H]
            ring
          simp_rw [hexp]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
            Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hzx : z ≠ x := fun h => hxz h.symm
          rw [hn, hArow x, hArow y, hArow z, hApair x y hxy, hApair y z hyz, hApair z x hzx]
          have ht := htri x y z hxy hyz hxz
          dsimp only [H]
          linarith
  let Hq : Matrix (Fin n) (Fin n) ℚ := Matrix.of (fun x y => (H x y : ℚ))
  let E : Matrix (Fin n) (Fin n) ℚ :=
    (1 / 2 : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) + (1 / (8 * (m : ℚ))) • Hq
  have hHqsym : Hq.transpose = Hq := by
    ext x y
    simp [Hq, Matrix.transpose_apply, hHsym]
  have hHqsq : Hq * Hq = (16 * (m : ℚ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext x y
    have hsum : (Hq * Hq) x y = ((∑ v : Fin n, H x v * H y v : ℤ) : ℚ) := by
      simp only [Matrix.mul_apply, Hq, Matrix.of_apply]
      simp_rw [hHsym _ y]
      push_cast
      rfl
    rw [hsum, hHorth x y]
    by_cases hxy : x = y
    · subst hxy
      simp [Matrix.smul_apply, Matrix.one_apply_eq]
    · simp [Matrix.smul_apply, Matrix.one_apply_ne hxy, hxy]
  have hS : ∀ x v : Fin n,
      8 * (m : ℚ) * E x v - (if x = v then 4 * (m : ℚ) else 0) = (H x v : ℚ) := by
    intro x v
    by_cases hxv : x = v
    · subst hxv
      simp only [E, Hq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.of_apply, smul_eq_mul, if_true]
      field_simp [hmne]
      ring
    · simp only [E, Hq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxv,
        Matrix.of_apply, smul_eq_mul, if_neg hxv]
      field_simp [hmne]
      ring
  refine ⟨E, hm, h3m, hn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [E, Matrix.transpose_add, Matrix.transpose_smul, hHqsym]
  · calc E * E
        = ((1 / 2 : ℚ) * (1 / 2 : ℚ)) • (1 : Matrix (Fin n) (Fin n) ℚ) +
          ((1 / 2 : ℚ) * (1 / (8 * (m : ℚ))) + (1 / (8 * (m : ℚ))) * (1 / 2 : ℚ)) • Hq +
          ((1 / (8 * (m : ℚ))) * (1 / (8 * (m : ℚ)))) • (Hq * Hq) := by
            dsimp only [E]
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
              one_mul, mul_one]
            ext x y
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            ring
      _ = E := by
            rw [hHqsq]
            ext x y
            simp only [E, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            field_simp [hmne]
            ring
  · intro x
    simp only [E, Hq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.of_apply, smul_eq_mul, hHdiag x]
    push_cast
    field_simp [hmne]
    ring
  · intro x y hxy
    simp only [E, Hq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy,
      Matrix.of_apply, smul_eq_mul, mul_zero, zero_add]
    dsimp only [H]
    rcases h01 x y with h0 | h1
    · left
      simp only [h0]
      push_cast
      ring
    · right
      simp only [h1]
      push_cast
      ring
  · intro x y z
    simp_rw [hS]
    have hlhs :
        (∑ v : Fin n, E z v * ((H x v : ℚ) * (H y v : ℚ))) =
          (1 / 2 : ℚ) * ((H x z : ℚ) * (H y z : ℚ)) +
          (1 / (8 * (m : ℚ))) * ((∑ v : Fin n, H x v * H y v * H z v : ℤ) : ℚ) := by
      have hterm : ∀ v : Fin n,
          E z v * ((H x v : ℚ) * (H y v : ℚ)) =
            (if z = v then (1 / 2 : ℚ) * ((H x v : ℚ) * (H y v : ℚ)) else 0) +
            (1 / (8 * (m : ℚ))) * ((H x v : ℚ) * (H y v : ℚ) * (H z v : ℚ)) := by
        intro v
        by_cases hzv : z = v
        · subst hzv
          simp only [E, Hq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
            Matrix.of_apply, smul_eq_mul, if_true]
          ring
        · simp only [E, Hq, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hzv,
            Matrix.of_apply, smul_eq_mul, if_neg hzv]
          ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
      congr 2
      push_cast
      rfl
    rw [hlhs, hHst x y z]
    push_cast
    rw [hHsym z x]
    rcases h01 x y with h0 | h1
    · have hHxy : (H x y : ℚ) = 1 := by
        dsimp only [H]
        rw [h0]
        norm_num
      rw [hHxy, if_pos rfl]
      field_simp [hmne]
      ring
    · have hHxy : (H x y : ℚ) = -1 := by
        dsimp only [H]
        rw [h1]
        norm_num
      rw [hHxy, if_neg (by norm_num : (-1 : ℚ) ≠ 1)]
      field_simp [hmne]
      ring
  · intro σ hσ
    apply hasym σ
    intro x y
    have hHeq : (H (σ x) (σ y) : ℚ) = (H x y : ℚ) := by
      rw [← hS (σ x) (σ y), ← hS x y, hσ x y]
      have hiff : (σ x = σ y) ↔ (x = y) := σ.injective.eq_iff
      simp only [hiff]
    have hHint : H (σ x) (σ y) = H x y := by exact_mod_cast hHeq
    dsimp only [H] at hHint
    linarith

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n m A hm h3m hn h01 hdiag hsym hsq htri hasym
  exact OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.menon_design_to_projection
    m A hm h3m hn h01 hdiag hsym hsq htri hasym
