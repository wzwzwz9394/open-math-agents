import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

private lemma triple_sign_eq (a b c : ZMod 2) :
    (if a = 0 then (1 : ℤ) else -1) *
      (if b = 0 then (1 : ℤ) else -1) *
      (if c = 0 then (1 : ℤ) else -1) =
    if a + b + c = 1 then -1 else 1 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma sum_sign_filter {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (∑ v : Fin n, if P v then (-1 : ℤ) else 1) =
      (n : ℤ) - 2 * ((Finset.univ.filter P).card : ℤ) := by
  have h1 : ∀ v : Fin n, (if P v then (-1 : ℤ) else 1) = (1 : ℤ) - 2 * (if P v then 1 else 0) := by
    intro v
    split_ifs <;> ring
  simp_rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hA : (∑ _v : Fin n, (1 : ℤ)) = (n : ℤ) := by simp
  have hB : (∑ v : Fin n, if P v then (1 : ℤ) else 0) = ((Finset.univ.filter P).card : ℤ) := by
    simp [Finset.sum_ite]
  rw [hA, hB]

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n m U hm _h3m hn hsym hinv hdiag hpm hbraid hasym
  have hmq : (4 * (m : ℚ)) ≠ 0 := by
    have hm_q : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    exact mul_ne_zero (by norm_num) hm_q
  have h1ne : (1 / (4 * (m : ℚ))) ≠ -(1 / (4 * (m : ℚ))) := by
    intro h
    have h0 : (1 / (4 * (m : ℚ))) = 0 := by linarith
    exact one_div_ne_zero hmq h0
  let C : Fin n → Fin n → ZMod 2 := fun x y =>
    if U x y = 1 / (4 * (m : ℚ)) then 0 else 1
  let H : Fin n → Fin n → ℤ := fun x y =>
    if C x y = 0 then 1 else -1
  have hHU : ∀ x y : Fin n, (H x y : ℚ) = (4 * (m : ℚ)) * U x y := by
    intro x y
    rcases hpm x y with h | h
    · have hC0 : C x y = 0 := by simp [C, h]
      have hH1 : H x y = 1 := by simp [H, hC0]
      rw [hH1, h]
      push_cast
      field_simp
    · have hne : U x y ≠ 1 / (4 * (m : ℚ)) := by
        rw [h]
        exact h1ne.symm
      have hC1 : C x y = 1 := if_neg hne
      have hH1 : H x y = -1 := by
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        simp [H, hC1, h10]
      rw [hH1, h]
      push_cast
      field_simp
  have hHsq : ∀ x y : Fin n, (H x y : ℚ) * (H x y : ℚ) = 1 := by
    intro x y
    dsimp [H]
    split_ifs <;> norm_num
  have hUsym : ∀ x y : Fin n, U y x = U x y := by
    intro x y
    have := congr_fun (congr_fun hsym x) y
    simpa [Matrix.transpose_apply] using this
  have hCdiag : ∀ x : Fin n, C x x = 0 := by
    intro x
    simp [C, hdiag x]
  have hCsym : ∀ x y : Fin n, C x y = C y x := by
    intro x y
    simp [C, hUsym x y]
  have htri : ∀ x y z : Fin n,
      ((Finset.univ.filter fun v : Fin n => C x v + C y v + C z v = 1).card : ℤ) =
        if C x y + C y z + C z x = 1 then 8 * m ^ 2 + 2 * m
        else 8 * m ^ 2 - 2 * m := by
    intro x y z
    let D : Matrix (Fin n) (Fin n) ℚ := Matrix.diagonal (fun v : Fin n => (4 * (m : ℚ)) * U x v)
    have hDsq : D * D = 1 := by
      ext i j
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      split_ifs with hij
      · rw [← hHU x i]
        exact hHsq x i
      · rfl
    have hUDU : U * D * U = D * U * D := by
      have h3 : (U * D) * (U * D) * (U * D) = 1 := by
        simpa [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc] using hbraid x
      have hDsq_mul : ∀ M : Matrix (Fin n) (Fin n) ℚ, D * (D * M) = M := fun M => by
        rw [← Matrix.mul_assoc, hDsq, Matrix.one_mul]
      have hinv_mul : ∀ M : Matrix (Fin n) (Fin n) ℚ, U * (U * M) = M := fun M => by
        rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
      calc
        U * D * U
            = ((U * D) * (U * D) * (U * D)) * (D * U * D) := by
              simp only [Matrix.mul_assoc, hDsq_mul, hinv_mul, hDsq, Matrix.mul_one]
        _ = 1 * (D * U * D) := by rw [h3]
        _ = D * U * D := Matrix.one_mul _
    have hentry := congr_fun (congr_fun hUDU y) z
    have hlhs : (U * D * U) y z =
        ∑ v : Fin n, U y v * ((4 * (m : ℚ)) * U x v) * U v z := by
      rw [Matrix.mul_apply]
      simp [D, Matrix.mul_diagonal]
    have hrhs : (D * U * D) y z =
        ((4 * (m : ℚ)) * U x y) * U y z * ((4 * (m : ℚ)) * U x z) := by
      simp [D, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [hlhs, hrhs] at hentry
    have hq_sum :
        ∑ v : Fin n, (H x v : ℚ) * (H y v : ℚ) * (H z v : ℚ) =
          (4 * (m : ℚ)) * (H x y : ℚ) * (H y z : ℚ) * (H z x : ℚ) := by
      have hscale := congr_arg (fun t => (4 * (m : ℚ)) ^ 2 * t) hentry
      rw [Finset.mul_sum] at hscale
      have hL :
          ∑ v : Fin n, (4 * (m : ℚ)) ^ 2 * (U y v * ((4 * (m : ℚ)) * U x v) * U v z) =
            ∑ v : Fin n, (H x v : ℚ) * (H y v : ℚ) * (H z v : ℚ) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hHU x v, hHU y v, hHU z v, hUsym z v]
        ring
      have hR :
          (4 * (m : ℚ)) ^ 2 * (((4 * (m : ℚ)) * U x y) * U y z * ((4 * (m : ℚ)) * U x z)) =
            (4 * (m : ℚ)) * (H x y : ℚ) * (H y z : ℚ) * (H z x : ℚ) := by
        rw [hHU x y, hHU y z, hHU z x, hUsym x z]
        ring
      rw [← hL, ← hR]
      exact hscale
    have hz_sum :
        ∑ v : Fin n, H x v * H y v * H z v =
          4 * m * H x y * H y z * H z x := by
      have hq_cast :
          ((∑ v : Fin n, H x v * H y v * H z v : ℤ) : ℚ) =
            ((4 * m * H x y * H y z * H z x : ℤ) : ℚ) := by
        push_cast
        exact hq_sum
      exact Int.cast_injective hq_cast
    have hL_card :
        ∑ v : Fin n, H x v * H y v * H z v =
          (n : ℤ) - 2 * ((Finset.univ.filter fun v : Fin n => C x v + C y v + C z v = 1).card : ℤ) := by
      calc
        ∑ v : Fin n, H x v * H y v * H z v
            = ∑ v : Fin n, (if C x v + C y v + C z v = 1 then (-1 : ℤ) else 1) := by
              apply Finset.sum_congr rfl
              intro v _
              exact
                OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.triple_sign_eq
                  (C x v) (C y v) (C z v)
        _ = (n : ℤ) - 2 * ((Finset.univ.filter fun v : Fin n => C x v + C y v + C z v = 1).card : ℤ) :=
              OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.sum_sign_filter _
    have hR_val :
        4 * m * H x y * H y z * H z x =
          4 * m * (if C x y + C y z + C z x = 1 then (-1 : ℤ) else 1) := by
      have ht :=
        OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2.triple_sign_eq
          (C x y) (C y z) (C z x)
      calc
        4 * m * H x y * H y z * H z x
            = 4 * m * (H x y * H y z * H z x) := by ring
        _ = 4 * m * (if C x y + C y z + C z x = 1 then (-1 : ℤ) else 1) := by rw [ht]
    rw [hL_card, hR_val, hn] at hz_sum
    split_ifs at hz_sum ⊢ <;> linarith
  have hasym_C : ∀ σ : Equiv.Perm (Fin n),
      (∀ x y : Fin n, C (σ x) (σ y) = C x y) → ∀ x : Fin n, σ x = x := by
    intro σ hCσ
    apply hasym σ
    intro x y
    have hEq := hCσ x y
    rcases hpm (σ x) (σ y) with h1 | h1 <;> rcases hpm x y with h2 | h2
    · rw [h1, h2]
    · have hne2 : U x y ≠ 1 / (4 * (m : ℚ)) := by rw [h2]; exact h1ne.symm
      have hCσ0 : C (σ x) (σ y) = 0 := if_pos h1
      have hC1 : C x y = 1 := if_neg hne2
      rw [hCσ0, hC1] at hEq
      exact absurd hEq (by decide)
    · have hne1 : U (σ x) (σ y) ≠ 1 / (4 * (m : ℚ)) := by rw [h1]; exact h1ne.symm
      have hCσ1 : C (σ x) (σ y) = 1 := if_neg hne1
      have hC0 : C x y = 0 := if_pos h2
      rw [hCσ1, hC0] at hEq
      exact absurd hEq (by decide)
    · rw [h1, h2]
  exact ⟨C, hm, hn, hCdiag, hCsym, htri, hasym_C⟩
