import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter Matrix
open scoped BigOperators Classical Matrix Topology

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1

open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1

private def quadratic {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  z ⬝ᵥ (Y *ᵥ z)

private def degreeScale (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * p

private noncomputable def tolerance (n : ℕ) (p : ℝ) : ℝ :=
  degreeScale n p ^ (-(1 / 16) : ℝ)

private def restrictRows {n r : ℕ} (S : Finset (Fin n)) (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix S (Fin r) ℝ := fun i a => U i.1 a

private theorem large_degree (κ b : ℝ) (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
      (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) → b < degreeScale n p := by
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hT.eventually (eventually_gt_atTop b))
  refine ⟨max 1 N, fun n hn p hp => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    b < (n : ℝ) ^ κ := hN n ((le_max_right _ _).trans hn)
    _ = (n : ℝ) * (n : ℝ) ^ (-1 + κ) := by
      conv_lhs => rw [show κ = 1 + (-1 + κ) by ring, Real.rpow_add hn', Real.rpow_one]
    _ ≤ degreeScale n p := mul_le_mul_of_nonneg_left hp hn'.le

private theorem gram_quadratic {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (V : Matrix ι ρ ℝ) (a : ρ → ℝ) :
    quadratic (Vᵀ * V) a = ∑ i, (V *ᵥ a) i ^ 2 := by
  rw [quadratic, ← mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, pow_two]

private theorem retained_energy {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    {S : Finset (Fin n)} (hGram : Uᵀ * U = 1)
    (hRows : ∀ i, (∑ b, U i b ^ 2) ≤ (r : ℝ) / n)
    (hRemoved : ((Sᶜ : Finset (Fin n)).card : ℝ) * ((r : ℝ) / n) ≤ 1 / 2)
    (a : Fin r → ℝ) :
    (a ⬝ᵥ a) / 2 ≤ quadratic ((restrictRows S U)ᵀ * restrictRows S U) a := by
  classical
  let v := U *ᵥ a
  have hAnorm : ∑ b, a b ^ 2 = a ⬝ᵥ a := by simp [dotProduct, pow_two]
  have haNonneg : 0 ≤ a ⬝ᵥ a := by
    rw [← hAnorm]
    exact Finset.sum_nonneg fun b _ => sq_nonneg (a b)
  have hTotal : (∑ i, v i ^ 2) = a ⬝ᵥ a := by
    rw [← gram_quadratic U, hGram, quadratic, one_mulVec]
  have hOne (i : Fin n) : v i ^ 2 ≤ (r : ℝ) / n * (a ⬝ᵥ a) := by
    calc
      v i ^ 2 ≤ (∑ b, U i b ^ 2) * ∑ b, a b ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (U i) a
      _ ≤ (r : ℝ) / n * (a ⬝ᵥ a) := by
        rw [hAnorm]
        exact mul_le_mul_of_nonneg_right (hRows i) haNonneg
  have hLoss : (∑ i ∈ Sᶜ, v i ^ 2) ≤ (a ⬝ᵥ a) / 2 := calc
    _ ≤ ∑ _i ∈ Sᶜ, (r : ℝ) / n * (a ⬝ᵥ a) := Finset.sum_le_sum fun i _ => hOne i
    _ = (((Sᶜ : Finset (Fin n)).card : ℝ) * ((r : ℝ) / n)) * (a ⬝ᵥ a) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      mul_le_mul_of_nonneg_right hRemoved haNonneg
  have hPart : (∑ i ∈ S, v i ^ 2) + (∑ i ∈ Sᶜ, v i ^ 2) = a ⬝ᵥ a :=
    (Finset.sum_add_sum_compl S _).trans hTotal
  rw [gram_quadratic]
  have hRet : (∑ i : S, ((restrictRows S U) *ᵥ a) i ^ 2) = ∑ i ∈ S, v i ^ 2 := by
    change (∑ i : S, v i.1 ^ 2) = _
    exact (Finset.sum_subtype S (fun _ => Iff.rfl) (fun i : Fin n => v i ^ 2)).symm
  rw [hRet]
  linarith

theorem result : H1 := by
  classical
  intro r κ hκ
  let C : ℝ := max 1 (4 * (r : ℝ) ^ 4)
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith
  obtain ⟨N, hN⟩ := large_degree κ (C ^ 16) hκ
  refine ⟨max 1 N, fun n hn p hp G U S h => ?_⟩
  obtain ⟨_, _, hGram, hRows, hRemoved, _⟩ := h
  have hd := hN n ((le_max_right _ _).trans hn) p hp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hDpos : 0 < degreeScale n p := (pow_pos hCpos _).trans hd
  let t := tolerance n (p : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hDpos.le _
  have htc : t ≤ C⁻¹ := by
    have hh := Real.rpow_le_rpow_of_nonpos (pow_pos hCpos 16) hd.le
      (by norm_num : (-(1 / 16) : ℝ) ≤ 0)
    change t ≤ (C ^ (16 : ℕ)) ^ (-(1 / 16) : ℝ) at hh
    rw [← Real.rpow_natCast, ← Real.rpow_mul hCpos.le] at hh
    norm_num at hh
    simpa only [Real.rpow_neg_one] using hh
  have ht1 : t ≤ 1 := htc.trans (inv_le_one_of_one_le₀ hC)
  have ht6 : t ^ 6 ≤ t := by
    simpa only [pow_succ t 5, one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 5) ht ht1) ht
  have hCt : C * t ≤ 1 := calc
    C * t ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left htc hCpos.le
    _ = 1 := mul_inv_cancel₀ hCpos.ne'
  have hRt : 4 * (r : ℝ) ^ 4 * t ^ 6 ≤ 1 := calc
    _ ≤ 4 * (r : ℝ) ^ 4 * t := mul_le_mul_of_nonneg_left ht6 (by positivity)
    _ ≤ C * t := mul_le_mul_of_nonneg_right (le_max_right _ _) ht
    _ ≤ 1 := hCt
  apply retained_energy hGram hRows
  have hLoss := mul_le_mul_of_nonneg_right hRemoved (show 0 ≤ (r : ℝ) / n by positivity)
  change _ ≤ 2 * (r : ℝ) ^ 3 * n * t ^ 6 * ((r : ℝ) / n) at hLoss
  have hCancel : 2 * (r : ℝ) ^ 3 * n * t ^ 6 * ((r : ℝ) / n) =
      (4 * (r : ℝ) ^ 4 * t ^ 6) / 2 := by
    field_simp
    ring
  rw [hCancel] at hLoss
  linarith

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1.result
