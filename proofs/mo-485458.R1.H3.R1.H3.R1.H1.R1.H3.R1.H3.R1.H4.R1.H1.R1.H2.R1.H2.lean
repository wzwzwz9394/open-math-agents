import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Matrix
open scoped BigOperators Classical Matrix

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2

private noncomputable def adjVal {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else 0

private def Spectral {n : ℕ} (G : SimpleGraph (Fin n)) (p L : ℝ) : Prop :=
  ∀ z : Fin n → ℝ, (∑ i, (∑ j, (adjVal G i j - p) * z j) ^ 2) ≤ L * ∑ j, z j ^ 2

private noncomputable def localCov {n r : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (S : Finset (Fin n))
    (i : Fin n) (a b : Fin r) : ℝ :=
  (∑ j ∈ S, adjVal G i j * (U j a * U j b)) / p

private noncomputable def badRows {n r : ℕ} (G : SimpleGraph (Fin n)) (p t : ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ a b, t < |localCov G p U Finset.univ i a b - (1 : Matrix (Fin r) (Fin r) ℝ) a b|

private def Goal : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)) (p t : ℝ),
    0 < (n : ℝ) → 0 < p → 0 < t →
    let D := (n : ℝ) * p
    t = D ^ (-(1 / 16) : ℝ) →
    Spectral G p (D ^ (3 / 2 : ℝ)) →
    ∀ U : Matrix (Fin n) (Fin r) ℝ, Uᵀ * U = 1 →
      (∀ i, (∑ a, U i a ^ 2) ≤ (r : ℝ) / n) →
      ((badRows G p t U).card : ℝ) ≤ (r : ℝ) ^ 3 * n * t ^ 6

theorem solveCovariance : Goal := by
  classical
  intro n r G p t hn hp
  intro ht
  dsimp only
  let D : ℝ := (n : ℝ) * p
  intro htD hSpec U hU hNorm
  have hD : 0 < D := mul_pos hn hp
  let f (i : Fin n) (a b : Fin r) :=
    localCov G p U Finset.univ i a b - (1 : Matrix (Fin r) (Fin r) ℝ) a b
  have hCol (a b : Fin r) :
      (∑ j : Fin n, U j a * U j b) = (1 : Matrix (Fin r) (Fin r) ℝ) a b := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
      congrArg (fun M : Matrix (Fin r) (Fin r) ℝ => M a b) hU
  have hRow (j : Fin n) (b : Fin r) : U j b ^ 2 ≤ (r : ℝ) / n :=
    (Finset.single_le_sum (fun c _ => sq_nonneg (U j c)) (Finset.mem_univ b)).trans (hNorm j)
  have hMul (i : Fin n) (a b : Fin r) :
      (∑ j : Fin n, (adjVal G i j - p) * (U j a * U j b)) = p * f i a b := by
    simp only [f, localCov, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hCol]
    field_simp [hp.ne'] <;> ring
  have hid : D ^ (3 / 2 : ℝ) = D ^ 2 * t ^ 8 := by
    change t = D ^ (-(1 / 16) : ℝ) at htD
    rw [htD, ← Real.rpow_mul_natCast hD.le, ← Real.rpow_natCast D 2, ← Real.rpow_add hD]
    congr 1
    norm_num
  have hBound (a b : Fin r) : (∑ i, f i a b ^ 2) ≤ (r : ℝ) * n * t ^ 8 := by
    have hz : (∑ j : Fin n, (U j a * U j b) ^ 2) ≤ (r : ℝ) / n := calc
      _ ≤ ∑ j : Fin n, U j a ^ 2 * ((r : ℝ) / n) := by
        apply Finset.sum_le_sum
        intro j _
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (hRow j b) (sq_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul]
        simp only [pow_two, hCol]
        simp
    have hs : p ^ 2 * (∑ i, f i a b ^ 2) ≤
        D ^ (3 / 2 : ℝ) * ∑ j : Fin n, (U j a * U j b) ^ 2 := by
      rw [Finset.mul_sum]
      simpa only [hMul, mul_pow] using hSpec (fun j => U j a * U j b)
    have hs' := hs.trans (mul_le_mul_of_nonneg_left hz (by positivity))
    have hscale : D ^ (3 / 2 : ℝ) * ((r : ℝ) / n) =
        p ^ 2 * ((r : ℝ) * n * t ^ 8) := by
      rw [hid]
      dsimp [D]
      field_simp [hn.ne']
      <;> ring
    rw [hscale] at hs'
    exact le_of_mul_le_mul_left hs' (sq_pos_of_pos hp)
  let B := badRows G p t U
  have hOne (i) (hi : i ∈ B) : t ^ 2 ≤ ∑ a : Fin r, ∑ b : Fin r, f i a b ^ 2 := by
    simp only [B, badRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨a, b, hab⟩ := hi
    change t < |f i a b| at hab
    have hsq : t ^ 2 ≤ f i a b ^ 2 := by
      calc
        t ^ 2 ≤ |f i a b| ^ 2 := pow_le_pow_left₀ ht.le hab.le _
        _ = _ := sq_abs _
    exact hsq.trans ((Finset.single_le_sum (fun c _ => sq_nonneg (f i a c))
      (Finset.mem_univ b)).trans (Finset.single_le_sum
        (fun c _ => Finset.sum_nonneg (fun j _ => sq_nonneg (f i c j))) (Finset.mem_univ a)))
  have hAll : (B.card : ℝ) * t ^ 2 ≤ (r : ℝ) ^ 3 * n * t ^ 8 := calc
    _ = ∑ _i ∈ B, t ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ B, ∑ a : Fin r, ∑ b : Fin r, f i a b ^ 2 := Finset.sum_le_sum hOne
    _ ≤ ∑ i : Fin n, ∑ a : Fin r, ∑ b : Fin r, f i a b ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
    _ = ∑ a : Fin r, ∑ b : Fin r, ∑ i : Fin n, f i a b ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ ≤ ∑ _a : Fin r, ∑ _b : Fin r, (r : ℝ) * n * t ^ 8 :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hBound a b
    _ = _ := by simp [nsmul_eq_mul]; ring
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
  change (B.card : ℝ) * t ^ 2 ≤ _
  convert hAll using 1 <;> ring

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2.solveCovariance
