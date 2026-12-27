import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Matrix
open scoped BigOperators Classical Matrix Matrix.Norms.Frobenius

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3

private theorem matrix_norm_sq {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (X : Matrix ι ρ ℝ) : ‖X‖ ^ 2 = ∑ i, ∑ a, X i a ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  · positivity

private theorem sum_sq_mul {ι : Type*} [Fintype ι]
    (f : ι → ℝ) : (∑ a, f a) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ a, f a ^ 2 := by
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one] using
    (sq_sum_le_card_mul_sum_sq : (∑ a ∈ (Finset.univ : Finset ι), f a) ^ 2 ≤
      ((Finset.univ : Finset ι).card : ℝ) * ∑ a ∈ (Finset.univ : Finset ι), f a ^ 2)

private theorem contraction_estimate {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (W X : Matrix ι ρ ℝ) (E : Matrix ι ι ℝ) (w s q : ℝ) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hW : ∀ i a, W i a ^ 2 ≤ w)
    (hE : ∀ z : ι → ℝ, (∑ i, (E *ᵥ z) i ^ 2) ≤ s * ∑ i, z i ^ 2)
    (hCov : ∀ i a b, (∑ j, E i j * (W j a * W j b)) ^ 2 ≤ q) :
    let L : Matrix ι ρ ℝ := fun i b => ∑ a,
      W i a * (E *ᵥ (fun j => X j a * W j b)) i
    let R : Matrix ι ρ ℝ := fun i b => ∑ a,
      X i a * ∑ j, E i j * (W j a * W j b)
    (∑ i, ∑ b, (L i b + R i b) ^ 2) ≤
      (2 * (Fintype.card ρ : ℝ) ^ 2 * (w ^ 2 * s + q)) * ∑ i, ∑ b, X i b ^ 2 := by
  let r : ℝ := Fintype.card ρ
  have hr : 0 ≤ r := Nat.cast_nonneg _
  dsimp only
  let l (i : ι) (a b : ρ) := W i a * (E *ᵥ (fun j => X j a * W j b)) i
  let c (i : ι) (a b : ρ) := X i a * ∑ j, E i j * (W j a * W j b)
  change (∑ i, ∑ b, ((∑ a, l i a b) + (∑ a, c i a b)) ^ 2) ≤
    2 * r ^ 2 * (w ^ 2 * s + q) * ∑ i, ∑ a, X i a ^ 2
  have hL (a b : ρ) : (∑ i, l i a b ^ 2) ≤ (w ^ 2 * s) * ∑ i, X i a ^ 2 := by
    let z : ι → ℝ := fun j => X j a * W j b
    have hz : (∑ i, z i ^ 2) ≤ w * ∑ i, X i a ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [show z i ^ 2 = X i a ^ 2 * W i b ^ 2 by simp [z, mul_pow],
          mul_comm w]
        exact mul_le_mul_of_nonneg_left (hW i b) (sq_nonneg _)
    calc
      _ ≤ w * ∑ i, (E *ᵥ z) i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by
          change (W i a * (E *ᵥ z) i) ^ 2 ≤ w * (E *ᵥ z) i ^ 2
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hW i a) (sq_nonneg _)
      _ ≤ w * (s * (w * ∑ i, X i a ^ 2)) := by
        exact mul_le_mul_of_nonneg_left ((hE z).trans (mul_le_mul_of_nonneg_left hz hs)) hw
      _ = _ := by ring
  have hR (a b : ρ) : (∑ i, c i a b ^ 2) ≤ q * ∑ i, X i a ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      dsimp only [c]
      rw [mul_pow, mul_comm q]
      exact mul_le_mul_of_nonneg_left (hCov i a b) (sq_nonneg _)
  calc
    _ ≤ ∑ i, ∑ b, (2 * r) * ∑ a, (l i a b ^ 2 + c i a b ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => ?_
      have hAdd (v u : ℝ) : (v + u) ^ 2 ≤ 2 * (v ^ 2 + u ^ 2) := by
        nlinarith [sq_nonneg (v - u)]
      rw [Finset.sum_add_distrib]
      exact (hAdd _ _).trans (by
        rw [mul_assoc, mul_add r]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (sum_sq_mul (fun a => l i a b)) (sum_sq_mul (fun a => c i a b)))
          (by norm_num : (0 : ℝ) ≤ 2))
    _ = (2 * r) * ∑ b, ∑ a, ∑ i, (l i a b ^ 2 + c i a b ^ 2) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
    _ ≤ (2 * r) * ∑ b : ρ, ∑ a : ρ, (w ^ 2 * s + q) * ∑ i, X i a ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun a _ => ?_) (mul_nonneg (by norm_num) hr)
      rw [Finset.sum_add_distrib, add_mul]
      exact add_le_add (hL a b) (hR a b)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm (f := fun (a : ρ) (i : ι) => X i a ^ 2)]
      dsimp [r]
      ring


open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1

private def leftMul {ι ρ σ : Type*} [Fintype ρ] (M : Matrix ι ρ ℝ) :
    Matrix ρ σ ℝ →ₗ[ℝ] Matrix ι σ ℝ where
  toFun X := M * X
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

private def rightMul {ι ρ σ : Type*} [Fintype ρ] (M : Matrix ρ σ ℝ) :
    Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι σ ℝ where
  toFun X := X * M
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

private noncomputable def tangent {ι ρ : Type*} [Fintype ρ] (W : Matrix ι ρ ℝ) :
    Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  (leftMul W).comp (Matrix.transposeLinearEquiv ι ρ ℝ ℝ).toLinearMap +
    rightMul Wᵀ

private noncomputable def mask {ι : Type*} (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun M := fun i j => A i j * M i j
  map_add' X Y := by ext i j; exact _root_.mul_add _ _ _
  map_smul' c X := by ext i j; exact mul_left_comm _ _ _

private noncomputable def masked {ι ρ : Type*} [Fintype ρ] (A : Matrix ι ι ℝ)
    (W : Matrix ι ρ ℝ) : Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  (mask A).comp (tangent W)

private noncomputable def error {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ι ℝ) (W : Matrix ι ρ ℝ) :
    Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ρ ℝ :=
  (rightMul W).comp (masked A W - tangent W)

private noncomputable def update {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ι ℝ) (W : Matrix ι ρ ℝ) :
    Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ρ ℝ :=
  -error A W + (1 / 2 : ℝ) •
    (leftMul (W * Wᵀ)).comp (error A W)

private noncomputable def edge {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else 0

private def degreeScale (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * p

private noncomputable def tolerance (n : ℕ) (p : ℝ) : ℝ :=
  degreeScale n p ^ (-(1 / 16) : ℝ)

private def restrictRows {n r : ℕ} (S : Finset (Fin n)) (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix S (Fin r) ℝ := fun i a => U i.1 a

private noncomputable def weights {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (S : Finset (Fin n)) : Matrix S S ℝ := fun i j => edge G i.1 j.1 / p

private def Input {n r : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (S : Finset (Fin n)) : Prop :=
  (∀ i, (G.degree i : ℝ) ≤ 2 * degreeScale n p) ∧
  (∀ z : Fin n → ℝ, (∑ i, (∑ j, (edge G i j - p) * z j) ^ 2) ≤
    degreeScale n p ^ (3 / 2 : ℝ) * ∑ j, z j ^ 2) ∧
  Uᵀ * U = 1 ∧
  (∀ i, (∑ a, U i a ^ 2) ≤ (r : ℝ) / n) ∧
  ((Sᶜ : Finset (Fin n)).card : ℝ) ≤ 2 * (r : ℝ) ^ 3 * n * tolerance n p ^ 6 ∧
  (∀ i ∈ S, ∀ a b, |(∑ j ∈ S, edge G i j * (U j a * U j b)) / p -
    (1 : Matrix (Fin r) (Fin r) ℝ) a b| ≤ (1 + (r : ℝ)) * tolerance n p)

private theorem error_split {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (W X : Matrix ι ρ ℝ) (A : Matrix ι ι ℝ) (i : ι) (b : ρ) :
    error A W X i b =
      (∑ a, W i a * ((fun j k => A j k - 1 : Matrix ι ι ℝ) *ᵥ
        (fun j => X j a * W j b)) i) +
      (∑ a, X i a * ∑ j, (A i j - 1) * (W j a * W j b)) := by
  let E : Matrix ι ι ℝ := fun j k => A j k - 1
  have hTan (k : ι) : tangent W X i k =
      ∑ a, (W i a * X k a + X i a * W k a) := by
    change (W * Xᵀ + X * Wᵀ) i k = _
    simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Finset.sum_add_distrib]
  have hEntry (k : ι) :
      (masked A W X - tangent W X) i k =
        ∑ a, E i k * (W i a * X k a + X i a * W k a) := by
    change A i k * tangent W X i k - tangent W X i k = _
    calc
      _ = E i k * tangent W X i k := by dsimp only [E]; ring
      _ = _ := by rw [hTan, Finset.mul_sum]
  change (∑ k, (masked A W X - tangent W X) i k * W k b) =
    (∑ a, W i a * (E *ᵥ (fun j => X j a * W j b)) i) +
      (∑ a, X i a * ∑ j, E i j * (W j a * W j b))
  simp only [hEntry, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem upper_update {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (A : Matrix ι ι ℝ) (W X : Matrix ι ρ ℝ) (hGram : Wᵀ * W = 1) :
    ‖update A W X‖ ≤ (1 + (Fintype.card ρ : ℝ) / 2) * ‖error A W X‖ := by
  let B := error A W X
  let P := W * Wᵀ
  have hF : ‖W‖ ^ 2 = (Fintype.card ρ : ℝ) := by
    have hOne (a : ρ) : ∑ i, W i a ^ 2 = 1 := by
      simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, pow_two] using
        congrFun (congrFun hGram a) a
    rw [matrix_norm_sq, Finset.sum_comm]
    simp only [hOne, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hP : ‖P‖ ≤ (Fintype.card ρ : ℝ) := calc
    _ ≤ ‖W‖ * ‖Wᵀ‖ := Matrix.frobenius_norm_mul W Wᵀ
    _ = _ := by rw [Matrix.frobenius_norm_transpose, ← pow_two, hF]
  change ‖-B + (1 / 2 : ℝ) • (P * B)‖ ≤ _
  calc
    _ ≤ ‖-B‖ + ‖(1 / 2 : ℝ) • (P * B)‖ := norm_add_le _ _
    _ = ‖B‖ + (1 / 2) * ‖P * B‖ := by
      rw [norm_neg, norm_smul]
      norm_num
    _ ≤ ‖B‖ + (1 / 2) * ((Fintype.card ρ : ℝ) * ‖B‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((Matrix.frobenius_norm_mul P B).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2))
    _ = _ := by ring


private theorem spectral_restriction {n : ℕ} (S : Finset (Fin n))
    (K : Matrix (Fin n) (Fin n) ℝ) (p L : ℝ) (hp : 0 < p)
    (hK : ∀ z : Fin n → ℝ, (∑ i, (K *ᵥ z) i ^ 2) ≤ L * ∑ i, z i ^ 2)
    (z : S → ℝ) :
    ∑ i : S, ((fun i j => K i.1 j.1 / p : Matrix S S ℝ) *ᵥ z) i ^ 2 ≤
      L / p ^ 2 * ∑ i : S, z i ^ 2 := by
  classical
  let v : Fin n → ℝ := fun i => if hi : i ∈ S then z ⟨i, hi⟩ else 0
  have hv (i : S) : v i.1 = z i := dif_pos i.2
  have hz (i : Fin n) (hi : i ∉ S) : v i = 0 := dif_neg hi
  have hRestrict (f : Fin n → ℝ) (h : ∀ i, i ∉ S → f i = 0) :
      (∑ i, f i) = ∑ i : S, f i.1 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => h j hj)]
    exact Finset.sum_subtype S (fun _ => Iff.rfl) f
  have hMul (i : S) :
      ((fun i j => K i.1 j.1 / p : Matrix S S ℝ) *ᵥ z) i = (K *ᵥ v) i.1 / p := by
    simp only [Matrix.mulVec, dotProduct]
    rw [hRestrict (fun j => K i.1 j * v j) (fun j hj => by simp [hz j hj]),
      Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [hv j]; ring
  have hNorm : ∑ i, v i ^ 2 = ∑ i : S, z i ^ 2 := by
    rw [hRestrict (fun i => v i ^ 2) (fun i hi => by simp [hz i hi])]
    simp only [hv]
  have hSub : (∑ i : S, (K *ᵥ v) i.1 ^ 2) ≤ ∑ i, (K *ᵥ v) i ^ 2 := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => (K *ᵥ v) i ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => sq_nonneg _)
  simp only [hMul, div_pow, ← Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).2
  calc
    _ ≤ _ := hSub.trans (hK v)
    _ = (L / p ^ 2 * ∑ i : S, z i ^ 2) * p ^ 2 := by
      rw [hNorm]
      field_simp <;> ring

private theorem transformed_row {n r : ℕ} {S : Finset (Fin n)}
    {U : Matrix (Fin n) (Fin r) ℝ} {W : Matrix S (Fin r) ℝ}
    {C : Matrix (Fin r) (Fin r) ℝ}
    (hW : W = restrictRows S U * C) (hc : ∀ a b, |C a b| ≤ 2)
    (hn : 0 < (n : ℝ)) (hRow : ∀ i, (∑ a, U i a ^ 2) ≤ (r : ℝ) / n)
    (i : S) (a : Fin r) :
    W i a ^ 2 ≤ 4 * (r : ℝ) ^ 2 / n := by
  have hcc : (∑ b, C b a ^ 2) ≤ 4 * (r : ℝ) := calc
    _ ≤ ∑ _b : Fin r, (4 : ℝ) := Finset.sum_le_sum fun b _ => by
      have hh := pow_le_pow_left₀ (abs_nonneg (C b a)) (hc b a) 2
      simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hh
    _ = _ := by simp [nsmul_eq_mul, mul_comm]
  rw [hW]
  change (∑ b, U i.1 b * C b a) ^ 2 ≤ _
  calc
    _ ≤ (∑ b, U i.1 b ^ 2) * ∑ b, C b a ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (U i.1) (fun b => C b a)
    _ ≤ ((r : ℝ) / n) * (4 * (r : ℝ)) :=
      mul_le_mul (hRow i.1) hcc (by positivity) (by positivity)
    _ = _ := by ring

private theorem normalized_moment {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (E : Matrix ι ι ℝ) (V W : Matrix ι ρ ℝ) (C : Matrix ρ ρ ℝ) (e : ℝ)
    (hW : W = V * C) (hc : ∀ a b, |C a b| ≤ 2) (he : 0 ≤ e)
    (hM : ∀ i a b, |∑ j, E i j * (V j a * V j b)| ≤ e)
    (i : ι) (a b : ρ) :
    |∑ j, E i j * (W j a * W j b)| ≤ 4 * (Fintype.card ρ : ℝ) ^ 2 * e := by
  have hExpansion : (∑ j, E i j * (W j a * W j b)) =
      ∑ c, ∑ d, (C c a * C d b) * ∑ j, E i j * (V j c * V j d) := by
    simp only [hW, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hExpansion]
  calc
    _ ≤ ∑ c, |∑ d, (C c a * C d b) * ∑ j, E i j * (V j c * V j d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : ρ, ∑ _d : ρ, (4 * e) := by
      refine Finset.sum_le_sum fun c _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun d _ => ?_
      simp only [abs_mul]
      have h4 : |C c a| * |C d b| ≤ 4 := by
        norm_num at ⊢
        exact (mul_le_mul (hc c a) (hc d b) (abs_nonneg _)
          (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num)
      exact mul_le_mul h4 (hM i c d) (abs_nonneg _) (by norm_num)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


private theorem original_moment {n r : ℕ} {S : Finset (Fin n)}
    {U : Matrix (Fin n) (Fin r) ℝ} {G : SimpleGraph (Fin n)} {p : ℝ}
    (h : Input G p U S) (hn : 0 < (n : ℝ)) (hp : 0 < p)
    (i : S) (a b : Fin r) :
    |∑ j : S, (weights G p S i j - 1) * (U j.1 a * U j.1 b)| ≤
      (1 + (r : ℝ)) * tolerance n p + 2 * (r : ℝ) ^ 4 * tolerance n p ^ 6 := by
  classical
  let f : Fin n → ℝ := fun j => U j a * U j b
  have hAll : (∑ j, f j) = (1 : Matrix (Fin r) (Fin r) ℝ) a b := by
    simpa only [f, Matrix.mul_apply, transpose_apply] using
      congrFun (congrFun h.2.2.1 a) b
  have hPart := (Finset.sum_add_sum_compl S f).trans hAll
  have hSum : (∑ j : S, (weights G p S i j - 1) * f j.1) =
      (∑ j ∈ S, edge G i.1 j * f j) / p - ∑ j ∈ S, f j := calc
    _ = ∑ j ∈ S, (edge G i.1 j / p - 1) * f j :=
      (Finset.sum_subtype S (fun _ => Iff.rfl) _).symm
    _ = _ := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
  have hf (j : Fin n) : |f j| ≤ (r : ℝ) / n := by
    have ha : U j a ^ 2 ≤ (r : ℝ) / n := (Finset.single_le_sum
        (fun c _ => sq_nonneg (U j c)) (Finset.mem_univ a)).trans (h.2.2.2.1 j)
    have hb : U j b ^ 2 ≤ (r : ℝ) / n := (Finset.single_le_sum
        (fun c _ => sq_nonneg (U j c)) (Finset.mem_univ b)).trans (h.2.2.2.1 j)
    change |U j a * U j b| ≤ _
    rw [abs_mul]
    nlinarith [sq_nonneg (|U j a| - |U j b|), sq_abs (U j a), sq_abs (U j b)]
  have hLoss : |∑ j ∈ Sᶜ, f j| ≤ 2 * (r : ℝ) ^ 4 * tolerance n p ^ 6 := calc
    _ ≤ ∑ j ∈ Sᶜ, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Sᶜ, (r : ℝ) / n := Finset.sum_le_sum fun j _ => hf j
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (2 * (r : ℝ) ^ 3 * n * tolerance n p ^ 6) * ((r : ℝ) / n) :=
          mul_le_mul_of_nonneg_right h.2.2.2.2.1 (by positivity)
        _ = _ := by field_simp <;> ring
  change |∑ j : S, (weights G p S i j - 1) * f j.1| ≤ _
  rw [hSum]
  have hTerm : (∑ j ∈ S, edge G i.1 j * f j) / p - ∑ j ∈ S, f j =
      ((∑ j ∈ S, edge G i.1 j * f j) / p - (1 : Matrix (Fin r) (Fin r) ℝ) a b) +
      ∑ j ∈ Sᶜ, f j := by linarith only [hPart]
  rw [hTerm]
  exact (abs_add_le _ _).trans (add_le_add (h.2.2.2.2.2 i.1 i.2 a b) hLoss)

private theorem scale_tolerance (κ c : ℝ) (hκ : 0 < κ) (hc : 1 ≤ c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
      (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) → 0 < (n : ℝ) ∧ 0 < (p : ℝ) ∧
        0 < tolerance n p ∧ c * tolerance n p ≤ 1 := by
  have hT : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ κ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hT.eventually (Filter.eventually_gt_atTop (c ^ (16 : ℕ))))
  refine ⟨max 1 N, fun n hn p hp => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hD : c ^ (16 : ℕ) < degreeScale n p := calc
    _ < (n : ℝ) ^ κ := hN n ((le_max_right _ _).trans hn)
    _ = (n : ℝ) * (n : ℝ) ^ (-1 + κ) := by
      conv_lhs => rw [show κ = 1 + (-1 + κ) by ring, Real.rpow_add hn', Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hn'.le
  have hcpos : 0 < c := by linarith
  have hDpos : 0 < degreeScale n p := (pow_pos hcpos _).trans hD
  have hp' : 0 < (p : ℝ) := by
    by_contra! hp'
    exact hDpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hn'.le hp')
  refine ⟨hn', hp', Real.rpow_pos_of_pos hDpos _, ?_⟩
  have hh := Real.rpow_le_rpow_of_nonpos (pow_pos hcpos 16) hD.le
    (by norm_num : (-(1 / 16) : ℝ) ≤ 0)
  change tolerance n p ≤ (c ^ (16 : ℕ)) ^ (-(1 / 16) : ℝ) at hh
  rw [← Real.rpow_natCast, ← Real.rpow_mul hcpos.le] at hh
  norm_num at hh
  have ht : tolerance n p ≤ c⁻¹ := by simpa only [Real.rpow_neg_one] using hh
  exact (mul_le_mul_of_nonneg_left ht hcpos.le).trans_eq (mul_inv_cancel₀ hcpos.ne')

set_option maxHeartbeats 1000000 in
theorem result : H3 := by
  classical
  intro r κ hκ
  let R : ℝ := r
  let C₀ : ℝ := 4 * R ^ 2 * (1 + R + 2 * R ^ 4)
  let c : ℝ := 1 + 4 * (1 + R / 2) * R * C₀
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  obtain ⟨N, hN⟩ := scale_tolerance κ c hκ hc
  refine ⟨N, fun n hn p hp G U S h W C hW X => ?_⟩
  obtain ⟨hn', hp', ht, hct⟩ := hN n hn p hp
  let t := tolerance n (p : ℝ)
  let D := degreeScale n (p : ℝ)
  let A := weights G (p : ℝ) S
  let E : Matrix S S ℝ := fun i j => A i j - 1
  let K : Matrix (Fin n) (Fin n) ℝ := fun i j => edge G i j - p
  have hD : 0 < D := mul_pos hn' hp'
  have ht1 : t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hc ht.le
    linarith
  have htPow (k : ℕ) : t ^ (k + 1) ≤ t := by
    simpa only [pow_succ, one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) ht.le ht1) ht.le
  have hE : E = fun i j => K i.1 j.1 / p := by
    ext i j
    change edge G i.1 j.1 / (p : ℝ) - 1 = (edge G i.1 j.1 - p) / (p : ℝ)
    field_simp
  have hSpect : ∀ z : S → ℝ, (∑ i, (E *ᵥ z) i ^ 2) ≤
      (D ^ (3 / 2 : ℝ) / (p : ℝ) ^ 2) * ∑ i, z i ^ 2 := by
    rw [hE]
    exact spectral_restriction S K p _ hp' h.2.1
  have hMoment (i : S) (a b : Fin r) :
      (∑ j : S, E i j * (W j a * W j b)) ^ 2 ≤ (C₀ * t) ^ 2 := by
    have hAbs := normalized_moment E (restrictRows S U) W C
      ((1 + R) * t + 2 * R ^ 4 * t ^ 6) hW.1 hW.2.2.2
      (by positivity) (original_moment h hn' hp') i a b
    have hT : (1 + R) * t + 2 * R ^ 4 * t ^ 6 ≤ (1 + R + 2 * R ^ 4) * t := calc
      _ ≤ (1 + R) * t + (2 * R ^ 4) * t := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (htPow 5) (by positivity))
      _ = _ := by ring
    have hL := hAbs.trans (mul_le_mul_of_nonneg_left hT (by positivity))
    have hL' : |∑ j : S, E i j * (W j a * W j b)| ≤ C₀ * t := by
      exact hL.trans_eq (by simp only [C₀, Fintype.card_fin]; ring)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hL' 2
  have hSq : (D * t ^ 4) ^ 2 = D ^ (3 / 2 : ℝ) := by
    dsimp [t, tolerance]
    change (D * (D ^ (-(1 / 16) : ℝ)) ^ (4 : ℕ)) ^ (2 : ℕ) = _
    rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hD.le, ← Real.rpow_natCast D,
      ← Real.rpow_add hD]
    congr 1
    norm_num
  have hFactor : (4 * R ^ 2 / n) ^ 2 * (D ^ (3 / 2 : ℝ) / (p : ℝ) ^ 2) ≤
      (C₀ * t) ^ 2 := by
    rw [← hSq]
    have hId : (4 * R ^ 2 / n) ^ 2 * ((D * t ^ 4) ^ 2 / (p : ℝ) ^ 2) =
        (4 * R ^ 2 * t ^ 4) ^ 2 := by
      dsimp [D, degreeScale]
      field_simp <;> ring
    rw [hId]
    have hCbase : 4 * R ^ 2 ≤ C₀ := by
      unfold C₀
      have hFac : (1 : ℝ) ≤ 1 + R + 2 * R ^ 4 := by linarith [pow_nonneg hR 4]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hFac (show 0 ≤ 4 * R ^ 2 by positivity)
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact (mul_le_mul_of_nonneg_left (htPow 3) (show 0 ≤ 4 * R ^ 2 by positivity)).trans
      (mul_le_mul_of_nonneg_right hCbase ht.le)
  have hEstimate := contraction_estimate W X E (4 * R ^ 2 / n)
    (D ^ (3 / 2 : ℝ) / (p : ℝ) ^ 2) ((C₀ * t) ^ 2) (by positivity) (by positivity)
    (transformed_row hW.1 hW.2.2.2 hn' h.2.2.2.1) hSpect hMoment
  have hError : ‖error A W X‖ ≤ (2 * R * C₀ * t) * ‖X‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    have hPoint (i : S) (b : Fin r) : error A W X i b =
        (∑ a, W i a * (E *ᵥ (fun j => X j a * W j b)) i) +
        (∑ a, X i a * ∑ j, E i j * (W j a * W j b)) := error_split W X A i b
    calc
      _ ≤ (2 * R ^ 2 *
          ((4 * R ^ 2 / n) ^ 2 * (D ^ (3 / 2 : ℝ) / (p : ℝ) ^ 2) + (C₀ * t) ^ 2)) * ‖X‖ ^ 2 := by
        rw [matrix_norm_sq, matrix_norm_sq]
        simpa only [Fintype.card_fin, R, hPoint] using hEstimate
      _ ≤ (2 * R ^ 2 * ((C₀ * t) ^ 2 + (C₀ * t) ^ 2)) * ‖X‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add hFactor le_rfl) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  have hSmall : (1 + R / 2) * (2 * R * C₀ * t) ≤ 1 / 2 := by
    change c * t ≤ 1 at hct
    dsimp [c] at hct
    nlinarith only [hct, ht.le]
  change ‖update A W X‖ ≤ _
  calc
    _ ≤ (1 + R / 2) * ‖error A W X‖ := by
      simpa only [Fintype.card_fin] using upper_update A W X hW.2.1
    _ ≤ ((1 + R / 2) * (2 * R * C₀ * t)) * ‖X‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hError (by positivity)
    _ ≤ (1 / 2 : ℝ) * ‖X‖ := mul_le_mul_of_nonneg_right hSmall (norm_nonneg X)
    _ = _ := by ring

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3.result
