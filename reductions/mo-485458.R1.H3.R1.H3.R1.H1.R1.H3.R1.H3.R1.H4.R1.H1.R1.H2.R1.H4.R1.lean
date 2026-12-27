import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Matrix
open scoped BigOperators Classical Matrix.Norms.Frobenius

namespace OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1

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

private def quadratic {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  z ⬝ᵥ (Y *ᵥ z)

private theorem tangent_apply {ι ρ : Type*} [Fintype ρ]
    (W X : Matrix ι ρ ℝ) : tangent W X = W * Xᵀ + X * Wᵀ := rfl

private theorem masked_transpose {ι ρ : Type*} [Fintype ρ] {A : Matrix ι ι ℝ}
    (hA : Aᵀ = A) (W X : Matrix ι ρ ℝ) : (masked A W X)ᵀ = masked A W X := by
  have hT : (tangent W X)ᵀ = tangent W X := by
    rw [tangent_apply, transpose_add, transpose_mul, transpose_mul,
      transpose_transpose, transpose_transpose, add_comm]
  ext i j
  exact congrArg₂ (· * ·) (congrFun (congrFun hA i) j)
    (congrFun (congrFun hT i) j)

private theorem tangent_update {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] {A : Matrix ι ι ℝ} (hA : Aᵀ = A) {W : Matrix ι ρ ℝ}
    (hW : Wᵀ * W = 1) (X : Matrix ι ρ ℝ) :
    tangent W (X - update A W X) * W = masked A W X * W := by
  let B := error A W X
  have hB : B = (masked A W X - tangent W X) * W := rfl
  have hSym : Bᵀ * W = Wᵀ * B := by
    have hT : (tangent W X)ᵀ = tangent W X := by
      rw [tangent_apply, transpose_add, transpose_mul, transpose_mul,
        transpose_transpose, transpose_transpose, add_comm]
    rw [hB, transpose_mul, transpose_sub, masked_transpose hA, hT, Matrix.mul_assoc]
  have hUpdate : update A W X = -B + (1 / 2 : ℝ) • ((W * Wᵀ) * B) := rfl
  have hFormula (Z : Matrix ι ρ ℝ) : tangent W Z * W = W * (Zᵀ * W) + Z := by
    rw [tangent_apply, Matrix.add_mul, Matrix.mul_assoc W, Matrix.mul_assoc Z, hW, Matrix.mul_one]
  have hP : (((W * Wᵀ) * B)ᵀ * W) = Bᵀ * W := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc Bᵀ,
      Matrix.mul_assoc W, hW, Matrix.mul_one]
  have hU : tangent W (update A W X) * W = -B := by
    rw [hFormula, hUpdate, transpose_add, transpose_neg, transpose_smul, Matrix.add_mul,
      Matrix.neg_mul, Matrix.smul_mul, hP, hSym, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc W]
    module
  rw [map_sub, Matrix.sub_mul, hU, sub_neg_eq_add, hB, Matrix.sub_mul, add_sub_cancel]
  
private theorem solve_update {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (T : Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ρ ℝ)
    (hT : ∀ X, ‖T X‖ ≤ ‖X‖ / 2) (X₀ R : Matrix ι ρ ℝ) :
    ∃ X, X - T X = R ∧ ‖X - X₀‖ ≤ 2 * ‖R - (X₀ - T X₀)‖ := by
  let L : Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ρ ℝ := LinearMap.id - T
  have hL (X : Matrix ι ρ ℝ) : L X = X - T X := rfl
  have hBound (X : Matrix ι ρ ℝ) : ‖X‖ ≤ 2 * ‖L X‖ := by
    have hh := norm_add_le (L X) (T X)
    rw [hL, sub_add_cancel] at hh
    rw [hL]
    linarith [hT X]
  have hi : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro X hX
    have hz : L X = 0 := LinearMap.mem_ker.mp hX
    have hb := hBound X
    rw [hz, norm_zero, mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  obtain ⟨X, hX⟩ := LinearMap.surjective_of_injective hi R
  refine ⟨X, hX, ?_⟩
  simpa only [map_sub, hX, hL X₀] using hBound (X - X₀)

private theorem stress_of_certificate {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ι] {Y : Matrix ι ι ℝ} {W : Matrix ι ρ ℝ}
    (hSym : Yᵀ = Y) (hYW : Y * W = W)
    [DecidableEq ρ] (hW : Wᵀ * W = 1)
    (hq : ∀ z, Wᵀ *ᵥ z = 0 → quadratic Y z ≤ (z ⬝ᵥ z) / 2) :
    (1 - Y).PosSemidef ∧
      ∀ z : ι → ℝ, (1 - Y) *ᵥ z = 0 ↔ ∃ a : ρ → ℝ, z = W *ᵥ a := by
  classical
  let M : Matrix ι ι ℝ := 1 - Y
  have hMW : M * W = 0 := by simp [M, Matrix.sub_mul, hYW]
  have hMT : Mᵀ = M := by simp [M, hSym]
  have hMH : M.IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hMT
  have hMv (a : ρ → ℝ) : M *ᵥ (W *ᵥ a) = 0 := by rw [mulVec_mulVec, hMW, zero_mulVec]
  have hDecomp (v : ι → ℝ) :
      ∃ a : ρ → ℝ, ∃ z : ι → ℝ, Wᵀ *ᵥ z = 0 ∧ v = z + W *ᵥ a := by
    refine ⟨Wᵀ *ᵥ v, v - W *ᵥ (Wᵀ *ᵥ v), ?_, (sub_add_cancel _ _).symm⟩
    rw [mulVec_sub, mulVec_mulVec, hW, one_mulVec, sub_self]
  have hLow (z : ι → ℝ) (hz : Wᵀ *ᵥ z = 0) : (z ⬝ᵥ z) / 2 ≤ z ⬝ᵥ (M *ᵥ z) := by
    have hh := hq z hz
    unfold quadratic at hh
    rw [show M = 1 - Y from rfl, sub_mulVec, one_mulVec, dotProduct_sub]
    linarith
  constructor
  · refine (Matrix.posSemidef_iff_dotProduct_mulVec).2 ⟨hMH, ?_⟩
    intro v
    obtain ⟨a, z, hz, rfl⟩ := hDecomp v
    have hCross : (W *ᵥ a) ⬝ᵥ (M *ᵥ z) = 0 := by
      rw [← Matrix.dotProduct_transpose_mulVec M z (W *ᵥ a), hMT, hMv, dotProduct_zero]
    change 0 ≤ star (z + W *ᵥ a) ⬝ᵥ (M *ᵥ (z + W *ᵥ a))
    simp only [star_trivial, mulVec_add, hMv, add_zero, add_dotProduct, hCross]
    have hNonneg : 0 ≤ z ⬝ᵥ z := by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
    linarith [hLow z hz]
  · intro v
    constructor
    · intro hv
      change M *ᵥ v = 0 at hv
      obtain ⟨a, z, hz, rfl⟩ := hDecomp v
      have hzM : M *ᵥ z = 0 := by simpa only [mulVec_add, hMv, add_zero] using hv
      have hl := hLow z hz
      rw [hzM, dotProduct_zero] at hl
      have hNonneg : 0 ≤ z ⬝ᵥ z := by
        unfold dotProduct
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
      have hz0 : z = 0 := dotProduct_self_eq_zero.mp (by linarith)
      exact ⟨a, by rw [hz0, zero_add]⟩
    · rintro ⟨a, rfl⟩
      exact hMv a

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

private def LargeInputs (r : ℕ) (κ : ℝ)
    (P : ∀ n : ℕ, ℝ → SimpleGraph (Fin n) → Matrix (Fin n) (Fin r) ℝ →
      Finset (Fin n) → Prop) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
    (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) →
    ∀ (G : SimpleGraph (Fin n)) (U : Matrix (Fin n) (Fin r) ℝ) (S : Finset (Fin n)),
      Input G p U S → P n p G U S

private def Frame {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (V B : Matrix ι ρ ℝ) (C : Matrix ρ ρ ℝ) : Prop :=
  B = V * C ∧ Bᵀ * B = 1 ∧ IsUnit C ∧ ∀ a b, |C a b| ≤ 2

-- The removed rows consume at most half of the original column energy.
def H1 : Prop :=
  ∀ (r : ℕ) (κ : ℝ), 0 < κ →
    LargeInputs r κ fun _ _ _ U S =>
      ∀ a : Fin r → ℝ, (a ⬝ᵥ a) / 2 ≤
        quadratic ((restrictRows S U)ᵀ * restrictRows S U) a

-- Normalize the retained columns with a bounded invertible change of basis.
def H2 : Prop :=
  ∀ (n r : ℕ) (S : Finset (Fin n)) (V : Matrix S (Fin r) ℝ),
    (∀ a : Fin r → ℝ, (a ⬝ᵥ a) / 2 ≤ quadratic (Vᵀ * V) a) →
    ∃ (W : Matrix S (Fin r) ℝ) (C : Matrix (Fin r) (Fin r) ℝ), Frame V W C

-- Estimate the update in the Frobenius norm.
def H3 : Prop :=
  ∀ (r : ℕ) (κ : ℝ), 0 < κ →
    LargeInputs r κ fun _ p G U S =>
      ∀ (W : Matrix S (Fin r) ℝ) (C : Matrix (Fin r) (Fin r) ℝ),
        Frame (restrictRows S U) W C →
        ∀ X, ‖update (weights G p S) W X‖ ≤ ‖X‖ / 2

private noncomputable def start {ι ρ : Type*} (W : Matrix ι ρ ℝ) : Matrix ι ρ ℝ :=
  (1 / 2 : ℝ) • W

private noncomputable def prefixIter {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ι ℝ) (W : Matrix ι ρ ℝ) : ℕ → Matrix ι ρ ℝ
  | 0 => 0
  | k + 1 => start W + update A W (prefixIter A W k)

-- Control a finite prefix on the orthogonal complement, with room for its residual.
def H4 : Prop :=
  ∀ (r : ℕ) (κ : ℝ), 0 < κ →
    LargeInputs r κ fun _ p G U S =>
      ∀ (W : Matrix S (Fin r) ℝ) (C : Matrix (Fin r) (Fin r) ℝ),
        Frame (restrictRows S U) W C →
        let A := weights G p S
        ∃ (k : ℕ) (L : ℝ), 0 ≤ L ∧
          (∀ X z, quadratic (masked A W X) z ≤ L * ‖X‖ * (z ⬝ᵥ z)) ∧
          (∀ z, Wᵀ *ᵥ z = 0 →
            quadratic (masked A W (prefixIter A W k)) z ≤ (z ⬝ᵥ z) / 4) ∧
          2 * L * ‖start W - (prefixIter A W k - update A W (prefixIter A W k))‖ ≤ 1 / 4

private theorem tangent_start {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] (W : Matrix ι ρ ℝ) (hW : Wᵀ * W = 1) :
    tangent W (start W) * W = W := by
  simp only [tangent_apply, start, transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_mul, Matrix.mul_assoc, hW, Matrix.mul_one]
  module

private theorem range_eq_of_frame {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] {V W : Matrix ι ρ ℝ} {C : Matrix ρ ρ ℝ}
    (h : Frame V W C) (z : ι → ℝ) :
    (∃ a : ρ → ℝ, z = W *ᵥ a) ↔ (∃ a : ρ → ℝ, z = V *ᵥ a) := by
  obtain ⟨rfl, _, hC, _⟩ := h
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨C *ᵥ a, ha.trans (mulVec_mulVec a V C).symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨c, rfl⟩ := hC
    refine ⟨(↑c⁻¹ : Matrix ρ ρ ℝ) *ᵥ a, ?_⟩
    rw [mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private theorem quadratic_add {ι : Type*} [Fintype ι] (Y Z : Matrix ι ι ℝ)
    (z : ι → ℝ) : quadratic (Y + Z) z = quadratic Y z + quadratic Z z := by
  simp only [quadratic, add_mulVec, dotProduct_add]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
  classical
  intro h1 h2 h3 h4 r κ hκ
  obtain ⟨N₁, hN₁⟩ := h1 r κ hκ
  obtain ⟨N₂, hN₂⟩ := h3 r κ hκ
  obtain ⟨N₃, hN₃⟩ := h4 r κ hκ
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  dsimp only
  intro n hn p hp G U S hDeg hSpec hGram hRow hRemoved hCov
  let A := weights G (p : ℝ) S
  have hInput : Input G (p : ℝ) U S := ⟨hDeg, hSpec, hGram, hRow, hRemoved, hCov⟩
  obtain ⟨W, C, hFrame⟩ := h2 n r S (restrictRows S U)
    (hN₁ n ((le_max_left _ _).trans hn) p hp G U S hInput)
  have h₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right N₁ _).trans hn)
  have h₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right N₁ _).trans hn)
  have hT := hN₂ n h₂ p hp G U S hInput W C hFrame
  obtain ⟨k, L, hL, hMask, hPrefix, hResidual⟩ := hN₃ n h₃ p hp G U S hInput W C hFrame
  obtain ⟨X, hX, hXbound⟩ := solve_update (update A W) hT (prefixIter A W k) (start W)
  let Y := masked A W X
  have hA : Aᵀ = A := by
    ext i j
    simp only [A, weights, edge, transpose_apply]
    rw [G.adj_comm]
  have hYW : Y * W = W := by
    rw [← tangent_update hA hFrame.2.1 X, hX, tangent_start W hFrame.2.1]
  have hq (z : S → ℝ) (hz : Wᵀ *ᵥ z = 0) : quadratic Y z ≤ (z ⬝ᵥ z) / 2 := by
    let X₀ := prefixIter A W k
    have hY : Y = masked A W X₀ + masked A W (X - X₀) := by
      have hadd : X₀ + (X - X₀) = X := by abel
      change masked A W X = _
      rw [← map_add, hadd]
    have hzNonneg : 0 ≤ z ⬝ᵥ z := by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
    have hDist : L * ‖X - X₀‖ ≤ 1 / 4 := by
      have hh := mul_le_mul_of_nonneg_left hXbound hL
      calc
        _ ≤ _ := hh
        _ = 2 * L * ‖start W - (X₀ - update A W X₀)‖ := by ring
        _ ≤ _ := hResidual
    calc
      quadratic Y z = quadratic (masked A W X₀) z +
          quadratic (masked A W (X - X₀)) z := by rw [hY, quadratic_add]
      _ ≤ (z ⬝ᵥ z) / 4 + (1 / 4) * (z ⬝ᵥ z) :=
        add_le_add (hPrefix z hz)
          ((hMask (X - X₀) z).trans (mul_le_mul_of_nonneg_right hDist hzNonneg))
      _ = (z ⬝ᵥ z) / 2 := by ring
  obtain ⟨hPSD, hKernel⟩ := stress_of_certificate (masked_transpose hA W X) hYW hFrame.2.1 hq
  refine ⟨1 - Y, hPSD, ?_, fun z => (hKernel z).trans (range_eq_of_frame hFrame z)⟩
  intro i j hij hAdj
  change (1 : Matrix S S ℝ) i j - (A i j * tangent W X i j) = 0
  simp [hij, A, weights, edge, hAdj]

end OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
