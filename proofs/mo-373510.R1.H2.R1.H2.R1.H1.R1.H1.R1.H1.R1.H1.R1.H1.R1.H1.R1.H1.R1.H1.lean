import OMAReductions.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open Matrix
open scoped BigOperators

private abbrev Index := Fin 22

private def hyperbolicPartner (i : ℕ) : ℕ :=
  if i % 2 = 0 then i + 1 else i - 1

private def e8 (i j : ℕ) : ℤ :=
  if i = j then -2 else
    if (min i j < 6 ∧ max i j = min i j + 1) ∨
      (min i j = 2 ∧ max i j = 7) then 1 else 0

private def k3Lattice : Matrix Index Index ℤ := fun i j =>
  if i.val < 6 then
    if j.val = hyperbolicPartner i.val then 1 else 0
  else if j.val < 6 then 0
  else if i.val < 14 then
    if j.val < 14 then e8 (i.val - 6) (j.val - 6) else 0
  else if j.val < 14 then 0
  else e8 (i.val - 14) (j.val - 14)

private def positiveDirections : Matrix Index (Fin 3) ℤ := fun i k =>
  if i.val = 2 * k.val ∨ i.val = 2 * k.val + 1 then 1 else 0

private def nullDirection : Index → ℤ := Pi.single 0 1

private def pairing {n : ℕ} (Q : Fin n → Fin n → ℤ) {R : Type} [CommRing R]
    (u v : Fin n → R) : R :=
  ∑ i, ∑ j, u i * (Q i j : R) * v j

private theorem pairing_eq_dot {R : Type} [CommRing R] (u v : Index → R) :
    pairing k3Lattice u v = u ⬝ᵥ ((k3Lattice.map (Int.castRingHom R)) *ᵥ v) := by
  rw [Matrix.dot_mulVec_eq_sum_sum, Finset.sum_comm]
  rfl

private theorem gram : positiveDirectionsᵀ * k3Lattice * positiveDirections = (2 : Matrix (Fin 3) (Fin 3) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem positive :
    ∃ p : Fin 3 → Index → ℝ, ∀ c : Fin 3 → ℝ, c ≠ 0 →
      let x := ∑ k, c k • p k
      0 < pairing k3Lattice x x := by
  let P := positiveDirections.map (Int.castRingHom ℝ)
  let Q := k3Lattice.map (Int.castRingHom ℝ)
  have hGram : Pᵀ * Q * P = (2 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M.map (Int.castRingHom ℝ)) gram
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map,
      Matrix.map_ofNat (map_zero (Int.castRingHom ℝ)) 2] at h
    simpa only [map_ofNat, Matrix.diagonal_ofNat] using h
  refine ⟨Pᵀ, fun c hc => ?_⟩
  have hpc : ∑ k, c k • Pᵀ k = P *ᵥ c := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  simp only [hpc, pairing_eq_dot]
  change 0 < (P *ᵥ c) ⬝ᵥ (Q *ᵥ (P *ᵥ c))
  rw [dotProduct_comm (P *ᵥ c), ← Matrix.dotProduct_transpose_mulVec P c,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hGram, Matrix.ofNat_mulVec]
  have hsum : 0 < ∑ i : Fin 3, c i ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! hz
      exact hc (funext hz)
    exact Finset.sum_pos' (fun j _ => sq_nonneg (c j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  calc
    0 < 2 * ∑ i : Fin 3, c i ^ 2 := mul_pos (by norm_num) hsum
    _ = c ⬝ᵥ ((2 : ℝ) • c) := by
      simp only [dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring

private theorem null : ∃ r : Index → ℤ, r ≠ 0 ∧ pairing k3Lattice r r = 0 := by
  refine ⟨nullDirection, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [nullDirection] at h0
  · decide +kernel

private theorem lattice_symmetric : ∀ i j, k3Lattice i j = k3Lattice j i := by
  intro i
  fin_cases i <;> decide +kernel

private def e8Inverse : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-4, -7, -10, -8, -6, -4, -2, -5;
     -7, -14, -20, -16, -12, -8, -4, -10;
     -10, -20, -30, -24, -18, -12, -6, -15;
     -8, -16, -24, -20, -15, -10, -5, -12;
     -6, -12, -18, -15, -12, -8, -4, -9;
     -4, -8, -12, -10, -8, -6, -3, -6;
     -2, -4, -6, -5, -4, -3, -2, -3;
     -5, -10, -15, -12, -9, -6, -3, -8]

private def latticeInverse : Matrix Index Index ℤ := fun i j =>
  if i.val < 6 then
    if j.val = hyperbolicPartner i.val then 1 else 0
  else if j.val < 6 then 0
  else if i.val < 14 then
    if j.val < 14 then e8Inverse (Fin.ofNat 8 (i.val - 6)) (Fin.ofNat 8 (j.val - 6)) else 0
  else if j.val < 14 then 0
  else e8Inverse (Fin.ofNat 8 (i.val - 14)) (Fin.ofNat 8 (j.val - 14))

private theorem inverse_left : latticeInverse * k3Lattice = 1 := by
  ext i j
  revert j
  fin_cases i <;> decide +kernel

private theorem inverse_right : k3Lattice * latticeInverse = 1 := by
  ext i j
  revert j
  fin_cases i <;> decide +kernel

end OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1

open OMA.P_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_373510_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  ⟨lattice_symmetric, ⟨latticeInverse, inverse_left, inverse_right⟩, positive, null⟩
