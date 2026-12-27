import OMAStatements.S_mo_354736
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

-- Credit: @AmitPinchasi and @weizj99 for the upstream proofs.
namespace MO354736
open OMA.S_mo_354736
open Finset Real

abbrev I := Fin 13

def off : I → I × I :=
  ![(0,0), (3,9), (12,8), (9,1), (7,5), (4,7), (10,11),
    (5,4), (2,12), (1,3), (11,6), (6,10), (8,2)]

def cp (p : I × I) : I × I := ((off (p.2 - p.1)).1 + p.1, (off (p.2 - p.1)).2 + p.1)

theorem cp_inv : ∀ p : I × I, cp (cp p) = p := by decide +kernel
theorem cp_swap : ∀ i j : I, cp (j, i) = (cp (i, j)).swap := by decide +kernel

def mn (x y : Vectors 13) (p : I × I) : ℝ := x p.1 * y p.2 - x p.2 * y p.1

noncomputable def B : BilinearProduct 13 := by
  refine LinearMap.mk₂ ℝ (fun x y => Matrix.of fun i j => (sqrt 2)⁻¹ * mn x y (cp (i, j)))
    ?_ ?_ ?_ ?_ <;> intros <;> ext <;> simp [mn] <;> ring

lemma contraction (x y : Vectors 13) : (B x y).mulVec x = 0 := by
  funext i
  change (∑ j : I, (sqrt 2)⁻¹ * mn x y (cp (i, j)) * x j) = 0
  simp_rw [mul_assoc, ← mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight i) fun j => mn x y (cp (i, j)) * x j]
  have h0 (u v : Vectors 13) : (∑ d : I, mn u v (off d) * u d) = 0 := by
    simp [Fin.sum_univ_succ, mn, off]; ring
  apply mul_eq_zero_of_right
  simpa [cp, mn] using h0 (x <| · + i) (y <| · + i)

end MO354736

open OMA.S_mo_354736 MO354736 Finset Real in
theorem OMA.solution : type_of% @OMA.S_mo_354736.main := by
  refine ⟨13, by decide, B, fun x y => ⟨?_, ?_, ?_, ?_⟩⟩
  · ext i j
    change (sqrt 2)⁻¹ * mn x y (cp (j, i)) = -((sqrt 2)⁻¹ * mn x y (cp (i, j)))
    rw [cp_swap]; simp [mn]; ring
  · exact contraction x y
  · have h : B x y = -(B y x) := by ext i j; change _ * mn x y _ = -(_ * mn y x _); unfold mn; ring
    rw [h, Matrix.neg_mulVec, contraction, neg_zero]
  · let e : I × I ≃ I × I := ⟨cp, cp, cp_inv, cp_inv⟩
    have h := e.sum_comp fun p => mn x y p ^ 2
    simp only [Fintype.sum_prod_type] at h
    change (∑ i : I, ∑ j : I, ((sqrt 2)⁻¹ * mn x y (cp (i, j))) ^ 2) = _
    simp_rw [mul_pow, ← mul_sum]
    rw [show (∑ i : I, ∑ j : I, mn x y (cp (i, j)) ^ 2) = _ from h, inv_pow,
      sq_sqrt (by norm_num)]
    have hm : (∑ i : I, ∑ j : I, mn x y (i, j) ^ 2) =
        2 * (dotProduct x x * dotProduct y y - dotProduct x y ^ 2) := by
      have h1 : ∀ i j : I, mn x y (i, j) ^ 2 =
          (x i * x i) * (y j * y j) + (y i * y i) * (x j * x j) -
            2 * ((x i * y i) * (x j * y j)) := fun _ _ => by unfold mn; ring
      simp only [h1, sum_sub_distrib, sum_add_distrib, ← mul_sum,
        ← sum_mul, dotProduct]
      ring
    rw [hm]; ring
