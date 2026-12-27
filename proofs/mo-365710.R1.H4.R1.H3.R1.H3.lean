import OMAReductions.R_mo_365710_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
A finite Taylor expansion reconstructs the Lie generators from the first Weyl pair
and its centralizer. Right fractions then give the whole division ring.
-/

section
open Matrix OMA.R_mo_365710_R1_H4_R1_H3_R1
open private Sp rootMat root grading image bracket PairCentralizer
  from OMAReductions.R_mo_365710_R1_H4_R1_H3_R1

namespace OMA.P_mo_365710_R1_H4_R1_H3_R1_H3

theorem gradedDecomp {K : Type} [Field K] [CharZero K] {n : ℕ} (i : Fin n) (a : Sp K n) :
    let r := root (K := K) i
    let g := grading K n
    ∃ b c d : Sp K n, a = b + c + d ∧ ⁅g, b⁆ = b ∧ ⁅r, b⁆ = 0 ∧
      ⁅g, c⁆ = 0 ∧ ⁅r, ⁅r, c⁆⁆ = 0 ∧ ⁅g, d⁆ = -d ∧ ⁅r, ⁅r, ⁅r, d⁆⁆⁆ = 0 := by
  obtain ⟨M, hM⟩ := a
  rw [← fromBlocks_toBlocks M] at hM
  obtain ⟨hB, hC, hD⟩ := blockMem.mp hM
  refine ⟨⟨fromBlocks 0 M.toBlocks₁₂ 0 0, blockMem.mpr (by simp [hB])⟩,
    ⟨fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂, blockMem.mpr (by simp [hD])⟩,
    ⟨fromBlocks 0 0 M.toBlocks₂₁ 0, blockMem.mpr (by simp [hC])⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  apply Subtype.ext <;>
  simp [root, rootMat, grading, Ring.lie_def, gradeBlocks, fromBlocks_multiply, fromBlocks_add,
    fromBlocks_neg, fromBlocks_toBlocks, mul_sub, sub_mul]

theorem bracket_add {D : Type} [Ring D] (a b c : D) :
    bracket a (b + c) = bracket a b + bracket a c := by
  unfold bracket
  noncomm_ring

theorem bracket_swap {D : Type} [Ring D] (a b c : D) :
    bracket a (bracket b c) = bracket (bracket a b) c + bracket b (bracket a c) := by
  unfold bracket
  noncomm_ring

theorem taylor {D : Type} [DivisionRing D] [CharZero D] {x h : D} (hx : x ≠ 0)
    (bhx : bracket h x = x) (S : Subring D) (hC : PairCentralizer x (x⁻¹ * h) ≤ S)
    (hxS : x ∈ S) (hdS : x⁻¹ * h ∈ S) (hi : ∀ z ∈ S, z⁻¹ ∈ S) :
    (∀ y, bracket h y = y → bracket x y = 0 → y ∈ S) ∧
    (∀ y, bracket h y = 0 → bracket x (bracket x y) = 0 → y ∈ S) ∧
    ∀ y, bracket h y = -y → bracket x (bracket x (bracket x y)) = 0 → y ∈ S := by
  set d := x⁻¹ * h
  have hdx : d * x = x * d + 1 := pair_of_bracket hx bhx
  have hh : x * d = h := mul_inv_cancel_left₀ hx h
  have bxd : bracket x d = -1 := by simp [bracket, hdx]
  have bhd : bracket h d = -d := by
    rw [← hh]
    simp [bracket, ← mul_assoc, hdx, add_mul]
  have both (z : D) (hzx : bracket x z = 0) (hzh : bracket h z = 0) : z ∈ S :=
    hC (joint_mem (bracket_zero.1 hzx) ((bracket_zero.1 hzx).inv_left₀.mul_left (bracket_zero.1 hzh)))
  have pos (y : D) (hhy : bracket h y = y) (hxy : bracket x y = 0) : y ∈ S := by
    have he := bracket_mul h x (x⁻¹ * y)
    simp [hhy, bhx, hx] at he
    simpa [hx] using S.mul_mem hxS (both _ (by rw [bracket_mul, hxy]; simp [bracket, hx]) he)
  have mid (y : D) (hhy : bracket h y = 0) (hxy : bracket x (bracket x y) = 0) : y ∈ S := by
    have bhb : bracket h (bracket x y) = bracket x y := by
      rw [bracket_swap, bhx, hhy]
      simp [bracket]
    convert S.sub_mem (both (y + d * bracket x y) ?_ ?_) (S.mul_mem hdS (pos _ bhb hxy)) using 1 <;>
      simp [bracket_add, bracket_mul, bxd, hxy, hhy, bhd, bhb]
  refine ⟨pos, mid, fun y hhy hxy => ?_⟩
  have bhb : bracket h (bracket x y) = 0 := by
    rw [bracket_swap, bhx, hhy]
    simp [bracket]
  have bhc : bracket h (bracket x (bracket x y)) = bracket x (bracket x y) := by
    rw [bracket_swap, bhx, bhb]
    simp [bracket]
  have hb := S.mul_mem hdS (mid _ bhb hxy)
  have hc := S.mul_mem (S.mul_mem hdS hdS) (pos _ bhc hxy)
  set b := bracket x y with eb
  set c := bracket x b with ec
  simpa [← two_mul, hx] using S.mul_mem (hi 2 (ofNat_mem S 2)) (S.sub_mem (S.sub_mem
    (S.mul_mem (hi x hxS) (both (x * (y + y + (d * b + d * b) + d * d * c))
      (by
        simp only [bracket_mul, bracket_add, bxd, hxy, ← eb, ← ec, bracket_zero.2 (Commute.refl x)]
        noncomm_ring)
      (by
        simp only [bracket_mul, bracket_add, bhx, hhy, bhd, bhb, bhc]
        noncomm_ring))) hc) (S.add_mem hb hb))

end OMA.P_mo_365710_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_365710_R1_H4_R1_H3_R1.H3 := by
  intro K _ _ n i D _ _ f hf S hc hxS hdS hinv
  have := charZero_of_injective_algebraMap (algebraMap K D).injective
  obtain ⟨hp, hm, hn⟩ := OMA.P_mo_365710_R1_H4_R1_H3_R1_H3.taylor
    (image_nonzero f hf.1 (rootNonzero i)) (by rw [bracket_image, gradeRoot]) S hc hxS hdS hinv
  have hgen (a : Sp K n) : image f a ∈ S := by
    obtain ⟨b, c, e, rfl, h⟩ := OMA.P_mo_365710_R1_H4_R1_H3_R1_H3.gradedDecomp i a
    simp only [image, map_add]
    refine S.add_mem (S.add_mem (hp (image f b) ?_ ?_) (hm (image f c) ?_ ?_)) (hn (image f e) ?_ ?_) <;>
      simp only [bracket_image, h] <;> simp [image]
  have key : ∀ a, f a ∈ S := Quotient.ind fun t => by
    change f (UniversalEnvelopingAlgebra.mkAlgHom K _ t) ∈ S
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      rw [AlgHom.commutes, AlgHom.commutes]
      exact hc (Subring.center_le_centralizer _ (Set.algebraMap_mem_center r))
    | ι a => exact hgen a
    | mul _ _ ha hb => rw [map_mul, map_mul]; exact S.mul_mem ha hb
    | add _ _ ha hb => rw [map_add, map_add]; exact S.add_mem ha hb
  apply top_unique
  intro z _
  obtain ⟨a, b, _, rfl⟩ := hf.2 z
  exact S.mul_mem (key a) (hinv _ (key b))

end
