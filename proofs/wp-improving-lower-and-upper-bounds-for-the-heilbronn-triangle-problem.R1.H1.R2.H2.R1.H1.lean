import OMAReductions.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "Heilbronn's triangle problem" (2026),
repo https://github.com/openai/math, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
path lean/OAI/Geometry/HeilbronnTriangle, license Apache-2.0.
Statement wp-improving-lower-and-upper-bounds-for-the-heilbronn-triangle-problem credited to @whiteblueman;
reduction R1 credited to @queelius (Alexander Richard Towell).
This closed atomic reduction tree packages the 195-module (1.01 MB) formal proof of
Heilbronn's power-law lower bound together with a Bertrand-postulate interpolation bridge
for all sufficiently large n into 2 reductions and 3 leaf proofs (each <= 420 KB).
-/


namespace OAI.Problem355.LatticeMoment

private theorem cubic_divisor_moment_of_diagonal_form
    (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → ℕ)
    (C : Matrix (Fin 3) (Fin 3) ℤ)
    (B R b e k : ℕ) (hB : B.Prime) (hR : B ^ e ≤ R) (hek : e ≤ k)
    (P Q : (Matrix (Fin 3) (Fin 3) (ZMod (B ^ k)))ˣ)
    (hC : C.map (Int.castRingHom (ZMod (B ^ k))) =
      (P : Matrix _ _ _) * Matrix.diagonal
        ![1, (B : ZMod (B ^ k)) ^ b, (B : ZMod (B ^ k)) ^ e] *
          (Q : Matrix _ _ _))
    (hbox : ∀ x ∈ S, ∀ i, -(R : ℤ) ≤ x i ∧ x i ≤ R)
    (hg : ∀ x ∈ S, g x ∣ B ^ e)
    (hrows : ∀ x ∈ S, ∀ i, (g x : ℤ) ∣ (C.mulVec x) i) :
    ∑ x ∈ S, (g x : ℝ) ^ 3 ≤
      128 * (R : ℝ) ^ 3 * (B : ℝ) ^ (b + e) := by
  classical
  let : NeZero B := ⟨hB.ne_zero⟩
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB.pos
  let T : ∀ j : ℕ, Finset (Fin 3 → ZMod (B ^ j)) := fun j =>
    Finset.univ.filter fun x => (C.map (Int.castRingHom (ZMod (B ^ j)))).mulVec x = 0
  apply cubic_divisor_moment_of_residue_counts S g B R b e hB hR T hbox hg
  · intro j hj x hx hjg
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      cast_mulVec_eq_zero_of_dvd_rows C x (g x) (B ^ j) hjg (hrows x hx)⟩
  · intro j hj
    have hc := DiagonalKernel.card_kernel_reduction_density B k j b e
      (hj.trans hek) hj (C.map (Int.castRingHom (ZMod (B ^ k)))) P Q hC
    have hmap : (C.map (Int.castRingHom (ZMod (B ^ k)))).map
        (ZMod.castHom (pow_dvd_pow B (hj.trans hek)) (ZMod (B ^ j))) =
        C.map (Int.castRingHom (ZMod (B ^ j))) := by
      ext i l
      simp
    rw [hmap] at hc
    have htc : (T j).card = Nat.card
        (DiagonalKernel.Kernel (C.map (Int.castRingHom (ZMod (B ^ j))))) := by
      simp [T, DiagonalKernel.Kernel, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hc' : (T j).card * B ^ (j + (j - b)) = B ^ (3 * j) := by
      rw [htc]
      simpa only [← pow_mul, Nat.mul_comm j 3] using hc
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < (B : ℝ) ^ (j + (j - b)))).mpr
    exact_mod_cast hc'.le

end OAI.Problem355.LatticeMoment

theorem OMA.solution : OMA.R_wp_improving_lower_and_upper_bounds_for_the_heilbronn_triangle_problem_R1_H1_R2_H2_R1.H1 := by
  exact @OAI.Problem355.LatticeMoment.cubic_divisor_moment_of_diagonal_form
