import OMAReductions.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2_H2_R1


-- Credit: @para1lel


section

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

namespace McMullenSix

noncomputable section

/-- The rows are the points with a leading homogeneous coordinate. -/
def homogeneousMatrix {d : ℕ} (p : Fin (d + 1) → (Fin d → ℝ)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  fun i => Matrix.vecCons 1 (p i)

theorem affineIndependent_of_homogeneousDet_ne_zero {d : ℕ}
    {p : Fin (d + 1) → (Fin d → ℝ)}
    (h : (homogeneousMatrix p).det ≠ 0) : AffineIndependent ℝ p := by
  have hli : LinearIndependent ℝ (fun i => homogeneousMatrix p i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero h
  refine affineIndependent_iff.mpr fun s w hw hp => (linearIndependent_iff'.mp hli) s w ?_
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simpa only [homogeneousMatrix, Finset.sum_apply, Pi.zero_apply, Pi.smul_apply,
      Matrix.cons_val_zero, smul_eq_mul, mul_one] using hw
  · simpa only [homogeneousMatrix, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_succ,
      Pi.zero_apply] using congrFun hp k

/-- Nonzero homogeneous determinants for the increasing subfamilies imply general position. -/
theorem genPos_of_homogeneousDet_ne_zero {d n : ℕ} {x : Fin n → (Fin d → ℝ)}
    (h : ∀ e : Fin (d + 1) → Fin n, StrictMono e →
      (homogeneousMatrix (fun i => x (e i))).det ≠ 0) : GenPos x := by
  intro s hs
  let e := s.orderIsoOfFin hs
  have hmono : StrictMono (fun i => (e i : Fin n)) := fun _ _ hij => e.strictMono hij
  have hi := (affineIndependent_of_homogeneousDet_ne_zero (h _ hmono)).comp_embedding
    e.symm.toOrderEmbedding.toEmbedding
  convert hi using 1
  funext i
  exact congrArg (fun j : s => x j) (e.apply_symm_apply i).symm

end
end McMullenSix

end

section

/- # General position from executable homogeneous integer minors -/

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

namespace McMullenIntMinor

def laplace : (n : ℕ) → Matrix (Fin n) (Fin n) ℤ → ℤ
  | 0, _ => 1
  | n + 1, A => ∑ j : Fin (n+1), (-1) ^ (j : ℕ) * A 0 j * laplace n (A.submatrix Fin.succ j.succAbove)

theorem laplace_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℤ) : laplace n A = A.det := by
  induction n with
  | zero => simp [laplace]
  | succ n ih => rw [laplace, Matrix.det_succ_row_zero]; simp only [ih]

def minor {n d : ℕ} (x : Fin n → Fin d → ℤ) (e : Fin (d+1) → Fin n) :=
  laplace (d+1) (fun i => Matrix.vecCons 1 (x (e i)))

theorem genPos {n d : ℕ} (x : Fin n → Fin d → ℤ)
    (h : ∀ e : Fin (d+1) → Fin n, StrictMono e → minor x e ≠ 0) :
    GenPos (fun j k => (x j k : ℝ)) := by
  apply McMullenSix.genPos_of_homogeneousDet_ne_zero
  intro e he
  let B : Matrix (Fin (d+1)) (Fin (d+1)) ℤ := fun i => Matrix.vecCons 1 (x (e i))
  have hB : B.det ≠ 0 := by rw [← laplace_eq]; exact h e he
  have heq : McMullenSix.homogeneousMatrix (fun i k => (x (e i) k : ℝ)) = (Int.castRingHom ℝ).mapMatrix B := by
    ext i j
    refine Fin.cases ?_ (fun k => ?_) j
    · change (1 : ℝ) = ((1 : ℤ) : ℝ); norm_num
    · rfl
  rw [heq, ← RingHom.map_det]
  change (B.det : ℝ) ≠ 0
  exact_mod_cast hB

end McMullenIntMinor

end

section

open scoped BigOperators Matrix

namespace OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

lemma not_projToConvex_of_signed_weights {d n : ℕ} (x : Fin n → (Fin d → ℝ))
    (h : ∀ s : Fin n → Bool, ∃ (w : Fin n → ℝ) (i : Fin n),
      (∑ j, w j) = 0 ∧ (∑ j, w j • x j) = 0 ∧
      (∀ j ≠ i, 0 ≤ if s j then w j else -w j) ∧
      (∃ j ≠ i, 0 < if s j then w j else -w j)) : ¬ ProjToConvex x := by
  rintro ⟨A, b, c, δ, _, hne, hconv⟩
  let den (j : Fin n) := c ⬝ᵥ x j + δ
  let y (j : Fin n) := (den j)⁻¹ • (A.mulVec (x j) + b)
  let s (j : Fin n) := decide (0 < den j)
  obtain ⟨w, i, hw, hwx, hnonneg, hpos⟩ := h s
  let v (j : Fin n) := w j * den j
  have hv_sum : ∑ j, v j = 0 := by
    have hdot : (∑ j, w j * (c ⬝ᵥ x j)) = 0 := by
      simpa only [dotProduct_sum, dotProduct_smul, smul_eq_mul, dotProduct_zero] using
        congrArg (fun z => c ⬝ᵥ z) hwx
    simp only [v, den, mul_add, Finset.sum_add_distrib, hdot, ← Finset.sum_mul,
      hw, zero_mul, add_zero]
  have hvy_sum : ∑ j, v j • y j = 0 := by
    have hcancel (j : Fin n) : v j • y j = w j • (A.mulVec (x j) + b) := by
      dsimp only [v, y]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hne j), mul_one]
    have hmulVec : ∑ j, w j • A.mulVec (x j) = 0 := by
      simpa only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_zero] using
        congrArg A.mulVec hwx
    simp only [hcancel, smul_add, Finset.sum_add_distrib, hmulVec, ← Finset.sum_smul,
      hw, zero_smul, add_zero]
  have hv_sign (j : Fin n) : v j = (if s j then w j else -w j) * |den j| := by
    by_cases hd : 0 < den j
    · simp [v, s, hd, abs_of_pos hd]
    · simp [v, s, hd, abs_of_nonpos (le_of_not_gt hd)]
  let t := Finset.univ.erase i
  have hv_nonneg (j : Fin n) (hj : j ∈ t) : 0 ≤ v j := by
    rw [hv_sign]
    exact mul_nonneg (hnonneg j (Finset.mem_erase.mp hj).1) (abs_nonneg _)
  let W := ∑ j ∈ t, v j
  have hW_pos : 0 < W := by
    obtain ⟨j, hji, hj⟩ := hpos
    refine Finset.sum_pos' hv_nonneg ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, ?_⟩
    rw [hv_sign]
    exact mul_pos hj (abs_pos.mpr (hne j))
  have hW : W = -v i := by
    apply eq_neg_of_add_eq_zero_left
    exact (Finset.sum_erase_add _ v (Finset.mem_univ i)).trans hv_sum
  have hweighted : ∑ j ∈ t, v j • y j = W • y i := by
    have hsplit := (Finset.sum_erase_add _ (fun j => v j • y j) (Finset.mem_univ i)).trans hvy_sum
    change (∑ j ∈ t, v j • y j) + v i • y i = 0 at hsplit
    rw [eq_neg_of_add_eq_zero_left hsplit, hW, neg_smul]
  have hnormalized : (∑ j ∈ t, (W⁻¹ * v j) • y j) = y i := by
    simp_rw [← smul_smul]
    rw [← Finset.smul_sum, hweighted, smul_smul, inv_mul_cancel₀ hW_pos.ne', one_smul]
  apply hconv i
  change y i ∈ convexHull ℝ (y '' {j | j ≠ i})
  rw [← hnormalized]
  refine (convex_convexHull ℝ _).sum_mem
    (fun j hj => mul_nonneg (inv_nonneg.mpr hW_pos.le) (hv_nonneg j hj)) ?_ ?_
  · rw [← Finset.mul_sum, inv_mul_cancel₀ hW_pos.ne']
  · intro j hj
    exact subset_convexHull ℝ _ ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩

end OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

end

open OMA.S_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio

theorem OMA.solution : OMA.R_wp_mcmullen_problem_on_projectively_transforming_sets_of_points_into_convex_positio_R2_H2_R1.H3 := by
  intro d n x hm hw hp
  have hgen : GenPos (fun j t => (x j t : ℝ)) := by
    apply McMullenIntMinor.genPos
    intro e he
    let B : Matrix (Fin (d+1)) (Fin (d+1)) ℤ := Matrix.of fun i => Matrix.vecCons 1 (x (e i))
    change McMullenIntMinor.laplace (d+1) B ≠ 0
    rw [McMullenIntMinor.laplace_eq (d+1) B]
    exact hm e he
  apply not_projToConvex_of_signed_weights (fun j t => (x j t : ℝ)) _ (hp _ hgen)
  intro s
  obtain ⟨w,i,h0,hx,hn,⟨j,hj,hp'⟩⟩ := hw s
  refine ⟨fun k => (w k : ℝ), i, ?_, ?_, ?_, j, hj, ?_⟩
  · change (∑ j, (w j : ℝ)) = 0
    exact_mod_cast h0
  · ext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact_mod_cast hx t
  · intro k hk
    specialize hn k hk
    cases h : s k <;> simp [h] at hn ⊢ <;> exact_mod_cast hn
  · cases h : s j <;> simp [h] at hp' ⊢ <;> exact_mod_cast hp'
