import OMAReductions.R_g_p_matrix_lcp_poly_R1

/-!
The certificate only needs positivity of the selected principal determinant.
The empty set and simultaneous zeros of a variable and its slack are allowed.
-/

namespace PrincipalSupport

open OMA.S_g_p_matrix_lcp_poly

variable {n : ℕ}

lemma restrict_row (M : Matrix (Fin n) (Fin n) ℚ) (z : Fin n → ℚ)
    (S : Finset (Fin n)) (off : ∀ i, i ∉ S → z i = 0) (i : Fin n) :
    M.mulVec z i = ∑ j : S, M i j * z j := by
  let f := fun j => M i j * z j
  have eq : ∑ j ∈ S, f j = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    simp [f, off j hj]
  exact ((Finset.sum_coe_sort S f).trans eq).symm

lemma scaled_slack (M : Matrix (Fin n) (Fin n) ℚ) (q z : Fin n → ℚ)
    (S : Finset (Fin n)) (D : ℚ) (c : S → ℚ)
    (off : ∀ i, i ∉ S → z i = 0) (scaled : ∀ j : S, D * z j = c j) (i : Fin n) :
    D * (M.mulVec z + q) i = (∑ j : S, M i j * c j) + D * q i := by
  rw [Pi.add_apply, mul_add, restrict_row M z S off, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← scaled j, mul_left_comm]

lemma cramer_of_solution {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℚ) (x b : I → ℚ) (eq : A.mulVec x = b) :
    A.det • x = A.cramer b := by
  rw [← eq, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma active_slack (M : Matrix (Fin n) (Fin n) ℚ) (q z : Fin n → ℚ)
    (sol : IsLCPSolution M q z) (i : Fin n) (hi : 0 < z i) :
    (M.mulVec z + q) i = 0 := by
  obtain ⟨hz,hw,hsum⟩ := sol
  have small : z i * (M.mulVec z + q) i ≤ 0 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun j => z j * (M.mulVec z + q) j)
      (fun j _ => mul_nonneg (hz j) (hw j)) (Finset.mem_univ i)
  exact (mul_eq_zero.mp (le_antisymm small (mul_nonneg (hz i) (hw i)))).resolve_left hi.ne'

end PrincipalSupport

open PrincipalSupport

theorem OMA.solution : OMA.R_g_p_matrix_lcp_poly_R1.H1 := by
  intro n M q S A c hd z
  constructor
  · rintro ⟨sol,supp⟩
    have off (i : Fin n) (hi : i ∉ S) : z i = 0 :=
      le_antisymm (not_lt.mp fun h => hi ((supp i).mpr h)) (sol.1 i)
    have onS (i : S) : 0 < z i := (supp i).mp i.property
    have eq : A.mulVec (fun i : S => z i) = (fun i : S => -q i) := by
      funext i
      have h := active_slack M q z sol i (onS i)
      rw [Pi.add_apply, restrict_row M z S off] at h
      exact eq_neg_of_add_eq_zero_left h
    have scaled (j : S) : A.det * z j = c j := by
      exact congrFun (cramer_of_solution A _ _ eq) j
    refine ⟨?_, ?_, ?_⟩
    · funext i
      by_cases hi : i ∈ S
      · rw [dif_pos hi]
        exact (eq_div_iff hd.ne').mpr ((mul_comm _ _).trans (scaled ⟨i,hi⟩))
      · rw [dif_neg hi, off i hi]
    · intro i
      rw [← scaled i]
      exact mul_pos hd (onS i)
    · intro i _
      rw [← scaled_slack M q z S A.det c off scaled i]
      exact mul_nonneg hd.le (sol.2.1 i)
  · rintro ⟨value, pos, inactive⟩
    have off (i : Fin n) (hi : i ∉ S) : z i = 0 := by
      simp only [value, dif_neg hi]
    have onS (i : S) : z i = c i / A.det := by
      simp only [value, dif_pos i.property]
    have scaled (j : S) : A.det * z j = c j := by
      rw [onS j, mul_div_cancel₀ _ hd.ne']
    have supp (i : Fin n) : i ∈ S ↔ 0 < z i := by
      constructor
      · intro hi
        exact (onS ⟨i,hi⟩).symm ▸ div_pos (pos ⟨i,hi⟩) hd
      · intro h
        by_contra hi
        exact h.ne' (off i hi)
    have active (i : S) : (M.mulVec z + q) i = 0 := by
      have prod := congrFun (Matrix.mulVec_cramer A (fun j : S => -q j)) i
      change (∑ j : S, M i j * c j) = A.det * (-q i) at prod
      have h := scaled_slack M q z S A.det c off scaled i
      rw [prod, mul_neg, neg_add_cancel] at h
      exact (mul_eq_zero.mp h).resolve_left hd.ne'
    refine ⟨⟨?_, ?_, ?_⟩, supp⟩
    · intro i
      by_cases hi : i ∈ S
      · exact ((supp i).mp hi).le
      · exact (off i hi).ge
    · intro i
      by_cases hi : i ∈ S
      · exact (active ⟨i,hi⟩).ge
      · have h := inactive i hi
        rw [← scaled_slack M q z S A.det c off scaled i] at h
        exact nonneg_of_mul_nonneg_right h hd
    · apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i ∈ S
      · exact mul_eq_zero_of_right _ (active ⟨i,hi⟩)
      · exact mul_eq_zero_of_left (off i hi) _
