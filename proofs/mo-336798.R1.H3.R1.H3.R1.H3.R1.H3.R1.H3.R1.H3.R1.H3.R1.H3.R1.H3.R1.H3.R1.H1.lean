import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

private lemma spectral_entry {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (x y : Fin n) :
    A x y = ∑ k : Fin n,
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) x k *
      hA.eigenvalues k *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) y k := by
  have hspec := congr_fun (congr_fun hA.spectral_theorem x) y
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply] at hspec
  simpa [Matrix.mul_diagonal, Matrix.star_apply, star_trivial,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, mul_assoc] using hspec

private lemma unitary_col_orth {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i j : Fin n) :
    ∑ x : Fin n,
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) x i *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) x j =
    if i = j then 1 else 0 := by
  have hu := congr_fun (congr_fun (Unitary.coe_star_mul_self hA.eigenvectorUnitary) i) j
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, star_trivial] using hu

end OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n q P hq hn hsym hidem hdiag hoff hasym
  let PR : Matrix (Fin n) (Fin n) ℝ := P.map (algebraMap ℚ ℝ)
  have hPR_apply : ∀ x y : Fin n, PR x y = (P x y : ℝ) := fun _ _ => rfl
  have hPR_herm : PR.IsHermitian := by
    rw [Matrix.IsHermitian]
    ext x y
    have hxy := congr_fun (congr_fun hsym x) y
    simp only [Matrix.conjTranspose_apply, star_trivial, hPR_apply]
    simpa [Matrix.transpose_apply] using congr_arg (fun t : ℚ => (t : ℝ)) hxy
  have hPR_idem : PR * PR = PR := by
    ext x y
    have hxy := congr_fun (congr_fun hidem x) y
    simp only [Matrix.mul_apply, hPR_apply]
    have hcast := congr_arg (fun t : ℚ => (t : ℝ)) hxy
    simpa [Matrix.mul_apply] using hcast
  have heig01 : ∀ k : Fin n, hPR_herm.eigenvalues k = 0 ∨ hPR_herm.eigenvalues k = 1 := by
    intro k
    have hv := hPR_herm.mulVec_eigenvectorBasis k
    have hsq : Matrix.mulVec PR (Matrix.mulVec PR ⇑(hPR_herm.eigenvectorBasis k)) =
        (hPR_herm.eigenvalues k * hPR_herm.eigenvalues k) • ⇑(hPR_herm.eigenvectorBasis k) := by
      rw [hv, Matrix.mulVec_smul, hv, smul_smul]
    rw [Matrix.mulVec_mulVec, hPR_idem, hv] at hsq
    have hne : (⇑(hPR_herm.eigenvectorBasis k) : Fin n → ℝ) ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hPR_herm.eigenvectorBasis.orthonormal.ne_zero k)
    have hsub : (hPR_herm.eigenvalues k - hPR_herm.eigenvalues k * hPR_herm.eigenvalues k) •
        (⇑(hPR_herm.eigenvectorBasis k) : Fin n → ℝ) = 0 := by
      rw [sub_smul, hsq, sub_self]
    have hcoeff : hPR_herm.eigenvalues k - hPR_herm.eigenvalues k * hPR_herm.eigenvalues k = 0 :=
      (smul_eq_zero.mp hsub).resolve_right hne
    have hfac : hPR_herm.eigenvalues k * (hPR_herm.eigenvalues k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  let S : Finset (Fin n) := Finset.univ.filter (fun k => hPR_herm.eigenvalues k = 1)
  have hsum_eig : ∑ k : Fin n, hPR_herm.eigenvalues k = (S.card : ℝ) := by
    calc
      ∑ k : Fin n, hPR_herm.eigenvalues k
          = ∑ k : Fin n, if hPR_herm.eigenvalues k = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro k _
            rcases heig01 k with h0 | h1
            · simp [h0]
            · simp [h1]
      _ = (S.card : ℝ) := by
            simp [S, Finset.sum_ite]
  let d : ℕ := q * (q ^ 2 - q + 1)
  have hd_cast : (d : ℝ) = (q : ℝ) * ((q : ℝ) ^ 2 - (q : ℝ) + 1) := by
    have hle : q ≤ q ^ 2 := by nlinarith
    dsimp [d]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hle]
    push_cast
    ring
  have htr : PR.trace = (d : ℝ) := by
    have hq1_ne : (q : ℝ) + 1 ≠ 0 := by positivity
    have hdiagR : ∀ x : Fin n, PR x x = (q : ℝ) / ((q : ℝ) + 1) ^ 2 := by
      intro x
      rw [hPR_apply, hdiag x]
      push_cast
      rfl
    have htr_sum : PR.trace = ∑ x : Fin n, PR x x := rfl
    rw [htr_sum]
    simp_rw [hdiagR, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hn, hd_cast]
    push_cast
    field_simp [hq1_ne]
    ring
  have hcard : S.card = d := by
    have htr_eig : PR.trace = ∑ k : Fin n, hPR_herm.eigenvalues k := by
      simpa using hPR_herm.trace_eq_sum_eigenvalues
    have h1 : (S.card : ℝ) = (d : ℝ) := by
      rw [← hsum_eig, ← htr_eig, htr]
    exact Nat.cast_injective h1
  let e : Fin d ≃ {k : Fin n // k ∈ S} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let U : Matrix (Fin n) (Fin n) ℝ := (hPR_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let Q : Fin n → Fin d → ℝ := fun x i => U x (e i).1
  have hQ_inner : ∀ x y : Fin n, ∑ i : Fin d, Q x i * Q y i = PR x y := by
    intro x y
    rw [OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.spectral_entry
      hPR_herm x y]
    have hterm : ∀ k : Fin n, U x k * hPR_herm.eigenvalues k * U y k =
        if k ∈ S then U x k * U y k else 0 := by
      intro k
      rcases heig01 k with h0 | h1
      · have hk : k ∉ S := by simp [S, h0]
        simp [h0, hk]
      · have hk : k ∈ S := by simp [S, h1]
        simp [h1, hk]
    calc
      ∑ i : Fin d, Q x i * Q y i
          = ∑ k : {k : Fin n // k ∈ S}, U x k.1 * U y k.1 := by
            exact Fintype.sum_equiv e (fun i => U x (e i).1 * U y (e i).1)
              (fun k => U x k.1 * U y k.1) (fun _ => rfl)
      _ = ∑ k ∈ S, U x k * U y k := by
            exact Finset.sum_coe_sort S (fun k => U x k * U y k)
      _ = ∑ k : Fin n, if k ∈ S then U x k * U y k else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ k : Fin n, U x k * hPR_herm.eigenvalues k * U y k := by
            apply Finset.sum_congr rfl
            intro k _
            exact (hterm k).symm
  refine ⟨d, Q, by omega, hn, rfl, ?_, ?_, ?_, ?_⟩
  · intro i j
    have h :=
      OMA.P_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.unitary_col_orth
        hPR_herm (e i).1 (e j).1
    have hij : (e i).1 = (e j).1 ↔ i = j := by
      constructor
      · intro hsub
        exact e.injective (Subtype.ext hsub)
      · intro hEq
        rw [hEq]
    simpa [Q, U, hij] using h
  · intro x
    have hsq : ∑ i : Fin d, Q x i ^ 2 = ∑ i : Fin d, Q x i * Q x i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsq, hQ_inner x x, hPR_apply, hdiag x]
    push_cast
    rfl
  · intro x y hxy
    rw [hQ_inner x y, hPR_apply]
    rcases hoff x y hxy with h1 | h2
    · left
      rw [h1]
      push_cast
      rfl
    · right
      rw [h2]
      push_cast
      rfl
  · intro σ hσ
    apply hasym σ
    intro x y
    have hiff := hσ x y
    rw [hQ_inner (σ x) (σ y), hQ_inner x y, hPR_apply, hPR_apply] at hiff
    exact_mod_cast hiff
