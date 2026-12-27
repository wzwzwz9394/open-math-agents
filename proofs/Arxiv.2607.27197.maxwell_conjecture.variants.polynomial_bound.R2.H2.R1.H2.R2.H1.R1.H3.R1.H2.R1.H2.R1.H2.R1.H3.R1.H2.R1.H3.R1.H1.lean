import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of H1: Exact Cayley-Hamilton spectral conditioning and Frobenius bounds
for the 3x3 symmetric traceless Hessian matrix M with det M > 0.
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1

open scoped RealInnerProductSpace BigOperators

private noncomputable def mulVecLp (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 => ∑ c : Fin 3, M i c * v c)

private lemma norm_sq_eq_sum3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_eq_sum3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma frob_eq_trace_sq (M : Matrix (Fin 3) (Fin 3) ℝ) (hSymm : M.transpose = M) :
    (∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2) = (M * M).trace := by
  have hsym : ∀ r c : Fin 3, M c r = M r c := fun r c => by
    have h := congrFun (congrFun hSymm r) c
    simpa [Matrix.transpose_apply] using h
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [hsym]
  ring

private lemma trace_sq_eq_sum_sq_eigenvalues (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hH : M.IsHermitian) :
    (M * M).trace = ∑ i : Fin 3, (hH.eigenvalues i) ^ 2 := by
  have hspec := hH.spectral_theorem
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hU1 : star U * U = 1 := by
    simp [U]
  have hM : M = U * D * star U := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.mul_assoc] using hspec
  have hMM : M * M = U * (D * D) * star U := by
    calc M * M = (U * D * star U) * (U * D * star U) := by rw [hM]
      _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * D * 1 * D * star U := by rw [hU1]
      _ = U * (D * D) * star U := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hMM, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, sq]

private lemma disc_bound_3x3 (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : M.transpose = M) (hTr : M.trace = 0) :
    54 * M.det ^ 2 ≤ (∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2) ^ 3 := by
  have hH : M.IsHermitian := by
    change M.conjTranspose = M
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSymm
  have htr_ev : ∑ i : Fin 3, hH.eigenvalues i = 0 := by
    have h := hH.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    linarith
  have hdet_ev : M.det = ∏ i : Fin 3, hH.eigenvalues i := by
    have h := hH.det_eq_prod_eigenvalues
    simpa [RCLike.ofReal_real_eq_id] using h
  have hS_ev : (∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2) = ∑ i : Fin 3, (hH.eigenvalues i) ^ 2 := by
    rw [frob_eq_trace_sq M hSymm, trace_sq_eq_sum_sq_eigenvalues M hH]
  set a := hH.eigenvalues 0
  set b := hH.eigenvalues 1
  set c := hH.eigenvalues 2
  have hc : c = -(a + b) := by
    rw [Fin.sum_univ_three] at htr_ev
    linarith
  have hdet_eq : M.det = -(a * b * (a + b)) := by
    rw [hdet_ev, Fin.prod_univ_three]
    change a * b * c = -(a * b * (a + b))
    rw [hc]
    ring
  have hS_eq : (∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2) = 2 * (a ^ 2 + a * b + b ^ 2) := by
    rw [hS_ev, Fin.sum_univ_three]
    change a ^ 2 + b ^ 2 + c ^ 2 = 2 * (a ^ 2 + a * b + b ^ 2)
    rw [hc]
    ring
  rw [hdet_eq, hS_eq]
  have hid : (2 * (a ^ 2 + a * b + b ^ 2)) ^ 3 - 54 * (-(a * b * (a + b))) ^ 2 =
      2 * ((a - b) * (2 * a + b) * (a + 2 * b)) ^ 2 := by ring
  nlinarith [sq_nonneg ((a - b) * (2 * a + b) * (a + 2 * b))]

private lemma cayley_hamilton_traceless_vec (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : M.transpose = M) (hTr : M.trace = 0) (v : EuclideanSpace ℝ (Fin 3)) :
    let S : ℝ := ∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2
    let w := mulVecLp M v
    let u2 := mulVecLp M w
    let u3 := mulVecLp M u2
    ∀ i : Fin 3, M.det * v i = u3 i - (S / 2) * w i := by
  have hsym : ∀ r c : Fin 3, M c r = M r c := fun r c => by
    have h := congrFun (congrFun hSymm r) c
    simpa [Matrix.transpose_apply] using h
  have h22 : M 2 2 = -(M 0 0 + M 1 1) := by
    rw [Matrix.trace, Fin.sum_univ_three] at hTr
    simp only [Matrix.diag_apply] at hTr
    linarith
  intro S w u2 u3 i
  have hdet : M.det = M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
      M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
      M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0) := by
    rw [Matrix.det_fin_three]
    ring
  have hS : S = M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 +
      M 1 0 ^ 2 + M 1 1 ^ 2 + M 1 2 ^ 2 +
      M 2 0 ^ 2 + M 2 1 ^ 2 + M 2 2 ^ 2 := by
    simp only [S, Fin.sum_univ_three]
    ring
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl <;>
  · simp only [u3, u2, w, mulVecLp, Fin.sum_univ_three, WithLp.ofLp_toLp, hdet, hS]
    simp only [hsym 1 0, hsym 2 0, hsym 2 1, h22]
    ring

private lemma mulVecLp_norm_sq_le (M : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖mulVecLp M v‖ ^ 2 ≤ (∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2) * ‖v‖ ^ 2 := by
  rw [norm_sq_eq_sum3, norm_sq_eq_sum3]
  simp only [mulVecLp, Fin.sum_univ_three, WithLp.ofLp_toLp]
  have hcs : ∀ a0 a1 a2 b0 b1 b2 : ℝ,
      (a0 * b0 + a1 * b1 + a2 * b2) ^ 2 ≤
        (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
    intro a0 a1 a2 b0 b1 b2
    nlinarith [sq_nonneg (a0 * b1 - a1 * b0), sq_nonneg (a0 * b2 - a2 * b0),
      sq_nonneg (a1 * b2 - a2 * b1)]
  have h0 := hcs (M 0 0) (M 0 1) (M 0 2) (v 0) (v 1) (v 2)
  have h1 := hcs (M 1 0) (M 1 1) (M 1 2) (v 0) (v 1) (v 2)
  have h2 := hcs (M 2 0) (M 2 1) (M 2 2) (v 0) (v 1) (v 2)
  linarith

private lemma inner_mulVecLp_symm (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : M.transpose = M) (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪mulVecLp M u, v⟫ = ⟪u, mulVecLp M v⟫ := by
  have hsym : ∀ r c : Fin 3, M c r = M r c := fun r c => by
    have h := congrFun (congrFun hSymm r) c
    simpa [Matrix.transpose_apply] using h
  rw [inner_eq_sum3, inner_eq_sum3]
  simp only [mulVecLp, Fin.sum_univ_three, WithLp.ofLp_toLp, hsym 1 0, hsym 2 0, hsym 2 1]
  ring

private lemma spectral_lower_bound (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hSymm : M.transpose = M) (hTr : M.trace = 0) (hDet : 0 < M.det)
    (v : EuclideanSpace ℝ (Fin 3)) :
    2 * M.det * ‖v‖ ≤ (∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2) * ‖mulVecLp M v‖ := by
  set S : ℝ := ∑ r : Fin 3, ∑ c : Fin 3, M r c ^ 2
  set w := mulVecLp M v
  set u2 := mulVecLp M w
  set u3 := mulVecLp M u2
  have hch := cayley_hamilton_traceless_vec M hSymm hTr v
  have hvec : M.det • v = u3 - (S / 2) • w := by
    ext i
    simpa [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using hch i
  have hS_nonneg : 0 ≤ S := by
    exact Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun c _ => sq_nonneg _))
  have hnorm_eq : (M.det * ‖v‖) ^ 2 =
      ‖u3‖ ^ 2 - S * ⟪u3, w⟫ + (S / 2) ^ 2 * ‖w‖ ^ 2 := by
    have h1 : ‖M.det • v‖ ^ 2 = (M.det * ‖v‖) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hDet]
    rw [← h1, hvec, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), real_inner_smul_right]
    ring
  have hinner : ⟪u3, w⟫ = ‖u2‖ ^ 2 := by
    calc ⟪u3, w⟫ = ⟪mulVecLp M u2, w⟫ := rfl
      _ = ⟪u2, mulVecLp M w⟫ := inner_mulVecLp_symm M hSymm u2 w
      _ = ⟪u2, u2⟫ := rfl
      _ = ‖u2‖ ^ 2 := real_inner_self_eq_norm_sq u2
  have hu3_le : ‖u3‖ ^ 2 ≤ S * ‖u2‖ ^ 2 := mulVecLp_norm_sq_le M u2
  have hsq : (2 * M.det * ‖v‖) ^ 2 ≤ (S * ‖w‖) ^ 2 := by
    nlinarith [hnorm_eq, hinner, hu3_le]
  have hL : 0 ≤ 2 * M.det * ‖v‖ := by positivity
  have hR : 0 ≤ S * ‖w‖ := by positivity
  nlinarith

private lemma single_term_frob_eq_six (d : EuclideanSpace ℝ (Fin 3)) (u : ℝ)
    (hu : u * ‖d‖ = 1) :
    let B : Fin 3 → Fin 3 → ℝ := fun r c =>
      (if r = c then (1 : ℝ) else 0) - 3 * u ^ 2 * d r * d c
    ∑ r : Fin 3, ∑ c : Fin 3, B r c ^ 2 = 6 := by
  intro B
  have hnorm : u ^ 2 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2) = 1 := by
    have hsq : (u * ‖d‖) ^ 2 = 1 := by rw [hu]; norm_num
    rw [mul_pow, norm_sq_eq_sum3] at hsq
    exact hsq
  have hexp : ∑ r : Fin 3, ∑ c : Fin 3, B r c ^ 2 =
      3 - 6 * (u ^ 2 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) +
      9 * (u ^ 2 * (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)) ^ 2 := by
    simp [B, Fin.sum_univ_three]
    ring
  rw [hexp, hnorm]
  norm_num

private lemma frob_sum_le_six_mul_sq {n : ℕ} (w : Fin n → ℝ) (B : Fin n → Fin 3 → Fin 3 → ℝ)
    (hB : ∀ j, ∑ r : Fin 3, ∑ c : Fin 3, B j r c ^ 2 = 6) :
    (∑ r : Fin 3, ∑ c : Fin 3, (∑ j : Fin n, w j * B j r c) ^ 2) ≤
      6 * (∑ j : Fin n, |w j|) ^ 2 := by
  have hexpand : (∑ r : Fin 3, ∑ c : Fin 3, (∑ j : Fin n, w j * B j r c) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n,
        w i * w j * (∑ r : Fin 3, ∑ c : Fin 3, B i r c * B j r c) := by
    have h1 : ∀ r c : Fin 3, (∑ j : Fin n, w j * B j r c) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, w i * w j * (B i r c * B j r c) := by
      intro r c
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    simp_rw [h1]
    calc ∑ r : Fin 3, ∑ c : Fin 3, ∑ i : Fin n, ∑ j : Fin n, w i * w j * (B i r c * B j r c)
        = ∑ r : Fin 3, ∑ i : Fin n, ∑ c : Fin 3, ∑ j : Fin n, w i * w j * (B i r c * B j r c) := by
          refine Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
      _ = ∑ i : Fin n, ∑ r : Fin 3, ∑ c : Fin 3, ∑ j : Fin n, w i * w j * (B i r c * B j r c) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, ∑ r : Fin 3, ∑ j : Fin n, ∑ c : Fin 3, w i * w j * (B i r c * B j r c) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun r _ => Finset.sum_comm))
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin 3, ∑ c : Fin 3, w i * w j * (B i r c * B j r c) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i : Fin n, ∑ j : Fin n, w i * w j * (∑ r : Fin 3, ∑ c : Fin 3, B i r c * B j r c) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [Finset.mul_sum]
  have hinner_le : ∀ i j : Fin n,
      |∑ r : Fin 3, ∑ c : Fin 3, B i r c * B j r c| ≤ 6 := by
    intro i j
    have htri : |∑ r : Fin 3, ∑ c : Fin 3, B i r c * B j r c| ≤
        ∑ r : Fin 3, ∑ c : Fin 3, |B i r c * B j r c| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum (fun r _ => Finset.abs_sum_le_sum_abs _ _)
    have hamgm : ∑ r : Fin 3, ∑ c : Fin 3, |B i r c * B j r c| ≤
        (1 / 2 : ℝ) * ((∑ r : Fin 3, ∑ c : Fin 3, B i r c ^ 2) +
          (∑ r : Fin 3, ∑ c : Fin 3, B j r c ^ 2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum (fun r _ => ?_)
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum (fun c _ => ?_)
      rw [abs_mul]
      nlinarith [sq_nonneg (|B i r c| - |B j r c|), sq_abs (B i r c), sq_abs (B j r c)]
    linarith [hB i, hB j]
  rw [hexpand]
  calc ∑ i : Fin n, ∑ j : Fin n,
        w i * w j * (∑ r : Fin 3, ∑ c : Fin 3, B i r c * B j r c)
      ≤ ∑ i : Fin n, ∑ j : Fin n, |w i| * |w j| * 6 := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        have h1 : w i * w j * (∑ r : Fin 3, ∑ c : Fin 3, B i r c * B j r c) ≤
            |w i * w j * (∑ r : Fin 3, ∑ c : Fin 3, B i r c * B j r c)| := le_abs_self _
        rw [abs_mul, abs_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hinner_le i j) (by positivity))
    _ = 6 * (∑ j : Fin n, |w j|) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => by ring)

private lemma kappa_ge_three_halves {r A S d : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hS : 0 < S) (hd : 0 < d)
    (hFrob : S ≤ 6 * (A / r) ^ 2) (hDisc : 54 * d ^ 2 ≤ S ^ 3) :
    3 / 2 ≤ A * S / (2 * r * d) := by
  have hden_pos : 0 < 2 * r * d := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
  have h1 : r ^ 2 * S ≤ 6 * A ^ 2 := by
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have h' : S / 6 ≤ A ^ 2 / r ^ 2 := by rw [div_pow] at hFrob; linarith
    have h'' := (le_div_iff₀ hr2).mp h'
    linarith
  have h2 : 54 * (r ^ 2 * d ^ 2) ≤ (r ^ 2 * S) * S ^ 2 := by
    have := mul_le_mul_of_nonneg_left hDisc (sq_nonneg r)
    linarith
  have h3 : 9 * (r * d) ^ 2 ≤ (A * S) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg S)]
  have hL : 0 ≤ 3 * (r * d) := by positivity
  have hR : 0 ≤ A * S := by positivity
  nlinarith

private lemma kappa_mul_bound {r A S d nv nmv : ℝ}
    (hr : 0 < r) (hA : 0 < A) (hd : 0 < d)
    (hsv : 2 * d * nv ≤ S * nmv) :
    A * nv ≤ (A * S / (2 * r * d)) * r * nmv := by
  have hkr : (A * S / (2 * r * d)) * r = A * S / (2 * d) := by
    field_simp [hr.ne', hd.ne']
  rw [hkr, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2 * d)]
  have h1 := mul_le_mul_of_nonneg_left hsv hA.le
  linarith

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1

open OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1
open scoped RealInnerProductSpace BigOperators

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro n hn q a x ha hq hx u M hSymm hTr hDet A S
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hdist_pos : ∀ j : Fin n, 0 < ‖x - a j‖ := by
    intro j
    have hx_lt : ‖x‖ ^ 2 < 1 := by simpa [real_inner_self_eq_norm_sq] using hx
    have ha_gt : 1 < ‖a j‖ ^ 2 := by simpa [real_inner_self_eq_norm_sq] using ha j
    have hx_ne : x ≠ a j := by
      intro heq
      rw [heq] at hx_lt
      linarith
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hx_ne)
  have hu_pos : ∀ j : Fin n, 0 < u j := fun j => inv_pos.mpr (hdist_pos j)
  have hu_mul : ∀ j : Fin n, u j * ‖x - a j‖ = 1 := fun j => inv_mul_cancel₀ (hdist_pos j).ne'
  set r : ℝ := Finset.univ.inf' hne (fun j => ‖x - a j‖)
  have hr_le : ∀ j, r ≤ ‖x - a j‖ := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  obtain ⟨jmin, _, hjmin⟩ := Finset.exists_mem_eq_inf' hne (fun j => ‖x - a j‖)
  have hr_eq_jmin : r = ‖x - a jmin‖ := hjmin
  have hr_pos : 0 < r := by rw [hr_eq_jmin]; exact hdist_pos jmin
  have hA_pos : 0 < A := by
    refine Finset.sum_pos (fun j _ => ?_) hne
    exact mul_pos (abs_pos.mpr (hq j)) (pow_pos (hu_pos j) 2)
  have hDisc : 54 * M.det ^ 2 ≤ S ^ 3 := disc_bound_3x3 M hSymm hTr
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg (fun r' _ => Finset.sum_nonneg (fun c' _ => sq_nonneg _))
  have hS_pos : 0 < S := by
    by_contra hle
    have hS0 : S = 0 := le_antisymm (le_of_not_gt hle) hS_nonneg
    rw [hS0] at hDisc
    nlinarith [sq_pos_of_pos hDet]
  have hFrob : S ≤ 6 * (A / r) ^ 2 := by
    let w : Fin n → ℝ := fun j => q j * u j ^ 3
    let B : Fin n → Fin 3 → Fin 3 → ℝ := fun j r' c' =>
      (if r' = c' then (1 : ℝ) else 0) - 3 * u j ^ 2 * (x r' - a j r') * (x c' - a j c')
    have hM_eq : ∀ r' c' : Fin 3, M r' c' = ∑ j : Fin n, w j * B j r' c' := by
      intro r' c'
      simp only [M, Matrix.of_apply, w, B]
      split_ifs with hrc
      · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun j _ => by ring)
      · rw [Finset.mul_sum, zero_sub, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => by ring)
    have hB_six : ∀ j, ∑ r' : Fin 3, ∑ c' : Fin 3, B j r' c' ^ 2 = 6 := by
      intro j
      simpa [B, PiLp.sub_apply] using single_term_frob_eq_six (x - a j) (u j) (hu_mul j)
    have hS_le : S ≤ 6 * (∑ j : Fin n, |w j|) ^ 2 := by
      have hrewrite : S = ∑ r' : Fin 3, ∑ c' : Fin 3, (∑ j : Fin n, w j * B j r' c') ^ 2 := by
        refine Finset.sum_congr rfl (fun r' _ => Finset.sum_congr rfl (fun c' _ => ?_))
        rw [hM_eq r' c']
      rw [hrewrite]
      exact frob_sum_le_six_mul_sq w B hB_six
    have hw_le : ∑ j : Fin n, |w j| ≤ A / r := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_le_sum (fun j _ => ?_)
      have huj_le : u j ≤ r⁻¹ := inv_anti₀ hr_pos (hr_le j)
      have hwj : |w j| = |q j| * u j ^ 2 * u j := by
        simp only [w, abs_mul, abs_pow, abs_of_pos (hu_pos j)]
        ring
      rw [hwj]
      exact mul_le_mul_of_nonneg_left huj_le (by positivity)
    have hw_nonneg : 0 ≤ ∑ j : Fin n, |w j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
    calc S ≤ 6 * (∑ j : Fin n, |w j|) ^ 2 := hS_le
      _ ≤ 6 * (A / r) ^ 2 := by gcongr
  have hκ_ge : 3 / 2 ≤ A * S / (2 * r * M.det) :=
    kappa_ge_three_halves hr_pos hA_pos hS_pos hDet hFrob hDisc
  refine ⟨r, hr_pos, hr_le, ⟨jmin, hr_eq_jmin⟩, hA_pos, hS_pos, hFrob, hDisc, hκ_ge, ?_⟩
  intro v
  have hsv := spectral_lower_bound M hSymm hTr hDet v
  exact ⟨hsv, kappa_mul_bound hr_pos hA_pos hDet hsv⟩
