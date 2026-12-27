import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of H2: Kelvin null-cone order-n linear recurrence and non-vanishing
order at most n for any injective outer-ball charge array.
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

open scoped RealInnerProductSpace BigOperators

private lemma inner_eq_sum3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma bessel_two {e1 e2 b : EuclideanSpace ℝ (Fin 3)}
    (he1 : ‖e1‖ = 1) (he2 : ‖e2‖ = 1) (horth : ⟪e1, e2⟫ = 0) :
    ⟪e1, b⟫ ^ 2 + ⟪e2, b⟫ ^ 2 ≤ ‖b‖ ^ 2 := by
  have h0 : 0 ≤ ‖b - ⟪e1, b⟫ • e1 - ⟪e2, b⟫ • e2‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq] at h0
  have he11 : ⟪e1, e1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1]; norm_num
  have he22 : ⟪e2, e2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he2]; norm_num
  have he21 : ⟪e2, e1⟫ = 0 := by rw [real_inner_comm]; exact horth
  have hbe1 : ⟪b, e1⟫ = ⟪e1, b⟫ := real_inner_comm _ _
  have hbe2 : ⟪b, e2⟫ = ⟪e2, b⟫ := real_inner_comm _ _
  have hbb : ⟪b, b⟫ = ‖b‖ ^ 2 := real_inner_self_eq_norm_sq b
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, he11, he22, horth, he21, hbe1, hbe2, hbb] at h0
  linarith

private lemma complex_norm_sq_of_real_imag (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply, sq]

private lemma complex_re_im_zero_iff (x y : ℝ) :
    (x : ℂ) + (y : ℂ) * Complex.I = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp at hre him
    exact ⟨hre, him⟩
  · rintro ⟨rfl, rfl⟩
    simp

private lemma exists_good_orthonormal {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin 3))
    (hb_ne : ∀ j, b j ≠ 0) (hb_inj : Function.Injective b) :
    ∃ (e1 e2 : EuclideanSpace ℝ (Fin 3)),
      ‖e1‖ = 1 ∧ ‖e2‖ = 1 ∧ ⟪e1, e2⟫ = 0 ∧
      (∀ j, ⟪e1, b j⟫ ≠ 0 ∨ ⟪e2, b j⟫ ≠ 0) ∧
      (∀ i j, i ≠ j → ⟪e1, b i⟫ ≠ ⟪e1, b j⟫ ∨ ⟪e2, b i⟫ ≠ ⟪e2, b j⟫) := by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  let S : Finset E :=
    Finset.univ.image b ∪
    ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).image
      (fun p => b p.1 - b p.2)
  have hS_ne : ∀ u ∈ S, u ≠ 0 := by
    intro u hu
    rcases Finset.mem_union.mp hu with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
      exact hb_ne j
    · rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      exact sub_ne_zero.mpr (fun heq => hne (hb_inj heq))
  let badT : Finset ℝ := S.image (fun u => u 1 / u 0)
  let t : ℝ := 1 + ∑ r ∈ badT, |r|
  have ht_not_mem : t ∉ badT := by
    intro hmem
    have hle : |t| ≤ ∑ r ∈ badT, |r| := Finset.single_le_sum (fun _ _ => abs_nonneg _) hmem
    have hle2 : t ≤ |t| := le_abs_self t
    dsimp only [t] at hle hle2
    linarith
  let v1 : E := WithLp.toLp 2 ![-t, 1, 0]
  let v2 : E := WithLp.toLp 2 ![-t ^ 2, -t ^ 3, 1 + t ^ 2]
  have hv1_sq : ‖v1‖ ^ 2 = 1 + t ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum3]
    simp [v1]
    ring
  have hv2_sq : ‖v2‖ ^ 2 = (1 + t ^ 2) * (1 + t ^ 2 + t ^ 4) := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_sum3]
    simp [v2]
    ring
  have hv1_pos : 0 < ‖v1‖ := by
    have hpos : 0 < ‖v1‖ ^ 2 := by rw [hv1_sq]; positivity
    nlinarith [norm_nonneg v1]
  have hv2_pos : 0 < ‖v2‖ := by
    have hpos : 0 < ‖v2‖ ^ 2 := by rw [hv2_sq]; positivity
    nlinarith [norm_nonneg v2]
  have hv12_orth : ⟪v1, v2⟫ = 0 := by
    rw [inner_eq_sum3]
    simp [v1, v2]
    ring
  let e1 : E := ‖v1‖⁻¹ • v1
  let e2 : E := ‖v2‖⁻¹ • v2
  have he1_norm : ‖e1‖ = 1 := by
    dsimp only [e1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv1_pos)]
    exact inv_mul_cancel₀ hv1_pos.ne'
  have he2_norm : ‖e2‖ = 1 := by
    dsimp only [e2]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv2_pos)]
    exact inv_mul_cancel₀ hv2_pos.ne'
  have he12_orth : ⟪e1, e2⟫ = 0 := by
    dsimp only [e1, e2]
    rw [real_inner_smul_left, real_inner_smul_right, hv12_orth]
    ring
  have hS_sep : ∀ u ∈ S, ⟪e1, u⟫ ≠ 0 ∨ ⟪e2, u⟫ ≠ 0 := by
    intro u hu
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have hv1u : ⟪v1, u⟫ = 0 := by
      dsimp only [e1] at h1
      rw [real_inner_smul_left] at h1
      exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hv1_pos.ne')
    have hv2u : ⟪v2, u⟫ = 0 := by
      dsimp only [e2] at h2
      rw [real_inner_smul_left] at h2
      exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hv2_pos.ne')
    rw [inner_eq_sum3] at hv1u hv2u
    simp [v1, v2] at hv1u hv2u
    have hu1 : u 1 = t * u 0 := by linarith
    have hu2_fac : (1 + t ^ 2) * (u 2 - t ^ 2 * u 0) = 0 := by
      rw [hu1] at hv2u
      linarith
    have hu2 : u 2 = t ^ 2 * u 0 := by
      have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
      have hsub := (mul_eq_zero.mp hu2_fac).resolve_left hpos
      linarith
    by_cases hu0 : u 0 = 0
    · apply hS_ne u hu
      ext k
      fin_cases k
      · exact hu0
      · simp [hu1, hu0]
      · simp [hu2, hu0]
    · apply ht_not_mem
      refine Finset.mem_image.mpr ⟨u, hu, ?_⟩
      rw [hu1]
      field_simp [hu0]
  refine ⟨e1, e2, he1_norm, he2_norm, he12_orth, ?_, ?_⟩
  · intro j
    exact hS_sep (b j) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
  · intro i j hij
    have hmem : b i - b j ∈ S := by
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩
    rcases hS_sep (b i - b j) hmem with h1 | h2
    · left
      rw [inner_sub_right] at h1
      exact sub_ne_zero.mp h1
    · right
      rw [inner_sub_right] at h2
      exact sub_ne_zero.mp h2

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

open scoped RealInnerProductSpace BigOperators

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro n hn q a ha ha_gt hq_ne
  let E := EuclideanSpace ℝ (Fin 3)
  let b : Fin n → E := fun j => ⟪a j, a j⟫⁻¹ • a j
  let w : Fin n → ℝ := fun j => q j / ‖a j‖
  have ha_norm_gt1 : ∀ j, 1 < ‖a j‖ := by
    intro j
    have hsq : 1 < ‖a j‖ ^ 2 := by simpa [real_inner_self_eq_norm_sq] using ha_gt j
    nlinarith [norm_nonneg (a j)]
  have ha_norm_pos : ∀ j, 0 < ‖a j‖ := fun j => by linarith [ha_norm_gt1 j]
  have hb_norm : ∀ j, ‖b j‖ = ‖a j‖⁻¹ := by
    intro j
    dsimp only [b]
    rw [norm_smul, Real.norm_eq_abs, real_inner_self_eq_norm_sq,
      abs_of_pos (inv_pos.mpr (pow_pos (ha_norm_pos j) 2))]
    field_simp [(ha_norm_pos j).ne']
  have hb_norm_lt1 : ∀ j, ‖b j‖ < 1 := by
    intro j
    rw [hb_norm j]
    exact inv_lt_one_of_one_lt₀ (ha_norm_gt1 j)
  have hb_ne : ∀ j, b j ≠ 0 := by
    intro j h0
    have h1 : ‖b j‖ = 0 := by rw [h0, norm_zero]
    rw [hb_norm j] at h1
    exact (inv_pos.mpr (ha_norm_pos j)).ne' h1
  have hb_inj : Function.Injective b := by
    intro i j hij
    have hnorm : ‖b i‖ = ‖b j‖ := congrArg norm hij
    rw [hb_norm i, hb_norm j] at hnorm
    have hanorm : ‖a i‖ = ‖a j‖ := by simpa using congrArg Inv.inv hnorm
    have hinner : ⟪a i, a i⟫ = ⟪a j, a j⟫ := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hanorm]
    have hai : a i = ⟪a i, a i⟫ • b i := by
      dsimp only [b]
      rw [smul_smul, mul_inv_cancel₀ (by linarith [ha_gt i] : ⟪a i, a i⟫ ≠ 0), one_smul]
    have haj : a j = ⟪a j, a j⟫ • b j := by
      dsimp only [b]
      rw [smul_smul, mul_inv_cancel₀ (by linarith [ha_gt j] : ⟪a j, a j⟫ ≠ 0), one_smul]
    apply ha
    rw [hai, haj, hinner, hij]
  have hw_ne : ∀ j, (w j : ℂ) ≠ 0 := by
    intro j
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (hq_ne j) (ha_norm_pos j).ne')
  constructor
  · intro e1 e2 he1 he2 horth
    let z : Fin n → ℂ := fun j => (⟪e1, b j⟫ : ℂ) + (⟪e2, b j⟫ : ℂ) * Complex.I
    let P : Polynomial ℂ := ∏ j : Fin n, (Polynomial.X - Polynomial.C (z j))
    let c : ℕ → ℂ := fun d => ∑ j : Fin n, (w j : ℂ) * z j ^ d
    have hz_lt1 : ∀ j, ‖z j‖ < 1 := by
      intro j
      have hsq : ‖z j‖ ^ 2 < 1 := by
        dsimp only [z]
        rw [OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2.complex_norm_sq_of_real_imag]
        have hbes := OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2.bessel_two he1 he2 horth (b := b j)
        have hblt : ‖b j‖ ^ 2 < 1 := by nlinarith [hb_norm_lt1 j, norm_nonneg (b j)]
        linarith
      nlinarith [norm_nonneg (z j)]
    have hP_deg : P.natDegree = n := by
      dsimp only [P]
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (z j))]
      simp [Polynomial.natDegree_X_sub_C]
    have hrec : ∀ d, n ≤ d → ∑ k ∈ Finset.range (n + 1), P.coeff k * c (d - n + k) = 0 := by
      intro d hd
      have hP_eval : ∀ j : Fin n, Polynomial.eval (z j) P = 0 := by
        intro j
        dsimp only [P]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      calc ∑ k ∈ Finset.range (n + 1), P.coeff k * c (d - n + k)
          = ∑ k ∈ Finset.range (n + 1), ∑ j : Fin n, P.coeff k * ((w j : ℂ) * z j ^ (d - n + k)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [c]
            rw [Finset.mul_sum]
        _ = ∑ j : Fin n, ∑ k ∈ Finset.range (n + 1), P.coeff k * ((w j : ℂ) * z j ^ (d - n + k)) := by
            rw [Finset.sum_comm]
        _ = ∑ j : Fin n, (w j : ℂ) * z j ^ (d - n) * ∑ k ∈ Finset.range (n + 1), P.coeff k * z j ^ k := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pow_add]
            ring
        _ = ∑ j : Fin n, (w j : ℂ) * z j ^ (d - n) * Polynomial.eval (z j) P := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            rw [Polynomial.eval_eq_sum_range, hP_deg]
        _ = 0 := by
            simp [hP_eval]
    exact ⟨hz_lt1, hP_deg, hrec⟩
  · obtain ⟨e1, e2, he1, he2, horth, hne0, hsep⟩ :=
      OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2.exists_good_orthonormal b hb_ne hb_inj
    let z : Fin n → ℂ := fun j => (⟪e1, b j⟫ : ℂ) + (⟪e2, b j⟫ : ℂ) * Complex.I
    have hz_ne0 : ∀ j, z j ≠ 0 := by
      intro j h0
      have hreim := (OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2.complex_re_im_zero_iff _ _).mp h0
      rcases hne0 j with h1 | h2
      · exact h1 hreim.1
      · exact h2 hreim.2
    have hz_inj : ∀ i j, i ≠ j → z i ≠ z j := by
      intro i j hij heq
      have hre := congrArg Complex.re heq
      have him := congrArg Complex.im heq
      simp [z] at hre him
      rcases hsep i j hij with h1 | h2
      · exact h1 hre
      · exact h2 him
    let j₀ : Fin n := ⟨0, by omega⟩
    let Q : Polynomial ℂ := Polynomial.X * ∏ j ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (z j))
    have hprod_monic : (∏ j ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (z j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (z j))
    have hprod_deg : (∏ j ∈ Finset.univ.erase j₀, (Polynomial.X - Polynomial.C (z j))).natDegree = n - 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C (z j))]
      simp [Polynomial.natDegree_X_sub_C]
    have hQ_deg : Q.natDegree = n := by
      dsimp only [Q]
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hprod_monic.ne_zero,
        Polynomial.natDegree_X, hprod_deg]
      omega
    have hQ_coeff0 : Q.coeff 0 = 0 := by
      dsimp only [Q]
      exact Polynomial.coeff_X_mul_zero _
    have hQ_eval_ne : ∀ j : Fin n, j ≠ j₀ → Polynomial.eval (z j) Q = 0 := by
      intro j hj
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_prod]
      have hmem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
    have hQ_eval_j0 : Polynomial.eval (z j₀) Q ≠ 0 := by
      dsimp only [Q]
      rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod]
      refine mul_ne_zero (hz_ne0 j₀) ?_
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact sub_ne_zero.mpr (hz_inj j₀ j hne.symm)
    have hex_m : ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ (∑ j : Fin n, (w j : ℂ) * z j ^ m) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsum_ne : (∑ j : Fin n, (w j : ℂ) * Polynomial.eval (z j) Q) ≠ 0 := by
        rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [hQ_eval_ne j hj, mul_zero])
          (fun h => absurd (Finset.mem_univ j₀) h)]
        exact mul_ne_zero (hw_ne j₀) hQ_eval_j0
      have hsum_zero : (∑ j : Fin n, (w j : ℂ) * Polynomial.eval (z j) Q) = 0 := by
        calc ∑ j : Fin n, (w j : ℂ) * Polynomial.eval (z j) Q
            = ∑ j : Fin n, (w j : ℂ) * ∑ m ∈ Finset.range (n + 1), Q.coeff m * z j ^ m := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Polynomial.eval_eq_sum_range, hQ_deg]
          _ = ∑ j : Fin n, ∑ m ∈ Finset.range (n + 1), Q.coeff m * ((w j : ℂ) * z j ^ m) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun m _ => ?_
              ring
          _ = ∑ m ∈ Finset.range (n + 1), ∑ j : Fin n, Q.coeff m * ((w j : ℂ) * z j ^ m) := by
              rw [Finset.sum_comm]
          _ = ∑ m ∈ Finset.range (n + 1), Q.coeff m * ∑ j : Fin n, (w j : ℂ) * z j ^ m := by
              refine Finset.sum_congr rfl fun m _ => ?_
              rw [← Finset.mul_sum]
          _ = 0 := by
              refine Finset.sum_eq_zero fun m hm => ?_
              have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              by_cases hm0 : m = 0
              · subst hm0
                rw [hQ_coeff0, zero_mul]
              · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
                rw [hall m hm1 hm_le, mul_zero]
      exact hsum_ne hsum_zero
    obtain ⟨m, hm1, hmn, hcm⟩ := hex_m
    exact ⟨e1, e2, m, he1, he2, horth, hm1, hmn, hcm⟩
