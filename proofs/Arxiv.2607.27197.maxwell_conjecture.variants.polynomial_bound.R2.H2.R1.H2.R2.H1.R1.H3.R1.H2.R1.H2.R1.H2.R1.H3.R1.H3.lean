import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Step Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R2.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3
-- Credit: @ebastos

open scoped RealInnerProductSpace BigOperators
open Polynomial

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3

private abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable def cross3 (u v : E) : E :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![
    u 1 * v 2 - u 2 * v 1,
    u 2 * v 0 - u 0 * v 2,
    u 0 * v 1 - u 1 * v 0
  ]

private lemma cross3_apply_0 (u v : E) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
private lemma cross3_apply_1 (u v : E) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
private lemma cross3_apply_2 (u v : E) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

private lemma inner_cross3_left (u v : E) : ⟪cross3 u v, u⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

private lemma inner_cross3_right (u v : E) : ⟪cross3 u v, v⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

private lemma norm_sq_cross3 (u v : E) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  rw [cross3_apply_0, cross3_apply_1, cross3_apply_2]
  ring

theorem h3_proof :
    ∀ (n : ℕ), 4 ≤ n → ∀ (q : Fin n → ℝ) (a : Fin n → E) (U : Finset E),
      Function.Injective a →
      (∃ (z e : E) (b : Fin n → ℝ), ‖e‖ = 1 ∧ ∀ j, a j = z + b j • e) →
      (∀ j, 1 < ⟪a j, a j⟫) →
      (∀ j, q j ≠ 0) →
      (0 : E) ∈ U →
      (∀ x ∈ U, ∃ (t : ℝ) (u : Fin n → ℝ), (
          t = ⟪x, x⟫ ∧
          (∀ j, 0 < u j ∧ u j ^ 2 * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) = 1) ∧
          (∑ j, (q j * u j ^ 3) • (x - a j)) = 0 ∧
          ∀ (v : E) (s : ℝ) (w : Fin n → ℝ),
            s = 2 * ⟪x, v⟫ →
            (∀ j, 2 * u j * w j * (t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫) +
              u j ^ 2 * (s - 2 * ⟪a j, v⟫) = 0) →
            (∑ j, ((q j * u j ^ 3) • v + (3 * q j * u j ^ 2 * w j) • (x - a j))) = 0 →
            v = 0 ∧ s = 0 ∧ w = 0) ∧ t < 1) →
      U.card ≤ 2 * n := by
  intro n hn q a U ha_inj hline ha_out hq_ne h0U hU
  obtain ⟨z, e, b, he_norm, ha_line⟩ := hline
  have he_sq : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  -- Step 1: Every x ∈ U lies on the line z + ℝ • e.
  have hon_line : ∀ x ∈ U, x = z + ⟪x - z, e⟫ • e := by
    intro x hxU
    obtain ⟨t, u, ⟨ht, hu, hsum, hreg⟩, _⟩ := hU x hxU
    let y : E := (x - z) - ⟪x - z, e⟫ • e
    have hye : ⟪y, e⟫ = 0 := by
      dsimp [y]
      rw [inner_sub_left, inner_smul_left, conj_trivial, he_sq, mul_one, sub_self]
    have hy_zero : y = 0 := by
      by_contra hy_ne
      let v : E := cross3 e y
      have hv_ne : v ≠ 0 := by
        intro hv0
        have h1 := norm_sq_cross3 e y
        rw [show cross3 e y = v from rfl, hv0, norm_zero, zero_pow two_ne_zero,
            he_norm, one_pow, one_mul, real_inner_comm, hye, zero_pow two_ne_zero, sub_zero] at h1
        have hyn : ‖y‖ = 0 := sq_eq_zero_iff.mp h1.symm
        exact hy_ne (norm_eq_zero.mp hyn)
      have hve : ⟪v, e⟫ = 0 := inner_cross3_left e y
      have hvy : ⟪v, y⟫ = 0 := inner_cross3_right e y
      have hxa : ∀ j : Fin n, x - a j = y + (⟪x - z, e⟫ - b j) • e := by
        intro j
        rw [ha_line j]
        dsimp [y]
        rw [sub_smul]
        abel
      have hsum_coeff : (∑ j : Fin n, q j * u j ^ 3) = 0 := by
        have hdot := congrArg (fun p : E => ⟪p, y⟫) hsum
        rw [inner_zero_left, sum_inner] at hdot
        have hterm : ∀ j : Fin n, ⟪(q j * u j ^ 3) • (x - a j), y⟫ = (q j * u j ^ 3) * ‖y‖ ^ 2 := by
          intro j
          rw [hxa j, real_inner_smul_left, inner_add_left, real_inner_smul_left,
              real_inner_comm y e, hye, mul_zero, add_zero, real_inner_self_eq_norm_sq]
        simp_rw [hterm, ← Finset.sum_mul] at hdot
        have hyn_sq : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy_ne)
        exact (mul_eq_zero.mp hdot).resolve_right hyn_sq
      have hreg_app := hreg v (2 * ⟪x, v⟫) (fun _ => 0) rfl (fun j => ?_) ?_
      · exact hv_ne hreg_app.1
      · have hxv : 2 * ⟪x, v⟫ - 2 * ⟪a j, v⟫ = 0 := by
          have h1 : ⟪x - a j, v⟫ = 0 := by
            rw [hxa j, inner_add_left, real_inner_smul_left,
                real_inner_comm v e, hve, real_inner_comm v y, hvy]
            ring
          rw [inner_sub_left] at h1
          linarith
        rw [hxv]
        ring
      · simp only [mul_zero, zero_smul, add_zero, ← Finset.sum_smul, hsum_coeff, zero_smul]
    have h1 : x - z = ⟪x - z, e⟫ • e := sub_eq_zero.mp hy_zero
    calc x = z + (x - z) := by abel
      _ = z + ⟪x - z, e⟫ • e := congrArg (z + ·) h1
  -- Step 2: Re-center line at 0 using 0 ∈ U.
  have hz_eq : z = (-⟪(0 : E) - z, e⟫) • e := by
    have h0 := hon_line 0 h0U
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h0.symm
  let c : Fin n → ℝ := fun j => b j - ⟪(0 : E) - z, e⟫
  have ha_c : ∀ j : Fin n, a j = c j • e := by
    intro j
    rw [ha_line j, hz_eq]
    dsimp [c]
    rw [sub_smul, neg_smul]
    abel
  have hc_inj : Function.Injective c := by
    intro j₁ j₂ hcj
    apply ha_inj
    rw [ha_c j₁, ha_c j₂, hcj]
  have hc_out : ∀ j : Fin n, 1 < (c j) ^ 2 := by
    intro j
    have h1 := ha_out j
    rw [ha_c j, inner_smul_left, inner_smul_right, conj_trivial, he_sq, mul_one, ← sq] at h1
    exact h1
  have hx_e : ∀ x ∈ U, x = ⟪x, e⟫ • e := by
    intro x hxU
    have hx : x = (-⟪(0 : E) - z, e⟫ + ⟪x - z, e⟫) • e := by
      calc x = z + ⟪x - z, e⟫ • e := hon_line x hxU
        _ = (-⟪(0 : E) - z, e⟫) • e + ⟪x - z, e⟫ • e := congrArg (· + _) hz_eq
        _ = (-⟪(0 : E) - z, e⟫ + ⟪x - z, e⟫) • e := (add_smul _ _ _).symm
    have hinner : ⟪x, e⟫ = -⟪(0 : E) - z, e⟫ + ⟪x - z, e⟫ := by
      conv_lhs => rw [hx]
      rw [real_inner_smul_left, he_sq, mul_one]
    rw [hinner]
    exact hx
  -- Step 3: Build nonzero polynomial P of degree ≤ 2 * n vanishing on {⟪x, e⟫ | x ∈ U}.
  let σ : Fin n → ℝ := fun j => if 0 < c j then 1 else -1
  have hσ_ne : ∀ j : Fin n, σ j ≠ 0 := by
    intro j; dsimp [σ]; split_ifs <;> norm_num
  have hσ_sq : ∀ j : Fin n, (σ j) ^ 2 = 1 := by
    intro j; dsimp [σ]; split_ifs <;> norm_num
  let P : Polynomial ℝ :=
    ∑ j : Fin n, C (q j * σ j) * ∏ k ∈ Finset.univ.erase j, (X - C (c k)) ^ 2
  have hprod_deg : ∀ s : Finset (Fin n),
      (∏ k ∈ s, (X - C (c k)) ^ 2).natDegree ≤ 2 * s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
      refine natDegree_mul_le.trans ?_
      rw [natDegree_pow, natDegree_X_sub_C]
      omega
  have hP_deg : P.natDegree ≤ 2 * n := by
    refine (natDegree_sum_le Finset.univ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j _ => ?_⟩
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    refine (hprod_deg (Finset.univ.erase j)).trans ?_
    have hcard : (Finset.univ.erase j).card ≤ n := (Finset.card_erase_le).trans (by simp)
    omega
  have hP_ne : P ≠ 0 := by
    let j₀ : Fin n := ⟨0, by omega⟩
    intro hP0
    have hev : P.eval (c j₀) = 0 := by rw [hP0, eval_zero]
    rw [eval_finsetSum] at hev
    have hother : ∀ j ∈ Finset.univ, j ≠ j₀ →
        (C (q j * σ j) * ∏ k ∈ Finset.univ.erase j, (X - C (c k)) ^ 2).eval (c j₀) = 0 := by
      intro j _ hne
      rw [eval_mul, eval_prod]
      have hmem : j₀ ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
      have hzero : ((X - C (c j₀)) ^ 2).eval (c j₀) = 0 := by simp
      rw [Finset.prod_eq_zero hmem hzero, mul_zero]
    rw [Finset.sum_eq_single j₀ hother (fun h => (h (Finset.mem_univ j₀)).elim)] at hev
    rw [eval_mul, eval_C, eval_prod] at hev
    have hprod_ne : (∏ k ∈ Finset.univ.erase j₀, ((X - C (c k)) ^ 2).eval (c j₀)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro k hk
      have hne : k ≠ j₀ := (Finset.mem_erase.mp hk).1
      simp only [eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero 2 (sub_ne_zero.mpr fun h => hne (hc_inj h).symm)
    have hqσ_ne : q j₀ * σ j₀ ≠ 0 := mul_ne_zero (hq_ne j₀) (hσ_ne j₀)
    exact mul_ne_zero hqσ_ne hprod_ne hev
  have hP_root : ∀ x ∈ U, ⟪x, e⟫ ∈ P.roots := by
    intro x hxU
    rw [mem_roots hP_ne, IsRoot.def]
    obtain ⟨t, u, ⟨ht, hu, hsum, _⟩, ht_lt⟩ := hU x hxU
    set r : ℝ := ⟪x, e⟫
    have hx_eq : x = r • e := hx_e x hxU
    have hr_sq : r ^ 2 < 1 := by
      have h1 : t = r ^ 2 := by
        rw [ht, hx_eq, inner_smul_left, inner_smul_right, conj_trivial, he_sq, mul_one, ← sq]
      linarith
    have hr_abs : |r| < 1 := by
      have h1 : |r| ^ 2 < 1 ^ 2 := by rw [sq_abs, one_pow]; exact hr_sq
      nlinarith [abs_nonneg r]
    have hrc_sign : ∀ j : Fin n, 0 < σ j * (c j - r) := by
      intro j
      have hcj := hc_out j
      dsimp [σ]
      split_ifs with hpos
      · have hc1 : 1 < c j := by nlinarith
        have hr1 : r < 1 := (abs_lt.mp hr_abs).2
        linarith
      · have hc1 : c j < -1 := by nlinarith
        have hr1 : -1 < r := (abs_lt.mp hr_abs).1
        linarith
    have hu_formula : ∀ j : Fin n, u j * (σ j * (c j - r)) = 1 := by
      intro j
      have h1 := (hu j).2
      have hsq_eq : t - 2 * ⟪a j, x⟫ + ⟪a j, a j⟫ = (c j - r) ^ 2 := by
        rw [ht, hx_eq, ha_c j, real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right,
            real_inner_smul_left, real_inner_smul_right, he_sq]
        ring
      rw [hsq_eq] at h1
      have h2 : (u j * (σ j * (c j - r))) ^ 2 = 1 := by
        calc (u j * (σ j * (c j - r))) ^ 2
            = (σ j) ^ 2 * (u j ^ 2 * (c j - r) ^ 2) := by ring
          _ = 1 * 1 := by rw [hσ_sq j, h1]
          _ = 1 := mul_one 1
      have hpos_prod : 0 < u j * (σ j * (c j - r)) := mul_pos (hu j).1 (hrc_sign j)
      nlinarith
    have hsum_r : (∑ j : Fin n, (q j * σ j) / (r - c j) ^ 2) = 0 := by
      have hdot := congrArg (fun p : E => ⟪p, e⟫) hsum
      rw [inner_zero_left, sum_inner] at hdot
      have hterm : ∀ j : Fin n,
          ⟪(q j * u j ^ 3) • (x - a j), e⟫ = - ((q j * σ j) / (r - c j) ^ 2) := by
        intro j
        rw [hx_eq, ha_c j, ← sub_smul, real_inner_smul_left, real_inner_smul_left,
            he_sq, mul_one]
        have hrc_ne : r - c j ≠ 0 := by
          intro heq
          have h0 := hrc_sign j
          have : c j - r = 0 := by linarith
          rw [this, mul_zero] at h0
          exact lt_irrefl 0 h0
        have hinv := hu_formula j
        have hu_eq : u j = σ j / (c j - r) := by
          have hcr_ne : c j - r ≠ 0 := by intro h; exact hrc_ne (by linarith)
          apply eq_div_of_mul_eq hcr_ne
          have hmul : u j * (c j - r) = σ j * (u j * (σ j * (c j - r))) := by
            calc u j * (c j - r) = (σ j) ^ 2 * (u j * (c j - r)) := by rw [hσ_sq j, one_mul]
              _ = σ j * (u j * (σ j * (c j - r))) := by ring
          rw [hmul, hinv, mul_one]
        rw [hu_eq]
        have hcr_ne : c j - r ≠ 0 := by intro h; exact hrc_ne (by linarith)
        have hσ3 : (σ j) ^ 3 = σ j := by rw [pow_succ, hσ_sq j, one_mul]
        field_simp [hrc_ne, hcr_ne]
        rw [hσ3]
        ring
      simp_rw [hterm, Finset.sum_neg_distrib] at hdot
      exact neg_eq_zero.mp hdot
    -- Multiply hsum_r by ∏ k, (r - c k)^2 to obtain P.eval r = 0.
    have heval_eq : P.eval r = (∏ k : Fin n, (r - c k) ^ 2) *
        (∑ j : Fin n, (q j * σ j) / (r - c j) ^ 2) := by
      rw [eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_C, eval_prod]
      have hsplit : (∏ k : Fin n, (r - c k) ^ 2) =
          (r - c j) ^ 2 * ∏ k ∈ Finset.univ.erase j, (r - c k) ^ 2 :=
        (Finset.mul_prod_erase Finset.univ (fun k => (r - c k) ^ 2) (Finset.mem_univ j)).symm
      have hrc_ne : r - c j ≠ 0 := by
        intro heq
        have h0 := hrc_sign j
        have : c j - r = 0 := by linarith
        rw [this, mul_zero] at h0
        exact lt_irrefl 0 h0
      have hprod_eq : (∏ k ∈ Finset.univ.erase j, ((X - C (c k)) ^ 2).eval r) =
          ∏ k ∈ Finset.univ.erase j, (r - c k) ^ 2 := by
        refine Finset.prod_congr rfl fun k _ => by simp
      rw [hprod_eq, hsplit]
      field_simp [hrc_ne]
    rw [heval_eq, hsum_r, mul_zero]
  -- Step 4: Injection U → P.roots.toFinset via x ↦ ⟪x, e⟫.
  have hinj_on : Set.InjOn (fun x : E => ⟪x, e⟫) (U : Set E) := by
    intro x₁ hx₁ x₂ hx₂ heq
    dsimp only at heq
    rw [hx_e x₁ hx₁, hx_e x₂ hx₂, heq]
  have himg_sub : U.image (fun x : E => ⟪x, e⟫) ⊆ P.roots.toFinset := by
    intro r hr
    obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp hr
    exact Multiset.mem_toFinset.mpr (hP_root x hxU)
  calc U.card = (U.image (fun x : E => ⟪x, e⟫)).card :=
        (Finset.card_image_of_injOn hinj_on).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card himg_sub
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 2 * n := hP_deg

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3.h3_proof
