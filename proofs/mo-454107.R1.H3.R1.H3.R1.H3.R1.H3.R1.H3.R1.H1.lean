import OMAReductions.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open Polynomial Real

private lemma poly_eq_of_eq_on_Ici {P Q : Polynomial ℝ} {a : ℝ}
    (h : ∀ u : ℝ, a ≤ u → P.eval u = Q.eval u) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hsub_zero : ∀ u : ℝ, a ≤ u → (P - Q).eval u = 0 := by
    intro u hu
    rw [eval_sub, h u hu, sub_self]
  have hsub_mem : Set.Ici a ⊆ ((P - Q).roots.toFinset : Set ℝ) := by
    intro u hu
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hsub, IsRoot.def]
    exact hsub_zero u hu
  have hinf : (Set.Ici a).Infinite := Set.Ici_infinite a
  exact hinf (((P - Q).roots.toFinset.finite_toSet).subset hsub_mem)

private lemma poly_nonneg_double_root {T Q : Polynomial ℝ} {r : ℝ}
    (hnonneg : ∀ t : ℝ, 0 ≤ T.eval t)
    (hfac : T = (X - C r) * Q) : Q.eval r = 0 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hcont : Continuous (fun t : ℝ => Q.eval t) := Q.continuous
    have hev : ∀ᶠ t in nhds r, Q.eval t < 0 := hcont.continuousAt.eventually (gt_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    let t0 : ℝ := r + ε / 2
    have hdist : dist t0 r < ε := by
      rw [Real.dist_eq]
      dsimp [t0]
      have : r + ε / 2 - r = ε / 2 := by ring
      rw [this, abs_of_pos (by linarith)]
      linarith
    have hQt : Q.eval t0 < 0 := hball hdist
    have hTt : T.eval t0 = (t0 - r) * Q.eval t0 := by
      rw [hfac]
      simp
    have hpos : 0 < t0 - r := by dsimp [t0]; linarith
    have hneg : T.eval t0 < 0 := by rw [hTt]; exact mul_neg_of_pos_of_neg hpos hQt
    linarith [hnonneg t0]
  · have hcont : Continuous (fun t : ℝ => Q.eval t) := Q.continuous
    have hev : ∀ᶠ t in nhds r, 0 < Q.eval t := hcont.continuousAt.eventually (lt_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hball⟩ := hev
    let t0 : ℝ := r - ε / 2
    have hdist : dist t0 r < ε := by
      rw [Real.dist_eq]
      dsimp [t0]
      have : r - ε / 2 - r = -(ε / 2) := by ring
      rw [this, abs_neg, abs_of_pos (by linarith)]
      linarith
    have hQt : 0 < Q.eval t0 := hball hdist
    have hTt : T.eval t0 = (t0 - r) * Q.eval t0 := by
      rw [hfac]
      simp
    have hneg_diff : t0 - r < 0 := by dsimp [t0]; linarith
    have hneg : T.eval t0 < 0 := by rw [hTt]; exact mul_neg_of_neg_of_pos hneg_diff hQt
    linarith [hnonneg t0]

private lemma quad_tail_degree_lt (α β : ℝ) :
    (C (-2 * α) * X + C (α ^ 2 + β ^ 2)).degree < (X ^ 2 : Polynomial ℝ).degree := by
  rw [degree_X_pow]
  refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (degree_mul_le _ _) ?_
    have hc : (C (-2 * α)).degree ≤ (0 : WithBot ℕ) := degree_C_le
    have hx : (X : Polynomial ℝ).degree = (1 : ℕ) := degree_X
    rw [hx]
    have hle : (C (-2 * α)).degree + (1 : WithBot ℕ) ≤ (1 : ℕ) := by
      calc
        (C (-2 * α)).degree + (1 : WithBot ℕ)
            ≤ (0 : WithBot ℕ) + (1 : WithBot ℕ) := by gcongr
        _ = (1 : ℕ) := rfl
    exact lt_of_le_of_lt hle (WithBot.coe_lt_coe.mpr (by omega))
  · exact lt_of_le_of_lt (degree_C_le : (C (α ^ 2 + β ^ 2)).degree ≤ (0 : ℕ))
      (WithBot.coe_lt_coe.mpr (by omega))

private lemma quad_expand (α β : ℝ) :
    (X - C α) ^ 2 + C (β ^ 2) = X ^ 2 + (C (-2 * α) * X + C (α ^ 2 + β ^ 2)) := by
  simp only [sub_sq, C_add, C_mul, C_neg, C_pow, C_ofNat]
  ring

private lemma quad_monic (α β : ℝ) : ((X - C α) ^ 2 + C (β ^ 2)).Monic := by
  rw [quad_expand]
  exact (monic_X_pow 2).add_of_left (quad_tail_degree_lt α β)

private lemma quad_degree (α β : ℝ) : ((X - C α) ^ 2 + C (β ^ 2)).degree = 2 := by
  rw [quad_expand, degree_add_eq_left_of_degree_lt (quad_tail_degree_lt α β), degree_X_pow]
  rfl

private lemma algebraMap_real_complex (x : ℝ) : algebraMap ℝ ℂ x = (x : ℂ) := rfl

private lemma quad_dvd_of_complex_root {T : Polynomial ℝ} {z : ℂ}
    (hz : aeval z T = 0) (him : z.im ≠ 0) :
    ((X - C z.re) ^ 2 + C (z.im ^ 2)) ∣ T := by
  set q : Polynomial ℝ := (X - C z.re) ^ 2 + C (z.im ^ 2)
  have hqm : q.Monic := quad_monic z.re z.im
  have hqdeg : q.degree = 2 := quad_degree z.re z.im
  set r : Polynomial ℝ := T %ₘ q
  have hdiv : r + q * (T /ₘ q) = T := modByMonic_add_div T q
  have hrdeg : r.degree < 2 := by
    rw [← hqdeg]
    exact degree_modByMonic_lt T hqm
  have hr_nat : r.natDegree ≤ 1 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have h1 := degree_eq_natDegree hr0
      rw [h1] at hrdeg
      have h2 : r.natDegree < 2 := WithBot.coe_lt_coe.mp hrdeg
      omega
  have hr_eq : r = C (r.coeff 0) + C (r.coeff 1) * X := by
    ext n
    rcases n with _ | n
    · simp
    · rcases n with _ | n
      · simp
      · have hgt : r.natDegree < n + 2 := by omega
        simp [coeff_eq_zero_of_natDegree_lt hgt]
  have hqz : aeval z q = 0 := by
    dsimp [q]
    simp only [map_add, map_pow, map_sub, aeval_X, aeval_C, algebraMap_real_complex]
    have hsub : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsub, mul_pow, Complex.I_sq]
    ring
  have hrz : aeval z r = 0 := by
    have := congrArg (aeval z) hdiv
    rw [map_add, map_mul, hqz, zero_mul, add_zero, hz] at this
    exact this
  rw [hr_eq] at hrz
  simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_real_complex] at hrz
  have him_eq := congrArg Complex.im hrz
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    zero_mul, add_zero, zero_add, Complex.zero_im] at him_eq
  have hr1 : r.coeff 1 = 0 := by
    rcases mul_eq_zero.mp him_eq with h0 | h0
    · exact h0
    · exact absurd h0 him
  have hre_eq := congrArg Complex.re hrz
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re] at hre_eq
  rw [hr1, zero_mul, add_zero] at hre_eq
  have hr0 : r = 0 := by
    rw [hr_eq, hre_eq, hr1]
    simp
  rw [hr0, zero_add] at hdiv
  exact ⟨T /ₘ q, hdiv.symm⟩

private lemma poly_nonneg_sum_two_sq :
    ∀ n : ℕ, ∀ T : Polynomial ℝ, T.natDegree ≤ n →
      (∀ t : ℝ, 0 ≤ T.eval t) →
      ∃ F G : Polynomial ℝ, T = F ^ 2 + G ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hdeg hnonneg
    by_cases hT0 : T = 0
    · exact ⟨0, 0, by simp [hT0]⟩
    by_cases hdeg0 : T.natDegree = 0
    · have hTc : T = C (T.coeff 0) := eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : 0 ≤ T.coeff 0 := by
        have := hnonneg 0
        rw [hTc, eval_C] at this
        exact this
      refine ⟨C (Real.sqrt (T.coeff 0)), 0, ?_⟩
      calc
        T = C (T.coeff 0) := hTc
        _ = C (Real.sqrt (T.coeff 0)) ^ 2 + 0 ^ 2 := by
            simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, ← C_pow, Real.sq_sqrt hc0]
    · have hmap_deg : (T.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
        rw [degree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)),
          degree_eq_natDegree hT0]
        intro h0
        exact hdeg0 (Nat.cast_injective (WithBot.coe_eq_coe.mp h0))
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (T.map (algebraMap ℝ ℂ)) hmap_deg
      have haeval_z : aeval z T = 0 := by
        rw [aeval_def, eval₂_eq_eval_map]
        exact hz
      by_cases him : z.im = 0
      · have hz_eq : z = algebraMap ℝ ℂ z.re := by
          rw [algebraMap_real_complex]
          apply Complex.ext <;> simp [him]
        have hTr : T.eval z.re = 0 := by
          rw [hz_eq, aeval_algebraMap_apply_eq_algebraMap_eval] at haeval_z
          exact RingHom.injective (algebraMap ℝ ℂ) (by simpa using haeval_z)
        have hdvd1 : (X - C z.re) ∣ T := dvd_iff_isRoot.mpr hTr
        obtain ⟨T1, hT1⟩ := hdvd1
        have hT1r : T1.eval z.re = 0 := poly_nonneg_double_root hnonneg hT1
        have hdvd2 : (X - C z.re) ∣ T1 := dvd_iff_isRoot.mpr hT1r
        obtain ⟨Q, hQ⟩ := hdvd2
        have hTQ : T = (X - C z.re) ^ 2 * Q := by
          rw [hT1, hQ]
          ring
        have hQ0 : Q ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hTQ
          exact hT0 hTQ
        have hlin_ne : (X - C z.re) ^ 2 ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero z.re)
        have hdeg_sq : ((X - C z.re) ^ 2).natDegree = 2 := by
          rw [natDegree_pow, natDegree_X_sub_C]
        have hQdeg : Q.natDegree < n := by
          have hTdeg : T.natDegree = 2 + Q.natDegree := by
            rw [hTQ, natDegree_mul hlin_ne hQ0, hdeg_sq]
          omega
        have hQnonneg : ∀ t : ℝ, 0 ≤ Q.eval t := by
          intro t
          by_cases ht : t = z.re
          · subst ht
            have hcont : Continuous (fun s : ℝ => Q.eval s) := Q.continuous
            by_contra hlt
            push Not at hlt
            have hev : ∀ᶠ s in nhds z.re, Q.eval s < 0 :=
              hcont.continuousAt.eventually (gt_mem_nhds hlt)
            rw [Metric.eventually_nhds_iff] at hev
            obtain ⟨ε, hε, hball⟩ := hev
            let s0 : ℝ := z.re + ε / 2
            have hdist : dist s0 z.re < ε := by
              rw [Real.dist_eq]
              dsimp [s0]
              have : z.re + ε / 2 - z.re = ε / 2 := by ring
              rw [this, abs_of_pos (by linarith)]
              linarith
            have hQs : Q.eval s0 < 0 := hball hdist
            have hTs : T.eval s0 = (s0 - z.re) ^ 2 * Q.eval s0 := by
              rw [hTQ]; simp
            have hsq : 0 < (s0 - z.re) ^ 2 := by
              have : s0 - z.re = ε / 2 := by dsimp [s0]; ring
              rw [this]; positivity
            have hTneg : T.eval s0 < 0 := by
              rw [hTs]; exact mul_neg_of_pos_of_neg hsq hQs
            linarith [hnonneg s0]
          · have hsq : 0 < (t - z.re) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
            have hTt : T.eval t = (t - z.re) ^ 2 * Q.eval t := by
              rw [hTQ]; simp
            have hge := hnonneg t
            rw [hTt] at hge
            exact nonneg_of_mul_nonneg_right hge hsq
        obtain ⟨F1, G1, hFG⟩ := ih Q.natDegree hQdeg Q le_rfl hQnonneg
        refine ⟨(X - C z.re) * F1, (X - C z.re) * G1, ?_⟩
        rw [hTQ, hFG]
        ring
      · obtain ⟨Q, hQ⟩ := quad_dvd_of_complex_root haeval_z him
        set q : Polynomial ℝ := (X - C z.re) ^ 2 + C (z.im ^ 2)
        have hq0 : q ≠ 0 := (quad_monic z.re z.im).ne_zero
        have hQ0 : Q ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hQ
          exact hT0 hQ
        have hq_nat : q.natDegree = 2 := by
          have h1 := quad_degree z.re z.im
          rw [degree_eq_natDegree hq0] at h1
          exact WithBot.coe_eq_coe.mp h1
        have hQdeg : Q.natDegree < n := by
          have hTdeg : T.natDegree = 2 + Q.natDegree := by
            rw [hQ, natDegree_mul hq0 hQ0, hq_nat]
          omega
        have hQnonneg : ∀ t : ℝ, 0 ≤ Q.eval t := by
          intro t
          have hqt : 0 < q.eval t := by
            dsimp [q]
            simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C]
            have him2 : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
            nlinarith [sq_nonneg (t - z.re)]
          have hTt : T.eval t = q.eval t * Q.eval t := by
            rw [hQ, eval_mul]
          have hge := hnonneg t
          rw [hTt] at hge
          exact nonneg_of_mul_nonneg_right hge hqt
        obtain ⟨F1, G1, hFG⟩ := ih Q.natDegree hQdeg Q le_rfl hQnonneg
        refine ⟨(X - C z.re) * F1 - C z.im * G1, (X - C z.re) * G1 + C z.im * F1, ?_⟩
        rw [hQ, hFG]
        dsimp [q]
        simp only [C_pow]
        ring

private noncomputable def evenPart (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * k)) * X ^ k

private noncomputable def oddPart (P : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * k + 1)) * X ^ k

private lemma sum_range_two_mul_poly (f : ℕ → ℝ) :
    ∀ m : ℕ, (∑ k ∈ Finset.range (2 * m), f k) =
      ∑ j ∈ Finset.range m, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | m + 1 => by
      have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        sum_range_two_mul_poly f m]
      ring

private lemma eval_even_odd_split (P : Polynomial ℝ) (t : ℝ) :
    P.eval t = (evenPart P).eval (t ^ 2) + t * (oddPart P).eval (t ^ 2) := by
  have hle : P.natDegree + 1 ≤ 2 * (P.natDegree / 2 + 1) := by omega
  have heval : P.eval t = ∑ k ∈ Finset.range (2 * (P.natDegree / 2 + 1)), P.coeff k * t ^ k := by
    rw [eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) hle)]
  rw [heval, sum_range_two_mul_poly, Finset.sum_add_distrib]
  dsimp [evenPart, oddPart]
  rw [eval_finsetSum, eval_finsetSum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [pow_mul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, pow_add, pow_one, pow_mul]
    ring

private lemma eval_sq_avg_even_odd (P : Polynomial ℝ) (t : ℝ) :
    ((P.eval t) ^ 2 + (P.eval (-t)) ^ 2) / 2 =
      ((evenPart P).eval (t ^ 2)) ^ 2 + t ^ 2 * ((oddPart P).eval (t ^ 2)) ^ 2 := by
  have h1 := eval_even_odd_split P t
  have h2 := eval_even_odd_split P (-t)
  rw [neg_sq] at h2
  rw [h1, h2]
  ring

private lemma markov_lukacs : OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro a R hR
  let T : Polynomial ℝ := R.comp (C a + X ^ 2)
  have hT_nonneg : ∀ t : ℝ, 0 ≤ T.eval t := by
    intro t
    dsimp [T]
    rw [eval_comp]
    simp only [eval_add, eval_C, eval_pow, eval_X]
    exact hR (a + t ^ 2) (by nlinarith [sq_nonneg t])
  obtain ⟨F, G, hTFG⟩ := poly_nonneg_sum_two_sq T.natDegree T le_rfl hT_nonneg
  let A1 : Polynomial ℝ := (evenPart F).comp (X - C a)
  let A2 : Polynomial ℝ := (evenPart G).comp (X - C a)
  let B1 : Polynomial ℝ := (oddPart F).comp (X - C a)
  let B2 : Polynomial ℝ := (oddPart G).comp (X - C a)
  let RHS : Polynomial ℝ := A1 ^ 2 + A2 ^ 2 + (X - C a) * (B1 ^ 2 + B2 ^ 2)
  have hagree : ∀ u : ℝ, a ≤ u → R.eval u = RHS.eval u := by
    intro u hu
    have hsub : 0 ≤ u - a := sub_nonneg.mpr hu
    let t : ℝ := Real.sqrt (u - a)
    have ht2 : t ^ 2 = u - a := Real.sq_sqrt hsub
    have hau : a + t ^ 2 = u := by linarith
    have hTeval : T.eval t = R.eval u := by
      dsimp [T]
      rw [eval_comp]
      simp only [eval_add, eval_C, eval_pow, eval_X, hau]
    have hTneg : T.eval (-t) = R.eval u := by
      dsimp [T]
      rw [eval_comp]
      simp only [eval_add, eval_C, eval_pow, eval_X, neg_sq, hau]
    have havg : R.eval u = (T.eval t + T.eval (-t)) / 2 := by linarith
    have hTF : T.eval t = (F.eval t) ^ 2 + (G.eval t) ^ 2 := by
      rw [hTFG]; simp
    have hTFn : T.eval (-t) = (F.eval (-t)) ^ 2 + (G.eval (-t)) ^ 2 := by
      rw [hTFG]; simp
    have hF := eval_sq_avg_even_odd F t
    have hG := eval_sq_avg_even_odd G t
    have hRHS : RHS.eval u =
        ((evenPart F).eval (t ^ 2)) ^ 2 +
        ((evenPart G).eval (t ^ 2)) ^ 2 +
        t ^ 2 * (((oddPart F).eval (t ^ 2)) ^ 2 + ((oddPart G).eval (t ^ 2)) ^ 2) := by
      dsimp [RHS, A1, A2, B1, B2]
      simp only [eval_add, eval_mul, eval_pow, eval_comp, eval_sub, eval_X, eval_C, ht2]
    linarith
  have hpoly : R = RHS := poly_eq_of_eq_on_Ici hagree
  refine ⟨A1, A2, B1, B2, fun u => ?_⟩
  rw [hpoly]
  dsimp [RHS]
  simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C]

end OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 :=
  OMA.P_mo_454107_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.markov_lukacs
