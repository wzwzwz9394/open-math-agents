import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1

open Arxiv.«2607.27197» InnerProductSpace
open scoped BigOperators RealInnerProductSpace Gradient

private abbrev E := EuclideanSpace ℝ (Fin 3)

private noncomputable def axisPt (t : ℝ) : E :=
  WithLp.toLp 2 (fun k : Fin 3 => if k = 0 then t else 0)

private def siteZ (n : ℕ) (j : Fin n) (k : Fin 3) : ℤ :=
  if k = 0 then 2 * (j : ℤ) else 0

private lemma toLp_siteZ (n : ℕ) (j : Fin n) :
    WithLp.toLp 2 (fun k : Fin 3 => (siteZ n j k : ℝ)) = axisPt (2 * (j : ℝ)) := by
  ext k
  by_cases hk : k = 0 <;> simp [siteZ, axisPt, hk]

private lemma axisPt_sub (t s : ℝ) : axisPt t - axisPt s = axisPt (t - s) := by
  ext k
  by_cases hk : k = 0 <;> simp [axisPt, hk]

private lemma axisPt_norm (t : ℝ) : ‖axisPt t‖ = |t| := by
  rw [EuclideanSpace.norm_eq]
  simp [axisPt, Real.sqrt_sq_eq_abs]

private lemma inner_axisPt (t : ℝ) (v : E) : ⟪axisPt t, v⟫ = t * v 0 := by
  rw [PiLp.inner_apply]
  simp [axisPt, mul_comm]

private lemma telescope_inv (n : ℕ) (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Ico 1 n, (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) = 1 - 1 / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    push_cast
    ring

private noncomputable def g (n : ℕ) (t : ℝ) : ℝ :=
  1 / t ^ 2 - ∑ m ∈ Finset.Ico 1 n, 1 / (2 * (m : ℝ) - t) ^ 2

private lemma g_half_pos (n : ℕ) (hn : 4 ≤ n) : 0 < g n (1 / 2) := by
  have hterm : ∀ m ∈ Finset.Ico 1 n,
      1 / (2 * (m : ℝ) - 1 / 2) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
    intro m hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    have hmp : (0 : ℝ) < (m : ℝ) := by linarith
    have hmp1 : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hden_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) := by positivity
    have hsub : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
      field_simp [hmp.ne', hmp1.ne']
      ring
    rw [hsub]
    refine one_div_le_one_div_of_le hden_pos ?_
    nlinarith
  have hsum_le : ∑ m ∈ Finset.Ico 1 n, 1 / (2 * (m : ℝ) - 1 / 2) ^ 2 ≤ 1 - 1 / (n : ℝ) := by
    calc ∑ m ∈ Finset.Ico 1 n, 1 / (2 * (m : ℝ) - 1 / 2) ^ 2
        ≤ ∑ m ∈ Finset.Ico 1 n, (1 / (m : ℝ) - 1 / ((m : ℝ) + 1)) :=
          Finset.sum_le_sum hterm
      _ = 1 - 1 / (n : ℝ) := telescope_inv n (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hinv_pos : (0 : ℝ) < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  dsimp only [g]
  have h4 : (1 : ℝ) / (1 / 2 : ℝ) ^ 2 = 4 := by norm_num
  rw [h4]
  linarith

private lemma g_one_neg (n : ℕ) (hn : 4 ≤ n) : g n 1 < 0 := by
  have hsub : ({1, 2} : Finset ℕ) ⊆ Finset.Ico 1 n := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_Ico]
    omega
  have hnonneg : ∀ m ∈ Finset.Ico 1 n, 0 ≤ 1 / (2 * (m : ℝ) - 1) ^ 2 := by
    intro m _
    positivity
  have hle : ∑ m ∈ ({1, 2} : Finset ℕ), 1 / (2 * (m : ℝ) - 1) ^ 2 ≤
      ∑ m ∈ Finset.Ico 1 n, 1 / (2 * (m : ℝ) - 1) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnonneg m hm)
  have hpair : ∑ m ∈ ({1, 2} : Finset ℕ), 1 / (2 * (m : ℝ) - 1) ^ 2 = 10 / 9 := by
    rw [Finset.sum_pair (by norm_num)]
    norm_num
  dsimp only [g]
  linarith

private lemma continuousOn_g (n : ℕ) : ContinuousOn (g n) (Set.Icc (1 / 2) 1) := by
  unfold g
  refine ContinuousOn.sub ?_ ?_
  · refine continuousOn_const.div (continuousOn_id.pow 2) ?_
    intro t ht
    have : (1 / 2 : ℝ) ≤ t := ht.1
    positivity
  · refine continuousOn_finset_sum _ ?_
    intro m hm
    refine continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) ?_
    intro t ht
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    have ht1 : t ≤ 1 := ht.2
    have hpos : (0 : ℝ) < 2 * (m : ℝ) - t := by linarith
    positivity

private lemma exists_root_g (n : ℕ) (hn : 4 ≤ n) :
    ∃ t : ℝ, 1 / 2 < t ∧ t < 1 ∧ g n t = 0 := by
  have hpos := g_half_pos n hn
  have hneg := g_one_neg n hn
  have h0mem : (0 : ℝ) ∈ Set.Icc (g n 1) (g n (1 / 2)) := ⟨hneg.le, hpos.le⟩
  obtain ⟨t, htmem, hgt⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1) (continuousOn_g n) h0mem
  refine ⟨t, ?_, ?_, hgt⟩
  · exact lt_of_le_of_ne htmem.1 (fun h => by rw [← h] at hgt; linarith)
  · exact lt_of_le_of_ne htmem.2 (fun h => by rw [h] at hgt; linarith)

private lemma sum_erase_zero_eq_Ico {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), f j.val = ∑ m ∈ Finset.Ico 1 n, f m := by
  refine Finset.sum_nbij (fun j => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Ico] at hj ⊢
    exact ⟨Nat.pos_of_ne_zero (fun h => hj (Fin.ext h)), j.isLt⟩
  · intro i _ j _ hij
    exact Fin.ext hij
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_Ico] at hm
    exact ⟨⟨m, hm.2⟩, by simp [Fin.ext_iff]; omega, rfl⟩
  · intro _ _
    rfl

private lemma hasFDerivAt_norm_sub (a x : E) (hxa : x ≠ a) :
    HasFDerivAt (fun y : E => ‖y - a‖) (‖x - a‖⁻¹ • innerSL ℝ (x - a)) x := by
  have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hs : HasFDerivAt (fun y : E => ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  have hsqrt := hs.sqrt (pow_ne_zero 2 hn)
  have hfun : (fun y : E => √(‖y - a‖ ^ 2)) = (fun y : E => ‖y - a‖) := by
    funext y
    exact Real.sqrt_sq (norm_nonneg _)
  have hder : (1 / (2 * √(‖x - a‖ ^ 2))) • (2 • innerSL ℝ (x - a)) =
      ‖x - a‖⁻¹ • innerSL ℝ (x - a) := by
    ext v
    simp only [Real.sqrt_sq (norm_nonneg _), ContinuousLinearMap.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hn]
  rw [hfun, hder] at hsqrt
  exact hsqrt

private lemma charge_hasFDerivAt (a x : E) (hxa : x ≠ a) :
    HasFDerivAt (fun y : E => (1 : ℝ) / dist y a)
      (toDual ℝ E ((-(1 : ℝ) / ‖x - a‖ ^ 3) • (x - a))) x := by
  have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hd := hasFDerivAt_norm_sub a x hxa
  have hi := (hasDerivAt_inv hn).comp_hasFDerivAt x hd
  have hfun : ((fun s : ℝ => s⁻¹) ∘ fun y : E => ‖y - a‖) = (fun y : E => (1 : ℝ) / dist y a) := by
    funext y
    simp [Function.comp, dist_eq_norm, one_div]
  have hder : (-(‖x - a‖ ^ 2)⁻¹) • (‖x - a‖⁻¹ • innerSL ℝ (x - a)) =
      toDual ℝ E ((-(1 : ℝ) / ‖x - a‖ ^ 3) • (x - a)) := by
    ext v
    simp only [toDual_apply_apply, inner_smul_left, ContinuousLinearMap.smul_apply,
      innerSL_apply_apply, smul_eq_mul, conj_trivial]
    field_simp [hn]
  rw [hfun, hder] at hi
  exact hi

private noncomputable def termDF (a x : E) : E →L[ℝ] E :=
  (1 / ‖x - a‖ ^ 3) • ContinuousLinearMap.id ℝ E +
  ((-3 / ‖x - a‖ ^ 5) • innerSL ℝ (x - a)).smulRight (x - a)

private lemma hasFDerivAt_fieldTerm (a x : E) (hxa : x ≠ a) :
    HasFDerivAt (fun y : E => ((1 : ℝ) / ‖y - a‖ ^ 3) • (y - a)) (termDF a x) x := by
  have hn : ‖x - a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxa)
  have hsub : HasFDerivAt (fun y : E => y - a) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const a
  have hd := hasFDerivAt_norm_sub a x hxa
  have hpow3 : HasDerivAt (fun s : ℝ => (s ^ 3)⁻¹) (-3 / ‖x - a‖ ^ 4) ‖x - a‖ := by
    have h1 := (hasDerivAt_pow 3 ‖x - a‖).inv (pow_ne_zero 3 hn)
    have h2 : -((3 : ℕ) * ‖x - a‖ ^ (3 - 1)) / (‖x - a‖ ^ 3) ^ 2 = -3 / ‖x - a‖ ^ 4 := by
      push_cast
      field_simp [hn]
    rw [h2] at h1
    exact h1
  have hcomp := hpow3.comp_hasFDerivAt x hd
  have hfun : ((fun s : ℝ => (s ^ 3)⁻¹) ∘ fun y : E => ‖y - a‖) =
      (fun y : E => (1 : ℝ) / ‖y - a‖ ^ 3) := by
    funext y
    simp [Function.comp, one_div]
  have hder : (-3 / ‖x - a‖ ^ 4) • (‖x - a‖⁻¹ • innerSL ℝ (x - a)) =
      (-3 / ‖x - a‖ ^ 5) • innerSL ℝ (x - a) := by
    ext v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp [hn]
  rw [hfun, hder] at hcomp
  exact hcomp.smul hsub

private lemma termDF_axis_apply (t s : ℝ) (hts : t ≠ s) (v : E) :
    let r := |t - s|
    (termDF (axisPt s) (axisPt t) v) 0 = (-2 / r ^ 3) * v 0 ∧
    (termDF (axisPt s) (axisPt t) v) 1 = (1 / r ^ 3) * v 1 ∧
    (termDF (axisPt s) (axisPt t) v) 2 = (1 / r ^ 3) * v 2 := by
  intro r
  have hr : r ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hts)
  have hsub : axisPt t - axisPt s = axisPt (t - s) := axisPt_sub t s
  have hnorm : ‖axisPt t - axisPt s‖ = r := by rw [hsub, axisPt_norm]
  have hinner : ⟪axisPt t - axisPt s, v⟫ = (t - s) * v 0 := by rw [hsub, inner_axisPt]
  have hsq : (t - s) ^ 2 = r ^ 2 := by simp [r, sq_abs]
  refine ⟨?_, ?_, ?_⟩
  · simp only [termDF, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hnorm, hinner]
    rw [hsub]
    simp only [axisPt, ↓reduceIte]
    have : (1 / r ^ 3) * v 0 + (-3 / r ^ 5) * ((t - s) * v 0) * (t - s) =
        (1 / r ^ 3 - 3 * (t - s) ^ 2 / r ^ 5) * v 0 := by ring
    rw [this, hsq]
    field_simp [hr]
    ring
  · simp only [termDF, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hnorm]
    rw [hsub]
    simp [axisPt]
  · simp only [termDF, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hnorm]
    rw [hsub]
    simp [axisPt]

private lemma nat_le_two_pow_self (m : ℕ) : (m : ℝ) ≤ (2 : ℝ) ^ m := by
  exact_mod_cast (Nat.lt_two_pow_self (n := m)).le

theorem proof_H1 :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  refine ⟨2, ?_⟩
  intro n hn
  have hn_pos : 0 < n := by omega
  let j0 : Fin n := ⟨0, hn_pos⟩
  let q : Fin n → ℤ := fun _ => 1
  let a₀ : Fin n → Fin 3 → ℤ := siteZ n
  obtain ⟨t, ht_half, ht_one, hgt⟩ := exists_root_g n hn
  have ht_pos : 0 < t := by linarith
  let x : E := axisPt t
  let qR : Fin n → ℝ := fun j => (q j : ℝ)
  let aR : Fin n → E := fun j => WithLp.toLp 2 (fun k => (a₀ j k : ℝ))
  have haR_eq : ∀ j : Fin n, aR j = axisPt (2 * (j : ℝ)) := fun j => toLp_siteZ n j
  have hqR_eq : ∀ j : Fin n, qR j = 1 := fun _ => by simp [qR, q]
  have hts_ne : ∀ j : Fin n, t ≠ 2 * (j : ℝ) := by
    intro j
    by_cases hj : j = j0
    · subst hj
      simp only [j0, Nat.cast_zero, mul_zero]
      linarith
    · have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
  have hx_ne : ∀ j : Fin n, x ≠ aR j := by
    intro j h
    have h0 : x 0 = (aR j) 0 := congrArg (fun u : E => u 0) h
    rw [haR_eq j] at h0
    simp only [x, axisPt, ↓reduceIte] at h0
    exact hts_ne j h0
  have hnorm_j : ∀ j : Fin n, ‖x - aR j‖ = |t - 2 * (j : ℝ)| := by
    intro j
    rw [haR_eq j]
    dsimp only [x]
    rw [axisPt_sub, axisPt_norm]
  have hnorm_j0 : ‖x - aR j0‖ = t := by
    rw [hnorm_j j0]
    simp only [j0, Nat.cast_zero, mul_zero, sub_zero, abs_of_pos ht_pos]
  have hnorm_pos_j : ∀ j : Fin n, j ≠ j0 → ‖x - aR j‖ = 2 * (j : ℝ) - t := by
    intro j hj
    rw [hnorm_j j]
    have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    rw [abs_of_neg (by linarith)]
    ring
  have hnorm_ge_t : ∀ j : Fin n, t ≤ ‖x - aR j‖ := by
    intro j
    by_cases hj : j = j0
    · subst hj
      rw [hnorm_j0]
    · rw [hnorm_pos_j j hj]
      have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
      have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
  have hsum_inv_sq : ∑ j ∈ Finset.univ.erase j0, 1 / ‖x - aR j‖ ^ 2 = 1 / t ^ 2 := by
    have h1 : ∑ j ∈ Finset.univ.erase j0, 1 / ‖x - aR j‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase j0, 1 / (2 * (j.val : ℝ) - t) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [hnorm_pos_j j (Finset.mem_erase.mp hj).1]
    rw [h1, sum_erase_zero_eq_Ico hn_pos (fun m => 1 / (2 * (m : ℝ) - t) ^ 2)]
    dsimp only [g] at hgt
    linarith
  have hgrad_zero : ∇ (potential qR aR) x = 0 := by
    have hterm : ∀ j : Fin n,
        HasFDerivAt (fun y : E => qR j / dist y (aR j))
          (toDual ℝ E ((-(1 : ℝ) / ‖x - aR j‖ ^ 3) • (x - aR j))) x := by
      intro j
      simpa [hqR_eq j] using charge_hasFDerivAt (aR j) x (hx_ne j)
    have hsum_fderiv : HasFDerivAt (potential qR aR)
        (toDual ℝ E (∑ j : Fin n, (-(1 : ℝ) / ‖x - aR j‖ ^ 3) • (x - aR j))) x := by
      have h1 : HasFDerivAt (fun y : E => ∑ j : Fin n, qR j / dist y (aR j))
          (∑ j : Fin n, toDual ℝ E ((-(1 : ℝ) / ‖x - aR j‖ ^ 3) • (x - aR j))) x :=
        HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
      have h2 : ∑ j : Fin n, toDual ℝ E ((-(1 : ℝ) / ‖x - aR j‖ ^ 3) • (x - aR j)) =
          toDual ℝ E (∑ j : Fin n, (-(1 : ℝ) / ‖x - aR j‖ ^ 3) • (x - aR j)) :=
        (map_sum (toDual ℝ E) _ _).symm
      rw [h2] at h1
      exact h1
    have hsum : HasGradientAt (potential qR aR)
        (∑ j : Fin n, (-(1 : ℝ) / ‖x - aR j‖ ^ 3) • (x - aR j)) x :=
      hasGradientAt_iff_hasFDerivAt.mpr hsum_fderiv
    rw [hsum.gradient]
    ext k
    simp only [PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply]
    by_cases hk : k = 0
    · subst hk
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
      have h0term : ((-(1 : ℝ) / ‖x - aR j0‖ ^ 3) • (x - aR j0)) 0 = -(1 / t ^ 2) := by
        rw [hnorm_j0, haR_eq j0]
        dsimp only [x]
        rw [axisPt_sub]
        simp only [j0, Nat.cast_zero, mul_zero, sub_zero, PiLp.smul_apply,
          axisPt, ↓reduceIte, smul_eq_mul]
        field_simp [ht_pos.ne']
      have hrest : ∑ j ∈ Finset.univ.erase j0,
          ((-(1 : ℝ) / ‖x - aR j‖ ^ 3) • (x - aR j)) 0 =
          ∑ j ∈ Finset.univ.erase j0, 1 / ‖x - aR j‖ ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hjne : j ≠ j0 := (Finset.mem_erase.mp hj).1
        have hposj : 0 < 2 * (j : ℝ) - t := by
          have hj1 : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hjne (Fin.ext h))
          have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
          linarith
        rw [hnorm_pos_j j hjne, haR_eq j]
        dsimp only [x]
        rw [axisPt_sub]
        simp only [PiLp.smul_apply, axisPt, ↓reduceIte, smul_eq_mul]
        field_simp [hposj.ne']
        ring
      rw [h0term, hrest, hsum_inv_sq]
      ring
    · refine Finset.sum_eq_zero ?_
      intro j _
      rw [haR_eq j]
      dsimp only [x]
      rw [axisPt_sub]
      simp [axisPt, hk]
  have hxeq : x ∈ equilibria qR aR := by
    refine ⟨?_, hgrad_zero⟩
    rintro ⟨j, hj⟩
    exact hx_ne j hj.symm
  refine ⟨q, a₀, x, ?_, ?_, ?_, ?_, ?_, hxeq, ?_⟩
  · intro j
    simp [q]
  · simp [q]
    omega
  · intro i j hij
    have h0 := congrArg (fun f : Fin 3 → ℤ => f 0) hij
    simp only [a₀, siteZ, ↓reduceIte] at h0
    exact Fin.ext (by omega)
  · intro j
    simp only [q, abs_one, Int.cast_one]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  · intro j k
    by_cases hk : k = 0
    · subst hk
      simp only [a₀, siteZ, ↓reduceIte]
      have hnn : (0 : ℝ) ≤ ((2 * (j : ℤ) : ℤ) : ℝ) := by positivity
      rw [abs_of_nonneg hnn]
      have hjlt : ((2 * (j : ℤ) : ℤ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
        have : 2 * j.val ≤ 2 * n := by omega
        exact_mod_cast this
      exact hjlt.trans (nat_le_two_pow_self (2 * n))
    · simp only [a₀, siteZ, hk, ↓reduceIte, abs_zero, Int.cast_zero]
      positivity
  · dsimp only
    intro v j
    let F : E → E := fun y => ∑ i, (qR i / ‖y - aR i‖ ^ 3) • (y - aR i)
    let A : ℝ := ∑ i, |qR i| / ‖x - aR i‖ ^ 2
    have hF_deriv : HasFDerivAt F (∑ i : Fin n, termDF (aR i) x) x := by
      have hterm : ∀ i : Fin n,
          HasFDerivAt (fun y : E => (qR i / ‖y - aR i‖ ^ 3) • (y - aR i))
            (termDF (aR i) x) x := by
        intro i
        simpa [hqR_eq i] using hasFDerivAt_fieldTerm (aR i) x (hx_ne i)
      simpa [F] using HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
    have hfderiv_eq : fderiv ℝ F x = ∑ i : Fin n, termDF (aR i) x := hF_deriv.fderiv
    let S3 : ℝ := ∑ i : Fin n, 1 / ‖x - aR i‖ ^ 3
    have hS3_nonneg : 0 ≤ S3 := Finset.sum_nonneg (fun i _ => by positivity)
    have hS3_ge : 1 / t ^ 3 ≤ S3 := by
      have hmem : j0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ j0
      have hle := Finset.single_le_sum (f := fun i : Fin n => 1 / ‖x - aR i‖ ^ 3)
        (fun i _ => by positivity) hmem
      simpa [S3, hnorm_j0] using hle
    have hA_eq : A = 2 / t ^ 2 := by
      dsimp only [A]
      have h1 : ∑ i : Fin n, |qR i| / ‖x - aR i‖ ^ 2 = ∑ i : Fin n, 1 / ‖x - aR i‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => by simp [hqR_eq i])
      rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0), hnorm_j0, hsum_inv_sq]
      ring
    have hcomp0 : (fderiv ℝ F x v) 0 = -2 * S3 * v 0 := by
      rw [hfderiv_eq, ContinuousLinearMap.sum_apply]
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin n, (termDF (aR i) x v) 0 = (-2 / ‖x - aR i‖ ^ 3) * v 0 := by
        intro i
        rw [hnorm_j i, haR_eq i]
        simpa [x] using (termDF_axis_apply t (2 * (i : ℝ)) (hts_ne i) v).1
      simp_rw [hterm]
      dsimp only [S3]
      rw [← Finset.sum_mul]
      have : ∑ i : Fin n, -2 / ‖x - aR i‖ ^ 3 = -2 * ∑ i : Fin n, 1 / ‖x - aR i‖ ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]
    have hcomp1 : (fderiv ℝ F x v) 1 = S3 * v 1 := by
      rw [hfderiv_eq, ContinuousLinearMap.sum_apply]
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin n, (termDF (aR i) x v) 1 = (1 / ‖x - aR i‖ ^ 3) * v 1 := by
        intro i
        rw [hnorm_j i, haR_eq i]
        simpa [x] using (termDF_axis_apply t (2 * (i : ℝ)) (hts_ne i) v).2.1
      simp_rw [hterm]
      rw [← Finset.sum_mul]
    have hcomp2 : (fderiv ℝ F x v) 2 = S3 * v 2 := by
      rw [hfderiv_eq, ContinuousLinearMap.sum_apply]
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ i : Fin n, (termDF (aR i) x v) 2 = (1 / ‖x - aR i‖ ^ 3) * v 2 := by
        intro i
        rw [hnorm_j i, haR_eq i]
        simpa [x] using (termDF_axis_apply t (2 * (i : ℝ)) (hts_ne i) v).2.2
      simp_rw [hterm]
      rw [← Finset.sum_mul]
    have hDF_norm : S3 * ‖v‖ ≤ ‖fderiv ℝ F x v‖ := by
      have hsq : (S3 * ‖v‖) ^ 2 ≤ ‖fderiv ℝ F x v‖ ^ 2 := by
        rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simp only [Fin.sum_univ_three, hcomp0, hcomp1, hcomp2]
        nlinarith [sq_nonneg (S3 * v 0)]
      have h1 : 0 ≤ S3 * ‖v‖ := mul_nonneg hS3_nonneg (norm_nonneg v)
      have h2 : 0 ≤ ‖fderiv ℝ F x v‖ := norm_nonneg _
      nlinarith
    have htwo_le : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
      have hexp : 1 ≤ 2 * n := by omega
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (2 * n) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
    have h2prod : A * ‖v‖ ≤ 2 * ‖x - aR j‖ * ‖fderiv ℝ F x v‖ := by
      calc A * ‖v‖ = 2 * t * ((1 / t ^ 3) * ‖v‖) := by
            rw [hA_eq]; field_simp [ht_pos.ne']
        _ ≤ 2 * ‖x - aR j‖ * (S3 * ‖v‖) := by
            gcongr
            exact hnorm_ge_t j
        _ ≤ 2 * ‖x - aR j‖ * ‖fderiv ℝ F x v‖ := by
            gcongr
    exact h2prod.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right htwo_le (norm_nonneg _)) (norm_nonneg _))

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1.proof_H1
