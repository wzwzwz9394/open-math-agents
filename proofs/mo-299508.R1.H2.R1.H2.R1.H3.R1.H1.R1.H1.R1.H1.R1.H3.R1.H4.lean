import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4

open Filter
open scoped Topology

private def coefficientSet (N h w : ℕ) : Set ℕ :=
  {p | h < p ∧ p ≤ N ∧ ∃ d t e x : ℕ,
    Nat.sqrt (h / w ^ 2 / w ^ 2) < d ∧ d ≤ Nat.sqrt h ∧
    0 < t ∧ t ≤ Nat.sqrt h / w ^ 6 + 1 ∧ 0 < e ∧ x ≤ h ∧
    (2 * p - d) * e + t = 4 * d * (N / (p + d) ^ 2) ∧
    t * (2 * p + d) = d ^ 2 * e + 4 * x}

private def admissible (N h d t p e : ℕ) : Prop :=
  h < p ∧ 0 < e ∧ (2 * p - d) * e + t = 4 * d * (N / (p + d) ^ 2) ∧
    ∃ x, x ≤ h ∧ t * (2 * p + d) = d ^ 2 * e + 4 * x

private lemma gap_order {N h d t p u e f : ℕ} (hd : d ≤ h) (hpu : p < u)
    (hp : admissible N h d t p e) (hu : admissible N h d t u f) : f < e := by
  obtain ⟨hp, he, heq, _⟩ := hp
  obtain ⟨hu, _, hfq, _⟩ := hu
  have hb : 2 * p - d < 2 * u - d := by omega
  have ha : N / (u + d) ^ 2 ≤ N / (p + d) ^ 2 :=
    Nat.div_le_div_left (Nat.pow_le_pow_left (Nat.add_le_add_right hpu.le d) 2)
      (pow_pos (by omega) 2)
  have hmul := Nat.mul_le_mul_left (4 * d) ha
  by_contra hn
  have hend : (2 * p - d) * e < (2 * u - d) * f :=
    (Nat.mul_lt_mul_of_pos_right hb he).trans_le (Nat.mul_le_mul_left _ (le_of_not_gt hn))
  omega

private lemma gap_width {N h w d t p u e f : ℕ} (hd : h < d ^ 2 * w ^ 4)
    (hpu : p ≤ u) (hp : admissible N h d t p e) (hu : admissible N h d t u f) :
    e ≤ f + 4 * w ^ 4 := by
  obtain ⟨_, _, _, x, hx, heq⟩ := hp
  obtain ⟨_, _, _, y, hy, hfq⟩ := hu
  have hmon : t * (2 * p + d) ≤ t * (2 * u + d) := Nat.mul_le_mul_left t (by omega)
  have hbound := Nat.mul_lt_mul_of_pos_left hd (show 0 < (4 : ℕ) by decide)
  have hring : d ^ 2 * (4 * w ^ 4) = 4 * (d ^ 2 * w ^ 4) := by ring
  have hxy := Nat.mul_le_mul_left 4 hy
  by_contra hn
  have hadd := Nat.mul_le_mul_left (d ^ 2) (show f + 4 * w ^ 4 ≤ e by omega)
  rw [Nat.mul_add, hring] at hadd
  omega

private noncomputable def minGap (N h d t : ℕ) : ℕ := by
  classical
  exact if hex : ∃ e, ∃ p, admissible N h d t p e then Nat.find hex else 0

private lemma minGap_bounds {N h w d t p e : ℕ} (hd : d ≤ h)
    (hprod : h < d ^ 2 * w ^ 4) (hp : admissible N h d t p e) :
    minGap N h d t ≤ e ∧ e ≤ minGap N h d t + 4 * w ^ 4 := by
  classical
  have hex : ∃ e, ∃ p, admissible N h d t p e := ⟨e, p, hp⟩
  rw [minGap, dif_pos hex]
  have hmin : Nat.find hex ≤ e := Nat.find_min' hex ⟨p, hp⟩
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  have hpu : p ≤ u := by
    by_contra h
    have := gap_order hd (lt_of_not_ge h) hu hp
    omega
  exact ⟨hmin, gap_width hprod hpu hp hu⟩

private lemma count_coefficients (N h w : ℕ) (hw : 0 < w) :
    (coefficientSet N h w).ncard ≤
      Nat.sqrt h * (Nat.sqrt h / w ^ 6 + 1) * (4 * w ^ 4 + 1) := by
  classical
  let S := coefficientSet N h w
  let R := Nat.sqrt h
  let T := R / w ^ 6 + 1
  let B := (Finset.Icc 1 R).product ((Finset.Icc 1 T).product (Finset.range (4 * w ^ 4 + 1)))
  have hwit (p : S) : ∃ d t e x : ℕ,
      Nat.sqrt (h / w ^ 2 / w ^ 2) < d ∧ d ≤ R ∧ 0 < t ∧ t ≤ T ∧ 0 < e ∧ x ≤ h ∧
      (2 * (p : ℕ) - d) * e + t = 4 * d * (N / ((p : ℕ) + d) ^ 2) ∧
      t * (2 * (p : ℕ) + d) = d ^ 2 * e + 4 * x :=
    p.property.2.2
  choose d t e x hd hdR ht htT he hx hfirst hsecond using hwit
  have hp (p : S) : admissible N h (d p) (t p) p (e p) :=
    ⟨p.property.1, he p, hfirst p, x p, hx p, hsecond p⟩
  have hdh (p : S) : d p ≤ h := (hdR p).trans (Nat.sqrt_le_self h)
  have hprod (p : S) : h < (d p) ^ 2 * w ^ 4 := by
    have hv : 0 < w ^ 2 := pow_pos hw 2
    have hfirst := (Nat.div_lt_iff_lt_mul hv).1 (Nat.sqrt_lt'.1 (hd p))
    have hsecond := (Nat.div_lt_iff_lt_mul hv).1 hfirst
    convert hsecond using 1 <;> ring
  have hbounds (p : S) := minGap_bounds (hdh p) (hprod p) (hp p)
  let f : S → B := fun p => ⟨(d p, t p, e p - minGap N h (d p) (t p)), by
    apply Finset.mem_product.2
    refine ⟨Finset.mem_Icc.2 ⟨by have := hd p; omega, hdR p⟩, ?_⟩
    apply Finset.mem_product.2
    refine ⟨Finset.mem_Icc.2 ⟨ht p, htT p⟩, Finset.mem_range.2 ?_⟩
    change e p - minGap N h (d p) (t p) < 4 * w ^ 4 + 1
    have := (hbounds p).2
    omega⟩
  have hfinj : Function.Injective f := by
    intro p u hpq
    have eq := congrArg Subtype.val hpq
    change (d p, t p, e p - minGap N h (d p) (t p)) =
      (d u, t u, e u - minGap N h (d u) (t u)) at eq
    have hde : d p = d u := congrArg Prod.fst eq
    have hte : t p = t u := congrArg (fun a : ℕ × ℕ × ℕ => a.2.1) eq
    have hre : e p - minGap N h (d p) (t p) = e u - minGap N h (d u) (t u) :=
      congrArg (fun a : ℕ × ℕ × ℕ => a.2.2) eq
    rw [← hde, ← hte] at hre
    have hmin1 := (hbounds p).1
    have hmin2 := (hbounds u).1
    rw [← hde, ← hte] at hmin2
    have hee : e p = e u := by omega
    have hpu := hp p
    have hup := hp u
    rw [← hde, ← hte] at hup
    apply Subtype.ext
    rcases lt_trichotomy (p : ℕ) (u : ℕ) with h | h | h
    · have := gap_order (hdh p) h hpu hup
      omega
    · exact h
    · have := gap_order (hdh p) h hup hpu
      omega
  have hcard := Nat.card_le_card_of_injective f hfinj
  change Nat.card S ≤ Nat.card B at hcard
  have hBcard : Nat.card (↥B) = B.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_coe_set_eq, hBcard] at hcard
  simpa [S, B, T, R, Finset.card_product, Nat.card_Icc, Nat.mul_assoc] using hcard

private noncomputable def scale (k m : ℕ) : ℝ := (m : ℝ) ^ ((1 : ℝ) / (k : ℝ))
private noncomputable def height (k m : ℕ) : ℕ := ⌊scale k m⌋₊
private noncomputable def modulus (m : ℕ) : ℕ := max 1 ⌊Real.log (m : ℝ)⌋₊

private lemma tendsto_far (k : ℕ) (hk : 0 < k) :
    Tendsto (fun m : ℕ => ((coefficientSet (m + height k m) (height k m) (modulus m)).ncard : ℝ) /
      scale k m) atTop (𝓝 0) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hfloor := tendsto_nat_floor_atTop.comp hlog
  have hmod : Tendsto modulus atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) hfloor
  have hwtop : Tendsto (fun m : ℕ => (modulus m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmod
  have hw2top : Tendsto (fun m : ℕ => (modulus m : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hwtop
  have hinv : Tendsto (fun m : ℕ => (5 : ℝ) / (modulus m : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hw2top
  have hroot (m : ℕ) : Real.sqrt (scale k m) = (m : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) := by
    unfold scale
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  have hpow : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ (4 : ℕ) /
      Real.sqrt (scale k m)) atTop (𝓝 0) := by
    simp only [hroot]
    have h := (isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ)
      (one_div_pos.mpr (by positivity : 0 < 2 * (k : ℝ)))).tendsto_div_nhds_zero
    simpa only [Function.comp_def, Real.rpow_natCast] using h.comp tendsto_natCast_atTop_atTop
  have hlim := hinv.add ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (5 : ℝ)) atTop (𝓝 5)).mul hpow)
  simp only [mul_zero, add_zero] at hlim
  refine squeeze_zero' (Filter.Eventually.of_forall fun m =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlog.eventually_ge_atTop 1] with m hm hl
  let h := height k m
  let w := modulus m
  let M := scale k m
  let R := Real.sqrt M
  have hM : 0 < M := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
  have hR : 0 < R := Real.sqrt_pos.2 hM
  have hR2 : R ^ 2 = M := Real.sq_sqrt hM.le
  have hw : 1 ≤ w := le_max_left _ _
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < w := zero_lt_one.trans_le hw1
  have hwL : (w : ℝ) ≤ Real.log (m : ℝ) := by
    change ((max 1 ⌊Real.log (m : ℝ)⌋₊ : ℕ) : ℝ) ≤ Real.log (m : ℝ)
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le hl (Nat.floor_le (by linarith))
  have hnat := count_coefficients (m + h) h w (by omega)
  have hsqrt : (Nat.sqrt h : ℝ) ≤ R := by
    have hc : (Nat.sqrt h : ℝ) ^ 2 ≤ (h : ℝ) := by
      exact_mod_cast Nat.sqrt_le' h
    exact (Real.le_sqrt (by positivity) hM.le).2 (hc.trans (Nat.floor_le hM.le))
  have hdiv : (↑(Nat.sqrt h / w ^ 6) : ℝ) ≤ R / (w : ℝ) ^ 6 := by
    apply (le_div_iff₀ (pow_pos hw0 6)).2
    have hh : (↑(Nat.sqrt h / w ^ 6) : ℝ) * (w : ℝ) ^ 6 ≤ (Nat.sqrt h : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (Nat.sqrt h) (w ^ 6)
    exact hh.trans hsqrt
  have hfactor : 4 * (w : ℝ) ^ 4 + 1 ≤ 5 * (w : ℝ) ^ 4 := by
    have := one_le_pow₀ hw1 (n := 4)
    linarith
  have hcomp : ((coefficientSet (m + h) h w).ncard : ℝ) ≤
      R * (R / (w : ℝ) ^ 6 + 1) * (5 * (w : ℝ) ^ 4) := by
    have hn : ((coefficientSet (m + h) h w).ncard : ℝ) ≤
        (Nat.sqrt h : ℝ) * (↑(Nat.sqrt h / w ^ 6) + 1) * (4 * (w : ℝ) ^ 4 + 1) := by
      exact_mod_cast hnat
    exact hn.trans (mul_le_mul
      (mul_le_mul hsqrt (add_le_add_left hdiv 1) (by positivity) hR.le)
      hfactor (by positivity) (by positivity))
  change ((coefficientSet (m + h) h w).ncard : ℝ) / M ≤
    5 / (w : ℝ) ^ 2 + 5 * (Real.log (m : ℝ) ^ (4 : ℕ) / R)
  calc
    _ ≤ R * (R / (w : ℝ) ^ 6 + 1) * (5 * (w : ℝ) ^ 4) / M :=
      div_le_div_of_nonneg_right hcomp hM.le
    _ = 5 / (w : ℝ) ^ 2 + 5 * ((w : ℝ) ^ 4 / R) := by
      rw [← hR2]
      field_simp [hw0.ne', hR.ne']
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0.le hwL 4) hR.le) (by norm_num : (0 : ℝ) ≤ 5)) _

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
  intro k hk
  exact OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4.tendsto_far k (by omega)

