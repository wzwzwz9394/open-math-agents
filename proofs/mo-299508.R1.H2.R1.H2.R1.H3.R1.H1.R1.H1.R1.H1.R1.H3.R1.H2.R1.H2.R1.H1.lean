import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @bigdegenenergy

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1
open Finset

private def coefficientSet (N h A R s offset : ℕ) : Set ℕ :=
  {p | h < p ∧ ∃ d t e x : ℕ,
    A ≤ d ∧ d ≤ R ∧ d ^ 2 ≤ h ∧
    0 < t ∧ t ≤ d / s ∧ 0 < e ∧ x ≤ h ∧
    (2 * p - d) * e + t = 4 * d * (N / (p + d) ^ 2 - offset * p ^ 2) ∧
    t * (2 * p + d) = d ^ 2 * e + 4 * x}

private def admissible (N h d t offset p e : ℕ) : Prop :=
  h < p ∧ 0 < e ∧ (2 * p - d) * e + t = 4 * d * (N / (p + d) ^ 2 - offset * p ^ 2) ∧
    ∃ x, x ≤ h ∧ t * (2 * p + d) = d ^ 2 * e + 4 * x

-- At fixed d and t the cofactor gap strictly decreases with p.
private lemma gap_order {N h d t offset p u e f : ℕ} (hd : d ≤ h) (hpu : p < u)
    (hp : admissible N h d t offset p e) (hu : admissible N h d t offset u f) : f < e := by
  obtain ⟨hp, he, heq, _⟩ := hp
  obtain ⟨hu, _, hfq, _⟩ := hu
  have hb : 2 * p - d < 2 * u - d := by omega
  have ha : N / (u + d) ^ 2 ≤ N / (p + d) ^ 2 :=
    Nat.div_le_div_left (Nat.pow_le_pow_left (Nat.add_le_add_right hpu.le d) 2)
      (pow_pos (by omega) 2)
  have hoff := Nat.mul_le_mul_left offset (Nat.pow_le_pow_left hpu.le 2)
  have hmul := Nat.mul_le_mul_left (4 * d) (tsub_le_tsub ha hoff)
  by_contra hn
  have hend : (2 * p - d) * e < (2 * u - d) * f :=
    (Nat.mul_lt_mul_of_pos_right hb he).trans_le (Nat.mul_le_mul_left _ (le_of_not_gt hn))
  omega

private def gapWidth (h d : ℕ) : ℕ := 4 * h / d ^ 2 + 1

private lemma gap_width {N h d t offset p u e f : ℕ} (hd : 0 < d)
    (hpu : p ≤ u) (hp : admissible N h d t offset p e) (hu : admissible N h d t offset u f) :
    e - f < gapWidth h d := by
  obtain ⟨_, _, _, x, hx, heq⟩ := hp
  obtain ⟨_, _, _, y, hy, hfq⟩ := hu
  have hmon : t * (2 * p + d) ≤ t * (2 * u + d) := Nat.mul_le_mul_left t (by omega)
  have hdiff : (e - f) * d ^ 2 ≤ 4 * h := by
    rw [Nat.sub_mul, mul_comm e, mul_comm f]
    omega
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (pow_pos hd 2)).2 hdiff)

private noncomputable def minGap (N h d t offset : ℕ) : ℕ := by
  classical
  exact if hex : ∃ e, ∃ p, admissible N h d t offset p e then Nat.find hex else 0

private lemma minGap_bounds {N h d t offset p e : ℕ} (hd : 0 < d) (hdh : d ≤ h)
    (hp : admissible N h d t offset p e) :
    minGap N h d t offset ≤ e ∧ e - minGap N h d t offset < gapWidth h d := by
  classical
  have hex : ∃ e, ∃ p, admissible N h d t offset p e := ⟨e, p, hp⟩
  rw [minGap, dif_pos hex]
  have hmin : Nat.find hex ≤ e := Nat.find_min' hex ⟨p, hp⟩
  obtain ⟨u, hu⟩ := Nat.find_spec hex
  have hpu : p ≤ u := by
    by_contra h
    have := gap_order hdh (lt_of_not_ge h) hu hp
    omega
  exact ⟨hmin, gap_width hd hpu hp hu⟩

private lemma pack_lt {a b width cap : ℕ} (ha : a < cap) (hb : b < width) :
    width * a + b < cap * width := by
  calc
    _ < width * a + width := Nat.add_lt_add_left hb _
    _ = (a + 1) * width := by ring
    _ ≤ _ := Nat.mul_le_mul_right width ha

private lemma pack_injective {a b c e width : ℕ} (hb : b < width)
    (he : e < width) (heq : width * a + b = width * c + e) :
    a = c ∧ b = e := by
  have hmod := congrArg (fun x : ℕ => x % width) heq
  simp only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt he] at hmod
  have hprod : width * a = width * c := by
    rw [hmod] at heq
    exact Nat.add_right_cancel heq
  exact ⟨(mul_right_inj' (by omega : width ≠ 0)).1 hprod, hmod⟩

private lemma count_coefficients (N h A R s offset : ℕ) (hA : 0 < A) :
    (coefficientSet N h A R s offset).ncard ≤ ∑ d ∈ Finset.Ico A (R + 1), (d / s) * gapWidth h d := by
  classical
  let S := coefficientSet N h A R s offset
  let B := (Finset.Ico A (R + 1)).sigma (fun d => Finset.range ((d / s) * gapWidth h d))
  have hwit (p : S) : ∃ d t e x : ℕ,
      A ≤ d ∧ d ≤ R ∧ d ^ 2 ≤ h ∧
      0 < t ∧ t ≤ d / s ∧ 0 < e ∧ x ≤ h ∧
      (2 * (p : ℕ) - d) * e + t = 4 * d * (N / ((p : ℕ) + d) ^ 2 - offset * (p : ℕ) ^ 2) ∧
      t * (2 * (p : ℕ) + d) = d ^ 2 * e + 4 * x := p.property.2
  choose d t e x hd hdD hd2 ht htT he hx hfirst hsecond using hwit
  have hp (p : S) : admissible N h (d p) (t p) offset p (e p) :=
    ⟨p.property.1, he p, hfirst p, x p, hx p, hsecond p⟩
  have hdh (p : S) : d p ≤ h := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hd2 p)
  have hbounds (p : S) := minGap_bounds (hA.trans_le (hd p)) (hdh p) (hp p)
  let f : S → B := fun p =>
    ⟨⟨d p, gapWidth h (d p) * (t p - 1) + (e p - minGap N h (d p) (t p) offset)⟩, by
      apply Finset.mem_sigma.2
      refine ⟨Finset.mem_Ico.2 ⟨hd p, Nat.lt_succ_of_le (hdD p)⟩, Finset.mem_range.2 ?_⟩
      have htlt : t p - 1 < d p / s := by
        have := ht p
        have := htT p
        omega
      exact pack_lt htlt (hbounds p).2⟩
  have hfinj : Function.Injective f := by
    intro p u hpq
    have hdEq : d p = d u := congrArg (fun b : B => (b : Σ _ : ℕ, ℕ).1) hpq
    have heq := congrArg (fun b : B => (b : Σ _ : ℕ, ℕ).2) hpq
    change gapWidth h (d p) * (t p - 1) + (e p - minGap N h (d p) (t p) offset) =
      gapWidth h (d u) * (t u - 1) + (e u - minGap N h (d u) (t u) offset) at heq
    rw [← hdEq] at heq
    have huwidth := (hbounds u).2
    rw [← hdEq] at huwidth
    obtain ⟨htEq, heEq⟩ := pack_injective (hbounds p).2 huwidth heq
    have htExact : t p = t u := by
      have := ht p
      have := ht u
      omega
    rw [← htExact] at heEq
    have hmp := (hbounds p).1
    have hmu := (hbounds u).1
    rw [← hdEq, ← htExact] at hmu
    have heExact : e p = e u := by omega
    have hup := hp u
    rw [← hdEq, ← htExact] at hup
    apply Subtype.ext
    rcases lt_trichotomy (p : ℕ) (u : ℕ) with hl | hl | hl
    · have := gap_order (hdh p) hl (hp p) hup
      omega
    · exact hl
    · have := gap_order (hdh p) hl hup (hp p)
      omega
  have hcard := Nat.card_le_card_of_injective f hfinj
  change Nat.card S ≤ Nat.card B at hcard
  have hBcard : Nat.card (↥B) = B.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [Nat.card_coe_set_eq, hBcard] at hcard
  simpa only [B, Finset.card_sigma, Finset.card_range] using hcard

private lemma harmonic_bound {A R : ℕ} (hA : 0 < A) (hAR : A ≤ R + 1) :
    ∑ d ∈ Finset.Ico A (R + 1), 1 / (d : ℝ) ≤
      2 * (Real.log ((R + 1 : ℕ) : ℝ) - Real.log (A : ℝ)) := by
  let F : ℕ → ℝ := fun d => Real.log (d : ℝ)
  calc
    _ ≤ ∑ d ∈ Finset.Ico A (R + 1), 2 * (F (d + 1) - F d) := by
      apply Finset.sum_le_sum
      intro d hd
      have hm := (Finset.mem_Ico.mp hd).1
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have hd0 : (0 : ℝ) < d := by linarith
      have hn0 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hn := Real.one_sub_inv_le_log_of_pos (div_pos hn0 hd0)
      rw [Real.log_div hn0.ne' hd0.ne', inv_div] at hn
      have hle : 1 / (d : ℝ) ≤ 2 / ((d : ℝ) + 1) := by
        apply (div_le_div_iff₀ hd0 hn0).2
        linarith
      have heq : 1 - (d : ℝ) / ((d : ℝ) + 1) = 1 / ((d : ℝ) + 1) := by
        field_simp
        ring
      rw [heq] at hn
      dsimp [F]
      push_cast
      exact hle.trans (by simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 2))
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub _ hAR,
        Finset.sum_range_sub F (R + 1), Finset.sum_range_sub F A]
      dsimp [F]
      ring

theorem count_small_real (N h w s offset : ℕ) (hw : 0 < w) :
    ((coefficientSet N h (Nat.sqrt h / w ^ 2 + 1) (Nat.sqrt h) s offset).ncard : ℝ) * s ≤
      (h : ℝ) * (1 + 16 * Real.log (w : ℝ)) := by
  let R := Nat.sqrt h
  let A := R / w ^ 2 + 1
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hA : 0 < A := Nat.succ_pos _
  have hAR : A ≤ R + 1 := Nat.add_le_add_right (Nat.div_le_self _ _) _
  have hApos : (0 : ℝ) < A := by exact_mod_cast hA
  have hRc : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
  have hR2 : (R : ℝ) ^ 2 ≤ h := by exact_mod_cast Nat.sqrt_le' h
  have hratio : ((R + 1 : ℕ) : ℝ) / A ≤ (w : ℝ) ^ 2 := by
    apply (div_le_iff₀ hApos).2
    have hn : R < A * w ^ 2 :=
      (Nat.div_lt_iff_lt_mul (pow_pos hw 2)).1 (Nat.lt_succ_self (R / w ^ 2))
    have hn' : R + 1 ≤ w ^ 2 * A := by simpa only [Nat.mul_comm] using Nat.succ_le_of_lt hn
    exact_mod_cast hn'
  have hlogw : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg hw1
  have hlog :
      Real.log ((R + 1 : ℕ) : ℝ) - Real.log (A : ℝ) ≤ 2 * Real.log (w : ℝ) := by
    rw [← Real.log_div hRc.ne' hApos.ne']
    have hlog2 : Real.log ((w : ℝ) ^ (2 : ℕ)) = 2 * Real.log (w : ℝ) := by
      simp [Real.log_pow]
    rw [← hlog2]
    exact Real.log_le_log (div_pos hRc hApos) hratio
  have hHarm := (harmonic_bound hA hAR).trans (show
    2 * (Real.log ((R + 1 : ℕ) : ℝ) - Real.log (A : ℝ)) ≤ 4 * Real.log (w : ℝ) by linarith)
  have hsumD : ∑ d ∈ Finset.Ico A (R + 1), (d : ℝ) ≤ h := by
    calc
      _ ≤ ∑ _d ∈ Finset.Ico A (R + 1), (R : ℝ) := by
        apply Finset.sum_le_sum
        intro d hd
        exact_mod_cast (show d ≤ R from Nat.le_of_lt_succ (Finset.mem_Ico.mp hd).2)
      _ ≤ (R : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, pow_two]
        have hlen : (↑(R + 1 - A : ℕ) : ℝ) ≤ R := by exact_mod_cast (show R + 1 - A ≤ R by omega)
        exact mul_le_mul_of_nonneg_right hlen (by positivity)
      _ ≤ _ := hR2
  have hcount : ((coefficientSet N h A R s offset).ncard : ℝ) ≤
      ∑ d ∈ Finset.Ico A (R + 1), (↑(d / s * gapWidth h d : ℕ) : ℝ) := by
    exact_mod_cast count_coefficients N h A R s offset hA
  calc
    _ ≤ (∑ d ∈ Finset.Ico A (R + 1), (↑(d / s * gapWidth h d : ℕ) : ℝ)) * s :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ ≤ ∑ d ∈ Finset.Ico A (R + 1), ((d : ℝ) + (4 * (h : ℝ)) * (1 / (d : ℝ))) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro d hd
      have hdpos := hA.trans_le (Finset.mem_Ico.mp hd).1
      have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
      have hds : (↑(d / s : ℕ) : ℝ) * s ≤ d := by
        exact_mod_cast Nat.div_mul_le_self d s
      have hdiv : (↑(4 * h / d ^ 2 : ℕ) : ℝ) ≤ 4 * (h : ℝ) / (d : ℝ) ^ 2 :=
        (le_div_iff₀ (pow_pos hdR 2)).2 (by exact_mod_cast Nat.div_mul_le_self (4 * h) (d ^ 2))
      unfold gapWidth
      push_cast
      calc
        _ = (↑(d / s : ℕ) * (s : ℝ)) * (↑(4 * h / d ^ 2 : ℕ) + 1) := by ring
        _ ≤ (d : ℝ) * (4 * (h : ℝ) / (d : ℝ) ^ 2 + 1) :=
          mul_le_mul hds (add_le_add_left hdiv 1) (by positivity) hdR.le
        _ = _ := by field_simp; ring
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [mul_le_mul_of_nonneg_left hHarm (show 0 ≤ 4 * (h : ℝ) by positivity)]

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_299508_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1.count_small_real
