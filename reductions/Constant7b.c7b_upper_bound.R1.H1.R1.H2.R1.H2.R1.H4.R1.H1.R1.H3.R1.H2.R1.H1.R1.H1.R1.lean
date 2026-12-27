import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib

/-! Separation for the two periods via rational approximation and primitive mixed forms. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1

open Real MeasureTheory Filter
open scoped Topology

private lemma integrableOn_rpow_one_sub {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioo (0 : ℝ) 1) volume := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hint' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ p) volume 0 1 := by
    simpa [sub_zero, sub_self] using (hint.comp_sub_left 1).symm
  have hIoc : IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint'
  exact hIoc.mono_set Set.Ioo_subset_Ioc_self

private lemma integrableOn_lemniscate :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) volume := by
  have hg : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_rpow_one_sub (by norm_num)
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have ht2 : t ^ 2 < 1 := by nlinarith
      have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  refine hg.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ht2 : t ^ 2 < 1 := by nlinarith
  have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
  have h1mt : 0 < 1 - t := by linarith
  have h1mt4 : 0 < 1 - t ^ 4 := by linarith
  have hle : 1 - t ≤ 1 - t ^ 4 := by
    have : t ^ 4 ≤ t := by nlinarith [sq_nonneg t]
    linarith
  have hsqrt_le : Real.sqrt (1 - t) ≤ Real.sqrt (1 - t ^ 4) := Real.sqrt_le_sqrt hle
  have hdiv : 1 / Real.sqrt (1 - t ^ 4) ≤ 1 / Real.sqrt (1 - t) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1mt) hsqrt_le
  have hrpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 : ℝ) / 2) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow,
      ← one_div]
  rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr h1mt4)), ← hrpow]
  exact hdiv

private lemma omega_ge_one :
    (1 : ℝ) ≤ ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) := by
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_const (by simp)
  have hmono :
      (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4) := by
    refine MeasureTheory.setIntegral_mono_on hconst integrableOn_lemniscate measurableSet_Ioo ?_
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have ht2 : t ^ 2 < 1 := by nlinarith
    have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
    have h1mt4 : 0 < 1 - t ^ 4 := by linarith
    have hsq1 : Real.sqrt (1 - t ^ 4) ≤ 1 :=
      Real.sqrt_le_one.mpr (by nlinarith [pow_nonneg ht0.le 4])
    exact (le_div_iff₀ (Real.sqrt_pos.mpr h1mt4)).mpr (by linarith)
  have h1 : (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by simp
  linarith

private lemma omega_le_two :
    (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) ≤ (2 : ℝ) := by
  have hg : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_rpow_one_sub (by norm_num)
  have hmono :
      (∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 : ℝ) / 2) := by
    refine MeasureTheory.setIntegral_mono_on integrableOn_lemniscate hg measurableSet_Ioo ?_
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have ht2 : t ^ 2 < 1 := by nlinarith
    have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
    have h1mt : 0 < 1 - t := by linarith
    have hle : 1 - t ≤ 1 - t ^ 4 := by
      have : t ^ 4 ≤ t := by nlinarith [sq_nonneg t]
      linarith
    have hdiv : 1 / Real.sqrt (1 - t ^ 4) ≤ 1 / Real.sqrt (1 - t) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1mt) (Real.sqrt_le_sqrt hle)
    have hrpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 : ℝ) / 2) := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow,
        ← one_div]
    linarith
  have heval : (∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (-(1 : ℝ) / 2)) = 2 := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 : ℝ) / 2)) (1 : ℝ)
      (a := (0 : ℝ)) (b := 1)
    simp only [sub_zero, sub_self] at hsub
    rw [hsub, integral_rpow (Or.inl (by norm_num : -(1 : ℝ) < -(1 : ℝ) / 2))]
    norm_num
  linarith

private lemma nat_gcd_div_gcd (a b c : ℤ) (ha : a ≠ 0) :
    let g : ℕ := Int.gcd a (Int.gcd b c)
    1 ≤ g ∧
    (g : ℤ) ∣ a ∧ (g : ℤ) ∣ b ∧ (g : ℤ) ∣ c ∧
    Int.gcd (a / (g : ℤ)) (Int.gcd (b / (g : ℤ)) (c / (g : ℤ))) = 1 := by
  intro g
  have hg_pos : 0 < g := by
    dsimp [g]
    exact Nat.pos_of_ne_zero fun h0 => ha (Int.gcd_eq_zero_iff.mp h0).1
  have hg_dvd_a : (g : ℤ) ∣ a := Int.gcd_dvd_left a (Int.gcd b c)
  have hg_dvd_bc : g ∣ Int.gcd b c := by
    have h := Int.gcd_dvd_right a (Int.gcd b c)
    exact Int.natCast_dvd_natCast.mp h
  have hg_dvd_b : (g : ℤ) ∣ b :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hg_dvd_bc) (Int.gcd_dvd_left b c)
  have hg_dvd_c : (g : ℤ) ∣ c :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hg_dvd_bc) (Int.gcd_dvd_right b c)
  refine ⟨hg_pos, hg_dvd_a, hg_dvd_b, hg_dvd_c, ?_⟩
  rw [Int.gcd_ediv hg_dvd_b hg_dvd_c, Int.natAbs_natCast, Int.natCast_ediv]
  exact Int.gcd_ediv_gcd_ediv_gcd hg_pos

private lemma natAbs_ediv_le (x : ℤ) (g : ℕ) (hg : 1 ≤ g) (hdvd : (g : ℤ) ∣ x) :
    (x / (g : ℤ)).natAbs ≤ x.natAbs := by
  have hx : (g : ℤ) * (x / (g : ℤ)) = x := Int.mul_ediv_cancel' hdvd
  have habs : g * (x / (g : ℤ)).natAbs = x.natAbs := by
    have := congrArg Int.natAbs hx
    simpa [Int.natAbs_mul] using this
  calc (x / (g : ℤ)).natAbs = 1 * (x / (g : ℤ)).natAbs := (one_mul _).symm
    _ ≤ g * (x / (g : ℤ)).natAbs := Nat.mul_le_mul_right _ hg
    _ = x.natAbs := habs

private lemma abs_int (a : ℤ) : |(a : ℝ)| = (a.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma decay_mono {k x y : ℝ} (hk : 0 ≤ k) (hx : 0 < x) (hxy : x ≤ y) :
    Real.exp (-(k * Real.log y)) ≤ Real.exp (-(k * Real.log x)) := by
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.log_le_log hx hxy) hk)

private lemma threshold {k C : ℝ} (hk : k < (89 * (10 : ℝ) ^ 8)) (hC : 0 < C) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ B : ℕ, N ≤ B →
      16 / Real.exp ((89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) <
        C * Real.exp (-(k * Real.log (16 * (B : ℝ)))) := by
  have hdiff : 0 < (89 * (10 : ℝ) ^ 8) - k := sub_pos.mpr hk
  let u := (Real.log 16 - Real.log C + k * Real.log 16) / ((89 * (10 : ℝ) ^ 8) - k)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 : ℝ) (Real.exp u))
  have hN1 : (1 : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hN
  refine ⟨N, by exact_mod_cast hN1.le, ?_⟩
  intro B hB
  have hNB : (N : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hBpos : 0 < (B : ℝ) := by linarith
  have heB : Real.exp u < (B : ℝ) := ((le_max_right _ _).trans_lt hN).trans_le hNB
  have hu : u < Real.log (B : ℝ) := (Real.exp_lt_exp.mp (by rwa [Real.exp_log hBpos]))
  have hmul := (div_lt_iff₀ hdiff).mp hu
  conv_lhs => rw [show (16 : ℝ) = Real.exp (Real.log 16) by exact (Real.exp_log (by norm_num)).symm,
    ← Real.exp_sub]
  rw [← Real.exp_log hC, ← Real.exp_add, Real.exp_lt_exp,
    Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hBpos.ne']
  linarith only [hmul]

private lemma rational_gap {x k : ℝ} (hx : Irrational x)
    (h : ¬ LiouvilleWith k x) :
    ∃ C : ℝ, 0 < C ∧ ∀ q p : ℤ, q ≠ 0 →
      C * Real.exp (-(k * Real.log |(q : ℝ)|)) ≤ |(q : ℝ) * x - (p : ℝ)| := by
  have hlarge : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      1 / (q : ℝ) ^ k ≤ |x - (p : ℝ) / (q : ℝ)| := by
    have hfreq : ¬ (∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
        x ≠ (p : ℝ) / (q : ℝ) ∧
          |x - (p : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ k) :=
      fun hf => h ⟨1, hf⟩
    rw [Filter.not_frequently] at hfreq
    filter_upwards [hfreq] with q hq p
    apply le_of_not_gt
    intro herr
    apply hq
    refine ⟨p, ?_, herr⟩
    intro heq
    apply hx
    refine ⟨(p : ℚ) / (q : ℚ), ?_⟩
    simpa using heq.symm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hlarge
  let m : ℕ := max N 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let C := Real.exp (-(k * Real.log (m : ℝ)))
  have hnaturals : ∀ q : ℕ, ∀ p : ℤ, 0 < q →
      C * Real.exp (-(k * Real.log (q : ℝ))) ≤ |(q : ℝ) * x - (p : ℝ)| := by
    intro q p hq
    have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
    have hmN : N ≤ m := le_max_left N 1
    have hmq : N ≤ m * q := hmN.trans
      (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (Nat.succ_le_of_lt hq))
    have hp := hN (m * q) hmq ((m : ℤ) * p)
    push_cast at hp
    have hquot : (m : ℝ) * (p : ℝ) / ((m : ℝ) * (q : ℝ)) = (p : ℝ) / (q : ℝ) := by
      field_simp [hmpos.ne', hqpos.ne']
    rw [hquot, Real.rpow_def_of_pos (mul_pos hmpos hqpos), Real.log_mul hmpos.ne' hqpos.ne',
      one_div, ← Real.exp_neg,
      show -((Real.log (m : ℝ) + Real.log (q : ℝ)) * k) =
        -(k * Real.log (m : ℝ)) + -(k * Real.log (q : ℝ)) by ring,
      Real.exp_add] at hp
    change C * Real.exp (-(k * Real.log (q : ℝ))) ≤ _ at hp
    exact hp.trans (by
      rw [show x - (p : ℝ) / (q : ℝ) = ((q : ℝ) * x - (p : ℝ)) / (q : ℝ) by
        field_simp
        <;> ring,
        abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos]
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      exact le_mul_of_one_le_right (abs_nonneg _) hq1)
  refine ⟨C, Real.exp_pos _, ?_⟩
  intro q p hq
  have hqpos : 0 < q.natAbs := Int.natAbs_pos.mpr hq
  rw [abs_int]
  rcases lt_or_gt_of_ne hq with hn | hp
  · have he : (q : ℝ) = -(q.natAbs : ℝ) := by
      have hqr : (q : ℝ) < 0 := by exact_mod_cast hn
      linarith [show |(q : ℝ)| = (q.natAbs : ℝ) from abs_int q,
        abs_of_neg hqr]
    have hg := hnaturals q.natAbs (-p) hqpos
    push_cast at hg
    rw [he, show -(q.natAbs : ℝ) * x - (p : ℝ) =
      -((q.natAbs : ℝ) * x - -(p : ℝ)) by ring, abs_neg]
    exact hg
  · have he : (q : ℝ) = (q.natAbs : ℝ) := by
      rw [← abs_int, abs_of_pos (by exact_mod_cast hp)]
    rw [he]
    exact hnaturals _ _ hqpos

private lemma primitive_gap (ω : ℝ) (hω1 : 1 ≤ ω) (hω2 : ω ≤ 2)
    {k C : ℝ} (hk : 0 ≤ k) (hC : 0 < C)
    (h : let form := fun (a b c : ℤ) => (a : ℝ) * Real.pi + (b : ℝ) * ω - (c : ℝ)
      ∀ a b c : ℤ, 0 < a → b ≠ 0 → c ≠ 0 → Int.gcd a (Int.gcd b c) = 1 →
      |form a b c| < 1 / 2 → c.natAbs ≤ 6 * max a.natAbs b.natAbs →
      C * Real.exp (-(k * Real.log (max (a.natAbs : ℝ) (b.natAbs : ℝ)))) ≤ |form a b c|)
    (B : ℕ) (a b c : ℤ) (ha : 0 < a) (hb : b ≠ 0) (hc : c ≠ 0)
    (haB : |(a : ℝ)| ≤ 16 * (B : ℝ)) (hbB : |(b : ℝ)| ≤ 16 * (B : ℝ))
    : let form := fun (a b c : ℤ) => (a : ℝ) * Real.pi + (b : ℝ) * ω - (c : ℝ)
      |form a b c| < 1 / 2 → C * Real.exp (-(k * Real.log (16 * (B : ℝ)))) ≤ |form a b c| := by
  intro form hclose
  set g : ℕ := Int.gcd a (Int.gcd b c)
  obtain ⟨hg, hga, hgb, hgc, hprim⟩ := nat_gcd_div_gcd a b c (ne_of_gt ha)
  set u : ℤ := a / (g : ℤ)
  set v : ℤ := b / (g : ℤ)
  set w : ℤ := c / (g : ℤ)
  have heu : (g : ℤ) * u = a := Int.mul_ediv_cancel' hga
  have hev : (g : ℤ) * v = b := Int.mul_ediv_cancel' hgb
  have hew : (g : ℤ) * w = c := Int.mul_ediv_cancel' hgc
  have hgZ : (0 : ℤ) < (g : ℤ) := by exact_mod_cast (by omega : 0 < g)
  have hu : 0 < u := by
    by_contra! hu
    exact (not_le_of_gt ha) (heu ▸ mul_nonpos_of_nonneg_of_nonpos hgZ.le hu)
  have hv : v ≠ 0 := by intro hv; exact hb (by simpa [hv] using hev.symm)
  have hw : w ≠ 0 := by intro hw; exact hc (by simpa [hw] using hew.symm)
  have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hform : form a b c = (g : ℝ) * form u v w := by
    unfold form
    rw [← heu, ← hev, ← hew]
    push_cast
    ring
  have hle : |form u v w| ≤ |form a b c| := by
    rw [hform, abs_mul, abs_of_pos (by linarith : 0 < (g : ℝ))]
    exact le_mul_of_one_le_left (abs_nonneg _) hg1
  have hsmall := hle.trans_lt hclose
  let A := max (u.natAbs : ℝ) (v.natAbs : ℝ)
  have huA : |(u : ℝ)| ≤ A := by rw [abs_int]; exact le_max_left _ _
  have hvA : |(v : ℝ)| ≤ A := by rw [abs_int]; exact le_max_right _ _
  have hA1 : 1 ≤ A := by
    have h₁ : (1 : ℝ) ≤ (u.natAbs : ℝ) := by
      exact_mod_cast (Int.natAbs_pos.mpr (ne_of_gt hu))
    exact h₁.trans (le_max_left _ _)
  have hω0 : 0 ≤ ω := by linarith
  have hpiPart : |(u : ℝ) * Real.pi| ≤ (7 / 2 : ℝ) * A := by
    rw [abs_mul, abs_of_pos Real.pi_pos, mul_comm]
    exact mul_le_mul (by linarith [Real.pi_lt_d2]) huA (abs_nonneg _) (by norm_num)
  have hωPart : |(v : ℝ) * ω| ≤ 2 * A := by
    rw [abs_mul, abs_of_nonneg hω0, mul_comm]
    exact mul_le_mul hω2 hvA (abs_nonneg _) (by norm_num)
  have hwPart : |(w : ℝ)| ≤ |(u : ℝ) * Real.pi + (v : ℝ) * ω| + |form u v w| := by
    conv_lhs => rw [show (w : ℝ) =
      ((u : ℝ) * Real.pi + (v : ℝ) * ω) - form u v w by unfold form; ring]
    exact abs_sub _ _
  have hwA : w.natAbs ≤ 6 * max u.natAbs v.natAbs := by
    have hreal : (w.natAbs : ℝ) ≤ 6 * A := by
      rw [← abs_int]
      linarith only [hA1, hpiPart, hωPart, hwPart, hsmall,
        abs_add_le ((u : ℝ) * Real.pi) ((v : ℝ) * ω)]
    dsimp [A] at hreal
    rw [← Nat.cast_max] at hreal
    exact_mod_cast hreal
  have hAB : A ≤ 16 * (B : ℝ) := by
    refine max_le ?_ ?_
    · have h₁ : (u.natAbs : ℝ) ≤ (a.natAbs : ℝ) := by
        exact_mod_cast (natAbs_ediv_le a g hg hga)
      exact h₁.trans (by simpa only [abs_int] using haB)
    · have h₁ : (v.natAbs : ℝ) ≤ (b.natAbs : ℝ) := by
        exact_mod_cast (natAbs_ediv_le b g hg hgb)
      exact h₁.trans (by simpa only [abs_int] using hbB)
  calc
    C * Real.exp (-(k * Real.log (16 * (B : ℝ)))) ≤ C * Real.exp (-(k * Real.log A)) :=
      mul_le_mul_of_nonneg_left (decay_mono hk (by linarith) hAB) hC.le
    _ ≤ |form u v w| := h u v w hu hv hw hprim hsmall hwA
    _ ≤ |form a b c| := hle

def H1 : Prop := ¬ LiouvilleWith (8 * (10 : ℝ) ^ 9) Real.pi

def H2 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  Irrational ω ∧ ¬ LiouvilleWith (8 * (10 : ℝ) ^ 9) ω

def H3 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  Irrational (Real.pi / ω) ∧
    ¬ LiouvilleWith (8 * (10 : ℝ) ^ 9) (Real.pi / ω)

-- A power bound on primitive forms with three nonzero coefficients and small absolute value.
def H4 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  let form := fun (a b c : ℤ) => (a : ℝ) * Real.pi + (b : ℝ) * ω - (c : ℝ)
  ∃ k : ℝ, 0 ≤ k ∧ k < (89 * (10 : ℝ) ^ 8) ∧ ∃ C : ℝ, 0 < C ∧
    ∀ a b c : ℤ, 0 < a → b ≠ 0 → c ≠ 0 → Int.gcd a (Int.gcd b c) = 1 →
      |form a b c| < 1 / 2 →
      c.natAbs ≤ 6 * max a.natAbs b.natAbs →
      C * Real.exp (-(k * Real.log (max (a.natAbs : ℝ) (b.natAbs : ℝ)))) ≤ |form a b c|

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  rintro hπ ⟨hωI, hω⟩ ⟨hrI, hr⟩ ⟨k, hk₀, hk, C, hC, hmixed⟩
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  let form := fun (a b c : ℤ) => (a : ℝ) * Real.pi + (b : ℝ) * ω - (c : ℝ)
  have hω1 : 1 ≤ ω := omega_ge_one
  have hω2 : ω ≤ 2 := omega_le_two
  obtain ⟨Cπ, hCπ, hπgap⟩ := rational_gap irrational_pi hπ
  obtain ⟨Cω, hCω, hωgap⟩ := rational_gap hωI hω
  obtain ⟨Cr, hCr, hrgap⟩ := rational_gap hrI hr
  have hP₀ : 0 ≤ (8 * (10 : ℝ) ^ 9) := by norm_num
  have hP : (8 * (10 : ℝ) ^ 9) < (89 * (10 : ℝ) ^ 8) := by norm_num
  let D := min Cπ (min Cω Cr)
  have hD : 0 < D := lt_min hCπ (lt_min hCω hCr)
  obtain ⟨N₁, _, h₁⟩ := threshold hP hD
  obtain ⟨N₂, _, h₂⟩ := threshold hk hC
  obtain ⟨N₃, _, h₃⟩ := threshold (by norm_num : 0 < (89 * (10 : ℝ) ^ 8))
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro B hB a b c hab haB hbB
  change 16 / Real.exp ((89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) < |form a b c|
  have hB₁ : N₁ ≤ B := (le_max_left _ _).trans hB
  have hB₂₃ : max N₂ N₃ ≤ B := (le_max_right _ _).trans hB
  have hB₂ : N₂ ≤ B := (le_max_left _ _).trans hB₂₃
  have hB₃ : N₃ ≤ B := (le_max_right _ _).trans hB₂₃
  by_cases hclose : |form a b c| < 1 / 2
  swap
  · have h := h₃ B hB₃
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at h
    exact h.trans_le (le_of_not_gt hclose)
  have step (q : ℤ) {E : ℝ} (hq : q ≠ 0) (hqB : |(q : ℝ)| ≤ 16 * (B : ℝ))
      (hDE : D ≤ E) (hgap : E * Real.exp (-((8 * (10 : ℝ) ^ 9) * Real.log |(q : ℝ)|)) ≤ |form a b c|) :
      16 / Real.exp ((89 * (10 : ℝ) ^ 8) * Real.log (B : ℝ)) < |form a b c| := by
    have hqpos : 0 < |(q : ℝ)| := abs_pos.mpr (by exact_mod_cast hq)
    exact (h₁ B hB₁).trans_le (le_trans
      (mul_le_mul hDE (decay_mono hP₀ hqpos hqB) (Real.exp_pos _).le (hD.le.trans hDE)) hgap)
  by_cases ha : a = 0
  · have hb := hab.resolve_left (fun h => h ha)
    exact step b hb hbB (le_trans (min_le_right _ _) (min_le_left _ _))
      (by simpa only [form, ha, Int.cast_zero, zero_mul, zero_add] using hωgap b c hb)
  by_cases hb : b = 0
  · exact step a ha haB (min_le_left _ _)
      (by simpa only [form, hb, Int.cast_zero, zero_mul, add_zero] using hπgap a c ha)
  by_cases hc : c = 0
  · have hωpos : 0 < ω := by linarith
    have hh := hrgap a (-b) ha
    have he : form a b c = ω * ((a : ℝ) * (Real.pi / ω) - ((-b : ℤ) : ℝ)) := by
      unfold form
      rw [hc]
      push_cast
      field_simp [hωpos.ne']
      ring
    apply step a ha haB (le_trans (min_le_right _ _) (min_le_right _ _))
    rw [he, abs_mul, abs_of_pos hωpos]
    exact hh.trans (le_mul_of_one_le_left (abs_nonneg _) hω1)
  apply (h₂ B hB₂).trans_le
  rcases lt_or_gt_of_ne ha with han | hap
  · have hneg : form (-a) (-b) (-c) = -form a b c := by unfold form; push_cast; ring
    have hn : |form (-a) (-b) (-c)| = |form a b c| := by rw [hneg, abs_neg]
    rw [← hn]
    exact primitive_gap ω hω1 hω2 hk₀ hC hmixed B (-a) (-b) (-c) (by omega) (by omega) (by omega)
      (by simpa using haB) (by simpa using hbB) (hn.symm ▸ hclose)
  · exact primitive_gap ω hω1 hω2 hk₀ hC hmixed B a b c hap hb hc haB hbB hclose

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
