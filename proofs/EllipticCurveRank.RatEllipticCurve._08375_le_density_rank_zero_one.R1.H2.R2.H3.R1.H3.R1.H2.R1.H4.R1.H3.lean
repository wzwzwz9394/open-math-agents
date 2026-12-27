import OMAReductions.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1_H3

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve
open Filter MeasureTheory Set
open scoped Topology BigOperators

private noncomputable def k : ℝ := (4 / 27 : ℝ) ^ (1 / 2 : ℝ)

private noncomputable def g (x : ℝ) : ℝ := k * x ^ (3 / 2 : ℝ)

private lemma k_pos : 0 < k := by unfold k; positivity

private lemma g_sq {x : ℝ} (hx : 0 ≤ x) : g x ^ 2 = 4 * x ^ 3 / 27 := by
  rw [g, mul_pow, k, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4 / 27),
    ← Real.rpow_mul_natCast hx]
  norm_num <;> ring

private lemma g_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : g x ≤ g y :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hxy (by norm_num)) k_pos.le

private lemma g_add {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : g x + g y ≤ g (x + y) := by
  simp only [g, ← mul_add]
  exact mul_le_mul_of_nonneg_left (Real.add_rpow_le_rpow_add hx hy (by norm_num)) k_pos.le

private lemma g_shift {q : ℝ} (hq : 1 ≤ q) : q ≤ g (4 * q) := by
  have hk : 1 / 4 ≤ k := by
    rw [k, ← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have hp : 4 * q ≤ (4 * q) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 4*q by linarith)
      (show (1 : ℝ) ≤ 3/2 by norm_num)
  calc q = (1 / 4) * (4 * q) := by ring
       _ ≤ k * (4 * q) := mul_le_mul_of_nonneg_right hk (by linarith)
       _ ≤ g (4 * q) := mul_le_mul_of_nonneg_left hp k_pos.le

private noncomputable def box (a b u v : ℝ) : Set (ℝ × ℝ) :=
  Ioc a (a + u) ×ˢ Ioc b (b + v)

private lemma gap_of_cast_eq {q : ℕ} {a b : ℤ}
    (he : (a : ZMod q) = (b : ZMod q)) (hne : a ≠ b) :
    (q : ℝ) ≤ |(b : ℝ) - (a : ℝ)| := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).mp he
  have hqm : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hm0 : m ≠ 0 := by intro h; simp [h] at hm; exact hqm hm
  have hm1 : (1 : ℤ) ≤ |m| := by
    have hp : 0 < |m| := abs_pos.mpr hm0
    omega
  have hr : (b : ℝ) - (a : ℝ) = (q : ℝ) * (m : ℝ) := by exact_mod_cast hm
  rw [hr, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
  have hmR : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm1
  simpa using mul_le_mul_of_nonneg_left hmR (show (0:ℝ) ≤ q by positivity)

private lemma Ioc_disjoint_of_gap {x y u : ℝ} (h : u ≤ |y-x|) :
    Disjoint (Ioc x (x+u)) (Ioc y (y+u)) := by
  rw [Set.disjoint_left]
  rintro t ⟨hx, hxt⟩ ⟨hy, hyt⟩
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at h
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at h
    linarith

private lemma region_volume {L : ℝ} (hL : 0 ≤ L) :
    (volume : Measure ℝ).prod volume (regionBetween (fun x => -g x) g (Ioc 0 L)) =
      ENNReal.ofReal ((2 * k / (5 / 2)) * L ^ (5 / 2 : ℝ)) := by
  change (volume : Measure ℝ).prod volume (regionBetween (-g) g (Ioc 0 L)) = _
  have hg : Continuous g :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (3 / 2 : ℝ))).const_mul k
  have hi : IntegrableOn g (Ioc 0 L) := hg.intervalIntegrable 0 L |>.1
  rw [volume_regionBetween_eq_integral hi.neg hi measurableSet_Ioc]
  · rw [← intervalIntegral.integral_of_le hL]
    have hintegrand : g - (-g) = fun x => (2 * k) * x ^ (3 / 2 : ℝ) := by
      funext x
      change g x - (-g x) = _
      unfold g
      ring
    rw [hintegrand, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num <;> ring
  · intro x hx
    change -g x ≤ g x
    have : 0 ≤ g x := mul_nonneg k_pos.le (Real.rpow_nonneg hx.1.le _)
    linarith

private lemma count_bound (H Q_A Q_B : ℕ) (hQA : 0 < Q_A) (hQB : 0 < Q_B)
    (a : ZMod Q_A) (b : ZMod Q_B) :
    let L := ((H : ℝ) / 4) ^ (1 / 3 : ℝ)
    let W := (Q_A : ℝ) + 4 * (Q_B : ℝ)
    let S := {E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
      (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b}
    (S.ncard : ℝ) * (Q_A : ℝ) * (Q_B : ℝ) ≤ (2 * k / (5 / 2)) * (L+W) ^ (5 / 2 : ℝ) := by
  classical
  intro L W S
  have hQA' : 0 < (Q_A : ℝ) := by exact_mod_cast hQA
  have hQB' : 1 ≤ (Q_B : ℝ) := by exact_mod_cast hQB
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLW : 0 ≤ L + W := by dsimp [W]; positivity
  have hfin : S.Finite :=
    (OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1.heightLE_finite H).subset
      (fun _ h => h.1)
  let f : RatEllipticCurve → Set (ℝ × ℝ) := fun E =>
    box (-(E.A : ℝ) + 4*(Q_B : ℝ)) (E.B : ℝ) Q_A Q_B
  have hdis : (↑hfin.toFinset : Set RatEllipticCurve).PairwiseDisjoint f := by
    intro E hE F hF hEF
    have he : E ∈ S := hfin.mem_toFinset.mp hE
    have hf : F ∈ S := hfin.mem_toFinset.mp hF
    change Disjoint (f E) (f F)
    rw [Set.disjoint_left]
    intro p hp hq
    change p.1 ∈ Ioc (-(E.A : ℝ) + 4*(Q_B : ℝ)) (-(E.A : ℝ) + 4*(Q_B : ℝ) + Q_A) ∧
      p.2 ∈ Ioc (E.B : ℝ) ((E.B : ℝ) + Q_B) at hp
    change p.1 ∈ Ioc (-(F.A : ℝ) + 4*(Q_B : ℝ)) (-(F.A : ℝ) + 4*(Q_B : ℝ) + Q_A) ∧
      p.2 ∈ Ioc (F.B : ℝ) ((F.B : ℝ) + Q_B) at hq
    by_cases ha : E.A = F.A
    · have hb : E.B ≠ F.B := by
        intro hb
        exact hEF (by cases E; cases F; simp_all)
      exact Set.disjoint_left.mp (Ioc_disjoint_of_gap
        (gap_of_cast_eq (he.2.2.2.trans hf.2.2.2.symm) hb)) hp.2 hq.2
    · have hgap := gap_of_cast_eq (he.2.2.1.trans hf.2.2.1.symm) ha
      have hshift :
          -(F.A : ℝ) + 4*(Q_B : ℝ) - (-(E.A : ℝ) + 4*(Q_B : ℝ)) =
            -((F.A : ℝ) - (E.A : ℝ)) := by ring
      exact Set.disjoint_left.mp (Ioc_disjoint_of_gap
        (show (Q_A : ℝ) ≤ |-(F.A : ℝ) + 4*(Q_B : ℝ) - (-(E.A : ℝ) + 4*(Q_B : ℝ))| by
          rwa [hshift, abs_neg])) hp.1 hq.1
  have hsub : (⋃ E ∈ hfin.toFinset, f E) ⊆ regionBetween (fun x => -g x) g (Ioc 0 (L+W)) := by
    intro p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨E, he, hbox⟩ := hp
    have heS : E ∈ S := hfin.mem_toFinset.mp he
    let x : ℝ := -(E.A : ℝ)
    have hdiscR : 4 * (E.A : ℝ)^3 + 27 * (E.B : ℝ)^2 < 0 := by
      exact_mod_cast heS.2.1
    have hAneg : E.A < 0 := by
      by_contra! hh
      have hAR : 0 ≤ (E.A : ℝ) := by exact_mod_cast hh
      have : 0 ≤ 4 * (E.A : ℝ)^3 + 27 * (E.B : ℝ)^2 := by positivity
      linarith
    have hX : 0 ≤ x := by dsimp [x]; exact neg_nonneg.mpr (by exact_mod_cast hAneg.le)
    have hAbs : (E.A.natAbs : ℝ) = x := by
      dsimp [x]
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hAneg.le, Int.cast_neg]
    have hHeight : 4 * E.A.natAbs ^ 3 ≤ H := (le_max_left _ _).trans heS.1
    have hHeightR : 4 * (E.A.natAbs : ℝ)^3 ≤ (H : ℝ) := by exact_mod_cast hHeight
    rw [hAbs] at hHeightR
    have hLcube : L ^ (3 : ℕ) = (H : ℝ) / 4 := by
      dsimp [L]
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have hxL : x ≤ L :=
      (pow_le_pow_iff_left₀ hX hL (by decide : 3 ≠ 0)).mp (by rw [hLcube]; linarith)
    have hBy : |(E.B : ℝ)| < g x := by
      have hgx : 0 ≤ g x := mul_nonneg k_pos.le (Real.rpow_nonneg hX _)
      apply (pow_lt_pow_iff_left₀ (abs_nonneg _) hgx (by decide : 2 ≠ 0)).mp
      rw [sq_abs, g_sq hX]
      dsimp [x]
      nlinarith only [hdiscR]
    change (x + 4*(Q_B : ℝ) < p.1 ∧ p.1 ≤ x + 4*(Q_B : ℝ) + (Q_A : ℝ)) ∧
      ((E.B : ℝ) < p.2 ∧ p.2 ≤ (E.B : ℝ) + (Q_B : ℝ)) at hbox
    have hgrow : g x + (Q_B : ℝ) ≤ g p.1 :=
      calc
        _ ≤ g x + g (4 * (Q_B : ℝ)) := by linarith only [g_shift hQB']
        _ ≤ g (x + 4 * (Q_B : ℝ)) := g_add hX (by positivity)
        _ ≤ _ := g_mono (show 0 ≤ x + 4 * (Q_B : ℝ) by positivity) hbox.1.1.le
    refine ⟨⟨by linarith [hbox.1.1], by dsimp [W]; linarith [hbox.1.2]⟩, ?_, ?_⟩
    · linarith [neg_abs_le (E.B : ℝ), hbox.2.1]
    · linarith [le_abs_self (E.B : ℝ), hbox.2.2]
  have hmass := measure_mono (μ := (volume : Measure ℝ).prod volume) hsub
  rw [measure_biUnion_finset hdis (fun E _ => measurableSet_Ioc.prod measurableSet_Ioc),
    region_volume hLW] at hmass
  have hfvol (E : RatEllipticCurve) :
      (volume : Measure ℝ).prod volume (f E) = ENNReal.ofReal ((Q_A : ℝ) * (Q_B : ℝ)) := by
    dsimp [f, box]
    rw [Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, add_sub_cancel_left,
      add_sub_cancel_left, ENNReal.ofReal_mul (by positivity)]
  simp_rw [hfvol] at hmass
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← Set.ncard_eq_toFinset_card S hfin] at hmass
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (show 0 ≤ (2 * k / (5 / 2)) * (L+W) ^ (5 / 2 : ℝ) by have := k_pos; positivity)).mp hmass
  simpa only [mul_assoc] using hreal

private lemma normalized_count
    (Q_A Q_B : ℕ) (hA : 0 < Q_A) (hB : 0 < Q_B)
    (a : ZMod Q_A) (b : ZMod Q_B) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop,
      (({E ∈ heightLE H | 4 * E.A ^ 3 + 27 * E.B ^ 2 < 0 ∧
        (E.A : ZMod Q_A) = a ∧ (E.B : ZMod Q_B) = b}).ncard : ℝ) /
        (H : ℝ) ^ (5 / 6 : ℝ) ≤
      ((1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ))) /
        ((Q_A : ℝ) * (Q_B : ℝ)) + ε := by
  let L (H : ℕ) : ℝ := ((H : ℝ) / 4) ^ (1 / 3 : ℝ)
  let W : ℝ := (Q_A : ℝ) + 4 * (Q_B : ℝ)
  let C : ℝ := (1 / 5 : ℝ) * ((2 : ℝ) ^ (4 / 3 : ℝ) * (3 : ℝ) ^ (-3 / 2 : ℝ))
  let Q : ℝ := (Q_A : ℝ) * (Q_B : ℝ)
  have hQr : 0 < Q := by
    unfold Q
    have ha : 0 < (Q_A : ℝ) := by exact_mod_cast hA
    have hb : 0 < (Q_B : ℝ) := by exact_mod_cast hB
    positivity
  have ht : Tendsto L atTop atTop := by
    apply (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    simpa [div_eq_mul_inv] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by norm_num : 0 < (4 : ℝ)⁻¹)
  have hrat : Tendsto (fun H => 1 + W / L H) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.add (ht.const_div_atTop W)
  have hpow : Tendsto (fun H => C / Q * (1 + W / L H) ^ (5 / 2 : ℝ)) atTop (𝓝 (C / Q)) := by
    simpa using ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 2)).continuousAt.tendsto.comp
      hrat).const_mul (C / Q)
  have hev := hpow.eventually (gt_mem_nhds (show C / Q < C / Q + ε by linarith))
  filter_upwards [hev, eventually_ge_atTop (1 : ℕ)] with H hbound hH
  have hh : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hl : 0 < L H := by dsimp [L]; positivity
  have hd : 0 < (H : ℝ) ^ (5 / 6 : ℝ) := by positivity
  have hmul : L H + W = L H * (1 + W / L H) := by field_simp [hl.ne']
  have hconst : (2 * k / (5 / 2)) * (L H) ^ (5 / 2 : ℝ) = C * (H : ℝ) ^ (5 / 6 : ℝ) := by
    have hk : k = 2 * (3 : ℝ) ^ (-3 / 2 : ℝ) := by
      unfold k
      rw [Real.div_rpow (by norm_num) (by norm_num),
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
      rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
    have h4 : (4 : ℝ) ^ (5 / 6 : ℝ) = (2 : ℝ) ^ (5 / 3 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : (2 : ℝ) ^ (3 : ℝ) / (2 : ℝ) ^ (5 / 3 : ℝ) = (2 : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      norm_num
    dsimp [L, C]
    rw [← Real.rpow_mul (by positivity), hk]
    norm_num
    rw [Real.div_rpow hh.le (by norm_num : (0 : ℝ) ≤ 4), h4, show (2 : ℝ) ^ (4 / 3 : ℝ) =
      8 / (2 : ℝ) ^ (5 / 3 : ℝ) by rw [← h2]; norm_num]
    ring
  have hcount := count_bound H Q_A Q_B hA hB a b
  change _ * (Q_A : ℝ) * (Q_B : ℝ) ≤ (2 * k / (5 / 2)) * (L H + W) ^ (5 / 2 : ℝ) at hcount
  rw [hmul, Real.mul_rpow hl.le (by positivity), ← mul_assoc, hconst, mul_assoc] at hcount
  change _ ≤ C / Q + ε
  apply (div_le_iff₀ hd).mpr
  apply (le_of_mul_le_mul_right _ hQr)
  calc _ ≤ C * ((H : ℝ) ^ (5 / 6 : ℝ) * (1 + W / L H) ^ (5 / 2 : ℝ)) := by
        simpa [Q, mul_assoc] using hcount
       _ = (C / Q * (1 + W / L H) ^ (5 / 2 : ℝ)) * (H : ℝ) ^ (5 / 6 : ℝ) * Q := by
         field_simp [hQr.ne']
       _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound.le hd.le) hQr.le

end OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1.H3 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve__08375_le_density_rank_zero_one_R1_H2_R2_H3_R1_H3_R1_H2_R1_H4_R1_H3.normalized_count
