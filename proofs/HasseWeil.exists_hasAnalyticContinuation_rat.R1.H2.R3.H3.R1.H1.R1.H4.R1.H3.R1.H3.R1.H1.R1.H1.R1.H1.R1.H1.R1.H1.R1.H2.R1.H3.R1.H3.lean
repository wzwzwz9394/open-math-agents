import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Holomorphic roots with prescribed interior multiplicities

On each bounded convex subdomain with closure in the half-plane,
factor the finite divisor, divide its multiplicities by ℓ and take a
continuous root of the remaining unit. The inverse derivative formula
gives holomorphy. Normalisation at a common point makes the roots agree
on all overlaps, by the identity principle.
-/

noncomputable section
namespace KummerHolomorphicRoots

open Set Filter Function Topology Metric
open scoped Manifold
variable {l : ℕ} [NeZero l]

private lemma unit_root {V : Set ℂ} (hv : IsOpen V) (cv : Convex ℝ V) (ne : V.Nonempty)
    {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g V) (hn : ∀ z : V, g z ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u V ∧ ∀ z, u z ^ l = g z := by
  have sc : IsSimplyConnected V := by
    letI : ContractibleSpace V := cv.contractibleSpace ne
    exact inferInstanceAs (SimplyConnectedSpace V)
  have hn' : (0 : ℂ) ∉ g '' V := by
    rintro ⟨z, hz, e⟩
    exact hn ⟨z,hz⟩ e
  obtain ⟨u, hu, he⟩ := Complex.exists_continuousOn_pow_eq sc hv hg.continuousOn hn' (NeZero.ne l)
  have d : DifferentiableOn ℂ u V := by
    intro z hz
    have h₀ : u z ≠ 0 := by
      intro h
      exact hn ⟨z,hz⟩ ((he z).symm.trans (by rw [h, zero_pow (NeZero.ne l)]))
    have h := HasDerivAt.of_comp_left (hu.continuousAt (hv.mem_nhds hz))
      (hasDerivAt_pow l (u z)) (hg z hz).differentiableAt.hasDerivAt
      (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne l)) (pow_ne_zero _ h₀))
      (.of_forall he)
    exact h.differentiableAt.differentiableWithinAt
  exact ⟨u, fun _ hz => d.analyticAt (hv.mem_nhds hz), he⟩

private lemma factor {V : Set ℂ} (hv : IsOpen V) (cv : Convex ℝ V)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f V) {a : ℂ} (ha : a ∈ V) (hn : f a ≠ 0)
    (hs : (MeromorphicOn.divisor f V).support.Finite)
    (hd : ∀ z ∈ V, l ∣ analyticOrderNatAt f z) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u V ∧ ∀ z ∈ V, u z ^ l = f z := by
  classical
  have fin (z : ℂ) (hz : z ∈ V) : analyticOrderAt f z ≠ ⊤ := by
    intro e
    exact hn (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero cv.isPreconnected hz
      (analyticOrderAt_eq_top.mp e) ha)
  have fm (z : V) : meromorphicOrderAt f z ≠ ⊤ := by
    rw [(hf z z.property).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (fin z z.property),
      ENat.map_natCast]
    exact WithTop.coe_ne_top
  obtain ⟨g, hg, hgn, he⟩ := hf.meromorphicOn.extract_zeros_poles fm hs
  let D (z : ℂ) : ℤ := if z ∈ V then ((analyticOrderNatAt f z / l : ℕ) : ℤ) else 0
  have plus (z : ℂ) : 0 ≤ D z := by
    unfold D
    split <;> positivity
  have ed (z : ℂ) : MeromorphicOn.divisor f V z = D z * (l : ℤ) := by
    by_cases hz : z ∈ V
    · rw [hf.meromorphicOn.divisor_apply hz, (hf z hz).meromorphicOrderAt_eq,
        ← Nat.cast_analyticOrderNatAt (fin z hz), ENat.map_natCast, WithTop.untop₀_coe]
      unfold D
      rw [if_pos hz]
      exact_mod_cast (Nat.div_mul_cancel (hd z hz)).symm
    · simp only [MeromorphicOn.divisor_def, D, hz, and_false, if_false, zero_mul]
  let P : ℂ → ℂ := ∏ᶠ z : ℂ, (· - z) ^ D z
  have hP : AnalyticOnNhd ℂ P V := fun z _ => FactorizedRational.analyticAt (plus z)
  have support : HasFiniteMulSupport (fun z : ℂ => (· - z) ^ D z) := by
    rw [HasFiniteMulSupport, FactorizedRational.mulSupport]
    apply hs.subset
    intro z hz
    rw [mem_support, ed]
    exact mul_ne_zero hz (Nat.cast_ne_zero.mpr (NeZero.ne l))
  have hp : P ^ l = ∏ᶠ z : ℂ, (· - z) ^ MeromorphicOn.divisor f V z := by
    unfold P
    rw [finprod_pow support]
    apply finprod_congr
    intro z
    funext w
    simp only [Pi.pow_apply, ed, zpow_mul, zpow_natCast]
  rw [← hp] at he
  obtain ⟨v, hv', hpow⟩ := unit_root (l := l) hv cv ⟨a, ha⟩ hg hgn
  refine ⟨P * v, fun z hz => (hP z hz).mul (hv' z hz), ?_⟩
  intro z hz
  have near : f =ᶠ[𝓝[≠] z] (P ^ l) • g := by
    have hmem := mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp he z hz
    filter_upwards [hmem, eventually_nhdsWithin_of_eventually_nhds (hv.mem_nhds hz)]
      with w hw hw'
    exact hw.resolve_right (fun h => h hw')
  have cont : ContinuousAt ((P ^ l) • g) z :=
    ((hP z hz).pow _).continuousAt.smul (hg z hz).continuousAt
  have eq := ((hf z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    cont).mp near
  rw [Pi.mul_apply, mul_pow, hpow]
  exact eq.eq_of_nhds.symm

private lemma agree {V : Set ℂ} (hv : IsOpen V) (cv : Convex ℝ V)
    {u v : ℂ → ℂ} (hu : AnalyticOnNhd ℂ u V) (hw : AnalyticOnNhd ℂ v V)
    {a : ℂ} (ha : a ∈ V) (hn : v a ≠ 0) (hb : u a = v a)
    (he : ∀ z ∈ V, u z ^ l = v z ^ l) : EqOn u v V := by
  let ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  have hζ : IsPrimitiveRoot ζ l := Complex.isPrimitiveRoot_exp l (NeZero.ne l)
  have e : ∀ᶠ z in 𝓝[≠] a, ∃ i : Fin l, u z = ζ ^ i.val * v z := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [hv.mem_nhds ha, (hw a ha).continuousAt.eventually_ne hn] with z hz hnz
    have h : (u z / v z) ^ l = 1 := by
      rw [div_pow, he z hz, div_self (pow_ne_zero _ hnz)]
    obtain ⟨i, hi, hq⟩ := hζ.eq_pow_of_pow_eq_one h
    exact ⟨⟨i,hi⟩, (div_eq_iff hnz).mp hq.symm⟩
  obtain ⟨i, hi⟩ := Filter.frequently_exists.mp e.frequently
  have hd : AnalyticOnNhd ℂ (fun z => ζ ^ i.val * v z) V :=
    fun z hz => analyticAt_const.mul (hw z hz)
  have eq := hu.eqOn_of_preconnected_of_frequently_eq hd cv.isPreconnected ha hi
  have key : ζ ^ i.val = 1 :=
    mul_right_cancel₀ hn ((eq ha).symm.trans (hb.trans (one_mul (v a)).symm))
  intro z hz
  exact (eq hz).trans (by simp only [key, one_mul])

private lemma region (a b : ℂ) (ha : 0 < a.im) (hb : 0 < b.im) :
    ∃ V K : Set ℂ, IsOpen V ∧ Convex ℝ V ∧ a ∈ V ∧ b ∈ V ∧
      V ⊆ K ∧ IsCompact K ∧ K ⊆ {z | 0 < z.im} := by
  let R := max ‖a‖ ‖b‖ + 1
  let t := min a.im b.im / 2
  have ht : 0 < t := half_pos (lt_min ha hb)
  have ht' : t < min a.im b.im := half_lt_self (lt_min ha hb)
  let V := ball (0 : ℂ) R ∩ {z | t < z.im}
  let K := closedBall (0 : ℂ) R ∩ {z | t ≤ z.im}
  have ha' : ‖a‖ < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hb' : ‖b‖ < R := (le_max_right _ _).trans_lt (lt_add_one _)
  refine ⟨V, K, isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im),
    (convex_ball _ _).inter (convex_halfSpace_gt Complex.imLm.isLinear _),
    ⟨mem_ball_zero_iff.mpr ha', (lt_min_iff.mp ht').1⟩,
    ⟨mem_ball_zero_iff.mpr hb', (lt_min_iff.mp ht').2⟩, ?_, ?_, ?_⟩
  · exact fun z hz => ⟨ball_subset_closedBall hz.1, (show t < z.im from hz.2).le⟩
  · exact (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
  · exact fun _ hz => ht.trans_le hz.2

end KummerHolomorphicRoots

open UpperHalfPlane Set Filter Function Topology KummerHolomorphicRoots

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  classical
  intro l hl f hf hn hd
  have hl' : 0 < l := (Fact.out : Nat.Prime l).pos
  obtain ⟨a,ha⟩ : ∃ a : ℍ, f a ≠ 0 := Function.ne_iff.mp hn
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (f a) hl'
  have hr₀ : r ≠ 0 := fun e => ha (hr.symm.trans (by rw [e, zero_pow hl'.ne']))
  let F := f ∘ ofComplex
  have hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.im} := fun _ hz =>
    (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have fa : F a = f a := by simp [F]
  have local_root (b : ℍ) : ∃ (V : Set ℂ) (u : ℂ → ℂ), IsOpen V ∧ Convex ℝ V ∧
      (a : ℂ) ∈ V ∧ (b : ℂ) ∈ V ∧ AnalyticOnNhd ℂ u V ∧ u a = r ∧
      ∀ z ∈ V, u z ^ l = F z := by
    obtain ⟨V,K,hv,cv,va,vb,vk,kc,ku⟩ := region a b a.im_pos b.im_pos
    have hK : AnalyticOnNhd ℂ F K := fun z hz => hF z (ku hz)
    have hV : AnalyticOnNhd ℂ F V := fun z hz => hK z (vk hz)
    have hD (z : ℂ) (hz : z ∈ V) : l ∣ analyticOrderNatAt F z :=
      hd ⟨z, ku (vk hz)⟩
    obtain ⟨w, hw, he⟩ := factor hv cv hV va (show F a ≠ 0 by rw [fa]; exact ha)
      (hK.meromorphicOn.divisor_support_finite_of_subset kc vk) hD
    have e : w a ^ l = f a := (he _ va).trans fa
    have wn : w a ≠ 0 := fun h => ha (e.symm.trans (by rw [h, zero_pow hl'.ne']))
    refine ⟨V, fun z => r / w a * w z, hv, cv, va, vb,
      fun z hz => analyticAt_const.mul (hw z hz), div_mul_cancel₀ _ wn, ?_⟩
    intro z hz
    rw [mul_pow, div_pow, hr, e, div_self ha, one_mul, he z hz]
  choose V u op cv va vb an norm eq using local_root
  have glue (b c : ℍ) : EqOn (u b) (u c) (V b ∩ V c) := by
    refine agree (l := l) ((op b).inter (op c)) ((cv b).inter (cv c))
      (fun z hz => an b z hz.1) (fun z hz => an c z hz.2)
      (show (a : ℂ) ∈ V b ∩ V c from ⟨va b, va c⟩)
      (by rw [norm]; exact hr₀) ((norm b).trans (norm c).symm) ?_
    exact fun z hz => (eq b z hz.1).trans (eq c z hz.2).symm
  let U : ℍ → ℂ := fun z => u z z
  refine ⟨U, ?_, ?_⟩
  · rw [UpperHalfPlane.mdifferentiable_iff]
    intro z hz
    let b : ℍ := ⟨z,hz⟩
    have hlocal : (U ∘ ofComplex) =ᶠ[𝓝 z] u b := by
      have hz' : 0 < z.im := hz
      filter_upwards [(op b).mem_nhds (vb b), isOpen_upperHalfPlaneSet.mem_nhds hz']
        with w hw hw'
      rw [comp_apply, ofComplex_apply_of_im_pos hw']
      exact glue ⟨w,hw'⟩ b (show w ∈ V ⟨w,hw'⟩ ∩ V b from ⟨vb _, hw⟩)
    exact ((an b z (vb b)).differentiableAt.congr_of_eventuallyEq hlocal).differentiableWithinAt
  · funext z
    change u z z ^ l = f z
    exact (eq z z (vb z)).trans (by simp [F])

end
