import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Spaces of analytic Kummer roots

An ordinary expansion at infinity determines the expansion of a holomorphic
root at width ℓ up to a constant. The proof first translates upwards, so
the initial expansion need only hold sufficiently high in the cusp.
-/

noncomputable section
namespace KummerRootSpaces

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup
open Filter Topology Function
open scoped MatrixGroups PowerSeries Manifold

def Sums (t : ℂ) (F : ℂ⟦X⟧) (a : ℂ) : Prop :=
  HasSum (fun n => PowerSeries.coeff n F * t ^ n) a

private lemma Sums.mul {t : ℂ} {F G : ℂ⟦X⟧} {a b : ℂ}
    (ha : Sums t F a) (hb : Sums t G b) :
    Sums t (F * G) (a * b) := by
  let u := fun n => PowerSeries.coeff n F * t ^ n
  let v := fun n => PowerSeries.coeff n G * t ^ n
  change HasSum u a at ha
  change HasSum v b at hb
  have he : (fun n => PowerSeries.coeff n (F * G) * t ^ n) =
      (fun n : ℕ => ∑ s ∈ Finset.HasAntidiagonal.antidiagonal n, u s.1 * v s.2) := by
    funext n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro s hs
    dsimp only [u, v]
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hs, pow_add, mul_mul_mul_comm]
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm
    ha.summable.norm hb.summable.norm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha.summable.norm
    hb.summable.norm, ha.tsum_eq, hb.tsum_eq] at h
  rwa [Sums, he]

private lemma sums_one (t : ℂ) : Sums t 1 1 := by
  have h := hasSum_single (f := fun n : ℕ => PowerSeries.coeff n (1 : ℂ⟦X⟧) * t ^ n) 0
    (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn, zero_mul])
  simpa [Sums, PowerSeries.coeff_one] using h

private lemma sums_expand (q : ℕ) (hq : q ≠ 0) (t : ℂ) (F : ℂ⟦X⟧) (a : ℂ) :
    Sums t (PowerSeries.expand q hq F) a ↔ Sums (t^q) F a := by
  let H := fun n => PowerSeries.coeff n (PowerSeries.expand q hq F) * t ^ n
  have hi : Function.Injective (fun n : ℕ => q * n) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) h
  have hz : ∀ n ∉ Set.range (fun m : ℕ => q * m), H n = 0 := by
    intro n hn
    have h : ¬ q ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    dsimp only [H]
    rw [PowerSeries.coeff_expand_of_not_dvd _ _ _ h, zero_mul]
  have he : (H ∘ (fun n : ℕ => q * n)) = fun n => PowerSeries.coeff n F * (t ^ q) ^ n := by
    funext n
    simp only [Function.comp_apply, H, PowerSeries.coeff_expand_mul, pow_mul]
  change HasSum H a ↔ HasSum (fun n => PowerSeries.coeff n F * (t ^ q) ^ n) a
  rw [← hi.hasSum_iff hz, he]

private lemma sums_rescale (ξ t : ℂ) (F : ℂ⟦X⟧) (a : ℂ)
    (h : Sums (ξ * t) F a) : Sums t (PowerSeries.rescale ξ F) a := by
  have e : (fun n => PowerSeries.coeff n (PowerSeries.rescale ξ F) * t ^ n) =
      (fun n => PowerSeries.coeff n F * (ξ * t)^n) := by
    funext n
    rw [PowerSeries.coeff_rescale, mul_pow]
    ring
  rwa [Sums, e]

def parameter (z : ℍ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ))

def AtInfinity (f : ℍ → ℂ) (F : ℂ⟦X⟧) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im → Sums (parameter z) F (f z)

def root (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

def Regular (u : ℍ → ℂ) : Prop :=
  AnalyticOnNhd ℂ (fun z : ℂ => u (ofComplex z)) {z : ℂ | 0 < z.im}

def Nonvanishing (u : ℍ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im → u z ≠ 0

def CuspGrowth (u : ℍ → ℂ) : Prop :=
  ∀ g : GL (Fin 2) ℚ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℍ, C < z.im →
    ‖u (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) g • z)‖ ≤ Real.exp (C * z.im)

private lemma growth_mul {u v : ℍ → ℂ} (hu : CuspGrowth u) (hv : CuspGrowth v) :
    CuspGrowth (fun z => u z * v z) := by
  intro g
  obtain ⟨C, hC, hc⟩ := hu g
  obtain ⟨D, hD, hd⟩ := hv g
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro z hz
  rw [_root_.norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hc z (by linarith)) (hd z (by linarith))
    (norm_nonneg _) (Real.exp_pos _).le

variable {m l : ℕ} [NeZero l]

def Multiplier (x : Gamma0 m → ZMod l) (u : ℍ → ℂ) : Prop :=
  ∀ (a : Gamma0 m) (z : ℍ), u ((a : SL(2, ℤ)) • z) = root l ^ (x a).val * u z

def Represents (x : Gamma0 m → ZMod l) (F : ℂ⟦X⟧) : Prop :=
  ∃ u : ℍ → ℂ, Regular u ∧ Nonvanishing u ∧ CuspGrowth u ∧
    AtInfinity (fun z => u z ^ l) F ∧ Multiplier x u

private lemma root_primitive : IsPrimitiveRoot (root l) l :=
  Complex.isPrimitiveRoot_exp l (NeZero.ne l)

private lemma root_inj {x y : ZMod l} (h : root l ^ x.val = root l ^ y.val) : x = y :=
  ZMod.val_injective l (root_primitive.pow_inj x.val_lt y.val_lt h)

private lemma high (C : ℝ) (hC : 0 ≤ C) : ∃ z : ℍ, C < z.im := by
  refine ⟨⟨⟨0, C + 1⟩, by change 0 < C + 1; linarith⟩, ?_⟩
  change C < C + 1
  linarith

private lemma proportional {u v : ℍ → ℂ} {F : ℂ⟦X⟧}
    (hu : Regular u) (hv : Regular v) (hv' : Nonvanishing v)
    (hf : AtInfinity (fun z => u z ^ l) F) (hg : AtInfinity (fun z => v z ^ l) F) :
    ∃ c : ℂ, ∀ z : ℍ, u z = c * v z := by
  obtain ⟨A, hA, h₁⟩ := hf
  obtain ⟨B, _, h₂⟩ := hg
  obtain ⟨C, _, h₃⟩ := hv'
  let D := max A (max B C)
  have hd : 0 ≤ D := hA.trans (le_max_left _ _)
  obtain ⟨a, ha⟩ := high D hd
  have hp : ∀ᶠ w : ℂ in 𝓝[≠] (a : ℂ),
      ∃ j : Fin l, u (ofComplex w) = root l ^ j.val * v (ofComplex w) := by
    have ev : ∀ᶠ w : ℂ in 𝓝 (a : ℂ), D < w.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds ha
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds ev] with w hw
    let z := ofComplex w
    have hz : D < z.im := by
      dsimp only [z]
      rw [ofComplex_apply_of_im_pos (hd.trans_lt hw)]
      exact hw
    obtain ⟨ha', hb', hc'⟩ := (show A < z.im ∧ B < z.im ∧ C < z.im by
      simpa only [D, max_lt_iff] using hz)
    have eq : u z ^ l = v z ^ l := HasSum.unique (h₁ z ha') (h₂ z hb')
    have hvz := h₃ z hc'
    have he : (u z / v z)^l = 1 := by rw [div_pow, eq, div_self (pow_ne_zero _ hvz)]
    obtain ⟨j, hj, hej⟩ := root_primitive.eq_pow_of_pow_eq_one he
    exact ⟨⟨j, hj⟩, (div_eq_iff hvz).mp hej.symm⟩
  obtain ⟨j, hj⟩ := Filter.frequently_exists.mp hp.frequently
  let c := root l ^ j.val
  have hc : AnalyticOnNhd ℂ (fun w : ℂ => c * v (ofComplex w)) {w : ℂ | 0 < w.im} :=
    fun w hw => analyticAt_const.mul (hv w hw)
  have connected : IsPreconnected {w : ℂ | 0 < w.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have h := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hu hc connected
    (show (a : ℂ) ∈ {w : ℂ | 0 < w.im} from a.im_pos) hj
  refine ⟨c, fun z => ?_⟩
  simpa only [ofComplex_apply] using
    h (show (z : ℂ) ∈ {w : ℂ | 0 < w.im} from z.im_pos)

theorem unique {x y : Gamma0 m → ZMod l} {F : ℂ⟦X⟧}
    (hx : Represents x F) (hy : Represents y F) : x = y := by
  obtain ⟨u, hu, ⟨C, hC, hnu⟩, _, hf, hm⟩ := hx
  obtain ⟨v, hv, hnv, _, hg, hn⟩ := hy
  obtain ⟨c, hc⟩ := proportional hu hv hnv hf hg
  obtain ⟨z, hz⟩ := high C hC
  funext a
  apply root_inj
  apply mul_right_cancel₀ (hnu z hz)
  unfold Multiplier at hm hn
  rw [← hm, hc, hc z, hn]
  ring

private lemma periodic_of_shift {f : ℍ → ℂ} {d : ℕ}
    (hf : ∀ z : ℍ, f (ModularGroup.T ^ (d : ℤ) • z) = f z) :
    Periodic (f ∘ ofComplex) (d : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + (d : ℝ) : ℂ).im := by simpa using hw
    rw [comp_apply, comp_apply, ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw]
    have he : (⟨w + (d : ℝ),hw'⟩ : ℍ) =
        ModularGroup.T ^ (d : ℤ) • (⟨w,hw⟩ : ℍ) := by
      rw [modular_T_zpow_smul]
      ext
      simp [add_comm]
    rw [he, hf]
  · have hw' : (w + (d : ℝ) : ℂ).im ≤ 0 := by simpa using le_of_not_gt hw
    simp only [comp_apply, ofComplex_apply_of_im_nonpos hw',
      ofComplex_apply_of_im_nonpos (le_of_not_gt hw)]

private lemma phase_add (x y : ZMod l) :
    root l ^ (x+y).val = root l ^ x.val * root l ^ y.val := by
  rw [← pow_add]
  apply pow_eq_pow_of_modEq _ (root_primitive (l := l)).pow_eq_one
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add, ZMod.natCast_zmod_val]

private lemma phase_power (x : ZMod l) : (root l ^ x.val) ^ l = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, root_primitive.pow_eq_one, one_pow]

private lemma additive {x : Gamma0 m → ZMod l} {F : ℂ⟦X⟧} (hx : Represents x F) :
    ∀ g k, x (g*k) = x g + x k := by
  obtain ⟨u, _, ⟨C,hC,h⟩, _, _, hu⟩ := hx
  obtain ⟨z, hz⟩ := high C hC
  intro g k
  apply root_inj
  apply mul_right_cancel₀ (h z hz)
  unfold Multiplier at hu
  rw [← hu, Subgroup.coe_mul, mul_smul, hu, hu, phase_add, mul_assoc]

private lemma product {x y : Gamma0 m → ZMod l} {F G : ℂ⟦X⟧}
    (hx : Represents x F) (hy : Represents y G) : Represents (x+y) (F*G) := by
  obtain ⟨u, hu, ⟨C,hC,hc⟩, gu, ⟨A,hA,ha⟩, tu⟩ := hx
  obtain ⟨v, hv, ⟨D,_,hd⟩, gv, ⟨B,_,hb⟩, tv⟩ := hy
  refine ⟨fun z => u z * v z, fun z hz => (hu z hz).mul (hv z hz),
    ⟨max C D, hC.trans (le_max_left _ _), ?_⟩, growth_mul gu gv,
    ⟨max A B, hA.trans (le_max_left _ _), ?_⟩, ?_⟩
  · intro z hz
    exact mul_ne_zero (hc z (max_lt_iff.mp hz).1) (hd z (max_lt_iff.mp hz).2)
  · intro z hz
    dsimp only
    rw [mul_pow]
    exact Sums.mul (ha z (max_lt_iff.mp hz).1) (hb z (max_lt_iff.mp hz).2)
  · intro g z
    dsimp only
    rw [tu g z, tv g z, Pi.add_apply, phase_add, mul_mul_mul_comm]

private lemma growth_add {u v : ℍ → ℂ} (hu : CuspGrowth u) (hv : CuspGrowth v) :
    CuspGrowth (u + v) := by
  intro g
  obtain ⟨C, hC, hc⟩ := hu g
  obtain ⟨D, _, hd⟩ := hv g
  let E := max C D
  have eC : C ≤ E := le_max_left _ _
  have eD : D ≤ E := le_max_right _ _
  refine ⟨E + 1, by linarith, ?_⟩
  intro z hz
  have h₁ := (hc z (by linarith)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right eC z.im_pos.le))
  have h₂ := (hd z (by linarith)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right eD z.im_pos.le))
  have h₃ : 2 ≤ Real.exp z.im := by linarith [Real.add_one_le_exp z.im]
  rw [Pi.add_apply]
  apply (norm_add_le _ _).trans
  apply (add_le_add h₁ h₂).trans
  rw [← two_mul, add_mul, one_mul, Real.exp_add, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le

private lemma growth_const (c : ℂ) : CuspGrowth (fun _ => c) := by
  intro g
  refine ⟨‖c‖ + 1, by positivity, ?_⟩
  intro z hz
  have h₁ : 1 ≤ z.im := by linarith [norm_nonneg c]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ ‖c‖ + 1 by positivity)
  linarith [Real.add_one_le_exp ((‖c‖ + 1) * z.im)]

private def move (C : ℝ) (hC : 0 ≤ C) (z : ℍ) : ℍ :=
  ⟨(C : ℂ) * Complex.I + (z : ℂ), by simpa using add_pos_of_nonneg_of_pos hC z.im_pos⟩

private lemma moved (C : ℝ) (hC : 0 ≤ C) (z : ℍ) : (move C hC z).im = C + z.im := by
  change ((C : ℂ) * Complex.I + (z : ℂ)).im = _
  simp

private lemma shifted {h C : ℝ} (hC : 0 ≤ C) {F : ℂ⟦X⟧} {u : ℍ → ℂ}
    (hf : ∀ z : ℍ, C < z.im → Sums (Periodic.qParam h z) F (u z)) :
    ∃ t : ℂ, t ≠ 0 ∧ ∀ z : ℍ,
      Sums (Periodic.qParam h z) (PowerSeries.rescale t F) (u (move C hC z)) := by
  let t := Periodic.qParam h ((C : ℂ) * Complex.I)
  refine ⟨t, Complex.exp_ne_zero _, fun z => sums_rescale _ _ _ _ ?_⟩
  have eq : t * Periodic.qParam h z = Periodic.qParam h (move C hC z) := by
    dsimp only [t, Periodic.qParam, move]
    rw [mul_add, add_div, Complex.exp_add]
  rw [eq]
  exact hf _ (by rw [moved]; linarith [z.im_pos])

private lemma sums_zero {h C : ℝ} (hh : 0 < h) (hC : 0 ≤ C) {F : ℂ⟦X⟧}
    (hf : ∀ z : ℍ, C < z.im → Sums (Periodic.qParam h z) F 0) : F = 0 := by
  obtain ⟨t, ht, hs⟩ := shifted hC (u := fun _ => 0) hf
  have hper : Periodic ((0 : ℍ → ℂ) ∘ ofComplex) h := fun _ => rfl
  have hd : MDiff (0 : ℍ → ℂ) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact differentiableOn_const _
  have ha := analyticAt_cuspFunction_zero hh hper hd zero_form_isBoundedAtImInfty
  letI : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, fun _ _ e => e⟩
  apply PowerSeries.ext
  intro n
  have hsum : ∀ z : ℍ, HasSum (fun k : ℕ =>
      PowerSeries.coeff k (PowerSeries.rescale t F) • Periodic.qParam h z ^ k)
      ((0 : ℍ → ℂ) z) := hs
  have eq := UpperHalfPlane.qExpansion_coeff_unique (F := ℍ → ℂ)
    (0 : ℍ → ℂ) hh ha hsum n
  change PowerSeries.coeff n (PowerSeries.rescale t F) =
    PowerSeries.coeff n (qExpansion h (0 : ℍ → ℂ)) at eq
  rw [qExpansion_zero, map_zero, PowerSeries.coeff_rescale] at eq
  rw [map_zero]
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ ht)

private lemma bounded_root {u : ℍ → ℂ} {F : ℂ⟦X⟧}
    (hf : AtInfinity (fun z => u z ^ l) F) : IsBoundedAtImInfty u := by
  obtain ⟨C, hC, h⟩ := hf
  have h' : ∀ z : ℍ, C < z.im → Sums (Periodic.qParam 1 z) F (u z ^ l) := by
    simpa only [Periodic.qParam, Complex.ofReal_one, div_one, parameter] using h
  obtain ⟨t, _, hs⟩ := shifted hC (u := fun z => u z ^ l) h'
  have hb : IsBoundedAtImInfty (fun z => u (move C hC z) ^ l) :=
    isBoundedAtImInfty_of_hasSum_qExpansion (h := 1)
      (c := fun n => PowerSeries.coeff n (PowerSeries.rescale t F)) zero_lt_one hs
  obtain ⟨M, A, hM⟩ := isBoundedAtImInfty_iff.mp hb
  refine isBoundedAtImInfty_iff.mpr ⟨max M 1, C + max A 1, ?_⟩
  intro z hz
  have hi : ((z : ℂ) - (C : ℂ) * Complex.I).im = z.im - C := by simp
  let w : ℍ := ⟨(z : ℂ) - (C : ℂ) * Complex.I, by
    rw [hi]; linarith [le_max_right A (1 : ℝ)]⟩
  have hw : A ≤ w.im := by
    change A ≤ ((z : ℂ) - (C : ℂ) * Complex.I).im
    rw [hi]; linarith [le_max_left A (1 : ℝ)]
  have eq : move C hC w = z := by
    apply UpperHalfPlane.ext
    change (C : ℂ) * Complex.I + ((z : ℂ) - (C : ℂ) * Complex.I) = (z : ℂ)
    ring
  have hle := hM w hw
  rw [eq, norm_pow] at hle
  rcases le_total ‖u z‖ 1 with small | large
  · exact small.trans (le_max_right _ _)
  · exact (le_self_pow₀ large (NeZero.ne l)).trans (hle.trans (le_max_left _ _))

private lemma wide_period {x : Gamma0 m → ZMod l} {u : ℍ → ℂ}
    (hu : Multiplier x u) : Periodic (u ∘ ofComplex) (l : ℝ) := by
  let a : Gamma0 m := ⟨ModularGroup.T, Gamma0_mem.mpr (by simp [ModularGroup.T])⟩
  have step (n : ℕ) (z : ℍ) :
      u (ModularGroup.T ^ n • z) = (root l ^ (x a).val) ^ n * u z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul]
      change u (a.val • (ModularGroup.T ^ n • z)) = _
      rw [hu a, ih, pow_succ', mul_assoc]
  apply periodic_of_shift
  intro z
  rw [zpow_natCast, step, phase_power, one_mul]

private lemma short_period {x : Gamma0 m → ZMod l} {u : ℍ → ℂ}
    (hu : Multiplier x u) : Periodic ((u ^ l) ∘ ofComplex) (1 : ℝ) := by
  let a : Gamma0 m := ⟨ModularGroup.T, Gamma0_mem.mpr (by simp [ModularGroup.T])⟩
  have hp : ∀ z : ℍ, (u ^ l) (ModularGroup.T ^ ((1 : ℕ) : ℤ) • z) = (u ^ l) z := by
    intro z
    rw [Nat.cast_one, zpow_one, Pi.pow_apply, Pi.pow_apply]
    change u (a.val • z) ^ l = u z ^ l
    rw [hu a, mul_pow, phase_power, one_mul]
  simpa only [Nat.cast_one] using periodic_of_shift (d := 1) hp

private lemma positive : 0 < (l : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)

private lemma mdiff {u : ℍ → ℂ} (hu : Regular u) : MDiff u :=
  UpperHalfPlane.mdifferentiable_iff.mpr fun z hz => (hu z hz).differentiableAt.differentiableWithinAt

private lemma Sums.pow {t : ℂ} {F : ℂ⟦X⟧} {a : ℂ} (h : Sums t F a) (n : ℕ) :
    Sums t (F ^ n) (a ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using sums_one t
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h

private lemma expansion {x : Gamma0 m → ZMod l} {u : ℍ → ℂ} {F : ℂ⟦X⟧}
    (hu : Regular u) (ht : Multiplier x u) (hf : AtInfinity (fun z => u z ^ l) F) :
    PowerSeries.expand l (NeZero.ne l) F = qExpansion l u ^ l := by
  have hb := bounded_root hf
  obtain ⟨C, hC, hs⟩ := hf
  apply sub_eq_zero.mp
  apply sums_zero (positive (l := l)) hC
  intro z hz
  have tpow : parameter z = Periodic.qParam l z ^ l := by
    have hn : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
    dsimp only [parameter, Periodic.qParam]
    rw [Complex.ofReal_natCast, ← Complex.exp_nat_mul]
    congr 1
    field_simp <;> ring
  have first := hs z hz
  rw [tpow] at first
  have hf := (sums_expand l (NeZero.ne l) _ _ _).mpr first
  have hg : Sums (Periodic.qParam l z) (qExpansion l u) (u z) :=
    UpperHalfPlane.hasSum_qExpansion positive (wide_period ht) (mdiff hu) hb z
  unfold Sums at hf ⊢
  simpa only [map_sub, sub_mul, sub_self] using hf.sub (Sums.pow hg l)

private lemma root_ratio {A B : ℂ⟦X⟧} (hb : B ≠ 0) (he : A ^ l = B ^ l) :
    ∃ c : ℂ, A = c • B := by
  let K := FractionRing (ℂ⟦X⟧)
  let j := algebraMap (ℂ⟦X⟧) K
  have hj : Function.Injective j := IsFractionRing.injective _ _
  let i := j.comp PowerSeries.C
  have hi : Function.Injective i := hj.comp PowerSeries.C_injective
  have hn : j B ≠ 0 := fun h => hb (hj (h.trans (map_zero j).symm))
  have hp : (j A / j B) ^ l = 1 := by
    rw [div_pow, ← map_pow, ← map_pow, he, div_self]
    exact fun h => pow_ne_zero l hb (hj (h.trans (map_zero j).symm))
  have hz : IsPrimitiveRoot (i (root l)) l := root_primitive.map_of_injective hi
  obtain ⟨n, _, h⟩ := hz.eq_pow_of_pow_eq_one hp
  refine ⟨root l ^ n, hj ?_⟩
  rw [PowerSeries.smul_eq_C_mul, map_mul]
  change j A = i (root l ^ n) * j B
  rw [map_pow]
  exact (div_eq_iff hn).mp h.symm

private lemma regular_power {x : Gamma0 m → ZMod l} {u : ℍ → ℂ}
    (hu : Regular u) (hb : IsBoundedAtImInfty u) (ht : Multiplier x u) :
    AtInfinity (fun z => u z ^ l) (qExpansion 1 (u ^ l)) := by
  have hd : MDiff (u ^ l) :=
    UpperHalfPlane.mdifferentiable_iff.mpr
      ((UpperHalfPlane.mdifferentiable_iff.mp (mdiff hu)).pow _)
  have b : IsBoundedAtImInfty (u ^ l) :=
    (boundedAtImInftySubalgebra ℂ).pow_mem hb l
  refine ⟨0, le_rfl, fun z _ => ?_⟩
  simpa only [smul_eq_mul, Periodic.qParam, Complex.ofReal_one, div_one, Pi.pow_apply,
    Sums, parameter] using
    UpperHalfPlane.hasSum_qExpansion zero_lt_one (short_period ht) hd b z

private lemma nonvanishing {x : Gamma0 m → ZMod l} {u : ℍ → ℂ}
    (hu : Regular u) (hb : IsBoundedAtImInfty u) (ht : Multiplier x u) (hn : u ≠ 0) :
    Nonvanishing u := by
  have p := wide_period ht
  have ha : AnalyticOnNhd ℂ (cuspFunction l u) (Metric.ball 0 1) := fun _ hz =>
    (differentiableOn_cuspFunction_ball positive p (mdiff hu) hb).analyticAt
      (Metric.isOpen_ball.mem_nhds hz)
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
  rcases (ha 0 h0).eventually_eq_zero_or_eventually_ne_zero with h | h
  · have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected h0 h
    exfalso
    apply hn
    funext z
    have hq : Periodic.qParam l z ∈ Metric.ball (0 : ℂ) 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using
        Periodic.norm_qParam_lt_one (positive (l := l)) z.im_pos
    have hh := he hq
    rw [eq_cuspFunction z (positive (l := l)).ne' p] at hh
    exact hh
  · have ht' : Tendsto (fun z : ℍ => Periodic.qParam l z) atImInfty (𝓝[≠] 0) :=
      (Periodic.qParam_tendsto positive).comp tendsto_coe_atImInfty
    obtain ⟨D,hD⟩ := (atImInfty_mem _).mp (ht'.eventually h)
    refine ⟨max 0 D, le_max_left _ _, fun z hz => ?_⟩
    have hh : cuspFunction l u (Periodic.qParam l z) ≠ 0 :=
      hD z ((le_max_right 0 D).trans hz.le)
    rwa [eq_cuspFunction z (positive (l := l)).ne' p] at hh

private def roots (x : Gamma0 m → ZMod l) : Submodule ℂ (ℕ → ℂ) where
  carrier := {f | ∃ u : ℍ → ℂ, Regular u ∧ IsBoundedAtImInfty u ∧ CuspGrowth u ∧
    Multiplier x u ∧ qExpansion l u = PowerSeries.mk f}
  zero_mem' := by
    refine ⟨0, fun _ _ => analyticAt_const, zero_form_isBoundedAtImInfty, growth_const 0,
      fun g z => ?_, ?_⟩
    · simp
    · rw [qExpansion_zero]
      apply PowerSeries.ext
      intro n
      simp only [PowerSeries.coeff_mk, map_zero, Pi.zero_apply]
  add_mem' := by
    rintro f g ⟨u, hu, bu, gu, tu, ef⟩ ⟨v, hv, bv, gv, tv, eg⟩
    refine ⟨u + v, fun z hz => (hu z hz).add (hv z hz),
      (boundedAtImInftySubalgebra ℂ).add_mem bu bv, growth_add gu gv, ?_, ?_⟩
    · intro a z
      rw [Pi.add_apply, tu a, tv a, Pi.add_apply, mul_add]
    · have au := analyticAt_cuspFunction_zero positive (wide_period tu) (mdiff hu) bu
      have av := analyticAt_cuspFunction_zero positive (wide_period tv) (mdiff hv) bv
      rw [qExpansion_add au av, ef, eg]
      apply PowerSeries.ext
      intro n
      rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Pi.add_apply]
  smul_mem' := by
    rintro c f ⟨u, hu, bu, gu, tu, ef⟩
    refine ⟨c • u, fun z hz => analyticAt_const.mul (hu z hz),
      (boundedAtImInftySubalgebra ℂ).smul_mem bu c, growth_mul (growth_const c) gu, ?_, ?_⟩
    · intro a z
      rw [Pi.smul_apply, tu a, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
    · have au := analyticAt_cuspFunction_zero positive (wide_period tu) (mdiff hu) bu
      rw [qExpansion_smul au, ef]
      apply PowerSeries.ext
      intro n
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Pi.smul_apply]

private lemma coeff_mk (A : ℂ⟦X⟧) : PowerSeries.mk (fun n => PowerSeries.coeff n A) = A := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk]

private lemma exists_formal {x : Gamma0 m → ZMod l} {F : ℂ⟦X⟧} (hx : Represents x F) :
    ∃ f : ℕ → ℂ, f ≠ 0 ∧
      PowerSeries.expand l (NeZero.ne l) F = PowerSeries.mk f ^ l := by
  obtain ⟨u, hu, ⟨C, hC, h⟩, _, hf, ht⟩ := hx
  refine ⟨fun n => PowerSeries.coeff n (qExpansion l u), ?_, ?_⟩
  · obtain ⟨z, hz⟩ := high C hC
    intro he
    have eq : qExpansion l u = 0 := by
      apply PowerSeries.ext
      intro n
      rw [map_zero]
      exact congrFun he n
    have hz' := (qExpansion_eq_zero_iff positive (wide_period ht) (mdiff hu)
      (bounded_root hf)).mp eq
    exact h z hz (congrFun hz' z)
  · rw [coeff_mk]
    exact expansion hu ht hf

private lemma mem_roots (x : Gamma0 m → ZMod l) (f : ℕ → ℂ) :
    f ∈ roots x ↔ f = 0 ∨ ∃ F, Represents x F ∧
      PowerSeries.expand l (NeZero.ne l) F = PowerSeries.mk f ^ l := by
  constructor
  · rintro ⟨u,hu,bu,gu,tu,eq⟩
    by_cases h : u = 0
    · left
      rw [h, qExpansion_zero] at eq
      funext n
      simpa only [PowerSeries.coeff_mk, map_zero, Pi.zero_apply] using
        congrArg (PowerSeries.coeff n) eq.symm
    · right
      have hf := regular_power hu bu tu
      exact ⟨qExpansion 1 (u ^ l), ⟨u, hu, nonvanishing hu bu tu h, gu, hf, tu⟩,
        (expansion hu tu hf).trans (congrArg (fun A : ℂ⟦X⟧ => A ^ l) eq)⟩
  · rintro (rfl | ⟨F, ⟨u,hu,⟨C,hC,h⟩,gu,hf,tu⟩, he⟩)
    · exact (roots x).zero_mem
    have bu := bounded_root hf
    have ne : qExpansion l u ≠ 0 := by
      obtain ⟨z, hz⟩ := high C hC
      intro eq
      exact h z hz (congrFun ((qExpansion_eq_zero_iff positive (wide_period tu)
        (mdiff hu) bu).mp eq) z)
    obtain ⟨c, hc⟩ := root_ratio ne (he.symm.trans (expansion hu tu hf))
    have mem : (fun n => PowerSeries.coeff n (qExpansion l u)) ∈ roots x :=
      ⟨u, hu, bu, gu, tu, (coeff_mk _).symm⟩
    have eq : f = c • (fun n => PowerSeries.coeff n (qExpansion l u)) := by
      funext n
      simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, Pi.smul_apply] using
        congrArg (PowerSeries.coeff n) hc
    exact eq.symm ▸ (roots x).smul_mem c mem

end KummerRootSpaces

open KummerRootSpaces

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro m hm l hl
  exact ⟨fun _ _ h => additive h, fun _ _ _ _ h k => product h k,
    fun _ _ _ h k => KummerRootSpaces.unique h k, fun _ _ h => exists_formal h,
    roots, mem_roots⟩

end
