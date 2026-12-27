import OMAReductions.R_mo_265431_R1_H4_R2

-- Credit: @qtyan0721. AI assistance: OpenAI Codex (GPT-6).
-- Source: https://lefttosolve.com/p/mo-265431 (Cameron-Lyons, note 2952672).
-- Tail integral formula: Rockafellar and Uryasev, Conditional Value-at-Risk
-- for General Loss Distributions, J. Banking & Finance 26 (2002), Theorem 10.

/-!
A finite mixture of upper and lower tail integrals in place of the unknown
functional. The only parameters to find are finitely many levels and weights.
This uses the exact change of ranks after centering. No discrete rotation model
or limit in the number of grid points is involved.

For example, one candidate to test is a decreasing-then-increasing density
on 24 equal rank intervals, in units of 1/1000:
1204 1131 1041 974 719 719 713 713 713 713 713 713
713 713 713 713 713 713 713 754 867 867 1588 1599.
Use the minimum times the mean, positive drops times upper tails, and
positive rises times lower tails. Scale all coefficients by 1600.
This example is not asserted to satisfy the first hypothesis.
-/

namespace OMA.R_mo_265431_R1_H4_R2_H1_R2
open OMA.S_mo_265431 MeasureTheory Filter Set Topology
open scoped ENNReal Real

/-- Find a finite list of levels and nonnegative coefficients for a
single real integral inequality on centered functions on the circle.
T p f is the integral over the top p fraction, including fractional ties.
The corresponding lower-tail integral is -T p (-f). -/
def H1 : Prop :=
  let T := fun (p : ℝ) (f : ℝ → ℝ) =>
    sInf (Set.range fun s : ℝ => p*s + ∫ x, max (f x - s) 0 ∂angleLaw)
  ∃ (n : ℕ) (p w v : Fin n → ℝ),
    (∀ i, 0 ≤ p i ∧ p i ≤ 1 ∧ 0 ≤ w i ∧ 0 ≤ v i) ∧
    let K := ∑ i, (w i + v i) * p i
    let L := fun f : ℝ → ℝ => ∑ i, (w i * T (p i) f - v i * T (p i) (-f))
    0 < K ∧
    ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f (2 * Real.pi) →
      (∫ x, f x • Complex.exp ((x : ℂ) * Complex.I) ∂angleLaw) = 0 →
      let u := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
      let g := fun θ x : ℝ => max (f x) (f (x - θ))
      let d := fun θ => ∫ x, g θ x - f x ∂angleLaw
      let a := fun θ => (2 : ℝ) • (∫ x, g θ x • u x ∂angleLaw)
      let H := fun θ x => g θ x - (a θ * star (u x)).re
      (∫ θ, K * ‖a θ‖ + 4 * d θ - L (H θ) ∂angleLaw) ≤ -L f

/-- The one-sided stability estimate for upper-tail integrals.
The offset r is arbitrary. Taking r=0 gives L¹ continuity. Taking r
to majorize f-g gives the one-sided uniform bound with constant p. -/
def H2 : Prop :=
  let T := fun (p : ℝ) (f : ℝ → ℝ) =>
    sInf (Set.range fun s : ℝ => p*s + ∫ x, max (f x - s) 0 ∂angleLaw)
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    T p (fun _ => 0) = 0 ∧
    ∀ f g : ℝ → ℝ, Integrable f angleLaw → Integrable g angleLaw → ∀ r : ℝ,
      T p f ≤ T p g + p*r + ∫ x, max (f x - g x - r) 0 ∂angleLaw

lemma tailIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) : Integrable f angleLaw :=
  ((hf.integrableOn_Icc (a := 0) (b := 2*π)).mono_set Ico_subset_Icc_self).smul_measure
    ENNReal.ofReal_ne_top

lemma familyIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {f : ℝ → ℝ → E} (h : Continuous (Function.uncurry f)) :
    Continuous (fun t => ∫ x, f t x ∂angleLaw) := by
  simp only [angleLaw,integral_smul_measure,← integral_Icc_eq_integral_Ico]
  exact continuous_const.smul (continuous_parametric_integral_of_continuous h isCompact_Icc)

lemma tailFamily (q : ℝ) (S : (ℝ → ℝ) → ℝ)
    (h : ∀ f g : ℝ → ℝ, Integrable f angleLaw → Integrable g angleLaw → ∀ r : ℝ,
      S f ≤ S g + q*r + ∫ x, max (f x - g x - r) 0 ∂angleLaw)
    {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun t => S (F t)) := by
  have cf (t : ℝ) : Continuous (F t) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hi (t : ℝ) := tailIntegrable (cf t)
  rw [continuous_iff_continuousAt]
  intro t
  let B := fun y x => max (F y x - F t x - 0) 0
  let A := fun y x => max (F t x - F y x - 0) 0
  have hb : Continuous (fun y => ∫ x, B y x ∂angleLaw) := by
    apply familyIntegral
    exact ((hF.sub ((cf t).comp continuous_snd)).sub continuous_const).sup continuous_const
  have ha : Continuous (fun y => ∫ x, A y x ∂angleLaw) := by
    apply familyIntegral
    exact ((((cf t).comp continuous_snd).sub hF).sub continuous_const).sup continuous_const
  have lo : Tendsto (fun y => S (F t) - ∫ x, A y x ∂angleLaw) (𝓝 t) (𝓝 (S (F t))) := by
    have hca : Continuous (fun y => S (F t) - ∫ x, A y x ∂angleLaw) :=
      continuous_const.sub ha
    simpa [A] using (hca.continuousAt (x := t)).tendsto
  have up : Tendsto (fun y => S (F t) + ∫ x, B y x ∂angleLaw) (𝓝 t) (𝓝 (S (F t))) := by
    have hcb : Continuous (fun y => S (F t) + ∫ x, B y x ∂angleLaw) :=
      continuous_const.add hb
    simpa [B] using (hcb.continuousAt (x := t)).tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo up
  · intro y
    apply sub_le_iff_le_add.mpr
    simpa only [A, mul_zero, add_zero] using h (F t) (F y) (hi t) (hi y) 0
  · intro y
    simpa only [B, mul_zero, add_zero] using h (F y) (F t) (hi y) (hi t) 0

lemma mixProperties (T : ℝ → (ℝ → ℝ) → ℝ)
    (ht : ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      T p (fun _ => 0) = 0 ∧
      ∀ f g : ℝ → ℝ, Integrable f angleLaw → Integrable g angleLaw → ∀ r : ℝ,
        T p f ≤ T p g + p*r + ∫ x, max (f x - g x - r) 0 ∂angleLaw)
    {n : ℕ} (p w v : Fin n → ℝ) (hw : ∀ i, 0 ≤ p i ∧ p i ≤ 1 ∧ 0 ≤ w i ∧ 0 ≤ v i) :
    let K := ∑ i, (w i + v i) * p i
    let L := fun f : ℝ → ℝ => ∑ i, (w i * T (p i) f - v i * T (p i) (-f))
    L (fun _ => 0) = 0 ∧
    (∀ f g : ℝ → ℝ, Continuous f → Continuous g → ∀ r : ℝ, (∀ x, f x ≤ g x + r) →
      L f ≤ L g + K*r) ∧
    (∀ F : ℝ → ℝ → ℝ, Continuous (Function.uncurry F) → Continuous (fun t => L (F t))) := by
  intro K L
  have ht' (i : Fin n) := ht (p i) (hw i).1 (hw i).2.1
  refine ⟨?_,?_,?_⟩
  · apply Finset.sum_eq_zero
    intro i _
    simp only [show (-(fun _ : ℝ => (0:ℝ))) = (fun _ => 0) by ext; simp,
      (ht' i).1,mul_zero,sub_zero]
  · intro f g hf hg r hr
    have mono (i : Fin n) (a b : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
        (hab : ∀ x, a x ≤ b x+r) : T (p i) a ≤ T (p i) b + p i * r := by
      have hz : (fun x => max (a x - b x - r) 0) = fun _ => 0 := by
        ext x
        exact max_eq_right (by linarith [hab x])
      have hh := (ht' i).2 a b (tailIntegrable ha) (tailIntegrable hb) r
      simp only [hz,integral_zero,add_zero] at hh
      exact hh
    unfold L K
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h1 := mul_le_mul_of_nonneg_left (mono i f g hf hg hr) (hw i).2.2.1
    have h2 := mul_le_mul_of_nonneg_left (mono i (-g) (-f) hg.neg hf.neg
      (fun x => by simp only [Pi.neg_apply]; linarith [hr x])) (hw i).2.2.2
    linarith
  · intro F hF
    unfold L
    apply continuous_finsetSum
    intro i _
    exact (continuous_const.mul (tailFamily _ _ (ht' i).2 hF)).sub
      (continuous_const.mul (tailFamily _ _ (ht' i).2 (F := fun t => -F t) hF.neg))

lemma extendPrice (P : (ℝ → ℝ) → Prop) (R : (ℝ → ℝ) → ℝ) (C : ℝ) (hc : 0 ≤ C)
    (hn : ∀ f, P f → 0 ≤ R f)
    (hl : ∀ f g, P f → P g → ∀ r : ℝ, (∀ x, |f x - g x| ≤ r) → R f ≤ R g + C*r) :
    ∃ V : (ℝ → ℝ) → ℝ, (∀ f, P f → V f = R f) ∧ (∀ f, 0 ≤ V f) ∧
      ∀ f g : ℝ → ℝ, ∀ r : ℝ, (∀ x, |f x-g x| ≤ r) → V f ≤ V g+C*r := by
  let S := fun f : ℝ → ℝ => {z : ℝ | ∃ (g : ℝ → ℝ) (r : ℝ),
    P g ∧ (∀ x, |f x-g x| ≤ r) ∧ z = R g+C*r}
  have nn (f) : ∀ z ∈ S f, 0 ≤ z := by
    rintro _ ⟨g,r,hg,h,rfl⟩
    exact add_nonneg (hn g hg) (mul_nonneg hc ((abs_nonneg _).trans (h 0)))
  refine ⟨fun f => sInf (S f), ?_, ?_, ?_⟩
  · intro f hf
    have h : R f ∈ S f := ⟨f,0,hf,fun _ => by simp, by ring⟩
    apply le_antisymm (csInf_le ⟨0,nn f⟩ h)
    refine le_csInf ⟨_,h⟩ ?_
    rintro _ ⟨g,r,hg,hh,rfl⟩
    exact hl f g hf hg r hh
  · intro f
    rcases eq_empty_or_nonempty (S f) with h|h
    · simp [h]
    · exact le_csInf h (nn f)
  · intro f g r h
    have hr : 0 ≤ r := (abs_nonneg _).trans (h 0)
    rcases eq_empty_or_nonempty (S g) with hg|hg
    · have hf : S f = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨k,s,hk,h',rfl⟩
        have hz : R k+C*(s+r) ∈ S g := by
          refine ⟨k,s+r,hk,fun x => ?_,rfl⟩
          rw [abs_le]
          constructor <;> linarith [(abs_le.mp (h x)).1,(abs_le.mp (h x)).2,
            (abs_le.mp (h' x)).1,(abs_le.mp (h' x)).2]
        rw [hg] at hz
        exact hz
      simp [hf,hg,mul_nonneg hc hr]
    · rw [← sub_le_iff_le_add]
      apply le_csInf hg
      rintro _ ⟨k,s,hk,h',rfl⟩
      have hz : R k+C*(s+r) ∈ S f := by
        refine ⟨k,s+r,hk,fun x => ?_,rfl⟩
        rw [abs_le]
        constructor <;> linarith [(abs_le.mp (h x)).1,(abs_le.mp (h x)).2,
          (abs_le.mp (h' x)).1,(abs_le.mp (h' x)).2]
      have hv : sInf (S f) ≤ R k+C*(s+r) := csInf_le ⟨0,nn f⟩ hz
      linarith

set_option maxHeartbeats 800000 in
lemma finish (L : (ℝ → ℝ) → ℝ) (K : ℝ) (hK : 0 < K)
    (hz : L (fun _ => 0) = 0)
    (hl : ∀ f g : ℝ → ℝ, Continuous f → Continuous g → ∀ r : ℝ,
      (∀ x, f x ≤ g x + r) → L f ≤ L g + K*r)
    (hcont : ∀ F : ℝ → ℝ → ℝ, Continuous (Function.uncurry F) →
      Continuous (fun t => L (F t)))
    (h :
    ∀ f : ℝ → ℝ, Continuous f → Function.Periodic f (2 * Real.pi) →
      (∫ x, f x • Complex.exp ((x : ℂ) * Complex.I) ∂angleLaw) = 0 →
      let u := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)
      let g := fun θ x : ℝ => max (f x) (f (x - θ))
      let d := fun θ => ∫ x, g θ x - f x ∂angleLaw
      let a := fun θ => (2 : ℝ) • (∫ x, g θ x • u x ∂angleLaw)
      let H := fun θ x => g θ x - (a θ * star (u x)).re
      (∫ θ, K * ‖a θ‖ + 4 * d θ - L (H θ) ∂angleLaw) ≤ -L f) :
    OMA.R_mo_265431_R1_H4_R2.H1 := by
  let P := fun f : ℝ → ℝ => Continuous f ∧ BddAbove (range f)
  let peak := fun f : ℝ → ℝ => sSup (range f)
  let R := fun f => K * peak f - L f
  have upper {f} (hf : P f) (x) : f x ≤ peak f := le_csSup hf.2 (mem_range_self x)
  have hn : ∀ f, P f → 0 ≤ R f := by
    intro f hf
    have hh := hl f (fun _ => 0) hf.1 continuous_const (peak f)
      (fun x => by simpa using upper hf x)
    unfold R
    linarith
  have hL : ∀ f g, P f → P g → ∀ r : ℝ,
      (∀ x, |f x-g x| ≤ r) → R f ≤ R g+2*K*r := by
    intro f g hf hg r hr
    have hp : peak f ≤ peak g + r := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨x,rfl⟩
      linarith [upper hg x,(abs_le.mp (hr x)).2]
    have hm := hl g f hg.1 hf.1 r (fun x => by linarith [(abs_le.mp (hr x)).1])
    unfold R
    linarith [mul_le_mul_of_nonneg_left hp hK.le]
  obtain ⟨V,he,hv,hlip⟩ := extendPrice P R (2*K) (by positivity) hn hL
  refine ⟨V,2*K,by positivity,?_,hv,hlip,?_⟩
  · rw [he _ ⟨continuous_const,by simp⟩]
    simp [R,peak,hz]
  intro f hf hp hc u g d a H
  have pf : P f := ⟨hf,(hp.compact_of_continuous (by positivity) hf).bddAbove⟩
  have hu : Continuous u := by unfold u; fun_prop
  have hd : Continuous d := by
    unfold d
    apply familyIntegral
    unfold Function.uncurry g
    fun_prop
  have ha : Continuous a := by
    refine Continuous.smul (f := fun _ => (2:ℝ))
      (g := fun t : ℝ => ∫ x, g t x • u x ∂angleLaw) continuous_const ?_
    apply familyIntegral
    unfold Function.uncurry g
    fun_prop
  have hH : Continuous (Function.uncurry H) := by
    unfold Function.uncurry H g
    refine Continuous.sub (by fun_prop) ?_
    exact Complex.continuous_re.comp ((ha.comp continuous_fst).mul (hu.comp continuous_snd).star)
  have hLe (t x : ℝ) : H t x ≤ peak f + ‖a t‖ := by
    have h1 : g t x ≤ peak f := max_le (upper pf x) (upper pf _)
    have h2 := Complex.abs_re_le_norm (a t * star (u x))
    rw [norm_mul,norm_star,show ‖u x‖=1 from Complex.norm_exp_ofReal_mul_I x,mul_one] at h2
    unfold H
    linarith [(abs_le.mp h2).1]
  have ph (t : ℝ) : P (H t) := by
    refine ⟨hH.comp (continuous_const.prodMk continuous_id),peak f + ‖a t‖,?_⟩
    rintro _ ⟨x,rfl⟩
    exact hLe t x
  let J := fun t => K * ‖a t‖ + 4 * d t - L (H t)
  have hj : Continuous J :=
    ((continuous_const.mul ha.norm).add (continuous_const.mul hd)).sub (hcont H hH)
  have hJ : (∫ t, J t ∂angleLaw) ≤ -L f := h f hf hp hc
  let M := fun t => K * peak f + J t
  have mb (t : ℝ) : V (H t)+4*d t ≤ M t := by
    have hm : peak (H t) ≤ peak f + ‖a t‖ := by
      apply csSup_le (range_nonempty _)
      rintro _ ⟨x,rfl⟩
      exact hLe t x
    rw [he _ (ph t)]
    unfold R M J
    linarith [mul_le_mul_of_nonneg_left hm hK.le]
  have mi : Integrable M angleLaw := tailIntegrable (continuous_const.add hj : Continuous M)
  have m0 : 0 ≤ᵐ[angleLaw] M := by
    filter_upwards with t
    have dn : 0 ≤ d t := integral_nonneg fun x => sub_nonneg.mpr (le_max_left _ _)
    exact (add_nonneg (hv _) (mul_nonneg (by norm_num) dn)).trans (mb t)
  apply le_trans (b := ∫⁻ t, ENNReal.ofReal (M t) ∂angleLaw)
  · exact lintegral_mono fun t => ENNReal.ofReal_le_ofReal (mb t)
  rw [← ofReal_integral_eq_lintegral_ofReal mi m0,he f pf]
  apply ENNReal.ofReal_le_ofReal
  unfold M R
  rw [integral_add (f := fun _ : ℝ => K * peak f) (g := J) (integrable_const _) (tailIntegrable hj), integral_const,
    probReal_univ,one_smul]
  linarith

theorem main : H1 → H2 → OMA.R_mo_265431_R1_H4_R2.H1 := by
  intro hr ht
  let T := fun (p : ℝ) (f : ℝ → ℝ) =>
    sInf (Set.range fun s : ℝ => p*s + ∫ x, max (f x - s) 0 ∂angleLaw)
  unfold H1 at hr
  obtain ⟨n,p,w,v,hw,hk,h⟩ := hr
  have props := mixProperties T ht p w v hw
  exact finish (fun f => ∑ i, (w i * T (p i) f - v i * T (p i) (-f)))
    (∑ i, (w i+v i)*p i) hk props.1 props.2.1 props.2.2 h

end OMA.R_mo_265431_R1_H4_R2_H1_R2
