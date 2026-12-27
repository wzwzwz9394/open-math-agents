import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "A smooth three-torus diffeomorphism with simple
Lebesgue spectrum" (2026), repo https://github.com/openai/math,
commit 3344da59991ed94f9ba711217b29c1d760badfa6, path lean/OAI/Dynamics/ThreeTorus,
license Apache-2.0.
Statement wp-banach-s-problem-is-there-an-ergodic-system-with-simple-lebesgue-spectrum credited to
@biondadave; reduction R1 also adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6.
This closed atomic reduction tree packages the 35-module (1.66 MB) formal proof of
`exists_physical_basis` together with a direct bridge to `R1.H1` into 4 reductions and 5 leaf
proofs (each <= 420 KB).
-/


-- === MOD: OAI.Dynamics.ThreeTorus.TensorPackets ===
section

namespace OAI

/-! Good-arc cutoffs, scalar and tensor packet constructors, fiber insertion, and initial dense tests. -/

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace ThreeTorus

lemma sharp_cutoff_integral_bound {δ t : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ)
    (hu : δ+t < 1/2) {b : ℝ → ℝ} (hbc : Continuous b) (_hbs : HasCompactSupport b)
    (hb : ∀ x, 0 ≤ b x ∧ b x ≤ 1)
    (hone : ∀ x ∈ Icc (δ+t) (1-δ-t), b x = 1) :
    (∫ x in Ioo (0:ℝ) 1, (1-b x)^2) ≤ 2*δ+2*t := by
  have hbint : IntegrableOn (fun x : ℝ => b x^2) (Ioo (0:ℝ) 1) :=
    (hbc.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hlower : 1-2*δ-2*t ≤ ∫ x in Ioo (0:ℝ) 1, b x^2 := by
    calc
      _ = ∫ x in Icc (δ+t) (1-δ-t), (1:ℝ) := by
        simp only [integral_const,Measure.restrict_apply_univ,smul_eq_mul,mul_one,
          Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0 ≤ 1-δ-t-(δ+t))]
        ring
      _ = ∫ x in Icc (δ+t) (1-δ-t), b x^2 := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        dsimp only
        rw [hone x hx,one_pow]
      _ ≤ ∫ x in Ioo (0:ℝ) 1, b x^2 := by
        apply setIntegral_mono_set hbint (.of_forall fun _ => sq_nonneg _)
        exact .of_forall fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (0:ℝ) 1) :=
    continuous_const.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  calc
    _ ≤ ∫ x in Ioo (0:ℝ) 1, 1-b x^2 := by
      apply setIntegral_mono_on
        ((continuous_const.sub hbc).pow 2 |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hi.sub hbint) measurableSet_Ioo
      intro x _
      change (1-b x)^2 ≤ 1-b x^2
      nlinarith [(hb x).1,(hb x).2]
    _ = 1-∫ x in Ioo (0:ℝ) 1, b x^2 := by rw [integral_sub hi hbint]; simp
    _ ≤ _ := by linarith

/-- Smooth compact arc cutoffs with arbitrarily small excess over the ACTUAL
complement length. The standard neutral 4δ estimate is not sharp enough here. -/
theorem exists_sharp_arc_cutoff {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 < t)
    (hu : δ+t < 1/2) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ Ioo δ (1-δ) ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ Icc (δ+t) (1-δ-t), χ x = 1) ∧
      (∫ x in Ioo (0:ℝ) 1, (1-χ x)^2) ≤ 2*δ+2*t := by
  let b : ContDiffBump (1/2:ℝ) := ⟨1/2-δ-t,1/2-δ-t/2,by linarith,by linarith⟩
  have hs : tsupport (b : ℝ → ℝ) ⊆ Ioo δ (1-δ) := by
    intro x hx
    rw [b.tsupport_eq] at hx
    change |x-1/2| ≤ 1/2-δ-t/2 at hx
    have hh := abs_le.mp hx
    constructor <;> linarith
  have hone : ∀ x ∈ Icc (δ+t) (1-δ-t), b x = 1 := by
    intro x hx
    apply b.one_of_mem_closedBall
    change |x-1/2| ≤ 1/2-δ-t
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2]
  refine ⟨b,b.contDiff,b.hasCompactSupport,hs,fun x => ⟨b.nonneg,b.le_one⟩,hone,?_⟩
  exact sharp_cutoff_integral_bound ht hδ hu b.continuous b.hasCompactSupport
    (fun _ => ⟨b.nonneg,b.le_one⟩) hone

lemma circle_cutoff_squared_error {χ : ℝ → ℝ}
    (_hc : HasCompactSupport χ) (hs : support χ ⊆ Ioo (0:ℝ) 1)
    (_hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) :
    (∫ x, (1-(periodize_periodic χ).lift x)^2 ∂AddCircle.haarAddCircle) =
      ∫ x in Ioo (0:ℝ) 1, (1-χ x)^2 := by
  have he := AddCircle.integral_preimage 1 0
    (fun x : UnitAddCircle => (1-(periodize_periodic χ).lift x)^2)
  simp only [zero_add,AddCircle.volume_eq_smul_haarAddCircle,ENNReal.ofReal_one,one_smul] at he
  rw [← he,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  change (1-periodize χ x)^2 = (1-χ x)^2
  rw [periodize_eq_on_unit hs ⟨hx.1.le,hx.2.le⟩]

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma cylinderTorusCutoff_scalar (χ : ℝ → ℝ) (p : UnitAddCircle × UnitAddCircle) :
    cylinderTorusCutoff (fun q => χ q.1) p = (periodize_periodic χ).lift p.1 := by
  rcases p with ⟨p,q⟩
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective p
  subst p
  rfl

/-- A common scalar good-arc cutoff produces literal smooth input packets;
all data are fixed before any passage integer is chosen. -/
theorem exists_scalar_cutoff_packets {ι : Type*}
    (m : ι → ℤ) (hm : ∀ i, m i ≠ 0)
    (C : ι → UnitAddCircle × UnitAddCircle → ℂ)
    (hCc : ∀ i, Continuous (C i))
    (hCs : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => C i (p.1,p.2)))
    {χ : ℝ → ℝ} (hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < 1/2)
    (hχI : tsupport χ ⊆ Ioo δ (1-δ))
    (V : ℝ → ℝ) (hVp : Periodic V 1)
    (hVs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hVd : ∀ x ∈ Ioo δ (1-δ), 0 < deriv V x) :
    ∃ F : PassagePackets ι, F.m=m ∧ F.V=V ∧ F.GoodArc δ ∧
      (∀ i p, F.A i p = ((periodize_periodic χ).lift p.1:ℂ)*C i p) ∧
      ∀ i a x, F.A₀ i a x = (χ x:ℂ)*C i ((x:UnitAddCircle),a) := by
  obtain ⟨l,u,R,hdl,hlu,hud,hR,hKI,hbuffer⟩ := compact_inside_buffered_interval
    hχc (by linarith : δ < 1-δ) hχI
  have hs : CylinderSmooth (fun p : ℝ × UnitAddCircle => χ p.1) := hχs.comp contDiff_fst
  have hc : HasCompactSupport (fun p : ℝ × UnitAddCircle => χ p.1) := scalar_cylinder_compact hχc
  have hso : support (fun p : ℝ × UnitAddCircle => χ p.1) ⊆ Ioo (0:ℝ) (0+1) ×ˢ univ := by
    intro p hp
    have h := hχI (subset_tsupport χ hp)
    exact ⟨⟨hδ.trans_lt h.1,by linarith [h.2]⟩,mem_univ _⟩
  have hsi : support (fun p : ℝ × UnitAddCircle => χ p.1) ⊆ Ioc l u ×ˢ univ :=
    fun p hp => ⟨hKI (subset_tsupport χ hp),mem_univ _⟩
  let F := cutoffPackets m hm C hCc hCs (fun _ p => χ p.1) (fun _ => hs) (fun _ => hc)
    0 l u R (fun _ => hso) (fun _ => hsi) (hδ.trans hdl.le) (by linarith) hlu.le hR
    V hVp hVs (fun x hx => hVd x (hbuffer hx))
  refine ⟨F,rfl,rfl,⟨rfl,hdl,hud,hVd⟩,?_,fun _ _ _ => rfl⟩
  intro i p
  change (cylinderTorusCutoff (fun q => χ q.1) p:ℂ)*C i p = _
  rw [cylinderTorusCutoff_scalar]

lemma scalar_packets_reflection {ι : Type*} (F : PassagePackets ι)
    {τ : ι → ι} {m : ι → ℤ} {C : ι → UnitAddCircle × UnitAddCircle → ℂ}
    {χ : ℝ → ℝ} (hm : F.m=m) (hmi : ∀ i, m (τ i) = -m i)
    (hc : ∀ i p, C (τ i) p = conj (C i p))
    (hA : ∀ i p, F.A i p = ((periodize_periodic χ).lift p.1:ℂ)*C i p)
    (hA₀ : ∀ i a x, F.A₀ i a x = (χ x:ℂ)*C i ((x:UnitAddCircle),a)) :
    F.Reflection τ := by
  constructor
  · simpa only [hm] using hmi
  · intro i p; rw [hA,hA,hc]; simp only [map_mul,Complex.conj_ofReal]
  · intro i a x; rw [hA₀,hA₀,hc]; simp only [map_mul,Complex.conj_ofReal]

end ThreeTorus
end
end

section

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ComplexConjugate
namespace ThreeTorus

lemma tensor_filter_reflection {c : TensorIndex →₀ ℂ} (hc : ∀ k, c (-k)=conj (c k))
    (P : TensorIndex → Prop) [DecidablePred P] (hP : ∀ k, P (-k) ↔ P k) :
    ∀ k, (c.filter P) (-k)=conj ((c.filter P) k) := by
  intro k
  simp only [Finsupp.filter_apply,hP,hc,apply_ite,map_zero]
  split_ifs <;> rfl

lemma tensorAngular_reflection {c : TensorIndex →₀ ℂ} (hc : ∀ k, c (-k)=conj (c k)) :
    ∀ k, tensorAngular c (-k)=conj (tensorAngular c k) :=
  tensor_filter_reflection hc _ (fun _ => by simp)
lemma tensorMiddle_reflection {c : TensorIndex →₀ ℂ} (hc : ∀ k, c (-k)=conj (c k)) :
    ∀ k, tensorMiddle c (-k)=conj (tensorMiddle c k) :=
  tensor_filter_reflection hc _ (fun _ => by simp)
lemma tensorLast_reflection {c : TensorIndex →₀ ℂ} (hc : ∀ k, c (-k)=conj (c k)) :
    ∀ k, tensorLast c (-k)=conj (tensorLast c k) :=
  tensor_filter_reflection hc _ (fun _ => by simp)

def tensorSupportNeg {c : TensorIndex →₀ ℂ} (hc : ∀ k, c (-k)=conj (c k)) :
    ↥c.support → ↥c.support := fun k => ⟨-k.val,by
      rw [Finsupp.mem_support_iff,hc]
      exact (map_ne_zero (starRingEnd ℂ)).mpr (Finsupp.mem_support_iff.mp k.property)⟩

lemma tensorSupportNeg_involutive {c : TensorIndex →₀ ℂ} (hc : ∀ k, c (-k)=conj (c k)) :
    Involutive (tensorSupportNeg hc) := fun _ => Subtype.ext (neg_neg _)

/-- Literal smooth packets of a finite tensor polynomial after a cyclic
coordinate change. The unused old coordinate is not silently discarded. -/
theorem exists_rotated_tensor_packets (c : TensorIndex →₀ ℂ)
    (hc : ∀ k, c (-k)=conj (c k)) (a b d : Fin 3)
    (hn : ∀ k ∈ c.support, k a ≠ 0)
    {χ : ℝ → ℝ} (hχs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχc : HasCompactSupport χ) {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < 1/2)
    (hχI : tsupport χ ⊆ Ioo δ (1-δ))
    (V : ℝ → ℝ) (hVp : Periodic V 1)
    (hVs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hVd : ∀ x ∈ Ioo δ (1-δ), 0 < deriv V x) :
    ∃ F : PassagePackets ↥c.support, F.V=V ∧ F.GoodArc δ ∧
      F.Reflection (tensorSupportNeg hc) ∧
      (∀ k, F.m k=k.val a) ∧
      ∀ x, finitePacketVector F.m F.A x = ((periodize_periodic χ).lift x.2.1:ℂ)*
        ∑ k ∈ c.support, c k*(fourier (k a) x.1*fourier (k b) x.2.1*fourier (k d) x.2.2) := by
  let C : ↥c.support → UnitAddCircle × UnitAddCircle → ℂ :=
    fun k ua => c k.val*fourier (k.val b) ua.1*fourier (k.val d) ua.2
  have hCc k : Continuous (C k) := by dsimp [C]; fun_prop
  have hCs k : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => C k (p.1,p.2)) :=
    (contDiff_const.mul ((smooth_fourier_lift (k.val b)).comp contDiff_fst)).mul
      ((smooth_fourier_lift (k.val d)).comp contDiff_snd)
  obtain ⟨F,hFm,hFV,hFg,hFA,hFA₀⟩ := exists_scalar_cutoff_packets
    (fun k : ↥c.support => k.val a) (fun k => hn k.val k.property) C hCc hCs
    hχs hχc hδ hd hχI V hVp hVs hVd
  have hCr k p : C (tensorSupportNeg hc k) p=conj (C k p) := by
    simp only [C,tensorSupportNeg,hc,Pi.neg_apply,fourier_neg,map_mul]
  have hFr := scalar_packets_reflection F hFm (fun _ => rfl) hCr hFA hFA₀
  refine ⟨F,hFV,hFg,hFr,fun _ => congrFun hFm _,?_⟩
  intro x
  simp only [finitePacketVector,packet,hFA,hFm,C]
  rw [Finset.mul_sum]
  change (∑ k ∈ c.support.attach, _) = _
  refine (Finset.sum_congr rfl (fun k _ => ?_)).trans
    (Finset.sum_attach c.support (fun k => ((periodize_periodic χ).lift x.2.1:ℂ)*
      (c k*(fourier (k a) x.1*fourier (k b) x.2.1*fourier (k d) x.2.2))))
  ring

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

lemma tensorPolynomial_add (c d : TensorIndex →₀ ℂ) :
    tensorPolynomial (c+d) = fun x => tensorPolynomial c x+tensorPolynomial d x := by
  funext x
  simp only [tensorPolynomial_eq,comp_apply,multiTrigPolynomial_add]
  rfl

lemma tensorPolynomial_filter (c : TensorIndex →₀ ℂ) (p : TensorIndex → Prop)
    [DecidablePred p] (x : TripleTorus) :
    tensorPolynomial (c.filter p) x = ∑ k ∈ c.support, if p k then c k*tensorCharacter k x else 0 := by
  classical
  simp only [tensorPolynomial,Finsupp.sum,Finsupp.support_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : p k <;> simp [h]

lemma tensorCharacter_angular_integral (k : TensorIndex) (ua : UnitAddCircle × UnitAddCircle) :
    (∫ θ, tensorCharacter k (θ,ua) ∂phaseHaar) =
      if k 0=0 then fourier (k 1) ua.1*fourier (k 2) ua.2 else 0 := by
  simp only [tensorCharacter,integral_mul_const,integral_fourier_haar]
  split_ifs <;> simp_all

lemma tensorAngular_eq_remove_mean (c : TensorIndex →₀ ℂ) (x : TripleTorus) :
    tensorPolynomial (tensorAngular c) x =
      tensorPolynomial c x-∫ θ, tensorPolynomial c (θ,x.2) ∂phaseHaar := by
  classical
  have hsplit : ∀ k, (if k 0≠0 then c k*tensorCharacter k x else 0) =
      c k*tensorCharacter k x-c k*(if k 0=0 then fourier (k 1) x.2.1*fourier (k 2) x.2.2 else 0) := by
    intro k
    by_cases hk : k 0=0
    · simp [hk,tensorCharacter]
    · simp [hk]
  rw [tensorAngular,tensorPolynomial_filter]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib]
  congr 1
  change _ = ∫ θ, ∑ k ∈ c.support, c k*tensorCharacter k (θ,x.2) ∂phaseHaar
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul,tensorCharacter_angular_integral]
  · intro k _
    exact (continuous_const.mul ((tensorCharacter_continuous k).comp
      (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

lemma tensorAngular_fiber_energy_le (c : TensorIndex →₀ ℂ) {B : ℝ} (_hB : 0 ≤ B)
    (hc : ∀ x, ‖tensorPolynomial c x‖ ≤ B) (ua : UnitAddCircle × UnitAddCircle) :
    (∫ θ, ‖tensorPolynomial (tensorAngular c) (θ,ua)‖^2 ∂phaseHaar) ≤ B^2 := by
  have hcont : Continuous (fun θ => tensorPolynomial c (θ,ua)) :=
    (tensorPolynomial_continuous c).comp (continuous_id.prodMk continuous_const)
  simp_rw [tensorAngular_eq_remove_mean]
  have hf := hcont.memLp_of_hasCompactSupport (p := 2) (μ := phaseHaar) (HasCompactSupport.of_compactSpace _)
  refine (integral_sq_sub_mean_le hf).trans ?_
  have he : (∫ θ : UnitAddCircle, B^2 ∂phaseHaar) = B^2 := by simp
  rw [← he]
  apply integral_mono (hcont.norm.pow 2 |>.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _)
  intro θ
  exact pow_le_pow_left₀ (norm_nonneg _) (hc (θ,ua)) 2

/-- Exact constant-one angular cutoff bound; it is the actual lost arc length,
not four times that length, which appears in the preparation error. -/
lemma tensorAngular_cutoff_energy (c : TensorIndex →₀ ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ x, ‖tensorPolynomial c x‖ ≤ B) {χ : UnitAddCircle → ℝ} (hχ : Continuous χ) :
    (∫ x : TripleTorus, ‖tensorPolynomial (tensorAngular c) x-
      (χ x.2.1:ℂ)*tensorPolynomial (tensorAngular c) x‖^2 ∂tripleVolume) ≤
      B^2 * ∫ u, (1-χ u)^2 ∂phaseHaar := by
  let f := tensorPolynomial (tensorAngular c)
  have hfc : Continuous f := tensorPolynomial_continuous _
  have he (x : TripleTorus) : ‖f x-(χ x.2.1:ℂ)*f x‖^2 = (1-χ x.2.1)^2*‖f x‖^2 := by
    rw [show f x-(χ x.2.1:ℂ)*f x = ((1-χ x.2.1:ℝ):ℂ)*f x by push_cast; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  change (∫ x : TripleTorus, ‖f x-(χ x.2.1:ℂ)*f x‖^2 ∂tripleVolume) ≤ _
  simp_rw [he]
  have hi : Integrable (fun x : TripleTorus => (1-χ x.2.1)^2*‖f x‖^2) tripleVolume :=
    (((continuous_const.sub (hχ.comp (continuous_fst.comp continuous_snd))).pow 2).mul
      (hfc.norm.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_prod_symm _ hi]
  simp_rw [integral_const_mul]
  calc
    _ ≤ ∫ ua, (1-χ ua.1)^2*B^2 ∂slowVolume := by
      apply integral_mono (by simpa only [integral_const_mul] using hi.integral_prod_right)
        ((((continuous_const.sub (hχ.comp continuous_fst)).pow 2).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
      intro ua
      exact mul_le_mul_of_nonneg_left (tensorAngular_fiber_energy_le c hB hc ua) (sq_nonneg _)
    _ = _ := by
      rw [integral_prod]
      · simp only [integral_const,probReal_univ,one_smul]
        rw [integral_mul_const,mul_comm]
      · exact (((continuous_const.sub (hχ.comp continuous_fst)).pow 2).mul continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma neutralCircleCutoff_squared_error {δ : ℝ} (cut : LawCutoffs δ)
    (hδ : 0 < δ) (hd : δ < 1/8) :
    (∫ a, (1-neutralCircleCutoff cut a)^2 ∂phaseHaar) ≤ 4*δ := by
  have hs : support cut.ψ ⊆ Ioo (0:ℝ) 1 := fun x hx => by
    have hh := cut.ψ_support (subset_tsupport _ hx)
    exact ⟨hδ.trans hh.1,by linarith [hh.2]⟩
  change (∫ a, (1-(periodize_periodic cut.ψ).lift a)^2 ∂phaseHaar) ≤ _
  rw [circle_cutoff_squared_error cut.ψ_compact hs (fun x => ⟨cut.ψ_nonneg x,cut.ψ_le_one x⟩)]
  have hh := sharp_cutoff_integral_bound hδ hδ.le (by linarith : δ+δ < 1/2)
    cut.ψ_smooth.continuous cut.ψ_compact (fun x => ⟨cut.ψ_nonneg x,cut.ψ_le_one x⟩)
    (by simpa only [two_mul,sub_sub] using cut.ψ_one)
  linarith

lemma uniform_slow_cutoff_energy {f : TripleTorus → ℂ} (hf : Continuous f)
    {B : ℝ} (_hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B)
    {χ : UnitAddCircle → ℝ} (hχ : Continuous χ) :
    physicalError f (fun x => (χ x.2.1:ℂ)*f x) ≤
      B^2*(∫ u, (1-χ u)^2 ∂phaseHaar) := by
  have he (x : TripleTorus) : ‖f x-(χ x.2.1:ℂ)*f x‖^2 = (1-χ x.2.1)^2*‖f x‖^2 := by
    rw [show f x-(χ x.2.1:ℂ)*f x = ((1-χ x.2.1:ℝ):ℂ)*f x by push_cast; ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold physicalError
  simp_rw [he]
  calc
    _ ≤ ∫ x : TripleTorus, (1-χ x.2.1)^2*B^2 ∂tripleVolume := by
      apply integral_mono
        (((continuous_const.sub (hχ.comp (continuous_fst.comp continuous_snd))).pow 2).mul (hf.norm.pow 2)
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (((continuous_const.sub (hχ.comp (continuous_fst.comp continuous_snd))).pow 2).mul continuous_const
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      intro x
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2) (sq_nonneg _)
    _ = _ := by
      rw [integral_prod]
      · simp only [integral_const,probReal_univ,one_smul]
        rw [integral_prod]
        · simp only [integral_const,probReal_univ,one_smul]
          rw [integral_mul_const,mul_comm]
        · exact (((continuous_const.sub (hχ.comp continuous_fst)).pow 2).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact (((continuous_const.sub (hχ.comp (continuous_fst.comp continuous_snd))).pow 2).mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma tensorMiddle_coords {c : TensorIndex →₀ ℂ} (H : UnitAddCircle → UnitAddCircle) (x : TripleTorus) :
    (∑ k ∈ (tensorMiddle c).support, tensorMiddle c k*(fourier (k 1) (passageChart H x).1 *
      fourier (k 2) (passageChart H x).2.1 * fourier (k 0) (passageChart H x).2.2)) =
      tensorPolynomial (tensorMiddle c) x := by
  classical
  unfold tensorPolynomial Finsupp.sum
  apply Finset.sum_congr rfl
  intro k hk
  have hh := Finsupp.mem_support_iff.mp hk
  have hk0 : k 0=0 := by
    simpa only [tensorMiddle,Finsupp.filter_apply] using
      (show k 0=0 from by
        by_contra hn
        exact hh (by simp [tensorMiddle,hn]))
  simp only [tensorCharacter,passageChart,circleThetaShear,circleCycle,Equiv.trans_apply,Equiv.coe_fn_mk,hk0,fourier_zero,one_mul,mul_one]

lemma tensorLast_coords {c : TensorIndex →₀ ℂ} (H J : UnitAddCircle → UnitAddCircle) (x : TripleTorus) :
    (∑ k ∈ (tensorLast c).support, tensorLast c k*(fourier (k 2) (passageChart J (passageChart H x)).1 *
      fourier (k 0) (passageChart J (passageChart H x)).2.1 *
      fourier (k 1) (passageChart J (passageChart H x)).2.2)) = tensorPolynomial (tensorLast c) x := by
  classical
  unfold tensorPolynomial Finsupp.sum
  apply Finset.sum_congr rfl
  intro k hk
  have hh := Finsupp.mem_support_iff.mp hk
  have hk01 : k 0=0 ∧ k 1=0 := by
    by_contra hn
    exact hh (by simp [tensorLast,hn])
  simp only [tensorCharacter,passageChart,circleThetaShear,circleCycle,Equiv.trans_apply,Equiv.coe_fn_mk,hk01.1,hk01.2,fourier_zero,one_mul,mul_one]

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

def rotatedTensor (c : TensorIndex →₀ ℂ) (a b d : Fin 3) (x : TripleTorus) : ℂ :=
  ∑ k ∈ c.support, c k*(fourier (k a) x.1*fourier (k b) x.2.1*fourier (k d) x.2.2)
def tensorBudget (c : TensorIndex →₀ ℂ) : ℝ := ∑ k ∈ c.support, ‖c k‖
lemma tensorBudget_nonneg (c : TensorIndex →₀ ℂ) : 0 ≤ tensorBudget c :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)
lemma rotatedTensor_continuous (c : TensorIndex →₀ ℂ) (a b d : Fin 3) :
    Continuous (rotatedTensor c a b d) := by
  unfold rotatedTensor
  apply continuous_finsetSum
  intro k _
  fun_prop
lemma rotatedTensor_norm_le (c : TensorIndex →₀ ℂ) (a b d : Fin 3) (x : TripleTorus) :
    ‖rotatedTensor c a b d x‖ ≤ tensorBudget c := by
  apply (norm_sum_le _ _).trans_eq
  simp only [norm_mul,fourier_apply,Circle.norm_coe,mul_one,tensorBudget]

lemma exists_tensor_cutoff_family (c : TensorIndex →₀ ℂ)
    (hc : ∀ k, c (-k)=conj (c k)) (a b d : Fin 3)
    (hn : ∀ k ∈ c.support, k a ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ < 1/8) (cut : LawCutoffs δ)
    (V : ℝ → ℝ) (hp : Periodic V 1) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hv : ∀ x ∈ Ioo δ (1-δ), 0 < deriv V x) :
    ∃ P : RealPacketFamily, P.data.V=V ∧ P.data.GoodArc δ ∧
      physicalError (rotatedTensor c a b d) P.vector ≤ 4*δ*(tensorBudget c)^2 := by
  obtain ⟨P,hPV,hPg,hPr,_hPm,hPv⟩ := exists_rotated_tensor_packets c hc a b d hn
    cut.ψ_smooth cut.ψ_compact hδ.le (by linarith : δ < 1/2) cut.ψ_support V hp hs hv
  let F : RealPacketFamily := ⟨↥c.support,inferInstance,P,tensorSupportNeg hc,
    tensorSupportNeg_involutive hc,hPr⟩
  refine ⟨F,hPV,hPg,?_⟩
  have he : F.vector = fun x => (neutralCircleCutoff cut x.2.1:ℂ)*rotatedTensor c a b d x := funext hPv
  rw [he]
  apply (uniform_slow_cutoff_energy (rotatedTensor_continuous c a b d)
    (tensorBudget_nonneg c) (rotatedTensor_norm_le c a b d) (continuous_neutralCircleCutoff cut)).trans
  have h := mul_le_mul_of_nonneg_left (neutralCircleCutoff_squared_error cut hδ hd)
    (sq_nonneg (tensorBudget c))
  nlinarith

lemma tensorAngular_nonzero {c : TensorIndex →₀ ℂ} {k : TensorIndex}
    (hk : k ∈ (tensorAngular c).support) : k 0 ≠ 0 := by
  have hh := Finsupp.mem_support_iff.mp hk
  intro hn
  exact hh (by simp [tensorAngular,hn])
lemma tensorMiddle_nonzero {c : TensorIndex →₀ ℂ} {k : TensorIndex}
    (hk : k ∈ (tensorMiddle c).support) : k 1 ≠ 0 := by
  classical
  have hh := Finsupp.mem_support_iff.mp hk
  intro hn
  exact hh (by simp [tensorMiddle,hn])

lemma tensor_split_vector (c : TensorIndex →₀ ℂ) (x : TripleTorus) :
    tensorPolynomial c x=tensorPolynomial (tensorAngular c) x+
      tensorPolynomial (tensorMiddle c) x+tensorPolynomial (tensorLast c) x := by
  have hs := congrArg (fun q => tensorPolynomial q x) (tensor_split c)
  unfold tensorPolynomial at hs
  rw [Finsupp.sum_add_index' (by simp) (by intros; ring),
    Finsupp.sum_add_index' (by simp) (by intros; ring)] at hs
  exact hs.symm
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma continuous_triple_memLp {f : TripleTorus → ℂ} (hf : Continuous f) : MemLp f 2 tripleVolume :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma exists_cutoff_loss_budget (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, δ < η → 4*δ*B^2 < ε^2 := by
  refine ⟨ε^2/(4*(B^2+1)),by positivity,?_⟩
  intro δ hd
  have hh := (lt_div_iff₀ (by positivity : 0 < 4*(B^2+1))).1 hd
  by_cases hδ : 0 ≤ δ
  · nlinarith [sq_nonneg B]
  · have : δ < 0 := lt_of_not_ge hδ
    have : 4*δ*B^2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg B)
    exact this.trans_lt (sq_pos_of_pos he)

/-- Two literal neutral passages convert both retained slow Fourier components
into nonzero angular packets. The F list alone is kept orthogonal. All objects,
cutoffs and bounds are fixed before their respective passage integer choices. -/
theorem exists_two_slow_insertions (F H : RealPacketFamily) (hmi : Injective F.data.m)
    {δ : ℝ} (hδ : 0 ≤ δ) (hgF : F.data.GoodArc δ) (hgH : H.data.GoodArc δ) (hV : H.data.V=F.data.V)
    (c : TensorIndex →₀ ℂ) (hc0 : c 0=0) (hcr : ∀ k, c (-k)=conj (c k))
    (Q : PhysicalJetData) (frame : PhysicalFrame)
    {ε κ ζ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hζ : 0 < ζ) :
    ∃ F' H' : RealPacketFamily, ∃ α : Equiv.Perm TripleTorus, ∃ frame' : PhysicalFrame,
      Continuous α ∧ MeasurePreserving α tripleVolume tripleVolume ∧
      frame'.chart=frame.chart.trans α ∧ H'.data.V=F'.data.V ∧ Injective F'.data.m ∧
      (∃ δ' : ℝ, 0 < δ' ∧ δ' < 1/8 ∧ δ' < κ ∧ F'.data.GoodArc δ' ∧ H'.data.GoodArc δ') ∧
      Q.Close ζ frame F.data.V frame' F'.data.V ∧
      physicalDist F.vector (F'.vector ∘ α) < ε ∧
      physicalDist (fun x => H.vector x+tensorPolynomial (tensorMiddle c) x+tensorPolynomial (tensorLast c) x)
        (H'.vector ∘ α) < ε ∧
      (∫ z, |F'.density z-F.density z| ∂phaseHaar) < ε := by
  classical
  let e := ε/4
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨η,hη,hηe⟩ := exists_cutoff_loss_budget (tensorBudget (tensorMiddle c)) he
  obtain ⟨s,F₁,H₁,hF₁V,hH₁V,hF₁g,hH₁g,hsδ,hsjet,hF₁i,hsF,hsH,hsp⟩ :=
    exists_neutral_families F H hmi hδ hgF hgH hV Q frame he hη (half_pos hζ)
  obtain ⟨P₁,hP₁V,hP₁g,hP₁e⟩ := exists_tensor_cutoff_family (tensorMiddle c)
    (tensorMiddle_reflection hcr) 1 2 0 (fun _ => tensorMiddle_nonzero)
    s.δpos s.δsmall s.cut s.final.V s.final.periodic s.final.smooth_speed s.good.2.2.2
  let K := H₁.append P₁ s.δpos.le hH₁g hP₁g (hP₁V.trans hH₁V.symm)
  have hKg : K.data.GoodArc s.δ := H₁.data.append_good P₁.data s.δpos.le hH₁g hP₁g (hP₁V.trans hH₁V.symm)
  have hKV : K.data.V=F₁.data.V := hH₁V.trans hF₁V.symm
  obtain ⟨η₂,hη₂,hη₂e⟩ := exists_cutoff_loss_budget (tensorBudget (tensorLast c)) he
  obtain ⟨t,F₂,H₂,hF₂V,hH₂V,hF₂g,hH₂g,htδ,htjet,hF₂i,htF,htH,htp⟩ :=
    exists_neutral_families F₁ K hF₁i s.δpos.le hF₁g hKg hKV Q (s.nextFrame frame)
      he (lt_min hκ hη₂) (half_pos hζ)
  obtain ⟨P₂,hP₂V,hP₂g,hP₂e⟩ := exists_tensor_cutoff_family (tensorLast c)
    (tensorLast_reflection hcr) 2 0 1 (fun _ => tensorLast_nonzero hc0)
    t.δpos t.δsmall t.cut t.final.V t.final.periodic t.final.smooth_speed t.good.2.2.2
  let H' := H₂.append P₂ t.δpos.le hH₂g hP₂g (hP₂V.trans hH₂V.symm)
  have hscont : Continuous s.chart := continuous_passageChart (s.geometry.Hcontinuous s.n)
  have htcont : Continuous t.chart := continuous_passageChart (t.geometry.Hcontinuous t.n)
  have hsmp : MeasurePreserving s.chart tripleVolume tripleVolume := measurePreserving_passageChart (s.geometry.Hcontinuous s.n).measurable
  have htmp : MeasurePreserving t.chart tripleVolume tripleVolume := measurePreserving_passageChart (t.geometry.Hcontinuous t.n).measurable
  refine ⟨F₂,H',s.chart.trans t.chart,t.nextFrame (s.nextFrame frame),htcont.comp hscont,htmp.comp hsmp,rfl,
    hH₂V.trans hF₂V.symm,hF₂i,⟨t.δ,t.δpos,t.δsmall,htδ.trans_le (min_le_left _ _),hF₂g,?_⟩,?_,?_,?_,?_⟩
  · exact H₂.data.append_good P₂.data t.δpos.le hH₂g hP₂g (hP₂V.trans hH₂V.symm)
  · have hh := hsjet.trans htjet
    convert hh using 1; simp [show ζ/2+ζ/2=ζ by ring]
  · have htF' : physicalDist (F₁.vector ∘ s.chart) (F₂.vector ∘ (s.chart.trans t.chart)) < e := by
      change physicalDist (F₁.vector ∘ s.chart) ((F₂.vector ∘ t.chart) ∘ s.chart) < e
      rwa [physicalDist_continuous_comp s.chart hscont hsmp]
    have hh := physicalDist_triangle F.vector_memLp (continuous_triple_memLp (F₁.continuous_vector.comp hscont))
      (continuous_triple_memLp (F₂.continuous_vector.comp (htcont.comp hscont)))
    exact (hh.trans_lt (add_lt_add hsF htF')).trans_le (by dsimp [e]; linarith)
  · have hm : (rotatedTensor (tensorMiddle c) 1 2 0 ∘ s.chart)=tensorPolynomial (tensorMiddle c) :=
      funext (tensorMiddle_coords (s.geometry.H s.n))
    have hl : (rotatedTensor (tensorLast c) 2 0 1 ∘ (s.chart.trans t.chart))=tensorPolynomial (tensorLast c) :=
      funext (tensorLast_coords (s.geometry.H s.n) (t.geometry.H t.n))
    have hP₁ : physicalDist (tensorPolynomial (tensorMiddle c)) (P₁.vector ∘ s.chart) < e := by
      rw [← hm,physicalDist_continuous_comp s.chart hscont hsmp]
      exact (physicalDist_lt_iff _ _ he).2 (hP₁e.trans_lt (hηe _ hsδ))
    have hP₂ : physicalDist (tensorPolynomial (tensorLast c)) (P₂.vector ∘ (s.chart.trans t.chart)) < e := by
      rw [← hl,physicalDist_continuous_comp (s.chart.trans t.chart) (htcont.comp hscont) (htmp.comp hsmp)]
      exact (physicalDist_lt_iff _ _ he).2 (hP₂e.trans_lt (hη₂e _ (htδ.trans_le (min_le_right _ _))))
    have hK : physicalDist (fun x => H.vector x+tensorPolynomial (tensorMiddle c) x) (K.vector ∘ s.chart) < e+e := by
      have hh := physicalDist_add_le H.vector_memLp (continuous_triple_memLp (H₁.continuous_vector.comp hscont))
        (continuous_triple_memLp (tensorPolynomial_continuous (tensorMiddle c))) (continuous_triple_memLp (P₁.continuous_vector.comp hscont))
      have hv := H₁.append_vector P₁ s.δpos.le hH₁g hP₁g (hP₁V.trans hH₁V.symm)
      change K.vector = _ at hv
      rw [hv]
      exact hh.trans_lt (add_lt_add hsH hP₁)
    have hT : physicalDist (K.vector ∘ s.chart) (H₂.vector ∘ (s.chart.trans t.chart)) < e := by
      change physicalDist (K.vector ∘ s.chart) ((H₂.vector ∘ t.chart) ∘ s.chart) < e
      rwa [physicalDist_continuous_comp s.chart hscont hsmp]
    have hKH : physicalDist (fun x => H.vector x+tensorPolynomial (tensorMiddle c) x)
        (H₂.vector ∘ (s.chart.trans t.chart)) < (e+e)+e :=
      (physicalDist_triangle (continuous_triple_memLp (H.continuous_vector.add (tensorPolynomial_continuous (tensorMiddle c))))
        (continuous_triple_memLp (K.continuous_vector.comp hscont))
        (continuous_triple_memLp (H₂.continuous_vector.comp (htcont.comp hscont)))).trans_lt (add_lt_add hK hT)
    have hh := physicalDist_add_le (continuous_triple_memLp (H.continuous_vector.add (tensorPolynomial_continuous (tensorMiddle c))))
      (continuous_triple_memLp (H₂.continuous_vector.comp (htcont.comp hscont)))
      (continuous_triple_memLp (tensorPolynomial_continuous (tensorLast c)))
      (continuous_triple_memLp (P₂.continuous_vector.comp (htcont.comp hscont)))
    have hv := H₂.append_vector P₂ t.δpos.le hH₂g hP₂g (hP₂V.trans hH₂V.symm)
    change H'.vector = _ at hv
    rw [hv]
    convert hh.trans_lt (add_lt_add hKH hP₂) using 1 <;> first | rfl | (simp only [e]; ring)
  · have hh := densityDist_triangle F₂.density_integrable F₁.density_integrable F.density_integrable
    have ht := hh.trans_lt (add_lt_add htp hsp)
    dsimp [e] at ht
    linarith
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma physicalDist_le_of_uniform {f g : TripleTorus → ℂ} (hf : Continuous f) (hg : Continuous g)
    {e : ℝ} (he : 0 ≤ e) (h : ∀ x, ‖f x-g x‖ ≤ e) : physicalDist f g ≤ e := by
  have hh : physicalDist f g^2 ≤ e^2 := by
    rw [physicalDist_sq,physicalError]
    calc
      _ ≤ ∫ _x : TripleTorus, e^2 ∂tripleVolume :=
        integral_mono (((hf.sub hg).norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _)
          (fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
      _ = _ := by simp
  nlinarith [physicalDist_nonneg f g]

lemma small_angular_loss {δ e t : ℝ} (hδ : 0 ≤ δ) (hd : δ < 1/2)
    (he : 0 < e) (hem : e ≤ 1/8) (ht : 0 < t) (htm : t ≤ e^2) :
    (1+e)^2*(2*δ+2*t) < (Real.sqrt (2*δ)+5*e)^2 := by
  have hs : 0 ≤ Real.sqrt (2*δ) := Real.sqrt_nonneg _
  have hss : (Real.sqrt (2*δ))^2=2*δ := Real.sq_sqrt (by positivity)
  have hs1 : Real.sqrt (2*δ) ≤ 1 := (Real.sqrt_le_iff).2 ⟨by norm_num,by linarith⟩
  have he2 : e^2 ≤ e/8 := by nlinarith
  have hm : (1+e)*(Real.sqrt (2*δ)+2*e) < Real.sqrt (2*δ)+5*e := by
    have hh := mul_le_mul_of_nonneg_left hs1 he.le
    nlinarith
  have hn : 0 ≤ (1+e)*(Real.sqrt (2*δ)+2*e) := by positivity
  have hb : 2*δ+2*t ≤ (Real.sqrt (2*δ)+2*e)^2 := by
    nlinarith [mul_nonneg hs he.le]
  have hmul := mul_le_mul_of_nonneg_left hb (sq_nonneg (1+e))
  have hsq := sq_lt_sq₀ hn (by positivity : 0 ≤ Real.sqrt (2*δ)+5*e) |>.2 hm
  rw [mul_pow] at hsq
  exact hmul.trans_lt hsq

/-- The INITIAL cutoff costs the exact old complement square root. Both slow
components are retained as the very same finite real tensor polynomial. -/
theorem exists_initial_tensor_test {h : TripleTorus → ℂ} (hh : Continuous h)
    (hr : ∀ x, conj (h x)=h x) (hc : ∫ x, h x ∂tripleVolume=0) (hb : ∀ x, ‖h x‖ ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ < 1/2)
    (V : ℝ → ℝ) (hp : Periodic V 1) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hv : ∀ x ∈ Ioo δ (1-δ), 0 < deriv V x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : TensorIndex →₀ ℂ, c 0=0 ∧ (∀ k, c (-k)=conj (c k)) ∧
      ∃ H : RealPacketFamily, H.data.V=V ∧ H.data.GoodArc δ ∧
      physicalDist h (fun x => H.vector x+tensorPolynomial (tensorMiddle c) x+tensorPolynomial (tensorLast c) x)
        < Real.sqrt (2*δ)+ε := by
  classical
  let e := min (ε/8) (1/8)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have hem : e ≤ 1/8 := min_le_right _ _
  have heε : 8*e ≤ ε := by have := min_le_left (ε/8) (1/8); dsimp [e]; linarith
  obtain ⟨c,hc0,hcr,hce⟩ := exists_real_centered_tensor hh hr hc he
  let t := min (e^2) ((1/2-δ)/2)
  have ht : 0 < t := lt_min (sq_pos_of_pos he) (by linarith)
  have hdt : δ+t < 1/2 := by have := min_le_right (e^2) ((1/2-δ)/2); dsimp [t]; linarith
  obtain ⟨χ,hχs,hχc,hχI,hχb,_hχ1,hχe⟩ := exists_sharp_arc_cutoff hδ ht hdt
  obtain ⟨P,hPV,hPg,hPr,_hPm,hPv⟩ := exists_rotated_tensor_packets (tensorAngular c)
    (tensorAngular_reflection hcr) 0 1 2 (fun _ => tensorAngular_nonzero)
    hχs hχc hδ hd hχI V hp hs hv
  let H : RealPacketFamily := ⟨_,inferInstance,P,tensorSupportNeg (tensorAngular_reflection hcr),
    tensorSupportNeg_involutive _,hPr⟩
  refine ⟨c,hc0,hcr,H,hPV,hPg,?_⟩
  have hχsupp : support χ ⊆ Ioo (0:ℝ) 1 := fun x hx => by
    have hx := hχI (subset_tsupport _ hx)
    exact ⟨hδ.trans_lt hx.1,by linarith [hx.2]⟩
  have hχcont : Continuous ((periodize_periodic χ).lift) :=
    continuous_of_continuous_lift (by simpa only [Periodic.lift_coe] using (contDiff_periodize hχs hχc).continuous)
  have hHv : H.vector = fun x => ((periodize_periodic χ).lift x.2.1:ℂ)*tensorPolynomial (tensorAngular c) x := by
    funext x
    exact hPv x
  have hcb (x : TripleTorus) : ‖tensorPolynomial c x‖ ≤ 1+e := by
    have ht := norm_le_norm_add_norm_sub (h x) (tensorPolynomial c x)
    linarith [hb x,hce x]
  have hA : physicalDist (tensorPolynomial (tensorAngular c)) H.vector < Real.sqrt (2*δ)+5*e := by
    apply (physicalDist_lt_iff _ _ (by positivity)).2
    rw [hHv]
    have htE := tensorAngular_cutoff_energy c (by positivity : 0 ≤ 1+e) hcb hχcont
    have hl := circle_cutoff_squared_error hχc hχsupp hχb
    rw [hl] at htE
    exact htE.trans_lt ((mul_le_mul_of_nonneg_left hχe (sq_nonneg (1+e))).trans_lt
      (small_angular_loss hδ hd he hem ht (min_le_left _ _)))
  have hpoly : physicalDist h (tensorPolynomial c) ≤ e := physicalDist_le_of_uniform hh
    (tensorPolynomial_continuous c) he.le (fun x => (hce x).le)
  let K := fun x => H.vector x+tensorPolynomial (tensorMiddle c) x+tensorPolynomial (tensorLast c) x
  have hKc : Continuous K := (H.continuous_vector.add (tensorPolynomial_continuous _)).add (tensorPolynomial_continuous _)
  have hAK : physicalDist (tensorPolynomial c) K = physicalDist (tensorPolynomial (tensorAngular c)) H.vector := by
    have hcFun := funext (tensor_split_vector c)
    rw [hcFun]
    change physicalDist (fun x => (tensorPolynomial (tensorAngular c) x+tensorPolynomial (tensorMiddle c) x)+tensorPolynomial (tensorLast c) x)
      (fun x => (H.vector x+tensorPolynomial (tensorMiddle c) x)+tensorPolynomial (tensorLast c) x) = _
    rw [physicalDist_add_right,physicalDist_add_right]
  have hsum := physicalDist_triangle (continuous_triple_memLp hh) (continuous_triple_memLp (tensorPolynomial_continuous c))
    (continuous_triple_memLp hKc)
  rw [hAK] at hsum
  have hh' := hsum.trans_lt (add_lt_add_of_le_of_lt hpoly hA)
  exact hh'.trans_le (by dsimp [e] at *; linarith)
end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.Prediction ===
section

namespace OAI

/-! Laurent prediction, flat packet filling, color energies, measurable packets, reflected smoothing, and prepared pairs. -/

section

noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
namespace ThreeTorus
section FinitePacket
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma memLp_multiplyPackets {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (m : ι → ℤ) {a : UnitAddCircle → ℂ} (ha : Continuous a)
    {A : ι → UnitAddCircle × UnitAddCircle → ℂ} (hAm : ∀ i, Measurable (A i))
    (hA : ∀ i, MemLp (A i) 2 slowVolume) (i : ι) :
    MemLp (multiplyPackets φ m a A i) 2 slowVolume := by
  obtain ⟨C,hC⟩ := (isCompact_range ha).isBounded.exists_norm_le
  apply (hA i).of_le_mul (measurable_multiplyPackets hφ m ha.measurable hAm i).aestronglyMeasurable
  filter_upwards [] with ua
  exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (hC _ (mem_range_self _)) (norm_nonneg _))

lemma multiplyPackets_energy_flat {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    {m : ι → ℤ} (hm : Injective m) {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hA : ∀ i, MemLp (A i) 2 slowVolume)
    (hflat : finitePacketSpectralMeasure φ m A = phaseHaar)
    {a : UnitAddCircle → ℂ} (ha : Continuous a) :
    (∫ x, ‖finitePacketVector m (multiplyPackets φ m a A) x‖^2 ∂tripleVolume) =
      ∫ z, ‖a z‖^2 ∂phaseHaar := by
  have hpush : finitePacketSpectralMeasure φ m A = phaseHaar.withDensity (fun _ => ENNReal.ofReal (1:ℝ)) := by
    simpa only [ENNReal.ofReal_one,withDensity_const,one_smul] using hflat
  have he := multiplyPackets_spectrum hφ m measurable_const (fun _ => zero_le_one) hAm hpush ha.measurable
  simp only [one_mul] at he
  exact finitePacket_energy_density hφ hm (measurable_multiplyPackets hφ m ha.measurable hAm)
    (memLp_multiplyPackets hφ m ha hAm hA) (ha.measurable.norm.pow_const 2) (fun _ => sq_nonneg _) he

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma multiplyPackets_sub (φ : UnitAddCircle → UnitAddCircle) (m : ι → ℤ)
    (a b : UnitAddCircle → ℂ) (A : ι → UnitAddCircle × UnitAddCircle → ℂ) :
    multiplyPackets φ m (fun z => a z-b z) A =
      fun i ua => multiplyPackets φ m a A i ua - multiplyPackets φ m b A i ua := by
  funext i ua
  exact sub_mul _ _ _

lemma multiplyPackets_distance_flat {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    {m : ι → ℤ} (hm : Injective m) {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hA : ∀ i, MemLp (A i) 2 slowVolume)
    (hflat : finitePacketSpectralMeasure φ m A = phaseHaar)
    {a b : UnitAddCircle → ℂ} (ha : Continuous a) (hb : Continuous b) :
    (∫ x, ‖finitePacketVector m (multiplyPackets φ m a A) x -
      finitePacketVector m (multiplyPackets φ m b A) x‖^2 ∂tripleVolume) =
      ∫ z, ‖a z-b z‖^2 ∂phaseHaar := by
  simp_rw [← congrFun (finitePacketVector_sub m (multiplyPackets φ m a A) (multiplyPackets φ m b A))]
  rw [← multiplyPackets_sub]
  exact multiplyPackets_energy_flat hφ hm hAm hA hflat (ha.sub hb)

/-- A literal finite Laurent polynomial in the Koopman orbit of a measurable packet vector. -/
def finitePacketLaurent (φ : UnitAddCircle → UnitAddCircle) (m : ι → ℤ)
    (A : ι → UnitAddCircle × UnitAddCircle → ℂ) (c : ℤ →₀ ℂ) (x : TripleTorus) : ℂ :=
  ∑ k ∈ c.support, c k*finitePacketVector m A (twistIter φ k x)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma finitePacketLaurent_eq_multiplier (φ : UnitAddCircle → UnitAddCircle) (m : ι → ℤ)
    (A : ι → UnitAddCircle × UnitAddCircle → ℂ) (c : ℤ →₀ ℂ) (x : TripleTorus) :
    finitePacketLaurent φ m A c x =
      finitePacketVector m (multiplyPackets φ m (fun z => ∑ k ∈ c.support, c k*fourier k z) A) x := by
  simp only [finitePacketLaurent,finitePacketVector,Finset.mul_sum,packet_twistIter]
  simp only [multiplyPackets,packet]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma exists_finitePacketLaurent_approx {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    {m : ι → ℤ} (hm : Injective m) {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hA : ∀ i, MemLp (A i) 2 slowVolume)
    (hflat : finitePacketSpectralMeasure φ m A = phaseHaar)
    {a : UnitAddCircle → ℂ} (ha : Continuous a) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℤ →₀ ℂ, (∫ x, ‖finitePacketVector m (multiplyPackets φ m a A) x -
      finitePacketLaurent φ m A c x‖^2 ∂tripleVolume) < ε^2 := by
  obtain ⟨c,hc⟩ := exists_uniform_laurent ha (show 0 < ε/2 by positivity)
  refine ⟨c,?_⟩
  simp_rw [finitePacketLaurent_eq_multiplier]
  have hpoly : Continuous (fun z : UnitAddCircle => ∑ k ∈ c.support, c k*fourier k z) :=
    continuous_finsetSum _ (fun k _ => continuous_const.mul (fourier k).continuous)
  rw [multiplyPackets_distance_flat hφ hm hAm hA hflat ha hpoly]
  have hi : (∫ z, ‖a z-∑ k ∈ c.support, c k*fourier k z‖^2 ∂phaseHaar) ≤ (ε/2)^2 := by
    calc
      _ ≤ ∫ _z : UnitAddCircle, (ε/2)^2 ∂phaseHaar := by
        apply integral_mono
        · exact continuous_circle_integrable
            ((ha.sub (continuous_finsetSum _ (fun k _ => continuous_const.mul (fourier k).continuous))).norm.pow 2)
        · exact integrable_const _
        · intro z
          exact pow_le_pow_left₀ (norm_nonneg _) (hc z).le 2
      _ = _ := by simp
  exact hi.trans_lt (by nlinarith [sq_pos_of_pos hε])

end FinitePacket
end ThreeTorus
end
end

section

/-! The source's reconstruction and prediction survive whitening for the same
finite packet coefficients. The output is a literal Laurent polynomial in the
actual twist, not just membership in an abstract cyclic subspace. -/
noncomputable section
open MeasureTheory Set Function Filter
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate
namespace ThreeTorus
section FinitePacket
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

lemma multiplyPackets_whiten_reconstruct_ae {φ : UnitAddCircle → UnitAddCircle}
    (hφ : Measurable φ) (m : ι → ℤ) {p : UnitAddCircle → ℝ}
    (hp : Measurable p) (hpn : ∀ z, 0 ≤ p z)
    {A V : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, Measurable (A i))
    (hpush : finitePacketSpectralMeasure φ m A =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (p z))) (D : UnitAddCircle → ℂ) :
    finitePacketVector m (multiplyPackets φ m (fun z => D z*(Real.sqrt (p z):ℂ))
      (whitenPackets φ m p A V)) =ᵐ[tripleVolume]
      finitePacketVector m (multiplyPackets φ m D A) := by
  apply finitePacketVector_congr_ae
  intro i
  filter_upwards [whitenPackets_reconstruct (V := V) hφ m hp hpn hA hpush i] with ua hua
  dsimp only [multiplyPackets]
  rw [mul_assoc,hua]

lemma exists_whitened_laurent_approx {φ : UnitAddCircle → UnitAddCircle}
    (hφ : Measurable φ) {m : ι → ℤ} (hm : Injective m) {p : UnitAddCircle → ℝ}
    (hp : Continuous p) (hpn : ∀ z, 0 ≤ p z)
    {A V : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hVm : ∀ i, Measurable (V i))
    (hpush : finitePacketSpectralMeasure φ m A =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (p z)))
    (hflat : finitePacketSpectralMeasure φ m V = phaseHaar)
    {D : UnitAddCircle → ℂ} (hD : Continuous D) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℤ →₀ ℂ, (∫ x, ‖finitePacketVector m (multiplyPackets φ m D A) x -
      finitePacketLaurent φ m (whitenPackets φ m p A V) c x‖^2 ∂tripleVolume) < ε^2 := by
  have hWm := measurable_whitenPackets hφ m hp.measurable hAm hVm
  have hW := memLp_whitenPackets hφ m hp.measurable hpn hAm hVm hpush hflat
  have hWflat := whitenPackets_flat hφ m hp.measurable hpn hAm hVm hpush hflat
  have hDs : Continuous (fun z => D z*(Real.sqrt (p z):ℂ)) :=
    hD.mul (Complex.continuous_ofReal.comp hp.sqrt)
  obtain ⟨c,hc⟩ := exists_finitePacketLaurent_approx hφ hm hWm hW hWflat hDs hε
  refine ⟨c,?_⟩
  have he := multiplyPackets_whiten_reconstruct_ae (V := V) hφ m hp.measurable hpn hAm hpush D
  have hei : (∫ x, ‖finitePacketVector m (multiplyPackets φ m (fun z => D z*(Real.sqrt (p z):ℂ))
      (whitenPackets φ m p A V)) x - finitePacketLaurent φ m (whitenPackets φ m p A V) c x‖^2
      ∂tripleVolume) = (∫ x, ‖finitePacketVector m (multiplyPackets φ m D A) x -
      finitePacketLaurent φ m (whitenPackets φ m p A V) c x‖^2 ∂tripleVolume) := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  exact hei ▸ hc

lemma whitenPackets_distance_mass {φ : UnitAddCircle → UnitAddCircle}
    (hφ : Measurable φ) {m : ι → ℤ} (hm : Injective m) {p : UnitAddCircle → ℝ}
    (hp : Continuous p) (hpn : ∀ z, 0 ≤ p z)
    {A V : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hAm : ∀ i, Measurable (A i)) (hVm : ∀ i, Measurable (V i))
    (hA : ∀ i, MemLp (A i) 2 slowVolume)
    (hpush : finitePacketSpectralMeasure φ m A =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (p z)))
    (hflat : finitePacketSpectralMeasure φ m V = phaseHaar) :
    (∫ x, ‖finitePacketVector m (whitenPackets φ m p A V) x-finitePacketVector m A x‖^2
      ∂tripleVolume) = (∫ x, ‖finitePacketVector m A x‖^2 ∂tripleVolume)+1-
        2*(∫ z, Real.sqrt (p z) ∂phaseHaar) := by
  rw [whitenPackets_distance hφ hm hp.measurable hpn hAm hVm hA hpush hflat,
    finitePacket_energy_density hφ hm hAm hA hp.measurable hpn hpush]
  have hpI := continuous_circle_integrable hp
  have hsI := continuous_circle_integrable hp.sqrt
  have he : (fun z => (Real.sqrt (p z)-1)^2) = fun z => p z+1-2*Real.sqrt (p z) := by
    funext z
    nlinarith [Real.sq_sqrt (hpn z)]
  have hsum : Integrable (fun z => p z+1) phaseHaar := hpI.add (integrable_const 1)
  have htwice : Integrable (fun z => 2*Real.sqrt (p z)) phaseHaar := hsI.const_mul 2
  rw [he,integral_sub hsum htwice,
    integral_add hpI (integrable_const 1),integral_const_mul]
  simp

end FinitePacket
end ThreeTorus
end
end

section

/-! The literal flat coefficient, with its two pushforward measures
retained and with an arbitrarily large angular index. This permits adjoining
it to any given finite packet list without changing that list's vector. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BigOperators ComplexConjugate
namespace ThreeTorus

lemma exists_integer_period_subinterval_above {ψ : ℝ → ℝ} {l u : ℝ}
    (hlu : l < u) (hc : ContinuousOn ψ (Icc l u))
    (hmono : StrictMonoOn ψ (Icc l u)) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ 0 < m ∧ ∃ t ∈ Icc l u, l < t ∧ (m:ℝ)*(ψ t-ψ l) = 1 := by
  have hgap : 0 < ψ u-ψ l := sub_pos.mpr (hmono (left_mem_Icc.mpr hlu.le)
    (right_mem_Icc.mpr hlu.le) hlu)
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1/(ψ u-ψ l)) (B:ℝ))
  have hmB : (B:ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
  have hmpos : (0:ℝ) < m := lt_of_le_of_lt (Nat.cast_nonneg B) hmB
  have hmnat : 0 < m := Nat.cast_pos.mp hmpos
  have hsmall : 1/(m:ℝ) < ψ u-ψ l := (one_div_lt hmpos hgap).2
    (lt_of_le_of_lt (le_max_left _ _) hm)
  have hrange : ψ l+1/(m:ℝ) ∈ Icc (ψ l) (ψ u) :=
    ⟨by linarith [one_div_pos.mpr hmpos], by linarith⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hlu.le hc hrange
  have hlt : l < t := by
    by_contra hh
    have htl : t = l := le_antisymm (le_of_not_gt hh) ht.1
    rw [htl] at he
    linarith [one_div_pos.mpr hmpos]
  refine ⟨m,by exact_mod_cast hmB,hmnat,t,ht,hlt,?_⟩
  rw [he]
  calc
    (m:ℝ)*(ψ l+1/(m:ℝ)-ψ l) = (m:ℝ)*(1/(m:ℝ)) := by ring
    _ = 1 := mul_one_div_cancel (ne_of_gt hmpos)

lemma exists_flat_packet_spectra_above {φ : UnitAddCircle → ℝ} {D : ℝ → ℝ}
    {l u o : ℝ} (hφ : Measurable φ) (hDm : Measurable D) (hlu : l < u)
    (hD : ∀ x ∈ Icc l u, HasDerivWithinAt
      (fun y : ℝ => φ (y : UnitAddCircle)) (D x) (Icc l u) x)
    (hmono : StrictMonoOn (fun y : ℝ => φ (y : UnitAddCircle)) (Icc l u))
    (hi : Icc l u ⊆ Ioc o (o+1)) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ 0 < m ∧ ∃ t ∈ Icc l u, l < t ∧
      let A := fun ua : UnitAddCircle × UnitAddCircle =>
        flatAmplitude o l t (fun x => (m:ℝ)*D x) ua.1
      Measurable A ∧ MemLp A 2 slowVolume ∧ (∀ ua, conj (A ua) = A ua) ∧
      packetSpectralMeasure (fun z => (φ z : UnitAddCircle)) (m:ℤ) A =
        ENNReal.ofReal (1/2:ℝ) • phaseHaar ∧
      packetSpectralMeasure (fun z => (φ z : UnitAddCircle)) (-(m:ℤ)) A =
        ENNReal.ofReal (1/2:ℝ) • phaseHaar ∧
      support A ⊆ ((fun x : ℝ => (x : UnitAddCircle)) '' Icc l t) ×ˢ univ := by
  have hc : ContinuousOn (fun y : ℝ => φ (y : UnitAddCircle)) (Icc l u) :=
    fun x hx => (hD x hx).continuousWithinAt
  obtain ⟨m,hmB,hm,t,ht,hlt,hperiod⟩ := exists_integer_period_subinterval_above hlu hc hmono B
  have hs : Icc l t ⊆ Icc l u := Icc_subset_Icc le_rfl ht.2
  have hmpos : (0:ℝ) < m := Nat.cast_pos.mpr hm
  let φc : UnitAddCircle → UnitAddCircle := fun z => (φ z : UnitAddCircle)
  have hφc : Measurable φc := AddCircle.measurable_mk'.comp hφ
  let Ac : UnitAddCircle → ℂ := flatAmplitude o l t (fun x => (m:ℝ)*D x)
  have hAc : Measurable Ac := measurable_flatAmplitude (measurable_const.mul hDm) o l t
  have hp : (AddCircle.haarAddCircle.withDensity (fun z => ENNReal.ofReal (‖Ac z‖^2))).map
      (fun z => (m:ℤ) • φc z) = ENNReal.ofReal (1/2:ℝ) • phaseHaar := by
    apply flatAmplitude_pushforward (f := fun x : ℝ => (m:ℝ)*φ (x : UnitAddCircle)) hlt.le
      (measurable_const.mul (hφ.comp AddCircle.measurable_mk')) (measurable_const.mul hDm)
    · intro x hx
      exact ((hD x (hs hx)).mono hs).const_mul (m:ℝ)
    · intro x hx y hy hxy
      exact mul_lt_mul_of_pos_left (hmono (hs hx) (hs hy) hxy) hmpos
    · nlinarith
    · exact hs.trans hi
    · exact hφc.const_smul m
    · intro x _
      dsimp only [φc]
      rw [← AddCircle.coe_zsmul,zsmul_eq_mul]
      simp
  have hn := frequency_energy_neg (hφc.const_smul (m:ℤ)) hp
  let : IsFiniteMeasure (ENNReal.ofReal (1/2:ℝ) • phaseHaar) :=
    ⟨by simp only [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]; finiteness⟩
  have hAcLp := memLp_of_energy_map hAc (hφc.const_smul (m:ℤ)) hp
  refine ⟨m,hmB,hm,t,ht,hlt,hAc.comp measurable_fst,
    hAcLp.comp_measurePreserving measurePreserving_fst,?_,?_,?_,?_⟩
  · intro ua
    simp [flatAmplitude]
  · rw [packetSpectrum_first_coeff hAc hφc]
    exact hp
  · rw [packetSpectrum_first_coeff hAc hφc]
    simpa only [Pi.smul_apply,neg_smul] using hn
  · intro ua hua
    exact ⟨flatAmplitude_support o l t _ hua,mem_univ _⟩

section Padding
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

local instance : MeasurableSingletonClass (ι ⊕ Bool) := by
  constructor
  intro x
  cases x with
  | inl i => simpa only [Set.image_singleton] using (measurableSet_singleton i).inl_image (β := Bool)
  | inr b => simpa only [Set.image_singleton] using (measurableSet_singleton b).inr_image (α := ι)

def paddedAngular (m : ι → ℤ) (k : ℤ) : ι ⊕ Bool → ℤ :=
  Sum.elim m (fun b => if b then k else -k)

def paddedOld (A : ι → UnitAddCircle × UnitAddCircle → ℂ) :
    ι ⊕ Bool → UnitAddCircle × UnitAddCircle → ℂ := Sum.elim A (fun _ _ => 0)

def paddedFlat (V : UnitAddCircle × UnitAddCircle → ℂ) :
    ι ⊕ Bool → UnitAddCircle × UnitAddCircle → ℂ := Sum.elim (fun _ _ => 0) (fun _ => V)

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma paddedAngular_injective {m : ι → ℤ} (hm : Injective m) {k : ℤ} (hk : k ≠ 0)
    (havoid : ∀ i, m i ≠ k ∧ m i ≠ -k) : Injective (paddedAngular m k) := by
  intro x y hxy
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (hm hxy)
    | inr b => cases b <;> simp_all [paddedAngular]
  | inr b =>
    cases y with
    | inl j =>
      cases b
      · exact False.elim ((havoid j).2 hxy.symm)
      · exact False.elim ((havoid j).1 hxy.symm)
    | inr b' =>
      cases b <;> cases b'
      · rfl
      · change -k = k at hxy
        exact False.elim (hk (by omega))
      · change k = -k at hxy
        exact False.elim (hk (by omega))
      · rfl

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma finitePacketVector_paddedOld (m : ι → ℤ) (k : ℤ)
    (A : ι → UnitAddCircle × UnitAddCircle → ℂ) :
    finitePacketVector (paddedAngular m k) (paddedOld A) = finitePacketVector m A := by
  funext x
  simp [finitePacketVector,Fintype.sum_sum_type,paddedAngular,paddedOld,packet]

lemma finitePacketSpectralMeasure_paddedOld {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (m : ι → ℤ) (k : ℤ) {A : ι → UnitAddCircle × UnitAddCircle → ℂ}
    (hA : ∀ i, Measurable (A i)) :
    finitePacketSpectralMeasure φ (paddedAngular m k) (paddedOld A) = finitePacketSpectralMeasure φ m A := by
  rw [finitePacketSpectralMeasure_eq_sum hφ _ (by
    intro i
    cases i with
    | inl j => exact hA j
    | inr _ => exact measurable_const),
    finitePacketSpectralMeasure_eq_sum hφ m hA]
  simp [Fintype.sum_sum_type,paddedAngular,paddedOld,packetSpectralMeasure_zero]

lemma finitePacketSpectralMeasure_paddedFlat {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (m : ι → ℤ) (k : ℤ) {V : UnitAddCircle × UnitAddCircle → ℂ} (hV : Measurable V)
    (hp : packetSpectralMeasure φ k V = ENNReal.ofReal (1/2:ℝ) • phaseHaar)
    (hn : packetSpectralMeasure φ (-k) V = ENNReal.ofReal (1/2:ℝ) • phaseHaar) :
    finitePacketSpectralMeasure φ (paddedAngular m k) (paddedFlat V) = phaseHaar := by
  rw [finitePacketSpectralMeasure_eq_sum hφ _ (by
    intro i
    cases i with
    | inl _ => exact measurable_const
    | inr _ => exact hV)]
  simp only [Fintype.sum_sum_type,paddedAngular,paddedFlat,Sum.elim_inl,Sum.elim_inr,
    packetSpectralMeasure_zero,Finset.sum_const_zero,zero_add,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_false,ite_true,hp,hn,← add_smul]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end Padding
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
namespace ColoredState
variable {m : ℕ} (C : ColoredState (Fin m))

lemma density_smooth (r : Fin m) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => C.density r (x:UnitAddCircle)) := by
  classical
  apply ContDiff.sum
  intro i _
  split_ifs <;> first | exact C.packets.density_smooth i | exact contDiff_const

def totalVector (x : TripleTorus) : ℂ := ∑ r, C.vector r x
lemma totalVector_eq (x : TripleTorus) :
    C.totalVector x = ∑ i, packet (C.packets.m i) (C.packets.A i) x := by
  classical
  simp only [totalVector,vector,colorVector]
  rw [Finset.sum_comm]
  simp
lemma totalDensity_eq (z : UnitAddCircle) :
    blockTotal C.density z = ∑ i, C.packets.density i z := by
  classical
  simp only [blockTotal,density,colorDensity]
  rw [Finset.sum_comm]
  simp
lemma totalVector_continuous : Continuous C.totalVector :=
  continuous_finsetSum _ (fun r _ => C.vector_continuous r)

lemma totalVector_spectral_moment (k : ℤ) :
    (∫ x : TripleTorus, conj (C.totalVector x)*C.totalVector
      (twistIter (fun a => (C.packets.periodic.lift a:UnitAddCircle)) k x) ∂tripleVolume) =
      ∫ z, (blockTotal C.density z:ℂ)*fourier k z ∂phaseHaar := by
  have hφ : Continuous (fun a => (C.packets.periodic.lift a:UnitAddCircle)) :=
    (AddCircle.continuous_mk' 1).comp C.packets.speed_continuous
  simp_rw [C.totalVector_eq]
  rw [disjoint_packet_list_correlation C.packets.m C.packets.A
    C.packets.continuous_amplitude hφ (fun i j hij hm => (hij (C.injective hm)).elim) k]
  simp_rw [C.packets.density_spectral C.spare]
  simp_rw [moment_withDensity_real (C.packets.density_continuous _).measurable
    (C.packets.density_nonneg _) (fourier k)]
  simp_rw [C.totalDensity_eq,Complex.ofReal_sum,Finset.sum_mul]
  exact (integral_finsetSum _ (fun i _ =>
    ((Complex.continuous_ofReal.comp (C.packets.density_continuous i)).mul (fourier k).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).symm

lemma total_mass_energy :
    (∫ z, blockTotal C.density z ∂phaseHaar) =
      ∫ x, ‖C.totalVector x‖^2 ∂tripleVolume := by
  have h := C.totalVector_spectral_moment 0
  have he (x : TripleTorus) :
      conj (C.totalVector x)*C.totalVector (twistIter (fun a => (C.packets.periodic.lift a:UnitAddCircle)) 0 x) =
        ((‖C.totalVector x‖^2:ℝ):ℂ) := by
    simp only [twistIter,zero_zsmul,add_zero]
    rw [mul_comm,Complex.mul_conj,Complex.sq_norm]
  simp_rw [he,fourier_zero,mul_one] at h
  rw [integral_complex_ofReal,integral_complex_ofReal] at h
  exact Complex.ofReal_injective h.symm

lemma exists_center {τR : Fin m → Fin m} (hr : C.Reflection τR) (hτ : Involutive τR)
    {b : Fin m → ℂ} (hb : ∀ r, ‖b r‖ ≤ 1) (hbr : ∀ r, b (τR r) = conj (b r))
    {delta : ℝ} (hd : 0 < delta) :
    ∃ q : UnitAddCircle → ℂ, Continuous q ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => q (x:UnitAddCircle)) ∧
      (∀ z, ‖q z‖ ≤ 2) ∧ (∀ z, q (-z) = conj (q z)) ∧
      (∫ z, Real.sqrt (blockTotal C.density z)*‖blockTagMean C.density b z-q z‖^2 ∂phaseHaar) < delta := by
  apply exists_smooth_symmetric_block_center C.density_nonneg C.density_continuous
    C.density_smooth hb hτ.toPerm _ hbr hd
  intro r z
  simpa using Reflection.density C hr hτ r (-z)

end ColoredState
end ThreeTorus
end
end

section

/-! Literal finite measurable packet states. The spectral measure is defined
from coefficient energy, not carried as an unspecified abstract spectrum. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

structure MeasurablePackets where
  Index : Type
  finite : Fintype Index
  m : Index → ℤ
  injective : Injective m
  nonzero : ∀ i, m i ≠ 0
  A : Index → UnitAddCircle × UnitAddCircle → ℂ
  measurable : ∀ i, Measurable (A i)
  memLp : ∀ i, MemLp (A i) 2 slowVolume

instance (F : MeasurablePackets) : Fintype F.Index := F.finite
namespace MeasurablePackets
variable (F : MeasurablePackets)
def vector := finitePacketVector F.m F.A
def spectrum (φ : UnitAddCircle → UnitAddCircle) : Measure UnitAddCircle :=
  ∑ i, packetSpectralMeasure φ (F.m i) (F.A i)

def Reflection (τ : F.Index → F.Index) : Prop :=
  Involutive τ ∧ (∀ i, F.m (τ i) = -F.m i) ∧ ∀ i ua, F.A (τ i) ua = conj (F.A i ua)

def Supported (l u : ℝ) : Prop :=
  ∀ i, support (F.A i) ⊆ ((fun x : ℝ => (x : UnitAddCircle)) '' Icc l u) ×ˢ univ

lemma vector_memLp : MemLp F.vector 2 tripleVolume := memLp_finitePacketVector F.memLp
lemma vector_centered : (∫ x, F.vector x ∂tripleVolume) = 0 :=
  finitePacket_integral_zero F.nonzero F.memLp
lemma vector_real {τ : F.Index → F.Index} (hr : F.Reflection τ) (x : TripleTorus) :
    conj (F.vector x) = F.vector x := finitePacketVector_real τ hr.1 hr.2.1 hr.2.2 x
lemma spectrum_eq [MeasurableSpace F.Index] [MeasurableSingletonClass F.Index]
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ) :
    F.spectrum φ = finitePacketSpectralMeasure φ F.m F.A :=
  (finitePacketSpectralMeasure_eq_sum hφ F.m F.measurable).symm

lemma flat_moment {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (hflat : F.spectrum φ = phaseHaar) (n : ℤ) :
    (∫ x, conj (F.vector x)*F.vector (twistIter φ n x) ∂tripleVolume) =
      if n = 0 then 1 else 0 := by
  let : MeasurableSpace F.Index := ⊤
  let : MeasurableSingletonClass F.Index := ⟨fun _ => trivial⟩
  exact finitePacket_flat_moment hφ F.injective F.measurable F.memLp
    ((F.spectrum_eq hφ).symm.trans hflat) n
end MeasurablePackets

namespace ColoredState
variable {n : ℕ} (C : ColoredState (Fin n))
def measurablePackets : MeasurablePackets where
  Index := C.Index
  finite := C.finite
  m := C.packets.m
  injective := C.injective
  nonzero := C.packets.nonzero
  A := C.packets.A
  measurable := fun i => (C.packets.continuous_amplitude i).measurable
  memLp := fun i => (C.packets.continuous_amplitude i).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma measurablePackets_vector : C.measurablePackets.vector = C.totalVector := by
  funext x
  exact (C.totalVector_eq x).symm

lemma measurablePackets_spectrum :
    C.measurablePackets.spectrum (fun u => (C.packets.periodic.lift u:UnitAddCircle)) =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (blockTotal C.density z)) := by
  classical
  change (∑ i, packetSpectralMeasure _ (C.packets.m i) (C.packets.A i)) = _
  simp_rw [C.packets.density_spectral C.spare]
  ext s hs
  rw [Measure.finsetSum_apply,withDensity_apply _ hs]
  simp_rw [withDensity_apply _ hs,C.totalDensity_eq]
  rw [← lintegral_finsetSum]
  · apply lintegral_congr
    intro z
    exact (ENNReal.ofReal_sum_of_nonneg (fun i _ => C.packets.density_nonneg i z)).symm
  · intro i _
    exact (C.packets.density_continuous i).measurable.ennreal_ofReal

lemma totalDensity_even {τR : Fin n → Fin n} (hr : C.Reflection τR)
    (hτR : Involutive τR) (z : UnitAddCircle) :
    blockTotal C.density (-z) = blockTotal C.density z := by
  classical
  unfold blockTotal
  simp_rw [← Reflection.density C hr hτR]
  exact Equiv.sum_comp hτR.toPerm (fun r => C.density r z)

end ColoredState
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

/-- Approximation is chosen on the positive members only; the negative
members are their literal conjugates. Thus reality is exact, not merely AE. -/
lemma exists_reflected_slow_approx (F : MeasurablePackets)
    {τ : F.Index → F.Index} (hr : F.Reflection τ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : F.Index → UnitAddCircle × UnitAddCircle → ℂ,
      (∀ i, Continuous (g i)) ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p : ℝ × ℝ => g i (p.1,p.2))) ∧
      (∀ i p, g (τ i) p = conj (g i p)) ∧
      ∀ i, eLpNorm (fun p => F.A i p-g i p) 2 slowVolume < ENNReal.ofReal ε := by
  classical
  choose a hac has hae using fun i => exists_smooth_slow_approx (F.memLp i) hε
  let g := fun i => if 0 < F.m i then a i else fun p => conj (a (τ i) p)
  have hneg (i : F.Index) (hi : ¬ 0 < F.m i) : 0 < F.m (τ i) := by
    rw [hr.2.1]
    have hn := F.nonzero i
    omega
  refine ⟨g,?_,?_,?_,?_⟩
  · intro i
    dsimp only [g]
    split_ifs
    · exact hac i
    · exact Complex.continuous_conj.comp (hac (τ i))
  · intro i
    dsimp only [g]
    split_ifs
    · exact has i
    · exact Complex.conjCLE.contDiff.comp (has (τ i))
  · intro i p
    by_cases hi : 0 < F.m i
    · have hti : ¬ 0 < F.m (τ i) := by rw [hr.2.1]; omega
      simp [g,hi,hti,hr.1 i]
    · simp [g,hi,hneg i hi]
  · intro i
    by_cases hi : 0 < F.m i
    · simpa only [g,hi,if_pos] using hae i
    · have he : (fun p => F.A i p-g i p) = fun p => conj (F.A (τ i) p-a (τ i) p) := by
        funext p
        simp [g,hi,map_sub,hr.2.2]
      rw [he]
      have hn : eLpNorm (fun p => conj (F.A (τ i) p-a (τ i) p)) 2 slowVolume =
          eLpNorm (fun p => F.A (τ i) p-a (τ i) p) 2 slowVolume :=
        eLpNorm_star
      rw [hn]
      exact hae (τ i)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

/-- Initial smoothing of the SAME supported admissible vector, with exact
reflection and arbitrarily small actual full-space L² error. -/
theorem exists_smooth_reflected_packets (F : MeasurablePackets)
    {τ : F.Index → F.Index} (hr : F.Reflection τ)
    {δ l u : ℝ} (hδ : 0 ≤ δ) (hd : δ < 1/2) (hdl : δ < l) (hud : u < 1-δ)
    (hsupp : F.Supported l u)
    (V : ℝ → ℝ) (hVp : Periodic V 1)
    (hVs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hVd : ∀ x ∈ Ioo δ (1-δ), 0 < deriv V x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ G : PassagePackets F.Index, G.m=F.m ∧ G.V=V ∧ G.GoodArc δ ∧
      G.Reflection τ ∧ physicalDist F.vector (finitePacketVector G.m G.A) < ε := by
  classical
  obtain ⟨χ,hχs,hχc,hχI,hχb,hχ1⟩ := compact_smooth_cutoff isCompact_Icc isOpen_Ioo
    (show Icc l u ⊆ Ioo δ (1-δ) from fun x hx => ⟨hdl.trans_le hx.1,hx.2.trans_lt hud⟩)
  have hχsupp : support (fun p : ℝ × UnitAddCircle => χ p.1) ⊆ Ioo (0:ℝ) (0+1) ×ˢ univ := by
    intro p hp
    have h := hχI (subset_tsupport χ hp)
    exact ⟨⟨hδ.trans_lt h.1,by linarith [h.2]⟩,mem_univ _⟩
  have hχone : ∀ p ∈ Icc l u ×ˢ (univ : Set UnitAddCircle), χ p.1 = 1 :=
    fun p hp => (hχ1 p.1 hp.1).self_of_nhds
  have hc : (0:ℝ) < Fintype.card F.Index+1 := by positivity
  obtain ⟨C,hCc,hCs,hCr,hCe⟩ := exists_reflected_slow_approx F hr (div_pos hε hc)
  obtain ⟨G,hGm,hGV,hGd,hGA,hGA₀⟩ := exists_scalar_cutoff_packets F.m F.nonzero C
    hCc hCs hχs hχc hδ hd hχI V hVp hVs hVd
  have hGr : G.Reflection τ := scalar_packets_reflection G hGm hr.2.1 hCr hGA hGA₀
  refine ⟨G,hGm,hGV,hGd,hGr,?_⟩
  have hGl i : MemLp (G.A i) 2 slowVolume := (G.continuous_amplitude i).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hge i : eLpNorm (fun p => F.A i p-G.A i p) 2 slowVolume <
      ENNReal.ofReal (ε/(Fintype.card F.Index+1)) := by
    apply lt_of_le_of_lt
      (eLpNorm_mono ?_)
      (hCe i)
    intro p
    have he := cylinderTorusCutoff_fixes hχsupp (hδ.trans_lt hdl) (by linarith : u < 0+1)
      hχone (hsupp i) p
    rw [cylinderTorusCutoff_scalar] at he
    have hb := cylinderTorusCutoff_bounds hχsupp (fun p => hχb p.1) p
    rw [cylinderTorusCutoff_scalar] at hb
    calc
      _ = ‖((periodize_periodic χ).lift p.1:ℂ)*(F.A i p-C i p)‖ := by
        rw [hGA,mul_sub,he]
      _ ≤ _ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hb.2
  rw [hGm]
  exact physicalDist_small_sum F.memLp hGl hε hge

end ThreeTorus
end
end

section

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

lemma physicalDist_zero_eq_norm {f : TripleTorus → ℂ} (hf : MemLp f 2 tripleVolume) :
    physicalDist f 0 = ‖hf.toLp f‖ := by
  rw [physicalDist_eq_norm hf MemLp.zero]
  simp

namespace MeasurablePackets
variable (F : MeasurablePackets)
lemma flat_norm {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (hflat : F.spectrum φ=phaseHaar) : physicalDist F.vector 0=1 := by
  have hm := F.flat_moment hφ hflat 0
  have hi : (∫ x, ‖F.vector x‖^2 ∂tripleVolume)=1 := by
    have he : (fun x => conj (F.vector x)*F.vector (twistIter φ 0 x)) =
        fun x => ((‖F.vector x‖^2:ℝ):ℂ) := by
      funext x
      simp only [twistIter,zero_smul,add_zero]
      exact normSq_complex (F.vector x)
    rw [he,integral_complex_ofReal] at hm
    simp only [ite_true] at hm
    exact_mod_cast hm
  have hd : physicalDist F.vector 0^2=1 := by
    rw [physicalDist_sq,physicalError]
    simpa only [Pi.zero_apply,sub_zero] using hi
  nlinarith [physicalDist_nonneg F.vector 0]

/-- Smoothing an admissible vector preserves its actual density in L1; the
constant is obtained from the SAME two physical packet vectors. -/
lemma smooth_density_distance (G : PassagePackets F.Index) (hm : G.m=F.m)
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ)
    (hφG : φ=fun u => (G.periodic.lift u:UnitAddCircle)) (hflat : F.spectrum φ=phaseHaar) :
    (∫ z, |(∑ i, G.marginalDensity i z)-1| ∂phaseHaar) ≤
      (physicalDist (finitePacketVector G.m G.A) 0+1)*
        physicalDist F.vector (finitePacketVector G.m G.A) := by
  let : MeasurableSpace F.Index := ⊤
  let : MeasurableSingletonClass F.Index := ⟨fun _ => trivial⟩
  have hGl i : MemLp (G.A i) 2 slowVolume := (G.continuous_amplitude i).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hGp : finitePacketSpectralMeasure φ F.m G.A =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (∑ i, G.marginalDensity i z)) := by
    rw [← hm,hφG]
    have hψ : Measurable (fun u => (G.periodic.lift u:UnitAddCircle)) :=
      AddCircle.measurable_mk'.comp G.speed_continuous.measurable
    exact (finitePacketSpectralMeasure_eq_sum hψ G.m (fun i => (G.continuous_amplitude i).measurable)).trans
      G.marginalDensity_sum_spectrum
  have hFp : finitePacketSpectralMeasure φ F.m F.A =
      phaseHaar.withDensity (fun _ => ENNReal.ofReal (1:ℝ)) := by
    rw [← F.spectrum_eq hφ,hflat]
    simp
  have he := finitePacket_density_distance hφ F.injective
    (fun i => (G.continuous_amplitude i).measurable) F.measurable hGl F.memLp
    (Finset.measurable_sum _ (fun i _ => G.marginalDensity_measurable i)) measurable_const
    (integrable_finsetSum _ (fun i _ => G.marginalDensity_integrable i)) (integrable_const _)
    (fun z => Finset.sum_nonneg (fun i _ => G.marginalDensity_nonneg i z)) (fun _ => zero_le_one)
    hGp hFp
  rw [← physicalDist_zero_eq_norm (memLp_finitePacketVector hGl),
    ← physicalDist_zero_eq_norm (memLp_finitePacketVector F.memLp)] at he
  change (∫ z, |(∑ i, G.marginalDensity i z)-1| ∂phaseHaar) ≤
      (physicalDist (finitePacketVector F.m G.A) 0+physicalDist F.vector 0)*
        physicalDist (finitePacketVector F.m G.A) F.vector at he
  rw [F.flat_norm hφ hflat,physicalDist_symm _ F.vector] at he
  simpa only [hm] using he
end MeasurablePackets
end ThreeTorus
end
end

section

noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- Source05's full preparation, including both slow insertions. The old
admissible vector and the test are compared in their ACTUAL common chart. -/
theorem exists_prepared_pair (F : MeasurablePackets)
    {τ : F.Index → F.Index} (hr : F.Reflection τ)
    {δ l u : ℝ} (hδ : 0 ≤ δ) (hd : δ < 1/2) (hdl : δ < l) (hud : u < 1-δ)
    (hsupp : F.Supported l u)
    (V : ℝ → ℝ) (hp : Periodic V 1) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hv : ∀ x ∈ Ioo δ (1-δ), 0 < deriv V x)
    (hflat : F.spectrum (fun z => (hp.lift z:UnitAddCircle))=phaseHaar)
    {h : TripleTorus → ℂ} (hh : Continuous h) (hrh : ∀ x, conj (h x)=h x)
    (hch : ∫ x, h x ∂tripleVolume=0) (hbh : ∀ x, ‖h x‖ ≤ 1)
    (Q : PhysicalJetData) (frame : PhysicalFrame)
    {ε κ ζ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hζ : 0 < ζ) :
    ∃ G H : RealPacketFamily, ∃ α : Equiv.Perm TripleTorus, ∃ frame' : PhysicalFrame,
      Continuous α ∧ MeasurePreserving α tripleVolume tripleVolume ∧
      frame'.chart=frame.chart.trans α ∧ H.data.V=G.data.V ∧ Injective G.data.m ∧
      (∃ δ' : ℝ, 0 < δ' ∧ δ' < 1/8 ∧ δ' < κ ∧ G.data.GoodArc δ' ∧ H.data.GoodArc δ') ∧
      Q.Close ζ frame V frame' G.data.V ∧
      physicalDist F.vector (G.vector ∘ α) < ε ∧
      physicalDist h (H.vector ∘ α) < Real.sqrt (2*δ)+ε ∧
      (∫ z, |G.density z-1| ∂phaseHaar) < ε := by
  classical
  let e := min (ε/16) (1/16)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he1 : e < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have heε : 16*e ≤ ε := by have := min_le_left (ε/16) (1/16); dsimp [e]; linarith
  obtain ⟨P,hPm,hPV,hPg,hPr,hPe⟩ := exists_smooth_reflected_packets F hr hδ hd hdl hud hsupp V hp hs hv he
  let P' : RealPacketFamily := ⟨F.Index,F.finite,P,τ,hr.1,hPr⟩
  have hPi : Injective P'.data.m := hPm ▸ F.injective
  have hφ : Measurable (fun z => (hp.lift z:UnitAddCircle)) :=
    AddCircle.measurable_mk'.comp (continuous_of_continuous_lift (by simpa only [Periodic.lift_coe] using hs.continuous)).measurable
  have hnorm := F.flat_norm hφ hflat
  have hPnorm : physicalDist P'.vector 0 < 1+e := by
    have ht := physicalDist_triangle P'.vector_memLp F.vector_memLp MemLp.zero
    rw [physicalDist_symm P'.vector F.vector,hnorm] at ht
    change physicalDist F.vector P'.vector < e at hPe
    linarith
  have hpD : (∫ z, |P'.density z-1| ∂phaseHaar) < 3*e := by
    have hdens := F.smooth_density_distance P hPm hφ (by
      funext z
      obtain ⟨z,rfl⟩ := Quotient.mk_surjective z
      exact congrArg (fun t : ℝ => (t:UnitAddCircle)) (congrFun hPV z).symm) hflat
    change (∫ z, |P'.density z-1| ∂phaseHaar) ≤
      (physicalDist P'.vector 0+1)*physicalDist F.vector P'.vector at hdens
    have hne : physicalDist P'.vector 0+1 < 3 := by linarith
    have hbd := mul_le_mul_of_nonneg_left hPe.le (by have := Real.sqrt_nonneg (physicalError P'.vector 0); dsimp [physicalDist]; linarith : 0 ≤ physicalDist P'.vector 0+1)
    exact hdens.trans hbd |>.trans_lt (mul_lt_mul_of_pos_right hne he)
  obtain ⟨c,hc0,hcr,H₀,hHV,hHg,hHe⟩ := exists_initial_tensor_test hh hrh hch hbh hδ hd V hp hs hv he
  obtain ⟨G,H,α,frame',hαc,hαm,hfr,hHV',hGi,hgood,hjet,hPF,hHH,hpd⟩ :=
    exists_two_slow_insertions P' H₀ hPi hδ hPg hHg (hHV.trans hPV.symm)
      c hc0 hcr Q frame he hκ hζ
  refine ⟨G,H,α,frame',hαc,hαm,hfr,hHV',hGi,hgood,?_,?_,?_,?_⟩
  · simpa only [show P'.data.V=V from hPV] using hjet
  · exact ((physicalDist_triangle F.vector_memLp P'.vector_memLp
      (continuous_triple_memLp (G.continuous_vector.comp hαc))).trans_lt
      (add_lt_add hPe hPF)).trans_le (by linarith)
  · have ht := physicalDist_triangle (continuous_triple_memLp hh)
      (continuous_triple_memLp ((H₀.continuous_vector.add (tensorPolynomial_continuous (tensorMiddle c))).add (tensorPolynomial_continuous (tensorLast c))))
      (continuous_triple_memLp (H.continuous_vector.comp hαc))
    exact (ht.trans_lt (add_lt_add hHe hHH)).trans_le (by linarith)
  · exact ((densityDist_triangle G.density_integrable P'.density_integrable (integrable_const _)).trans_lt
      (add_lt_add hpd hpD)).trans_le (by linarith)
end ThreeTorus
end
end

section

/-! The two neutral separations retain EACH root color, giving the concrete
input state for predicted blocks. No duplicated angular modes survive. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

theorem exists_colored_separation {n : ℕ} (F : PassagePackets (Fin n))
    (hd : ∀ i j, i ≠ j → F.m i = F.m j → Disjoint (F.cylinderCore i) (F.cylinderCore j))
    (τ : Fin n → Fin n) (hτ : Involutive τ) (hr : F.Reflection τ)
    (Q : PhysicalJetData) (frame : PhysicalFrame)
    {ε κ ζ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hζ : 0 < ζ) :
    ∃ C : ColoredState (Fin n), ∃ α : Equiv.Perm TripleTorus, ∃ frame' : PhysicalFrame,
      Continuous α ∧ MeasurePreserving α tripleVolume tripleVolume ∧
      frame'.chart = frame.chart.trans α ∧ C.Reflection τ ∧
      (∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ C.packets.GoodArc δ) ∧
      Q.Close ζ frame F.V frame' C.packets.V ∧
      ∀ i, physicalError (packet (F.m i) (F.A i)) (C.vector i ∘ α) < ε ∧
        (∫ z, |C.density i z-F.marginalDensity i z| ∂phaseHaar) < ε := by
  classical
  obtain ⟨s,t,hi,hδ,⟨τT,_hτT,hrT,hparent⟩,hjet,herr⟩ :=
    exists_two_neutral_separations F hd τ hτ hr Q frame hε hκ hζ
  let C : ColoredState (Fin n) := {
    Index := PassageOutputIndex t.S
    finite := inferInstance
    packets := t.final
    injective := hi
    spare := t.spare
    color := fun i => i.1.1
    scale := 1
    scale_pos := zero_lt_one }
  have hv (i : Fin n) : C.vector i = pairOutputVector t.final i := by
    funext x
    change colorVector t.final (id ∘ Sigma.fst ∘ Sigma.fst) i x = _
    rw [colorVector_pair]
    simp
  have hp (i : Fin n) : C.density i = pairOutputDensity t.final i := by
    funext z
    change colorDensity t.final (id ∘ Sigma.fst ∘ Sigma.fst) i z = _
    rw [colorDensity_pair]
    simp
  refine ⟨C,s.chart.trans t.chart,t.nextFrame (s.nextFrame frame),?_,?_,?_,?_,?_,hjet,?_⟩
  · exact (continuous_passageChart (t.geometry.Hcontinuous t.n)).comp
      (continuous_passageChart (s.geometry.Hcontinuous s.n))
  · exact (measurePreserving_passageChart (t.geometry.Hcontinuous t.n).measurable).comp
      (measurePreserving_passageChart (s.geometry.Hcontinuous s.n).measurable)
  · rfl
  · exact ⟨τT,hrT,hparent⟩
  · exact ⟨t.δ,t.δpos,t.δsmall,hδ,t.good⟩
  · intro i
    rw [hv,hp]
    exact herr i

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.FiniteBlocks ===
section

namespace OAI

/-! Symmetric anchored blocks, unconditional block production, physical mass, and estimator regularity. -/

section

/-! Concrete finite colored iteration. The cofinal-frequency tree is built
from actual neutral--signal pairs. The error budget is fixed before the
initial anchor state and before any future packet index type is known. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

def ColoredSignalReflectedRealizes (b D : ℝ) (d : ℝ → ℂ) (γ ell : ℝ) : Prop :=
  ∀ (R : Type) [DecidableEq R], ∀ (C : ColoredState R),
    ∀ τR : R → R, C.Reflection τR →
    ∀ margin : ℝ, 0 < margin → C.InBand b D margin →
    ∀ (a : R → UnitAddCircle → ℂ), (∀ r, Continuous (a r)) →
    ∀ ω : ℝ, 0 ≤ ω → C.Matches d a ω →
    ∀ ε η κ : ℝ, 0 < ε → 0 < η → 0 < κ →
    ∀ᶠ N : ℕ in atTop, ∃ s : ColoredPair C N, s.Tracks η ∧
      s.output.Reflection τR ∧
      (∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ s.final.GoodArc δ) ∧ ∀ r,
      physicalError (C.vector r) (s.output.vector r ∘ s.chart) < ε ∧
      (∫ z, |s.output.density r z-C.density r z*colorFactor a ell (N:ℤ) r z| ∂phaseHaar) <
        2*γ*ω*(∫ z, C.density r z ∂phaseHaar)+ε

/-- The interface is discharged by the actual geometric construction. -/
theorem exists_concrete_colored_reflected_signal {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ L : ℕ, ∃ γ₀ : ℝ, 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ColoredSignalReflectedRealizes b D d γ (refreshedStrength (signalPrimeProduct L) γ) :=
  exists_colored_reflected_signal hb hbD hd hdc hdr hd0 hds

/-- Fixed data and a small coefficient tolerance first; the threshold tree is
chosen on the actual initial state; ALL diagonals above that tree are realized
with small product-model and physical errors. No independence of the diagonal,
modeled next state, or unproved packet producer is used. -/
theorem ColoredSignalReflectedRealizes.iterate {b D γ ell : ℝ} {d : ℝ → ℂ}
    (hsignal : ColoredSignalReflectedRealizes b D d γ ell)
    (hd : Continuous d) (hdc : HasCompactSupport d) (hγ : 0 < γ)
    (hell : 0 ≤ ell) (hells : 6*ell ≤ 1)
    (m n : ℕ) (τR : Fin m → Fin m) (a : Fin m → UnitAddCircle → ℂ)
    (ha : ∀ r, Continuous (a r)) (ha3 : ∀ r z, ‖a r z‖ ≤ 3)
    {M ε κ : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ C : ColoredState (Fin m), C.Reflection τR →
      colorMass C.density ≤ M → ∀ margin : ℝ, 0 < margin → C.InBand b D margin →
      C.Matches d a ω →
      ∃ B : (j : ℕ) → (Fin j → ℤ) → ℤ, ∀ L : Fin n → ℤ,
        (∀ j : Fin n, B j (fun i => L ⟨i.val,i.isLt.trans j.isLt⟩) < L j) →
        ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
          ColoredPath C L E α ∧
          colorL1Distance (colorModel C.density a ell L) E.density < ε ∧
          (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < ε) ∧
          ∃ μ : ℝ, 0 < μ ∧ E.InBand b D μ ∧ E.Matches d a (((n:ℝ)+1)*ω) ∧ E.Reflection τR ∧
            (0 < n → ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ) := by
  classical
  obtain ⟨t,ω,U,ht,hω,hU,hfinal,hmassBound,hsubstitution⟩ := finite_iteration_budget n hM hγ hε
  obtain ⟨e,he,het,hem⟩ := finite_color_tolerance m ht
  refine ⟨ω,hω,?_⟩
  intro C hrC hmass margin hmargin hband hmatch
  let Reach (k : ℕ) (L : Fin k → ℤ) : Prop :=
    ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus, ∃ μ : ℝ,
      0 < μ ∧ ColoredPath C L E α ∧ E.InBand b D μ ∧
      E.Matches d a (((k:ℝ)+1)*ω) ∧
      colorL1Distance (colorModel C.density a ell L) E.density ≤ iterationError t k ∧
      (∀ r, physicalError (C.vector r) (E.vector r ∘ α) ≤ iterationError t k) ∧
      E.Reflection τR ∧
      (0 < k → ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ)
  have hzero : Reach 0 (fun i => Fin.elim0 i) := by
    refine ⟨C,Equiv.refl _,margin,hmargin,ColoredPath.nil,hband,?_,?_,?_,hrC,(by intro h; omega)⟩
    · simpa using hmatch
    · rw [colorModel_zero]
      simpa [colorL1Distance,iterationError] using ht.le
    · intro r
      simpa [physicalError,iterationError] using ht.le
  have hstep : ∀ k (L : Fin k → ℤ), k < n → Reach k L →
      ∀ᶠ N : ℤ in atTop, Reach (k+1) (Fin.snoc L N) := by
    intro k L hk hreach
    obtain ⟨E,α,μ,hμ,hpath,hbandE,hmatchE,herror,hphysical,hrE,_hgoodE⟩ := hreach
    have hmassE : colorMass E.density ≤ U := by
      have hmodel := colorModel_mass_bound C.density_continuous C.density_nonneg ha ha3 hell hells L
      have hbase := mul_le_mul_of_nonneg_right hmass (show (0:ℝ) ≤ 2^k by positivity)
      exact (colorMass_le_add_distance
        (continuous_colorModel C.density_continuous ha ell L) E.density_continuous).trans
        ((add_le_add (hmodel.trans hbase) herror).trans (hmassBound k hk.le))
    obtain ⟨η₀,hη₀,hcoeff⟩ := core_coefficient_drift_budget E.packets hd hdc
      (fun i => a (E.color i)) (fun i => ha (E.color i)) hω hmatchE
    let η := min η₀ (μ/2)
    have hη : 0 < η := lt_min hη₀ (half_pos hμ)
    have hωk : 0 ≤ ((k:ℝ)+1)*ω := by positivity
    have hready := hsignal (Fin m) E τR hrE μ hμ hbandE a ha (((k:ℝ)+1)*ω) hωk hmatchE e η κ he hη hκ
    apply eventually_int_of_eventually_nat
    filter_upwards [hready] with N hN
    obtain ⟨s,htrack,hrNext,hgoodNext,hcolor⟩ := hN
    have hbandNext : s.output.InBand b D (μ/2) :=
      htrack.band_margin hbandE (min_le_right _ _)
    have hcoeffNext : s.output.Matches d a ((((k+1:ℕ):ℝ)+1)*ω) := by
      intro i y _hy
      have hh := hcoeff _ s.final (Sigma.fst ∘ Sigma.fst) s.output.scale
        (htrack.mono (min_le_left _ _)) i y
      change ‖d ((s.final.m i:ℝ)/s.output.scale)-
        a (E.color ((Sigma.fst ∘ Sigma.fst) i))
          ((s.final.m i:ℝ)*s.final.V y:UnitAddCircle)‖ ≤ _
      have heq : ((((k+1:ℕ):ℝ)+1)*ω) = ((k:ℝ)+1)*ω+ω := by push_cast; ring
      rw [heq]
      exact hh
    have hdensityStep : colorL1Distance
        (fun r z => E.density r z*colorFactor a ell (N:ℤ) r z) s.output.density ≤ t := by
      rw [colorL1Distance_symm]
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun r _ => (hcolor r).2.le)
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      change colorL1Distance s.output.density
        (fun r z => E.density r z*colorFactor a ell (N:ℤ) r z) ≤
          2*γ*(((k:ℝ)+1)*ω)*colorMass E.density+(m:ℝ)*e at hh
      have hb := mul_le_mul_of_nonneg_left hmassE (show 0 ≤ 2*γ*(((k:ℝ)+1)*ω) by positivity)
      have hs := hsubstitution k hk.le
      linarith
    refine ⟨s.output,α.trans s.chart,μ/2,half_pos hμ,hpath.snoc s,hbandNext,hcoeffNext,?_,?_,hrNext,(fun _ => hgoodNext)⟩
    · have hh := colorModel_step_error C.density_continuous E.density_continuous
        s.output.density_continuous ha ha3 hell hells L (N:ℤ)
      have hs := iterationError_step ht.le k
      linarith
    · intro r
      have htwo := hpath.physicalError_eq (E.vector r) (s.output.vector r ∘ s.chart)
      have hh := physicalError_triangle (C.vector_continuous r)
        ((E.vector_continuous r).comp hpath.continuous)
        ((s.output.vector_continuous r).comp (s.chart_continuous.comp hpath.continuous))
      change physicalError (C.vector r) (s.output.vector r ∘ (α.trans s.chart)) ≤
        2*physicalError (C.vector r) (E.vector r ∘ α)+
          2*physicalError (E.vector r ∘ α) ((s.output.vector r ∘ s.chart) ∘ α) at hh
      rw [htwo] at hh
      have hs := iterationError_step ht.le k
      have hp := hphysical r
      have hp' := (hcolor r).1
      linarith
  obtain ⟨B,hB⟩ := finite_frequency_tree Reach hzero hstep
  refine ⟨B,?_⟩
  intro L hL
  obtain ⟨E,α,μ,hμ,hpath,hbandE,hmatchE,herr,hphys,hrE,hgoodE⟩ := hB L hL
  exact ⟨E,α,hpath,herr.trans_lt hfinal,fun r => (hphys r).trans_lt hfinal,
    μ,hμ,hbandE,hmatchE,hrE,hgoodE⟩

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- Accuracy requirements for the actual anchor are fixed BEFORE that anchor
is made. Given any such actual anchor, the two block tests are achieved on one
actual endpoint of a sequence of neutral/signal pairs. -/
theorem ColoredSignalReflectedRealizes.block {b D γ ell : ℝ} {d : ℝ → ℂ}
    (hsignal : ColoredSignalReflectedRealizes b D d γ ell)
    (hdc : Continuous d) (hds : HasCompactSupport d) (hγ : 0 < γ)
    {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (tags : Fin m → ℂ)
    (htags : ∀ r, ‖tags r‖ ≤ 1) {q A : UnitAddCircle → ℂ} (hq : Continuous q)
    (hqB : ∀ z, ‖q z‖ ≤ 2) (hA : Continuous A) (k : ℕ)
    {delta nu ε : ℝ} (hell : 0 < ell) (hells : 6*ell ≤ 1)
    (hd : 0 < delta) (hd1 : delta ≤ 1/100)
    (hn0 : delta/2 ≤ (n:ℝ)*ell^2) (hn1 : (n:ℝ)*ell^2 ≤ delta)
    (hmass : (∫ z, blockTotal p z ∂phaseHaar) ≤ 2)
    (hcenter : (∫ z, Real.sqrt (blockTotal p z)*‖blockTagMean p tags z-q z‖^2 ∂phaseHaar) ≤ delta)
    (hnu : 0 < nu) (hε : 0 < ε)
    (τR : Fin m → Fin m) {κ : ℝ} (hκ : 0 < κ) :
    ∃ e ω : ℝ, 0 < e ∧ 0 < ω ∧
      ∀ C : ColoredState (Fin m), C.Reflection τR → colorL1Distance p C.density ≤ e →
      ∀ margin : ℝ, 0 < margin → C.InBand b D margin →
      C.Matches d (fun r z => tags r-q z) ω →
      ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
        ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
          ColoredPath C L E α ∧
          (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < ε) ∧
          ((∫ z, Real.sqrt (blockTotal p z) ∂phaseHaar)-300*delta^2-nu ≤
            ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
          ((∑ r, ∫ z, E.density r z*
            ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*tags r‖^2 ∂phaseHaar) ≤
            (∫ z, blockPreviousError p tags A k z ∂phaseHaar)+4/delta+nu) ∧
          E.Reflection τR ∧
          ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ := by
  obtain ⟨e0,he0,htests⟩ := block_diagonal_transfer hp hc tags htags hq hqB hA k
    hell hells hd hd1 hn0 hn1 hmass hcenter hnu
  let a : Fin m → UnitAddCircle → ℂ := fun r z => tags r-q z
  have ha : ∀ r, Continuous (a r) := fun r => continuous_const.sub hq
  have ha3 : ∀ r z, ‖a r z‖ ≤ 3 := fun r z =>
    (norm_sub_le _ _).trans (by linarith [htags r,hqB z])
  obtain ⟨ω,hω,hiteration⟩ := hsignal.iterate hdc hds hγ hell.le hells m n τR a ha ha3
    (M := 3) (by norm_num) (lt_min (half_pos he0) hε) hκ
  let e : ℝ := min 1 (e0/(2*2^n))
  have he : 0 < e := lt_min zero_lt_one (div_pos he0 (by positivity))
  refine ⟨e,ω,he,hω,?_⟩
  intro C hrC hclose margin hmargin hband hmatch
  have hmassC : colorMass C.density ≤ 3 := by
    have h0 := colorMass_le_add_distance hc C.density_continuous
    rw [colorMass_eq_integral_total hc] at h0
    have he1 : e ≤ 1 := min_le_left _ _
    linarith
  obtain ⟨B,hB⟩ := hiteration C hrC hmassC margin hmargin hband hmatch
  obtain ⟨L,hL,hLB,htest⟩ := htests B
  obtain ⟨E,α,hpath,hdensity,hphysical,_μ,_hμ,_hbandE,_hmatchE,hrE,hgoodE⟩ := hB L hLB
  have hinitial := colorModel_initial_error hc C.density_continuous ha ha3 hell.le hells L
  have hsmall : 2^n*colorL1Distance p C.density ≤ e0/2 := by
    have he2 : e ≤ e0/(2*2^n) := min_le_right _ _
    have hprod := (le_div_iff₀ (show (0:ℝ) < 2*2^n by positivity)).1 (hclose.trans he2)
    nlinarith
  have hmodels := colorL1Distance_triangle (continuous_colorModel hc ha ell L)
    (continuous_colorModel C.density_continuous ha ell L) E.density_continuous
  have herr : colorL1Distance (blockModelColors p tags q ell L) E.density ≤ e0 := by
    rw [← colorModel_eq_blockModelColors]
    change colorL1Distance (colorModel p a ell L) E.density ≤ e0
    have hi := hinitial.trans hsmall
    have hd' := lt_of_lt_of_le hdensity (min_le_left (e0/2) ε)
    linarith
  obtain ⟨hsqrt,hpred⟩ := htest E.density E.density_continuous E.density_nonneg herr
  have hnpos : 0 < n := by
    by_contra hh
    have hn : n = 0 := by omega
    rw [hn] at hn0
    norm_num at hn0
    linarith
  exact ⟨L,hL,E,α,hpath,(fun r => (hphysical r).trans_le (min_le_right _ _)),hsqrt,hpred,hrE,hgoodE hnpos⟩

end ThreeTorus
end
end

section

/-! The correctly ordered anchor constructs the literal finite output state,
with coefficient matching valid on every next packet core. -/
noncomputable section
open Set Function Filter MeasureTheory Complex
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- Carrier first; signal, band and all block tolerances afterwards; anchor
integer last and still arbitrarily large. No modeled next densities occur. -/
theorem eventually_reflected_anchor_state {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) (hi : Injective F.m) (hmod : F.SpareIndependent)
    {τref : ι → ι} (hr : F.Reflection τref) :
    ∀ᶠ c : ℕ in atTop,
      ∀ (d : ℝ → ℂ) (q : UnitAddCircle → ℂ) (a : ι → ℂ), Continuous q →
      ∀ b D margin τ : ℝ, 0 < τ →
      (∀ i x, x ∈ F.core i → ∀ s,
        |s-(F.m i:ℝ)*((c:ℝ)+F.V x)| < τ →
        d s = a i-q (s:UnitAddCircle) ∧ b+margin ≤ |s| ∧ |s| ≤ D-margin) →
      ∀ ε ω κ : ℝ, 0 < ε → 0 < ω → 0 < κ →
      ∃ g : PassageGeometryFamily F.V, g.c = c ∧
      ∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ L : ℝ,
        0 < δ ∧ δ < κ ∧ 0 < L ∧ g.J₀ = neutralJitterReal cut L 0 ∧
      ∃ S : ℕ → ι → Finset ℤ, ∀ᶠ n : ℕ in atTop, 0 < n ∧
        ∃ G : PassagePackets (PassageOutputIndex (S n)),
          Injective G.m ∧ G.SpareIndependent ∧
          G.V = (fun x => (1+g.J₀ x/n)/n) ∧ (∀ i, G.m i = i.2.val) ∧
          (∀ i,
            (∫ x : TripleTorus, ‖packet (F.m i) (F.A i) x-
              outputVector G i (passageChart (g.H n) x)‖^2 ∂tripleVolume) < ε ∧
            (∫ z, |outputDensity G i z-F.density i z| ∂phaseHaar) < ε) ∧
          (∀ i, b+margin ≤ |(G.m i:ℝ)/n| ∧ |(G.m i:ℝ)/n| ≤ D-margin) ∧
          (∀ i y, ‖d ((G.m i:ℝ)/n)-
            (a i.1-q ((G.m i:ℝ)*G.V y:UnitAddCircle))‖ < ω) ∧
          ∃ τG : PassageOutputIndex (S n) → PassageOutputIndex (S n),
            (∀ i, (τG i).1 = τref i.1) ∧ G.Reflection τG ∧ G.GoodArc δ := by
  filter_upwards [eventually_neutral_anchor_reflected_family F hi hmod hr] with c hc
  intro d q a hq b D margin τ hτ hroom ε ω κ hε hω hκ
  obtain ⟨hcp,δ,cut,L,χ,Δ,H,hδ,_hδ',hδκ,hL,hχ,_hχd,hΔ,hΔt,hHc,hHe,
    hgeo,hgraph,hlimit,S,_hSd,hS,hgood⟩ := hc 1 (by norm_num) ε τ κ hε hτ hκ
  let g : PassageGeometryFamily F.V :=
    ⟨c,hcp,Δ,H,neutralJitter cut L 0,neutralJitterReal cut L 0,(fun _ => rfl),
      continuous_neutralJitter cut L 0,hΔ,hΔt,hHc,hHe,hgeo,hgraph,hlimit⟩
  obtain ⟨R,_hR,hRJ⟩ := periodic_real_bound (neutralJitterReal_smooth cut L 0).continuous
    (neutralJitterReal_periodic cut L 0)
  have hbudget := anchor_coefficient_budget (d := d) (D := D-margin) hq a hω R
  refine ⟨g,rfl,δ,cut,L,hδ,hδκ,hL,rfl,S,?_⟩
  filter_upwards [hgood,hbudget] with n hn hnω
  obtain ⟨hnp,haul,G,hGi,hGmod,hGV,hGm,hGA,_hGden,hgroup,hreflect⟩ := hn
  have hloc (i : PassageOutputIndex (S n)) :
      d ((G.m i:ℝ)/n) = a i.1-q (((G.m i:ℝ)/(n:ℝ)):UnitAddCircle) ∧
      b+margin ≤ |(G.m i:ℝ)/n| ∧ |(G.m i:ℝ)/n| ≤ D-margin := by
    obtain ⟨x,hx,hx'⟩ := (hχ i.1).2.2.2.2 _
      (subset_tsupport _ ((hS n hnp i.1 _).mp i.2.property))
    rw [hGm]
    exact hroom i.1 x hx _ hx'
  refine ⟨hnp,G,hGi,hGmod,hGV,hGm,?_,fun i => (hloc i).2,?_,hreflect⟩
  · intro i
    have hv := outputVector_eq_retained F G (neutralCircleCutoff cut) (fun i s _ => χ i s)
      H n hGm hGA i
    have hp : exactRetainedPacketDensity (Ioo δ (1-δ)) (neutralJitterReal cut L 0)
        (neutralCircleCutoff cut) (fun s _ => χ i s) (F.m i) H (F.A i) (S n i) n =
        outputDensity G i := by
      have hh := hgroup i (fun _ => True)
      change _ = fun z => ∑ j : ↥(S n i), G.density ⟨i,j⟩ z
      simpa only [Finset.filter_true,ite_true] using hh
    have hh := haul i
    dsimp only at hh
    rw [← hv,hp] at hh
    exact ⟨hh.1,hh.2.1⟩
  · intro i y
    rw [hGV]
    exact hnω.2 (G.m i) i.1 (neutralJitterReal cut L 0 y) (hloc i).2.2 (hRJ y) (hloc i).1

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- The carrier precedes the block signal and every block accuracy requirement.
The output retains the literal actual geometry and finite amplitudes. -/
theorem eventually_colored_reflected_anchor {m : ℕ} (C : ColoredState (Fin m))
    {τR : Fin m → Fin m} (hrC : C.Reflection τR) :
    ∀ᶠ c : ℕ in atTop,
      ∀ (d : ℝ → ℂ) (q : UnitAddCircle → ℂ) (tags : Fin m → ℂ), Continuous q →
      ∀ b D margin τ : ℝ, 0 < τ →
      (∀ i x, x ∈ C.packets.core i → ∀ s,
        |s-(C.packets.m i:ℝ)*((c:ℝ)+C.packets.V x)| < τ →
        d s = tags (C.color i)-q (s:UnitAddCircle) ∧ b+margin ≤ |s| ∧ |s| ≤ D-margin) →
      ∀ ε e ω κ : ℝ, 0 < ε → 0 < e → 0 < ω → 0 < κ →
      ∀ᶠ n : ℕ in atTop, ∃ s : ColoredAnchor C n,
        s.geometry.c = c ∧
        (∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ K : ℝ,
          0 < δ ∧ δ < κ ∧ 0 < K ∧ s.geometry.J₀ = neutralJitterReal cut K 0) ∧
        (∀ r, physicalError (C.vector r) (s.output.vector r ∘ s.chart) < ε) ∧
        colorL1Distance C.density s.output.density < e ∧
        s.output.InBand b D margin ∧
        s.output.Matches d (fun r z => tags r-q z) ω ∧
        s.output.Reflection τR ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < κ ∧ s.final.GoodArc δ := by
  classical
  obtain ⟨τref,hr,hτref⟩ := hrC
  filter_upwards [eventually_reflected_anchor_state C.packets C.injective C.spare hr] with c hc
  intro d q tags hq b D margin τ hτ hroom ε e ω κ hε he hω hκ
  let K : ℝ := Fintype.card C.Index
  have hK : 0 ≤ K := Nat.cast_nonneg _
  let e' : ℝ := min (ε/(K^2+1)) (e/((m:ℝ)*K+1))
  have he' : 0 < e' := lt_min (div_pos hε (by positivity)) (div_pos he (by positivity))
  have hphysicalBudget : K^2*e' < ε := by
    have he1 : e' ≤ ε/(K^2+1) := min_le_left _ _
    have hp := (le_div_iff₀ (show 0 < K^2+1 by positivity)).1 he1
    nlinarith
  have hdensityBudget : (m:ℝ)*K*e' < e := by
    have he1 : e' ≤ e/((m:ℝ)*K+1) := min_le_right _ _
    have hp := (le_div_iff₀ (show 0 < (m:ℝ)*K+1 by positivity)).1 he1
    nlinarith
  obtain ⟨g,hgc,δ,cut,L,hδ,hδκ,hL,hgJ,S,hready⟩ := hc d q (tags ∘ C.color) hq
    b D margin τ hτ hroom e' ω κ he' hω hκ
  filter_upwards [hready] with n hn
  obtain ⟨hnp,G,hGi,hGmod,hGV,hGm,herror,hband,hmatch,τG,hτG,hrG,hgoodG⟩ := hn
  let s : ColoredAnchor C n := ⟨g,S n,hnp,G,hGi,hGmod,hGV,hGm⟩
  refine ⟨s,hgc,⟨δ,cut,L,hδ,hδκ,hL,hgJ⟩,?_,?_,hband,?_,⟨τG,hrG,?_⟩,⟨δ,hδ,hδκ,hgoodG⟩⟩
  · intro r
    have hh := colored_physical_bound
      (fun i => continuous_packet (C.packets.continuous_amplitude i))
      (fun i => (continuous_outputVector G i).comp (continuous_passageChart (g.Hcontinuous n)))
      C.color r he'.le (fun i => (herror i).1.le) hphysicalBudget
    change physicalError (C.vector r) _ < ε at hh
    have heq : (s.output.vector r ∘ s.chart) =
        (fun x => ∑ i, if C.color i = r then outputVector G i (passageChart (g.H n) x) else 0) := by
      funext x
      exact colorVector_output G C.color r _
    rw [heq]
    exact hh
  · have hcolor r : (∫ z, |C.density r z-s.output.density r z| ∂phaseHaar) ≤ K*e' := by
      have hh := colored_density_bound
        (fun i => continuous_outputDensity G i) C.packets.density_continuous C.color r
        (fun _ => 0) (γ := 0) (ω := 0) he'.le (fun i => by simpa using (herror i).2.le)
      simp only [zero_mul,zero_add] at hh
      have heq : (fun z => ∑ i, if C.color i = r then outputDensity G i z else 0) =
          s.output.density r := by
        funext z
        exact (colorDensity_output G C.color r z).symm
      change (∫ z, |(fun z => ∑ i, if C.color i = r then outputDensity G i z else 0) z-
        C.density r z| ∂phaseHaar) ≤ K*e' at hh
      rw [heq] at hh
      simpa only [abs_sub_comm] using hh
    apply (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hcolor r)).trans_lt
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using hdensityBudget
  · intro i y _hy
    exact (hmatch i y).le
  · intro i
    change C.color ((τG i).1) = τR (C.color i.1)
    exact (congrArg C.color (hτG i)).trans (hτref i.1)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- All signal parameters and tolerances are fixed before the anchor. The
endpoint is a genuine actual state linked by its anchor and finite passage
path, and satisfies both prescribed source block inequalities. The input
reflection hypotheses are the ordinary packet reality conditions needed to
construct the real-symmetric band signal. -/
theorem actual_reflected_block_of_center {m : ℕ} (C : ColoredState (Fin m))
    (τR : Fin m → Fin m) (hrC : C.Reflection τR)
    (tags : Fin m → ℂ) (htags : ∀ r, ‖tags r‖ ≤ 1)
    (htrR : ∀ r, tags (τR r) = conj (tags r))
    {q A : UnitAddCircle → ℂ} (hq : Continuous q)
    (hqs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => q (x:UnitAddCircle)))
    (hqr : ∀ z, q (-z) = conj (q z)) (hqB : ∀ z, ‖q z‖ ≤ 2)
    (hA : Continuous A) (k : ℕ) {delta nu ε κ : ℝ}
    (hd : 0 < delta) (hd1 : delta ≤ 1/100) (hnu : 0 < nu) (hε : 0 < ε) (hκ : 0 < κ)
    (hmass : (∫ z, blockTotal C.density z ∂phaseHaar) ≤ 2)
    (hcenter : (∫ z, Real.sqrt (blockTotal C.density z)*
      ‖blockTagMean C.density tags z-q z‖^2 ∂phaseHaar) ≤ delta) :
    ∃ n : ℕ, ∃ ell : ℝ, 0 < n ∧ 0 < ell ∧ 6*ell ≤ 1 ∧
      delta/2 ≤ (n:ℝ)*ell^2 ∧ (n:ℝ)*ell^2 ≤ delta ∧
      ∃ N : ℕ, ∃ s : ColoredAnchor C N,
        (∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ K : ℝ,
          0 < δ ∧ δ < κ ∧ 0 < K ∧ s.geometry.J₀ = neutralJitterReal cut K 0) ∧
        ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
          ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
            ColoredPath s.output L E α ∧
            (∀ r, physicalError (C.vector r) (E.vector r ∘ s.chart.trans α) < ε) ∧
            ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-300*delta^2-nu ≤
              ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
            ((∑ r, ∫ z, E.density r z*
              ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*tags r‖^2 ∂phaseHaar) ≤
              (∫ z, blockPreviousError C.density tags A k z ∂phaseHaar)+4/delta+nu) ∧
            E.Reflection τR ∧
            ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ := by
  classical
  obtain ⟨τ,hr,hτ⟩ := hrC
  have hmr := hr.index
  have hcore i : C.packets.core i ⊆ C.packets.core (τ i) := by rw [hr.core]
  have htr i : tags (C.color (τ i)) = conj (tags (C.color i)) := by rw [hτ,htrR]
  obtain ⟨c,hsep,hanchor⟩ := ((eventually_integral_speed_separation C.packets.m
    C.packets.periodic.lift C.packets.nonzero C.packets.speed_continuous).and
    (eventually_colored_reflected_anchor C ⟨τ,hr,hτ⟩)).exists
  let K : C.Index → Set ℝ := fun i =>
    (fun x => (C.packets.m i:ℝ)*((c:ℝ)+C.packets.V x)) '' C.packets.core i
  have hK i : IsCompact (K i) := (C.packets.core_compact i).image
    (continuous_const.mul (continuous_const.add C.packets.smooth_speed.continuous))
  have hK0 i : 0 ∉ K i := by
    rintro ⟨x,_hx,he⟩
    exact hsep.2.1 i (x:UnitAddCircle) he
  have hKd : Pairwise (Disjoint on K) := by
    intro i j hij
    change Disjoint (K i) (K j)
    rw [Set.disjoint_left]
    rintro z ⟨x,_hx,rfl⟩ ⟨y,_hy,he⟩
    exact hij (C.injective (hsep.2.2 i j (x:UnitAddCircle) (y:UnitAddCircle) he.symm))
  have hKr i x (hx : x ∈ K i) : -x ∈ K (τ i) := by
    obtain ⟨y,hy,rfl⟩ := hx
    refine ⟨y,hcore i hy,?_⟩
    simp only [hmr,Int.cast_neg,neg_mul]
  obtain ⟨d,hds,hdcompact,hd0,hdr,hdlocal⟩ := exists_symmetric_anchor_band K hK hKd hK0
    τ hKr (tags ∘ C.color) htr hqs hqr
  obtain ⟨b,D,μ,t,hb,hbD,hμ,ht,hdsupport,hroom⟩ := anchor_uniform_room K hK hK0 hdcompact
    (fun i y => tags (C.color i)-q (y:UnitAddCircle)) hdlocal
  obtain ⟨P,γ₀,_hP,_hPD,hγ₀,hsignal⟩ := exists_concrete_colored_reflected_signal hb hbD hds hdcompact hdr hd0 hdsupport
  let γ : ℝ := min γ₀ (delta/2)/2
  have hγ : 0 < γ := half_pos (lt_min hγ₀ (half_pos hd))
  have hγ₀' : γ ≤ γ₀ := by
    have hh := min_le_left γ₀ (delta/2)
    dsimp [γ]
    linarith [lt_min hγ₀ (half_pos hd)]
  have hγd : γ ≤ delta/2 := by
    have hh := min_le_right γ₀ (delta/2)
    dsimp [γ]
    linarith [lt_min hγ₀ (half_pos hd)]
  let ell := refreshedStrength (signalPrimeProduct P) γ
  have hell : 0 < ell := refreshedStrength_pos _ hγ
  have helg : ell ≤ γ := refreshedStrength_le _ hγ.le
  have hells : 6*ell ≤ 1 := by linarith
  have helld : ell^2 ≤ delta/2 := by
    have hel1 : ell ≤ 1 := by linarith
    nlinarith
  obtain ⟨n,hn,hn0,hn1⟩ := exists_block_length hell hd helld
  obtain ⟨_hbound,hsig⟩ := hsignal γ hγ hγ₀'
  obtain ⟨e,ω,he,hω,hblock⟩ := hsig.block hds.continuous hdcompact hγ C.density_nonneg
    C.density_continuous tags htags hq hqB hA k hell hells hd hd1 hn0 hn1 hmass hcenter hnu
    (show 0 < ε/4 by positivity) τR hκ
  have hanchorReady := hanchor d q tags hq b D μ t ht
    (fun i x hx s hs => hroom i _ ⟨x,hx,rfl⟩ s hs)
    (ε/4) e ω κ (by positivity) he hω hκ
  obtain ⟨N,s,_hsc,hjitter,hphysical,hclose,hband,hmatch,hrAnchor,_hgoodAnchor⟩ := hanchorReady.exists
  obtain ⟨L,hL,E,α,hpath,hmovement,hsqrt,hpred,hrE,hgoodE⟩ := hblock s.output hrAnchor hclose.le μ hμ hband hmatch
  refine ⟨n,ell,hn,hell,hells,hn0,hn1,N,s,hjitter,L,hL,E,α,hpath,?_,hsqrt,hpred,hrE,hgoodE⟩
  intro r
  have hmove : physicalError (s.output.vector r ∘ s.chart)
      ((E.vector r ∘ α) ∘ s.chart) < ε/4 := by
    change physicalError (s.output.vector r ∘ passageChart (s.geometry.H N))
      ((E.vector r ∘ α) ∘ passageChart (s.geometry.H N)) < ε/4
    rw [physicalError_chart (s.geometry.Hcontinuous N).measurable]
    exact hmovement r
  have htriangle := physicalError_triangle (C.vector_continuous r)
    ((s.output.vector_continuous r).comp s.chart_continuous)
    (((E.vector_continuous r).comp hpath.continuous).comp s.chart_continuous)
  change physicalError (C.vector r) ((E.vector r ∘ α) ∘ s.chart) < ε
  have hfirst := hphysical r
  linarith

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- An actual finite block, centered using its ACTUAL input packet densities.
The finite chain contains the anchor and every signal/refresh pair. -/
structure ActualColoredBlock {m : ℕ} (C E : ColoredState (Fin m))
    (β : Equiv.Perm TripleTorus) (D : UnitAddCircle → ℂ) : Prop where
  witness : ∃ n : ℕ, ∃ ell : ℝ, 0 < n ∧ 0 < ell ∧
    ∃ q : UnitAddCircle → ℂ, Continuous q ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => q (x:UnitAddCircle)) ∧
      (∀ z, q (-z) = conj (q z)) ∧
      ∃ N : ℕ, ∃ s : ColoredAnchor C N, ∃ L : Fin n → ℤ,
      ∃ α : Equiv.Perm TripleTorus, ColoredPath s.output L E α ∧
        β = s.chart.trans α ∧ D = blockDiagonalEstimator q ell L

namespace ActualColoredBlock
variable {m : ℕ} {C E : ColoredState (Fin m)} {β : Equiv.Perm TripleTorus}
    {D : UnitAddCircle → ℂ} (h : ActualColoredBlock C E β D)
include h
lemma continuous : Continuous β := by
  obtain ⟨_,_,_,_,_,_,_,_,_,s,_,_,hp,rfl,_⟩ := h.witness
  exact hp.continuous.comp s.chart_continuous
lemma preserves : MeasurePreserving β tripleVolume tripleVolume := by
  obtain ⟨_,_,_,_,_,_,_,_,_,s,_,_,hp,rfl,_⟩ := h.witness
  exact hp.preserves.comp s.chart_preserves
lemma physicalError_eq (f g : TripleTorus → ℂ) :
    physicalError (f ∘ β) (g ∘ β) = physicalError f g := by
  obtain ⟨_,_,_,_,_,_,_,_,_,s,_,α,hp,rfl,_⟩ := h.witness
  change physicalError ((f ∘ α) ∘ passageChart (s.geometry.H _))
    ((g ∘ α) ∘ passageChart (s.geometry.H _)) = _
  rw [physicalError_chart (s.geometry.Hcontinuous _).measurable,hp.physicalError_eq]
lemma estimator_continuous : Continuous D := by
  obtain ⟨_,_,_,_,_,hq,_,_,_,_,_,_,_,_,rfl⟩ := h.witness
  exact continuous_blockPhaseEstimator_diagonal hq _ _
end ActualColoredBlock

theorem actual_reflected_block {m : ℕ} (C : ColoredState (Fin m))
    (τR : Fin m → Fin m) (hτR : Involutive τR) (hrC : C.Reflection τR)
    (tags : Fin m → ℂ) (htags : ∀ r, ‖tags r‖ ≤ 1)
    (htrR : ∀ r, tags (τR r) = conj (tags r))
    {A : UnitAddCircle → ℂ} (hA : Continuous A) (k : ℕ) {delta nu ε κ : ℝ}
    (hd : 0 < delta) (hd1 : delta ≤ 1/100) (hnu : 0 < nu) (hε : 0 < ε) (hκ : 0 < κ)
    (hmass : (∫ z, blockTotal C.density z ∂phaseHaar) ≤ 2) :
    ∃ E : ColoredState (Fin m), ∃ β : Equiv.Perm TripleTorus, ∃ D : UnitAddCircle → ℂ,
      ActualColoredBlock C E β D ∧
      (∀ r, physicalError (C.vector r) (E.vector r ∘ β) < ε) ∧
      ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-300*delta^2-nu ≤
        ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
      ((∑ r, ∫ z, E.density r z*‖A z+D z-((k:ℂ)+1)*tags r‖^2 ∂phaseHaar) ≤
        (∫ z, blockPreviousError C.density tags A k z ∂phaseHaar)+4/delta+nu) ∧
      E.Reflection τR ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ := by
  obtain ⟨q,hq,hqs,hqB,hqr,hcenter⟩ := C.exists_center hrC hτR htags htrR hd
  obtain ⟨n,ell,hn,hell,_hells,_hn0,_hn1,N,s,_hjitter,L,_hL,E,α,hpath,hphys,hsqrt,hpred,hr,hgood⟩ :=
    actual_reflected_block_of_center C τR hrC tags htags htrR hq hqs hqr hqB hA k
      hd hd1 hnu hε hκ hmass hcenter.le
  exact ⟨E,s.chart.trans α,blockDiagonalEstimator q ell L,
    ⟨n,ell,hn,hell,q,hq,hqs,hqr,N,s,L,α,hpath,rfl,rfl⟩,
    hphys,hsqrt,hpred,hr,hgood⟩

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

def physicalEnergy (f : TripleTorus → ℂ) : ℝ := ∫ x, ‖f x‖^2 ∂tripleVolume
lemma physicalEnergy_nonneg (f : TripleTorus → ℂ) : 0 ≤ physicalEnergy f :=
  integral_nonneg (fun _ => sq_nonneg _)
lemma physicalEnergy_integrable {f : TripleTorus → ℂ} (hf : Continuous f) :
    Integrable (fun x => ‖f x‖^2) tripleVolume :=
  (hf.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma scalar_energy_comparison {a b t : ℝ} (ht : 0 < t) :
    (a+b)^2 ≤ (1+t)*a^2+(1+1/t)*b^2 := by
  have he : ((1+t)*a^2+(1+1/t)*b^2-(a+b)^2)*t = (t*a-b)^2 := by
    field_simp
    ring
  have hh := sq_nonneg (t*a-b)
  nlinarith

lemma physicalEnergy_comparison {f g : TripleTorus → ℂ}
    (hf : Continuous f) (hg : Continuous g) {t : ℝ} (ht : 0 < t) :
    physicalEnergy g ≤ (1+t)*physicalEnergy f+(1+1/t)*physicalError f g := by
  have hp x : ‖g x‖^2 ≤ (1+t)*‖f x‖^2+(1+1/t)*‖f x-g x‖^2 := by
    calc
      _ ≤ (‖f x‖+‖f x-g x‖)^2 := by
        gcongr
        simpa only [dist_eq_norm,sub_zero,norm_sub_rev,add_comm] using dist_triangle (g x) (f x) 0
      _ ≤ _ := scalar_energy_comparison ht
  unfold physicalEnergy physicalError
  calc
    _ ≤ ∫ x, (1+t)*‖f x‖^2+(1+1/t)*‖f x-g x‖^2 ∂tripleVolume :=
      integral_mono (physicalEnergy_integrable hg)
        (((physicalEnergy_integrable hf).const_mul _).add ((physicalError_integrable hf hg).const_mul _)) hp
    _ = _ := by
      rw [integral_add ((physicalEnergy_integrable hf).const_mul _)
        ((physicalError_integrable hf hg).const_mul _),integral_const_mul,integral_const_mul]

lemma exists_physical_mass_tolerance {f : TripleTorus → ℂ} (hf : Continuous f)
    (hm : physicalEnergy f < 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : TripleTorus → ℂ, Continuous g →
      physicalError f g < ε → physicalEnergy g < 2 := by
  let M := physicalEnergy f
  have hM : 0 ≤ M := physicalEnergy_nonneg f
  let t := (2-M)/(2*(M+1))
  have ht : 0 < t := div_pos (sub_pos.mpr hm) (by positivity)
  have htM : t*(2*(M+1)) = 2-M := div_mul_cancel₀ _ (by positivity)
  have hgap : 0 < 2-(1+t)*M := by nlinarith
  let ε := (2-(1+t)*M)/(2*(1+1/t))
  have hε : 0 < ε := div_pos hgap (by positivity)
  have heq : ε*(2*(1+1/t)) = 2-(1+t)*M := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε,hε,?_⟩
  intro g hg he
  have hc := physicalEnergy_comparison hf hg ht
  have hmul : (1+1/t)*physicalError f g < (1+1/t)*ε :=
    mul_lt_mul_of_pos_left he (by positivity)
  dsimp only [M] at *
  nlinarith

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma ActualColoredBlock.physicalEnergy_eq {m : ℕ} {C E : ColoredState (Fin m)}
    {β : Equiv.Perm TripleTorus} {D : UnitAddCircle → ℂ}
    (h : ActualColoredBlock C E β D) (f : TripleTorus → ℂ) :
    physicalEnergy (f ∘ β) = physicalEnergy f := by
  have he := h.physicalError_eq (fun _ => 0) f
  simpa [physicalError,physicalEnergy,Function.comp_def] using he

lemma ColoredState.mass_transport_tolerance {m : ℕ} (C : ColoredState (Fin m))
    (hm : (∫ z, blockTotal C.density z ∂phaseHaar) < 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (E : ColoredState (Fin m)) (β : Equiv.Perm TripleTorus)
      (D : UnitAddCircle → ℂ), ActualColoredBlock C E β D →
      (∀ r, physicalError (C.vector r) (E.vector r ∘ β) < ε) →
      (∫ z, blockTotal E.density z ∂phaseHaar) < 2 := by
  rw [C.total_mass_energy] at hm
  obtain ⟨η,hη,hclose⟩ := exists_physical_mass_tolerance C.totalVector_continuous hm
  let ε : ℝ := η/((m:ℝ)+1)^2
  have hm1 : 0 < (m:ℝ)+1 := by positivity
  have hε : 0 < ε := div_pos hη (sq_pos_of_pos hm1)
  have heq : ε*((m:ℝ)+1)^2 = η := div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hm1))
  refine ⟨ε,hε,?_⟩
  intro E β D hblock herrors
  have hs := physicalError_sum C.vector_continuous (fun r => (E.vector_continuous r).comp hblock.continuous)
  simp only [Fintype.card_fin] at hs
  have hsum : (∑ r, physicalError (C.vector r) (E.vector r ∘ β)) ≤ (m:ℝ)*ε := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun r _ => (herrors r).le)
  have hmul := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  have hsmall : (m:ℝ)*((m:ℝ)*ε) < η := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have herr : physicalError C.totalVector (E.totalVector ∘ β) < η :=
    hs.trans_lt (hmul.trans_lt hsmall)
  have henergy := hclose _ (E.totalVector_continuous.comp hblock.continuous) herr
  rw [hblock.physicalEnergy_eq] at henergy
  rw [E.total_mass_energy]
  exact henergy

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma fourier_diagonal_smooth_lift (n : ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => fourier 1 (n • (x:UnitAddCircle))) := by
  have he (x : ℝ) : fourier 1 (n • (x:UnitAddCircle)) = fourier n (x:UnitAddCircle) := by
    simp only [fourier_apply,one_zsmul]
  simp_rw [he,fourier_coe_apply]
  exact Complex.contDiff_exp.comp ((contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _)

lemma blockDiagonalEstimator_smooth {n : ℕ} {q : UnitAddCircle → ℂ}
    (hq : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => q (x:UnitAddCircle)))
    (ell : ℝ) (L : Fin n → ℤ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun x : ℝ => blockDiagonalEstimator q ell L (x:UnitAddCircle)) := by
  unfold blockDiagonalEstimator blockPhaseEstimator
  exact hq.add (contDiff_const.mul (ContDiff.sum (fun i _ => fourier_diagonal_smooth_lift (L i))))
lemma blockDiagonalEstimator_reflection {n : ℕ} {q : UnitAddCircle → ℂ}
    (hq : ∀ z, q (-z) = conj (q z)) (ell : ℝ) (L : Fin n → ℤ)
    (z : UnitAddCircle) :
    blockDiagonalEstimator q ell L (-z) = conj (blockDiagonalEstimator q ell L z) := by
  have hf (x : UnitAddCircle) : fourier 1 (-x) = conj (fourier 1 x) := by
    simpa only [fourier_apply,zsmul_neg] using (fourier_neg' (n := 1) (x := x))
  unfold blockDiagonalEstimator blockPhaseEstimator
  simp only [hq,zsmul_neg,hf,map_add,map_mul,map_sum,map_inv₀,
    map_natCast,Complex.conj_ofReal]

namespace ActualColoredBlock
variable {m : ℕ} {C E : ColoredState (Fin m)} {β : Equiv.Perm TripleTorus}
    {D : UnitAddCircle → ℂ} (h : ActualColoredBlock C E β D)
include h
lemma estimator_smooth :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => D (x:UnitAddCircle)) := by
  obtain ⟨_,_,_,_,_,_,hqs,_,_,_,_,_,_,_,rfl⟩ := h.witness
  exact blockDiagonalEstimator_smooth hqs _ _
lemma estimator_reflection (z : UnitAddCircle) : D (-z) = conj (D z) := by
  obtain ⟨_,_,_,_,_,_,_,hqr,_,_,_,_,_,_,rfl⟩ := h.witness
  exact blockDiagonalEstimator_reflection hqr _ _ _
end ActualColoredBlock
end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.CyclicPrediction ===
section

namespace OAI

/-! Repeated blocks, prediction budgets, physical Laurent polynomials, and actual cyclic approximation. -/

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- A finite trace of actual centered blocks. `A` is exactly the sum of their
estimators. This data retains each anchor and each physical passage. -/
inductive ActualColoredBlocks {m : ℕ} (C : ColoredState (Fin m)) :
    ColoredState (Fin m) → ℕ → Equiv.Perm TripleTorus → (UnitAddCircle → ℂ) → Prop
  | nil : ActualColoredBlocks C C 0 (Equiv.refl _) (fun _ => 0)
  | snoc {E F : ColoredState (Fin m)} {k : ℕ} {α β : Equiv.Perm TripleTorus}
      {A D : UnitAddCircle → ℂ} (h : ActualColoredBlocks C E k α A)
      (hb : ActualColoredBlock E F β D) :
      ActualColoredBlocks C F (k+1) (α.trans β) (fun z => A z+D z)

namespace ActualColoredBlocks
variable {m : ℕ} {C E : ColoredState (Fin m)} {k : ℕ} {α : Equiv.Perm TripleTorus}
    {A : UnitAddCircle → ℂ} (h : ActualColoredBlocks C E k α A)
include h
lemma continuous : Continuous α := by
  induction h with
  | nil => exact continuous_id
  | snoc h hb ih => exact hb.continuous.comp ih
lemma preserves : MeasurePreserving α tripleVolume tripleVolume := by
  induction h with
  | nil => exact MeasurePreserving.id _
  | snoc h hb ih => exact hb.preserves.comp ih
lemma physicalError_eq (f g : TripleTorus → ℂ) :
    physicalError (f ∘ α) (g ∘ α) = physicalError f g := by
  induction h generalizing f g with
  | nil => rfl
  | @snoc E F k α β A D h hb ih =>
    change physicalError ((f ∘ β) ∘ α) ((g ∘ β) ∘ α) = _
    rw [ih,hb.physicalError_eq]
lemma estimator_continuous : Continuous A := by
  induction h with
  | nil => exact continuous_const
  | snoc _ hb ih => exact ih.add hb.estimator_continuous
lemma estimator_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
    (fun x : ℝ => A (x:UnitAddCircle)) := by
  induction h with
  | nil => exact contDiff_const
  | snoc _ hb ih => exact ih.add hb.estimator_smooth
lemma estimator_reflection (z : UnitAddCircle) : A (-z) = conj (A z) := by
  induction h with
  | nil => simp
  | snoc _ hb ih => simp only [ih,hb.estimator_reflection,map_add]
end ActualColoredBlocks

lemma integral_blockPreviousError_eq {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hc : ∀ r, Continuous (p r)) (b : Fin m → ℂ) {A : UnitAddCircle → ℂ}
    (hA : Continuous A) (k : ℕ) :
    (∫ z, blockPreviousError p b A k z ∂phaseHaar) =
      ∑ r, ∫ z, p r z*‖A z-(k:ℂ)*b r‖^2 ∂phaseHaar := by
  apply integral_finsetSum
  intro r _
  exact continuous_circle_integrable ((hc r).mul ((hA.sub continuous_const).norm.pow 2))

lemma block_increment_budget {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1/100) :
    4/δ+δ^2 ≤ 5/δ := by
  have hd' : δ ≤ 1 := by linarith
  have hs : δ^2 ≤ 1 := by nlinarith
  have hi : 1 ≤ 1/δ := (le_div_iff₀ hd).2 (by simpa using hd')
  simp only [div_eq_mul_inv] at *
  linarith

/-- Source04's repeated blocks, with every new center formed from the actual
current densities. Physical transport, not a spectral model, keeps the mass
strictly below two. No future uniform strength bound is required. -/
theorem actual_repeated_blocks {m : ℕ} (C : ColoredState (Fin m))
    (τR : Fin m → Fin m) (hτR : Involutive τR) (hrC : C.Reflection τR)
    (tags : Fin m → ℂ) (htags : ∀ r, ‖tags r‖ ≤ 1)
    (htrR : ∀ r, tags (τR r) = conj (tags r))
    {delta ε κ : ℝ} (hd : 0 < delta) (hd1 : delta ≤ 1/100) (hε : 0 < ε) (hκ : 0 < κ)
    (hmass : (∫ z, blockTotal C.density z ∂phaseHaar) < 2) (K : ℕ) :
    ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus, ∃ A : UnitAddCircle → ℂ,
      ActualColoredBlocks C E K α A ∧
      (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < ε) ∧
      ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-400*(K:ℝ)*delta^2 ≤
        ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
      ((∫ z, blockPreviousError E.density tags A K z ∂phaseHaar) ≤ (K:ℝ)*(5/delta)) ∧
      (∫ z, blockTotal E.density z ∂phaseHaar) < 2 ∧ E.Reflection τR ∧
      (0 < K → ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ) := by
  induction K generalizing ε with
  | zero =>
    refine ⟨C,Equiv.refl _,fun _ => 0,ActualColoredBlocks.nil,?_,?_,?_,hmass,hrC,?_⟩
    · intro r
      simpa [physicalError] using hε
    · simp
    · simp [blockPreviousError]
    · omega
  | succ K ih =>
    obtain ⟨E,α,A,hpath,hphys,hsqrt,hpred,hmassE,hrE,_hgoodE⟩ := ih (show 0 < ε/4 by positivity)
    obtain ⟨η,hη,hmassBudget⟩ := E.mass_transport_tolerance hmassE
    let e : ℝ := min η (ε/4)
    have he : 0 < e := lt_min hη (by positivity)
    obtain ⟨F,β,D,hblock,hphysB,hsqrtB,hpredB,hrF,hgoodF⟩ := actual_reflected_block E
      τR hτR hrE tags htags htrR hpath.estimator_continuous K hd hd1
      (sq_pos_of_pos hd) he hκ hmassE.le
    have hsmall r : physicalError (E.vector r) (F.vector r ∘ β) < η :=
      (hphysB r).trans_le (min_le_left _ _)
    have hmassF := hmassBudget F β D hblock hsmall
    refine ⟨F,α.trans β,fun z => A z+D z,hpath.snoc hblock,?_,?_,?_,hmassF,hrF,fun _ => hgoodF⟩
    · intro r
      have hmove : physicalError (E.vector r ∘ α) ((F.vector r ∘ β) ∘ α) < ε/4 := by
        rw [hpath.physicalError_eq]
        exact (hphysB r).trans_le (min_le_right _ _)
      have htriangle := physicalError_triangle (C.vector_continuous r)
        ((E.vector_continuous r).comp hpath.continuous)
        (((F.vector_continuous r).comp hblock.continuous).comp hpath.continuous)
      change physicalError (C.vector r) ((F.vector r ∘ β) ∘ α) < ε
      have hh := hphys r
      linarith
    · push_cast
      nlinarith [sq_nonneg delta]
    · rw [integral_blockPreviousError_eq (A := fun z => A z+D z) F.density_continuous tags
        (hpath.estimator_continuous.add hblock.estimator_continuous) (K+1)]
      simp only [Nat.cast_add,Nat.cast_one] at *
      have hinc := block_increment_budget hd hd1
      nlinarith

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- δ and K are fixed before any block strengths or lengths, with the exact
source choice K=ceil(10/(ε²δ)). -/
lemma exists_prediction_budget {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/100 ∧
      let K := ⌈10/(ε^2*δ)⌉₊
      0 < K ∧ 400*(K:ℝ)*δ^2 < τ ∧ 5/((K:ℝ)*δ) < ε^2 := by
  let δ := min (1/100) (min (ε^2*τ/16000) (τ/1600))/2
  have hd : 0 < δ := half_pos (lt_min (by norm_num)
    (lt_min (by positivity) (by positivity)))
  have hd1 : δ ≤ 1/100 := by
    have h := min_le_left (1/100:ℝ) (min (ε^2*τ/16000) (τ/1600))
    dsimp only [δ]
    linarith
  have hde : δ ≤ ε^2*τ/16000 := by
    have h := (min_le_right (1/100:ℝ) (min (ε^2*τ/16000) (τ/1600))).trans (min_le_left _ _)
    dsimp only [δ] at *
    linarith
  have hdt : δ ≤ τ/1600 := by
    have h := (min_le_right (1/100:ℝ) (min (ε^2*τ/16000) (τ/1600))).trans (min_le_right _ _)
    dsimp only [δ] at *
    linarith
  let K := ⌈10/(ε^2*δ)⌉₊
  have hden : 0 < ε^2*δ := mul_pos (sq_pos_of_pos hε) hd
  have hn0 : 0 < (K:ℝ) := (div_pos (by norm_num) hden).trans_le (Nat.le_ceil _)
  have hn : 0 < K := by exact_mod_cast hn0
  have hupper : (K:ℝ) < 10/(ε^2*δ)+1 := Nat.ceil_lt_add_one (by positivity)
  have heq : (10/(ε^2*δ)+1)*δ^2 = 10*δ/ε^2+δ^2 := by field_simp
  have hloss : 400*(K:ℝ)*δ^2 < τ := by
    have hm := mul_lt_mul_of_pos_right hupper (sq_pos_of_pos hd)
    rw [heq] at hm
    have h1 : 10*δ/ε^2 ≤ τ/1600 := (div_le_iff₀ (sq_pos_of_pos hε)).2 (by nlinarith)
    have h2 : δ^2 ≤ τ/1600 := by
      have : δ ≤ 1 := by linarith
      nlinarith
    nlinarith
  have hlower : 10 ≤ (K:ℝ)*(ε^2*δ) := (div_le_iff₀ hden).1 (Nat.le_ceil _)
  have hp : 5/((K:ℝ)*δ) < ε^2 := (div_lt_iff₀ (mul_pos hn0 hd)).2 (by nlinarith)
  exact ⟨δ,hd,hd1,hn,hloss,hp⟩

lemma averaged_prediction_identity {m : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r, Continuous (p r)) (b : Fin m → ℂ) {A : UnitAddCircle → ℂ}
    (hA : Continuous A) {K : ℕ} (hK : 0 < K) :
    (∑ r, ∫ z, p r z*‖A z/(K:ℂ)-b r‖^2 ∂phaseHaar) =
      (∫ z, blockPreviousError p b A K z ∂phaseHaar)/(K:ℝ)^2 := by
  classical
  have hKc : (K:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
  have he (r : Fin m) (z : UnitAddCircle) :
      A z/(K:ℂ)-b r = (A z-(K:ℂ)*b r)/(K:ℂ) := by
    field_simp
  simp_rw [he,norm_div,Complex.norm_natCast,div_pow]
  simp_rw [← mul_div_assoc,integral_div]
  rw [← Finset.sum_div,integral_blockPreviousError_eq hp b hA]

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- The source prediction estimate, for actual reflected packet passages.
The smooth-neighborhood requirement is not included here: it remains to be
threaded through the passage selection before exporting Proposition 4.1. -/
theorem actual_density_prediction {m : ℕ} (C : ColoredState (Fin m))
    (τR : Fin m → Fin m) (hτR : Involutive τR) (hrC : C.Reflection τR)
    (tags : Fin m → ℂ) (htags : ∀ r, ‖tags r‖ ≤ 1)
    (htrR : ∀ r, tags (τR r) = conj (tags r))
    {ε τ η κ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hη : 0 < η) (hκ : 0 < κ)
    (hmass : (∫ z, blockTotal C.density z ∂phaseHaar) < 2) :
    ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
      ∃ Ψ : UnitAddCircle → ℂ, ∃ K : ℕ, ∃ A : UnitAddCircle → ℂ,
      0 < K ∧ ActualColoredBlocks C E K α A ∧ Ψ = (fun z => A z/(K:ℂ)) ∧
      (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < η) ∧
      ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-τ <
        ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
      ((∑ r, ∫ z, E.density r z*‖Ψ z-tags r‖^2 ∂phaseHaar) < ε^2) ∧
      Continuous Ψ ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => Ψ (x:UnitAddCircle)) ∧
      (∀ z, Ψ (-z) = conj (Ψ z)) ∧
      (∫ z, blockTotal E.density z ∂phaseHaar) < 2 ∧ E.Reflection τR ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ := by
  obtain ⟨δ,hd,hd1,hK,hloss,hbudget⟩ := exists_prediction_budget hε hτ
  let K := ⌈10/(ε^2*δ)⌉₊
  change 0 < K at hK
  obtain ⟨E,α,A,hpath,hphys,hsqrt,hpred,hmassE,hrE,hgood⟩ :=
    actual_repeated_blocks C τR hτR hrC tags htags htrR hd hd1 hη hκ hmass K
  refine ⟨E,α,fun z => A z/(K:ℂ),K,A,hK,hpath,rfl,hphys,?_,?_,
    hpath.estimator_continuous.div_const _,hpath.estimator_smooth.div_const _,?_,
    hmassE,hrE,hgood hK⟩
  · change 400*(K:ℝ)*δ^2 < τ at hloss
    linarith
  · rw [averaged_prediction_identity E.density_continuous tags hpath.estimator_continuous hK]
    have hKr : 0 < (K:ℝ) := by exact_mod_cast hK
    have he : (K:ℝ)*(5/δ)/(K:ℝ)^2 = 5/((K:ℝ)*δ) := by field_simp
    exact (div_le_div_of_nonneg_right hpred (sq_nonneg _)).trans_lt (he ▸ hbudget)
  · intro z
    simp only [hpath.estimator_reflection]
    simp

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
namespace ColoredState
variable {m : ℕ} (C : ColoredState (Fin m))

/-- Literal packet spectral calculus, evaluated in the current coordinates. -/
def weightedVector (a : C.Index → UnitAddCircle → ℂ) (x : TripleTorus) : ℂ :=
  ∑ i, packet (C.packets.m i)
    (fun u => a i (C.packets.m i • (C.packets.periodic.lift u.1:UnitAddCircle))*C.packets.A i u) x

lemma weightedVector_continuous {a : C.Index → UnitAddCircle → ℂ}
    (ha : ∀ i, Continuous (a i)) : Continuous (C.weightedVector a) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_packet
  exact ((ha i).comp (((AddCircle.continuous_mk' 1).comp
    (C.packets.speed_continuous.comp continuous_fst)).const_smul (C.packets.m i))).mul
    (C.packets.continuous_amplitude i)

lemma weighted_packet_spectral {a : UnitAddCircle → ℂ} (ha : Continuous a) (i : C.Index) :
    packetSpectralMeasure (fun x => (C.packets.periodic.lift x:UnitAddCircle)) (C.packets.m i)
      (fun u => a (C.packets.m i • (C.packets.periodic.lift u.1:UnitAddCircle))*C.packets.A i u) =
    phaseHaar.withDensity (fun z => ENNReal.ofReal (C.packets.density i z*‖a z‖^2)) := by
  have hz : Measurable (fun u : UnitAddCircle × UnitAddCircle =>
      C.packets.m i • (C.packets.periodic.lift u.1:UnitAddCircle)) :=
    ((((AddCircle.continuous_mk' 1).comp C.packets.speed_continuous).comp
      continuous_fst).const_smul (C.packets.m i)).measurable
  have hs := energy_map_multiplier hz (C.packets.continuous_amplitude i).measurable
    (C.packets.density_continuous i).measurable.ennreal_ofReal
    (C.packets.density_spectral C.spare i) ha.measurable
  have hh : (fun z => ENNReal.ofReal (C.packets.density i z*‖a z‖^2)) =
      (fun z => ENNReal.ofReal (C.packets.density i z))*energyWeight a := by
    funext z
    exact ENNReal.ofReal_mul (C.packets.density_nonneg i z)
  rw [hh]
  exact hs

lemma weightedVector_energy {a : C.Index → UnitAddCircle → ℂ}
    (ha : ∀ i, Continuous (a i)) :
    (∫ x, ‖C.weightedVector a x‖^2 ∂tripleVolume) =
      ∑ i, ∫ z, C.packets.density i z*‖a i z‖^2 ∂phaseHaar := by
  let B (i : C.Index) (u : UnitAddCircle × UnitAddCircle) : ℂ :=
    a i (C.packets.m i • (C.packets.periodic.lift u.1:UnitAddCircle))*C.packets.A i u
  have hB (i : C.Index) : Continuous (B i) :=
    ((ha i).comp (((AddCircle.continuous_mk' 1).comp
      (C.packets.speed_continuous.comp continuous_fst)).const_smul (C.packets.m i))).mul
      (C.packets.continuous_amplitude i)
  have hφ : Continuous (fun x => (C.packets.periodic.lift x:UnitAddCircle)) :=
    (AddCircle.continuous_mk' 1).comp C.packets.speed_continuous
  have h := disjoint_packet_list_correlation C.packets.m B hB hφ
    (fun i j hij hm => (hij (C.injective hm)).elim) 0
  have he (x : TripleTorus) :
      conj (∑ i, packet (C.packets.m i) (B i) x)*
      (∑ i, packet (C.packets.m i) (B i)
        (twistIter (fun u => (C.packets.periodic.lift u:UnitAddCircle)) 0 x)) =
      ((‖C.weightedVector a x‖^2:ℝ):ℂ) := by
    simp only [twistIter,zero_zsmul,add_zero]
    change conj (C.weightedVector a x)*C.weightedVector a x = _
    rw [mul_comm,Complex.mul_conj,Complex.sq_norm]
  simp_rw [he] at h
  change _ = ∑ i, ∫ z, fourier 0 z ∂packetSpectralMeasure _ _ _ at h
  dsimp only [B] at h
  simp_rw [C.weighted_packet_spectral (ha _)] at h
  have hm (i : C.Index) : (∫ z, fourier 0 z ∂phaseHaar.withDensity
      (fun z => ENNReal.ofReal (C.packets.density i z*‖a i z‖^2))) =
      ((∫ z, C.packets.density i z*‖a i z‖^2 ∂phaseHaar:ℝ):ℂ) := by
    erw [moment_withDensity_real
      (((C.packets.density_continuous i).mul ((ha i).norm.pow 2)).measurable)
      (fun z => mul_nonneg (C.packets.density_nonneg i z) (sq_nonneg _)) (fourier 0)]
    simp only [fourier_zero,mul_one,integral_complex_ofReal]
    rfl
  simp_rw [hm] at h
  rw [integral_complex_ofReal,← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

lemma weightedVector_sub (a b : C.Index → UnitAddCircle → ℂ) (x : TripleTorus) :
    C.weightedVector (fun i z => a i z-b i z) x =
      C.weightedVector a x-C.weightedVector b x := by
  simp only [weightedVector,packet,sub_mul,Finset.sum_sub_distrib]

lemma weightedVector_tags (b : Fin m → ℂ) (x : TripleTorus) :
    C.weightedVector (fun i _ => b (C.color i)) x = ∑ r, b r*C.vector r x := by
  classical
  simp only [weightedVector,vector,colorVector,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [mul_ite,mul_zero]
  simp [packet,mul_assoc]

lemma weighted_density_colors (b : Fin m → ℂ) {Ψ : UnitAddCircle → ℂ}
    (hΨ : Continuous Ψ) :
    (∑ i, ∫ z, C.packets.density i z*‖Ψ z-b (C.color i)‖^2 ∂phaseHaar) =
      ∑ r, ∫ z, C.density r z*‖Ψ z-b r‖^2 ∂phaseHaar := by
  classical
  have hint (i : C.Index) (r : Fin m) : Integrable
      (fun z => (if C.color i = r then C.packets.density i z else 0)*‖Ψ z-b r‖^2) phaseHaar := by
    apply continuous_circle_integrable
    split_ifs
    · exact (C.packets.density_continuous i).mul ((hΨ.sub continuous_const).norm.pow 2)
    · fun_prop
  simp only [density,colorDensity,Finset.sum_mul]
  simp_rw [integral_finsetSum _ (fun i _ => hint i _)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have he (r : Fin m) : (∫ z, (if C.color i = r then C.packets.density i z else 0)*
      ‖Ψ z-b r‖^2 ∂phaseHaar) =
      if C.color i = r then (∫ z, C.packets.density i z*‖Ψ z-b r‖^2 ∂phaseHaar) else 0 := by
    split_ifs <;> simp_all
  simp_rw [he]
  simp

/-- The density prediction error is exactly the squared physical L² error
for the literal packet multiplier; no cyclic-space calculus is assumed. -/
lemma physical_prediction_energy (b : Fin m → ℂ) {Ψ : UnitAddCircle → ℂ}
    (hΨ : Continuous Ψ) :
    (∫ x, ‖C.weightedVector (fun _ => Ψ) x-∑ r, b r*C.vector r x‖^2 ∂tripleVolume) =
      ∑ r, ∫ z, C.density r z*‖Ψ z-b r‖^2 ∂phaseHaar := by
  simp_rw [← C.weightedVector_tags,← C.weightedVector_sub]
  have hh (i : C.Index) : Continuous (fun z => Ψ z-b (C.color i)) :=
    hΨ.sub continuous_const
  rw [C.weightedVector_energy hh]
  exact C.weighted_density_colors b hΨ

end ColoredState
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
namespace ColoredState
variable {m : ℕ} (C : ColoredState (Fin m))

/-- A finite Laurent polynomial in the actual twist Koopman operator. -/
def laurent (c : ℤ →₀ ℂ) (x : TripleTorus) : ℂ :=
  ∑ k ∈ c.support, c k*C.totalVector
    (twistIter (fun u => (C.packets.periodic.lift u:UnitAddCircle)) k x)

lemma laurent_eq_multiplier (c : ℤ →₀ ℂ) (x : TripleTorus) :
    C.laurent c x = C.weightedVector (fun _ z => ∑ k ∈ c.support, c k*fourier k z) x := by
  simp only [laurent,C.totalVector_eq,Finset.mul_sum]
  simp only [packet_twistIter]
  simp only [weightedVector,packet]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma laurent_continuous (c : ℤ →₀ ℂ) : Continuous (C.laurent c) := by
  have hh : C.laurent c = C.weightedVector (fun _ z => ∑ k ∈ c.support, c k*fourier k z) :=
    funext (C.laurent_eq_multiplier c)
  rw [hh]
  exact C.weightedVector_continuous (fun _ => continuous_finsetSum _
    (fun k _ => continuous_const.mul (fourier k).continuous))

lemma multiplier_error_bound {Ψ Φ : UnitAddCircle → ℂ} (hΨ : Continuous Ψ) (hΦ : Continuous Φ)
    {δ : ℝ} (hbound : ∀ z, ‖Ψ z-Φ z‖ ≤ δ) :
    physicalError (C.weightedVector (fun _ => Ψ)) (C.weightedVector (fun _ => Φ)) ≤
      δ^2*(∫ z, blockTotal C.density z ∂phaseHaar) := by
  unfold physicalError
  simp_rw [← C.weightedVector_sub]
  have hh (i : C.Index) : Continuous (fun z => Ψ z-Φ z) := hΨ.sub hΦ
  rw [C.weightedVector_energy hh]
  have he : (∑ i, ∫ z, C.packets.density i z*‖Ψ z-Φ z‖^2 ∂phaseHaar) =
      ∫ z, (blockTotal C.density z)*‖Ψ z-Φ z‖^2 ∂phaseHaar := by
    simp_rw [C.totalDensity_eq,Finset.sum_mul]
    exact (integral_finsetSum _ (fun i _ => continuous_circle_integrable
      ((C.packets.density_continuous i).mul ((hΨ.sub hΦ).norm.pow 2)))).symm
  rw [he]
  calc
    _ ≤ ∫ z, (blockTotal C.density z)*δ^2 ∂phaseHaar := by
      apply integral_mono
      · exact continuous_circle_integrable ((continuous_finsetSum _ (fun r _ => C.density_continuous r)).mul
          ((hΨ.sub hΦ).norm.pow 2))
      · exact continuous_circle_integrable ((continuous_finsetSum _ (fun r _ => C.density_continuous r)).mul continuous_const)
      · intro z
        apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun r _ => C.density_nonneg r z))
        exact pow_le_pow_left₀ (norm_nonneg _) (hbound z) 2
    _ = _ := by rw [integral_mul_const,mul_comm]

/-- Continuous spectral multiplication lies in the physical cyclic space,
proved by actual finite Laurent approximants, with any squared L² tolerance. -/
lemma exists_laurent_approx {Ψ : UnitAddCircle → ℂ} (hΨ : Continuous Ψ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℤ →₀ ℂ, physicalError (C.weightedVector (fun _ => Ψ)) (C.laurent c) < ε := by
  let M := ∫ z, blockTotal C.density z ∂phaseHaar
  have hM : 0 ≤ M := integral_nonneg (fun z => Finset.sum_nonneg (fun r _ => C.density_nonneg r z))
  let δ := min 1 (ε/(M+1))/2
  have hd : 0 < δ := half_pos (lt_min zero_lt_one (div_pos he (by positivity)))
  have hd1 : δ ≤ 1 := by dsimp only [δ]; linarith [min_le_left (1:ℝ) (ε/(M+1))]
  have hdε : δ*(M+1) < ε := by
    have hi := min_le_right (1:ℝ) (ε/(M+1))
    have heq : (ε/(M+1))*(M+1) = ε := div_mul_cancel₀ _ (by positivity)
    have hq : 0 < ε/(M+1) := div_pos he (by positivity)
    have hh : δ < ε/(M+1) := by dsimp only [δ]; linarith
    have hb := mul_lt_mul_of_pos_right hh (show 0 < M+1 by positivity)
    linarith
  have hsmall : δ^2*M < ε := by
    have hg : δ^2 ≤ δ := by nlinarith
    have hh := mul_le_mul_of_nonneg_right hg hM
    nlinarith
  obtain ⟨c,hc⟩ := exists_uniform_laurent hΨ hd
  refine ⟨c,?_⟩
  have hΦ : Continuous (fun z : UnitAddCircle => ∑ k ∈ c.support, c k*fourier k z) :=
    continuous_finsetSum _ (fun k _ => continuous_const.mul (fourier k).continuous)
  have hb := C.multiplier_error_bound hΨ hΦ (fun z => (hc z).le)
  have hv : C.laurent c = C.weightedVector (fun _ z => ∑ k ∈ c.support, c k*fourier k z) :=
    funext (C.laurent_eq_multiplier c)
  rw [← hv] at hb
  exact hb.trans_lt hsmall

end ColoredState
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma physicalError_symm (f g : TripleTorus → ℂ) : physicalError f g = physicalError g f := by
  unfold physicalError
  simp only [norm_sub_rev]

lemma physicalError_const_mul {f g : TripleTorus → ℂ} (b : ℂ) :
    physicalError (fun x => b*f x) (fun x => b*g x) = ‖b‖^2*physicalError f g := by
  unfold physicalError
  simp_rw [← mul_sub,norm_mul,mul_pow]
  rw [integral_const_mul]

lemma physicalError_tagged_sum {m : ℕ} {f g : Fin m → TripleTorus → ℂ}
    (hf : ∀ r, Continuous (f r)) (hg : ∀ r, Continuous (g r))
    (b : Fin m → ℂ) (hb : ∀ r, ‖b r‖ ≤ 1) {η : ℝ}
    (he : ∀ r, physicalError (f r) (g r) ≤ η) :
    physicalError (fun x => ∑ r, b r*f r x) (fun x => ∑ r, b r*g r x) ≤ (m:ℝ)^2*η := by
  have ht := physicalError_sum (fun r => continuous_const.mul (hf r))
    (fun r => continuous_const.mul (hg r)) (f := fun r x => b r*f r x) (g := fun r x => b r*g r x)
  simp_rw [physicalError_const_mul] at ht
  have hi r : ‖b r‖^2*physicalError (f r) (g r) ≤ η := by
    have hsq := pow_le_pow_left₀ (norm_nonneg (b r)) (hb r) 2
    calc
      _ ≤ 1*physicalError (f r) (g r) := mul_le_mul_of_nonneg_right (by simpa using hsq) (physicalError_nonneg _ _)
      _ ≤ η := by simpa using he r
  have hs := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin m))) => hi r)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs ht
  have hn : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hs hn
  nlinarith

/-- Actual finite Laurent approximation to the OLD tagged packet sum after
reflected signal blocks. Neither a cyclic-space oracle nor a formal spectral
operator is used: the witness is a literal finite sum of twist iterates. -/
theorem actual_cyclic_prediction {m : ℕ} (C : ColoredState (Fin m))
    (τR : Fin m → Fin m) (hτR : Involutive τR) (hrC : C.Reflection τR)
    (tags : Fin m → ℂ) (htags : ∀ r, ‖tags r‖ ≤ 1)
    (htrR : ∀ r, tags (τR r) = conj (tags r))
    {ε τ η κ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hη : 0 < η) (hκ : 0 < κ)
    (hmass : (∫ z, blockTotal C.density z ∂phaseHaar) < 2) :
    ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
      ∃ c : ℤ →₀ ℂ, ∃ K : ℕ, ∃ A : UnitAddCircle → ℂ,
      0 < K ∧ ActualColoredBlocks C E K α A ∧
      (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < η) ∧
      ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-τ <
        ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
      physicalError (fun x => ∑ r, tags r*C.vector r x) (E.laurent c ∘ α) < ε^2 ∧
      (∫ z, blockTotal E.density z ∂phaseHaar) < 2 ∧ E.Reflection τR ∧
      ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ := by
  let e := min η (ε^2/(16*((m:ℝ)+1)^2))
  have he : 0 < e := lt_min hη (div_pos (sq_pos_of_pos hε) (by positivity))
  obtain ⟨E,α,Ψ,K,A,hK,hpath,hΨdef,hphys,hsqrt,hpred,hΨ,_,_,hmassE,hrE,hgood⟩ :=
    actual_density_prediction C τR hτR hrC tags htags htrR (show 0 < ε/8 by positivity)
      hτ he hκ hmass
  obtain ⟨c,hc⟩ := E.exists_laurent_approx hΨ (show 0 < ε^2/64 by positivity)
  refine ⟨E,α,c,K,A,hK,hpath,fun r => (hphys r).trans_le (min_le_left _ _),hsqrt,?_,hmassE,hrE,hgood⟩
  let G : TripleTorus → ℂ := fun x => ∑ r, tags r*E.vector r x
  let F : TripleTorus → ℂ := fun x => ∑ r, tags r*C.vector r x
  let W := E.weightedVector (fun _ => Ψ)
  have hG : Continuous G := continuous_finsetSum _ (fun r _ => continuous_const.mul (E.vector_continuous r))
  have hF : Continuous F := continuous_finsetSum _ (fun r _ => continuous_const.mul (C.vector_continuous r))
  have hW : Continuous W := E.weightedVector_continuous (fun _ => hΨ)
  have hp : physicalError G W < (ε/8)^2 := by
    rw [physicalError_symm]
    exact (E.physical_prediction_energy tags hΨ).trans_lt hpred
  have ht := physicalError_triangle hG hW (E.laurent_continuous c)
  have heL : physicalError G (E.laurent c) < ε^2/16 := by linarith
  have htag : physicalError F (G ∘ α) ≤ (m:ℝ)^2*e :=
    physicalError_tagged_sum C.vector_continuous
      (fun r => (E.vector_continuous r).comp hpath.continuous) tags htags
      (fun r => (hphys r).le)
  have hsmall : (m:ℝ)^2*e < ε^2/16 := by
    have he' : e ≤ ε^2/(16*((m:ℝ)+1)^2) := min_le_right _ _
    have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
    have hden : 0 < 16*((m:ℝ)+1)^2 := by positivity
    have hmul : e*(16*((m:ℝ)+1)^2) ≤ ε^2 := (le_div_iff₀ hden).1 he'
    nlinarith [sq_nonneg (m:ℝ)]
  have hlast := physicalError_triangle hF (hG.comp hpath.continuous)
    ((E.laurent_continuous c).comp hpath.continuous)
  rw [hpath.physicalError_eq] at hlast
  change physicalError F (E.laurent c ∘ α) < ε^2
  linarith [sq_pos_of_pos hε]

end ThreeTorus
end
end

section

noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma physicalDist_const_mul {f g : TripleTorus → ℂ} (b : ℂ) :
    physicalDist (fun x => b*f x) (fun x => b*g x) = ‖b‖*physicalDist f g := by
  rw [physicalDist,physicalError_const_mul,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

lemma finite_weighted_dist_le {ι : Type*} [Fintype ι] {f g : ι → TripleTorus → ℂ}
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i))
    (b : ι → ℂ) {r : ℝ} (hd : ∀ i, physicalDist (f i) (g i) ≤ r) :
    physicalDist (fun x => ∑ i, b i*f i x) (fun x => ∑ i, b i*g i x) ≤ (∑ i, ‖b i‖)*r := by
  calc
    _ ≤ ∑ i, physicalDist (fun x => b i*f i x) (fun x => b i*g i x) :=
      physicalDist_finsum (fun i => (continuous_const.mul (hf i)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun i => (continuous_const.mul (hg i)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ ≤ ∑ i, ‖b i‖*r := by
      simp_rw [physicalDist_const_mul]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hd i) (norm_nonneg _))
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- The TWO separating passages simultaneously approximate the total vector,
its arbitrarily tagged test, and total density. Tags are fixed BEFORE choice. -/
theorem exists_colored_separation_small {n : ℕ} (F : PassagePackets (Fin n))
    (hd : ∀ i j, i ≠ j → F.m i = F.m j → Disjoint (F.cylinderCore i) (F.cylinderCore j))
    (τ : Fin n → Fin n) (hτ : Involutive τ) (hr : F.Reflection τ)
    (b : Fin n → ℂ) (Q : PhysicalJetData) (frame : PhysicalFrame)
    {ε κ ζ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hζ : 0 < ζ) :
    ∃ C : ColoredState (Fin n), ∃ α : Equiv.Perm TripleTorus, ∃ frame' : PhysicalFrame,
      Continuous α ∧ MeasurePreserving α tripleVolume tripleVolume ∧
      frame'.chart=frame.chart.trans α ∧ C.Reflection τ ∧
      (∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ C.packets.GoodArc δ) ∧
      Q.Close ζ frame F.V frame' C.packets.V ∧
      physicalDist (finitePacketVector F.m F.A) (C.totalVector ∘ α) < ε ∧
      physicalDist (fun x => ∑ i, b i*packet (F.m i) (F.A i) x)
        ((fun x => ∑ i, b i*C.vector i x) ∘ α) < ε ∧
      (∫ z, |blockTotal C.density z-(∑ i, F.marginalDensity i z)| ∂phaseHaar) < ε := by
  classical
  let B : ℝ := n+∑ i, ‖b i‖
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let r := min (ε/(B+1)) 1
  have hrp : 0 < r := lt_min (div_pos hε (by positivity)) zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have hbr : (B+1)*r ≤ ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < B+1)).1 (min_le_left (ε/(B+1)) 1)
    dsimp [r]; nlinarith
  have hnr : (n:ℝ)*r < ε := by
    have hn : (n:ℝ) ≤ B := by dsimp [B]; exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => norm_nonneg _))
    nlinarith
  have htr : (∑ i, ‖b i‖)*r < ε := by
    have hn : (∑ i, ‖b i‖) ≤ B := by dsimp [B]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    nlinarith
  obtain ⟨C,α,frame',hαc,hαm,hfr,hCr,hgood,hjet,herr⟩ :=
    exists_colored_separation F hd τ hτ hr Q frame (sq_pos_of_pos hrp) hκ hζ
  have hdist (i : Fin n) : physicalDist (packet (F.m i) (F.A i)) (C.vector i ∘ α) ≤ r :=
    ((physicalDist_lt_iff _ _ hrp).2 (herr i).1).le
  refine ⟨C,α,frame',hαc,hαm,hfr,hCr,hgood,hjet,?_,?_,?_⟩
  · have hh := finite_weighted_dist_le (fun i => continuous_packet (F.continuous_amplitude i))
      (fun i => (C.vector_continuous i).comp hαc) (fun _ => (1:ℂ)) hdist
    simp only [one_mul,norm_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    exact hh.trans_lt hnr
  · exact (finite_weighted_dist_le (fun i => continuous_packet (F.continuous_amplitude i))
      (fun i => (C.vector_continuous i).comp hαc) b hdist).trans_lt htr
  · have hh := integral_abs_sum_sub_le_of_integrable
      (fun i => (C.density_continuous i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (fun i => F.marginalDensity_integrable i)
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => (herr i).2.le)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
    refine (hh.trans hsum).trans_lt ?_
    have hn := Nat.cast_nonneg (α := ℝ) n
    nlinarith
end ThreeTorus
end
end

section

noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- Full source05 preparation through BOTH support-separating passages. The
same arbitrary tags, reality, physical errors and total density are retained. -/
theorem exists_prediction_ready (F : MeasurablePackets)
    {τ : F.Index → F.Index} (hr : F.Reflection τ)
    {δ l u : ℝ} (hδ : 0 ≤ δ) (hd : δ < 1/2) (hdl : δ < l) (hud : u < 1-δ)
    (hsupp : F.Supported l u)
    (V : ℝ → ℝ) (hp : Periodic V 1) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hv : ∀ x ∈ Ioo δ (1-δ), 0 < deriv V x)
    (hflat : F.spectrum (fun z => (hp.lift z:UnitAddCircle))=phaseHaar)
    {h : TripleTorus → ℂ} (hh : Continuous h) (hrh : ∀ x, conj (h x)=h x)
    (hch : ∫ x, h x ∂tripleVolume=0) (hbh : ∀ x, ‖h x‖ ≤ 1)
    (Q : PhysicalJetData) (frame : PhysicalFrame)
    {ε κ ζ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) (hζ : 0 < ζ) :
    ∃ n : ℕ, ∃ C : ColoredState (Fin n), ∃ ρ : Fin n → Fin n,
      ∃ b : Fin n → ℂ, ∃ α : Equiv.Perm TripleTorus, ∃ frame' : PhysicalFrame,
      Continuous α ∧ MeasurePreserving α tripleVolume tripleVolume ∧
      frame'.chart=frame.chart.trans α ∧ Involutive ρ ∧ C.Reflection ρ ∧
      (∀ i, b (ρ i)=conj (b i)) ∧
      (∃ δ' : ℝ, 0 < δ' ∧ δ' < 1/8 ∧ δ' < κ ∧ C.packets.GoodArc δ') ∧
      Q.Close ζ frame V frame' C.packets.V ∧
      physicalDist F.vector (C.totalVector ∘ α) < ε ∧
      physicalDist h ((fun x => ∑ i, b i*C.vector i x) ∘ α) < Real.sqrt (2*δ)+ε ∧
      (∫ z, |blockTotal C.density z-1| ∂phaseHaar) < ε := by
  classical
  let e := min (ε/32) (1/32)
  have he : 0 < e := lt_min (by positivity) (by norm_num)
  have he1 : e < 1/4 := (min_le_right _ _).trans_lt (by norm_num)
  have heε : 32*e ≤ ε := by have := min_le_left (ε/32) (1/32); dsimp [e]; linarith
  obtain ⟨G,H,α,P,hαc,hαm,hP,hHV,hGi,⟨d,hd0,hd8,hdκ,hGg,hHg⟩,hjet,hFG,hHH,hpG⟩ :=
    exists_prepared_pair F hr hδ hd hdl hud hsupp V hp hs hv hflat hh hrh hch hbh Q frame he hκ (half_pos hζ)
  obtain ⟨n,R,ρ,b,hRV,hRg,hρ,hRr,hb,hdR,hGR,hHR⟩ :=
    exists_ratio_packets_for_pair G.data H.data hd0.le hGg hHg hHV G.neg H.neg
      G.invol H.invol G.reflected H.reflected he
  let R' : RealPacketFamily := ⟨Fin n,inferInstance,R,ρ,hρ,hRr⟩
  change physicalDist G.vector R'.vector < e at hGR
  change physicalDist H.vector (fun x => ∑ i, b i*packet (R.m i) (R.A i) x) < e at hHR
  have hφ : Measurable (fun z => (hp.lift z:UnitAddCircle)) :=
    AddCircle.measurable_mk'.comp (continuous_of_continuous_lift (by simpa only [Periodic.lift_coe] using hs.continuous)).measurable
  have hf1 := F.flat_norm hφ hflat
  have hnG : physicalDist G.vector 0 < 1+e := by
    have ht := physicalDist_triangle (continuous_triple_memLp (G.continuous_vector.comp hαc)) F.vector_memLp MemLp.zero
    rw [physicalDist_symm (G.vector ∘ α) F.vector,hf1] at ht
    have hz : (0 : TripleTorus → ℂ) ∘ α = 0 := rfl
    rw [← hz,physicalDist_continuous_comp α hαc hαm] at ht
    linarith
  have hnR : physicalDist R'.vector 0 < 1+2*e := by
    have ht := physicalDist_triangle R'.vector_memLp G.vector_memLp MemLp.zero
    rw [physicalDist_symm R'.vector G.vector] at ht
    change physicalDist G.vector R'.vector < e at hGR
    linarith
  have hpR : (∫ z, |R'.density z-G.density z| ∂phaseHaar) < 4*e := by
    have hh := G.data.marginalDensity_distance R hRV
      (by intro x i j hij hm; exact (hij (hGi hm)).elim)
      (R.amplitude_disjoint_of_cylinderCore hdR)
    change (∫ z, |G.density z-R'.density z| ∂phaseHaar) ≤
      (physicalDist G.vector 0+physicalDist R'.vector 0)*physicalDist G.vector R'.vector at hh
    have hnorm : physicalDist G.vector 0+physicalDist R'.vector 0 < 4 := by linarith
    have hmp := mul_le_mul_of_nonneg_left hGR.le (add_nonneg (physicalDist_nonneg G.vector 0) (physicalDist_nonneg R'.vector 0))
    simp_rw [abs_sub_comm (R'.density _) (G.density _)]
    exact (hh.trans hmp).trans_lt (mul_lt_mul_of_pos_right hnorm he)
  obtain ⟨C,β,P',hβc,hβm,hP',hCr,hgood,hjet',hRC,hRb,hpC⟩ :=
    exists_colored_separation_small R hdR ρ hρ hRr b Q P he hκ (half_pos hζ)
  have hβac : Continuous (α.trans β) := hβc.comp hαc
  have hβam : MeasurePreserving (α.trans β) tripleVolume tripleVolume := hβm.comp hαm
  have hRC' : physicalDist (R'.vector ∘ α) (C.totalVector ∘ (α.trans β)) < e := by
    change physicalDist (R'.vector ∘ α) ((C.totalVector ∘ β) ∘ α) < e
    rw [physicalDist_continuous_comp α hαc hαm]
    exact hRC
  have hGR' : physicalDist (G.vector ∘ α) (R'.vector ∘ α) < e := by
    rw [physicalDist_continuous_comp α hαc hαm]
    exact hGR
  have hHC' : physicalDist (H.vector ∘ α)
      ((fun x => ∑ i, b i*C.vector i x) ∘ (α.trans β)) < 2*e := by
    have htag : Continuous (fun x => ∑ i, b i*packet (R.m i) (R.A i) x) :=
      continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_packet (R.continuous_amplitude i)))
    have hctag : Continuous (fun x => ∑ i, b i*C.vector i x) :=
      continuous_finsetSum _ (fun i _ => continuous_const.mul (C.vector_continuous i))
    change physicalDist (H.vector ∘ α) (((fun x => ∑ i, b i*C.vector i x) ∘ β) ∘ α) < 2*e
    rw [physicalDist_continuous_comp α hαc hαm]
    exact (physicalDist_triangle H.vector_memLp (continuous_triple_memLp htag)
      (continuous_triple_memLp (hctag.comp hβc))).trans_lt (by linarith)
  refine ⟨n,C,ρ,b,α.trans β,P',hβac,hβam,?_,hρ,hCr,hb,hgood,?_,?_,?_,?_⟩
  · rw [hP',hP]; rfl
  · rw [hRV] at hjet'
    exact (hjet.trans hjet').mono (by linarith)
  · have ht := physicalDist_triangle (continuous_triple_memLp (G.continuous_vector.comp hαc))
      (continuous_triple_memLp (R'.continuous_vector.comp hαc))
      (continuous_triple_memLp (C.totalVector_continuous.comp hβac))
    have ht' := physicalDist_triangle F.vector_memLp (continuous_triple_memLp (G.continuous_vector.comp hαc))
      (continuous_triple_memLp (C.totalVector_continuous.comp hβac))
    linarith
  · have hctag : Continuous (fun x => ∑ i, b i*C.vector i x) :=
      continuous_finsetSum _ (fun i _ => continuous_const.mul (C.vector_continuous i))
    have ht := physicalDist_triangle (continuous_triple_memLp hh) (continuous_triple_memLp (H.continuous_vector.comp hαc))
      (continuous_triple_memLp (hctag.comp hβac))
    linarith
  · have hpCi : Integrable (blockTotal C.density) phaseHaar :=
      integrable_finsetSum _ (fun i _ => (C.density_continuous i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    have ht := densityDist_triangle hpCi R'.density_integrable G.density_integrable
    have ht' := densityDist_triangle hpCi G.density_integrable (integrable_const (1:ℝ))
    change (∫ z, |blockTotal C.density z-R'.density z| ∂phaseHaar) < e at hpC
    linarith
end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.ControlledBlocks ===
section

namespace OAI

/-! Physical signal and derivative control through actual repeated blocks, cyclic prediction, and tag selection. -/

section

/-! The concrete signal producer with physical smooth restrictions. The first
passage integer is chosen only after the refresh family and all earlier
coordinates are fixed; the second is selected after the first output. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- Symmetric actual refresh--signal pairs, retaining the complete good arc
with arbitrarily small excluded measure. -/
theorem exists_colored_controlled_signal {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ L : ℕ, ∃ γ₀ : ℝ, 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ∀ (R : Type) [DecidableEq R], ∀ (C : ColoredState R),
      ∀ τR : R → R, C.Reflection τR →
      ∀ margin : ℝ, 0 < margin → C.InBand b D margin →
      ∀ (a : R → UnitAddCircle → ℂ), (∀ r, Continuous (a r)) →
      ∀ ω : ℝ, 0 ≤ ω → C.Matches d a ω →
      ∀ (Q : PhysicalJetData) (F : PhysicalFrame) (ζ : ℝ), 0 < ζ →
      ∀ ε η κ : ℝ, 0 < ε → 0 < η → 0 < κ →
      ∀ᶠ N : ℕ in atTop, ∃ s : ColoredPair C N, s.Tracks η ∧
        s.output.Reflection τR ∧
        (∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ s.final.GoodArc δ) ∧
        Q.Close ζ F C.packets.V (s.nextFrame F) s.final.V ∧
        ∀ r,
        physicalError (C.vector r) (s.output.vector r ∘ s.chart) < ε ∧
        (∫ z, |s.output.density r z-C.density r z*
          colorFactor a (refreshedStrength (signalPrimeProduct L) γ) (N:ℤ) r z| ∂phaseHaar) <
            2*γ*ω*(∫ z, C.density r z ∂phaseHaar)+ε := by
  classical
  obtain ⟨L,γ₀,hL,hLD,hγ₀,hfamily⟩ := exists_refresh_transmit_reflected_state hb hbD hd hdc hdr hd0 hds
  refine ⟨L,γ₀,hL,hLD,hγ₀,?_⟩
  intro γ hγ hγs
  obtain ⟨hsmall,hpair⟩ := hfamily γ hγ hγs
  refine ⟨hsmall,?_⟩
  intro R inst C τR hrC margin hmargin hband a ha ω hω hmatch Q F ζ hζ ε η κ hε hη hκ
  obtain ⟨τ,hr,hτ⟩ := hrC
  obtain ⟨e,he,hecard,hecard2⟩ := finite_card_error_budget C.Index hε
  obtain ⟨g,S,hG⟩ := hpair C.Index C.packets C.injective C.spare τ hr C.scale C.scale_pos
    margin hmargin hband (fun i => a (C.color i)) (fun i => ha (C.color i))
    ω hω hmatch e η κ he hη hκ
  obtain ⟨n₀,hn₀⟩ := hG.exists
  obtain ⟨hn₀p,G₀,_hG₀i,_hG₀mod,hG₀V,_hG₀m,_tail⟩ := hn₀
  have hgJ := g.smooth_jitter_of_output G₀ hn₀p hG₀V
  obtain ⟨n,hn,hjetn⟩ := (hG.and (Q.eventually_next F g C.packets.smooth_speed hgJ (half_pos hζ))).exists
  obtain ⟨hnp,G,hGi,hGmod,hGV,hGm,g',T,hK⟩ := hn
  let F₁ := F.next g C.packets.smooth_speed n
  have hjetG : Q.Close (ζ/2) F C.packets.V F₁ G.V := by
    rw [hGV]
    exact hjetn
  obtain ⟨N₀,hN₀⟩ := hK.exists
  obtain ⟨hN₀p,K₀,_hK₀i,_hK₀mod,hK₀V,_hK₀m,_tail₀⟩ := hN₀
  have hg'J := g'.smooth_jitter_of_output K₀ hN₀p hK₀V
  filter_upwards [hK,Q.eventually_next F₁ g' G.smooth_speed hg'J (half_pos hζ)] with N hN hjetN
  obtain ⟨hNp,K,hKi,hKmod,hKV,hKm,herror,htrack,τK,hτK,hrK,hgoodK⟩ := hN
  let s : ColoredPair C N :=
    ⟨g,S n,n,hnp,G,hGi,hGmod,hGV,hGm,g',T N,hNp,K,hKi,hKmod,hKV,hKm⟩
  refine ⟨s,htrack,⟨τK,hrK,?_⟩,hgoodK,?_,?_⟩
  · intro i
    change C.color ((τK i).1.1) = τR (C.color i.1.1)
    exact (congrArg C.color (hτK i)).trans (hτ i.1.1)
  · have hh : Q.Close (ζ/2) F₁ G.V (F₁.next g' G.smooth_speed N) K.V := by
      rw [hKV]
      exact hjetN
    have ht := hjetG.trans hh
    rw [add_halves] at ht
    exact ht
  · exact color_pair_errors C.packets K C.color a ha (g.Hcontinuous n) (g'.Hcontinuous N)
      N (refreshedStrength (signalPrimeProduct L) γ) he hecard hecard2 herror

end ThreeTorus
end
end

section

/-! Concrete finite colored iteration. The cofinal-frequency tree is built
from actual neutral--signal pairs. The error budget is fixed before the
initial anchor state and before any future packet index type is known. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

def ColoredSignalControlledRealizes (b D : ℝ) (d : ℝ → ℂ) (γ ell : ℝ) : Prop :=
  ∀ (R : Type) [DecidableEq R], ∀ (C : ColoredState R),
    ∀ τR : R → R, C.Reflection τR →
    ∀ margin : ℝ, 0 < margin → C.InBand b D margin →
    ∀ (a : R → UnitAddCircle → ℂ), (∀ r, Continuous (a r)) →
    ∀ ω : ℝ, 0 ≤ ω → C.Matches d a ω →
    ∀ (Q : PhysicalJetData) (F : PhysicalFrame) (ζ : ℝ), 0 < ζ →
    ∀ ε η κ : ℝ, 0 < ε → 0 < η → 0 < κ →
    ∀ᶠ N : ℕ in atTop, ∃ s : ColoredPair C N, s.Tracks η ∧
      s.output.Reflection τR ∧
      (∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ s.final.GoodArc δ) ∧ Q.Close ζ F C.packets.V (s.nextFrame F) s.final.V ∧ ∀ r,
      physicalError (C.vector r) (s.output.vector r ∘ s.chart) < ε ∧
      (∫ z, |s.output.density r z-C.density r z*colorFactor a ell (N:ℤ) r z| ∂phaseHaar) <
        2*γ*ω*(∫ z, C.density r z ∂phaseHaar)+ε

/-- The interface is discharged by the actual geometric construction. -/
theorem exists_concrete_colored_controlled_signal {b D : ℝ} (hb : 0 < b) (hbD : b < D)
    {d : ℝ → ℂ} (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) d)
    (hdc : HasCompactSupport d) (hdr : ∀ v, d (-v) = starRingEnd ℂ (d v))
    (hd0 : d 0 = 0) (hds : support d ⊆ Icc (-D) D) :
    ∃ L : ℕ, ∃ γ₀ : ℝ, 2 ≤ L ∧ D/b < L ∧ 0 < γ₀ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      (∀ v, 2*γ*‖d v‖ ≤ 1/2) ∧
      ColoredSignalControlledRealizes b D d γ (refreshedStrength (signalPrimeProduct L) γ) :=
  exists_colored_controlled_signal hb hbD hd hdc hdr hd0 hds

/-- Fixed data and a small coefficient tolerance first; the threshold tree is
chosen on the actual initial state; ALL diagonals above that tree are realized
with small product-model and physical errors. No independence of the diagonal,
modeled next state, or unproved packet producer is used. -/
theorem ColoredSignalControlledRealizes.iterate {b D γ ell : ℝ} {d : ℝ → ℂ}
    (hsignal : ColoredSignalControlledRealizes b D d γ ell)
    (hd : Continuous d) (hdc : HasCompactSupport d) (hγ : 0 < γ)
    (hell : 0 ≤ ell) (hells : 6*ell ≤ 1)
    (m n : ℕ) (τR : Fin m → Fin m) (a : Fin m → UnitAddCircle → ℂ)
    (ha : ∀ r, Continuous (a r)) (ha3 : ∀ r z, ‖a r z‖ ≤ 3)
    (Q : PhysicalJetData) {M ε κ : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hκ : 0 < κ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ C : ColoredState (Fin m), C.Reflection τR →
      colorMass C.density ≤ M → ∀ margin : ℝ, 0 < margin → C.InBand b D margin →
      C.Matches d a ω → ∀ F : PhysicalFrame,
      ∃ B : (j : ℕ) → (Fin j → ℤ) → ℤ, ∀ L : Fin n → ℤ,
        (∀ j : Fin n, B j (fun i => L ⟨i.val,i.isLt.trans j.isLt⟩) < L j) →
        ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
          ColoredPath C L E α ∧
          colorL1Distance (colorModel C.density a ell L) E.density < ε ∧
          (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < ε) ∧
          ∃ μ : ℝ, 0 < μ ∧ E.InBand b D μ ∧ E.Matches d a (((n:ℝ)+1)*ω) ∧ E.Reflection τR ∧
            (0 < n → ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ) ∧
            ∃ F' : PhysicalFrame, F'.chart = F.chart.trans α ∧ Q.Close ε F C.packets.V F' E.packets.V := by
  classical
  obtain ⟨t,ω,U,ht,hω,hU,hfinal,hmassBound,hsubstitution⟩ := finite_iteration_budget n hM hγ hε
  obtain ⟨e,he,het,hem⟩ := finite_color_tolerance m ht
  refine ⟨ω,hω,?_⟩
  intro C hrC hmass margin hmargin hband hmatch F
  let Reach (k : ℕ) (L : Fin k → ℤ) : Prop :=
    ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus, ∃ μ : ℝ,
      0 < μ ∧ ColoredPath C L E α ∧ E.InBand b D μ ∧
      E.Matches d a (((k:ℝ)+1)*ω) ∧
      colorL1Distance (colorModel C.density a ell L) E.density ≤ iterationError t k ∧
      (∀ r, physicalError (C.vector r) (E.vector r ∘ α) ≤ iterationError t k) ∧
      E.Reflection τR ∧
      (0 < k → ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ) ∧
      ∃ F' : PhysicalFrame, F'.chart = F.chart.trans α ∧ Q.Close (iterationError t k) F C.packets.V F' E.packets.V
  have hzero : Reach 0 (fun i => Fin.elim0 i) := by
    refine ⟨C,Equiv.refl _,margin,hmargin,ColoredPath.nil,hband,?_,?_,?_,hrC,(by intro h; omega),F,rfl,?_⟩
    · simpa using hmatch
    · rw [colorModel_zero]
      simpa [colorL1Distance,iterationError] using ht.le
    · intro r
      simpa [physicalError,iterationError] using ht.le
    · exact (Q.close_refl F C.packets.V).mono (by simp [iterationError]; exact ht.le)
  have hstep : ∀ k (L : Fin k → ℤ), k < n → Reach k L →
      ∀ᶠ N : ℤ in atTop, Reach (k+1) (Fin.snoc L N) := by
    intro k L hk hreach
    obtain ⟨E,α,μ,hμ,hpath,hbandE,hmatchE,herror,hphysical,hrE,_hgoodE,F',hF',hjets⟩ := hreach
    have hmassE : colorMass E.density ≤ U := by
      have hmodel := colorModel_mass_bound C.density_continuous C.density_nonneg ha ha3 hell hells L
      have hbase := mul_le_mul_of_nonneg_right hmass (show (0:ℝ) ≤ 2^k by positivity)
      exact (colorMass_le_add_distance
        (continuous_colorModel C.density_continuous ha ell L) E.density_continuous).trans
        ((add_le_add (hmodel.trans hbase) herror).trans (hmassBound k hk.le))
    obtain ⟨η₀,hη₀,hcoeff⟩ := core_coefficient_drift_budget E.packets hd hdc
      (fun i => a (E.color i)) (fun i => ha (E.color i)) hω hmatchE
    let η := min η₀ (μ/2)
    have hη : 0 < η := lt_min hη₀ (half_pos hμ)
    have hωk : 0 ≤ ((k:ℝ)+1)*ω := by positivity
    have hready := hsignal (Fin m) E τR hrE μ hμ hbandE a ha (((k:ℝ)+1)*ω) hωk hmatchE Q F' t ht e η κ he hη hκ
    apply eventually_int_of_eventually_nat
    filter_upwards [hready] with N hN
    obtain ⟨s,htrack,hrNext,hgoodNext,hjetStep,hcolor⟩ := hN
    have hbandNext : s.output.InBand b D (μ/2) :=
      htrack.band_margin hbandE (min_le_right _ _)
    have hcoeffNext : s.output.Matches d a ((((k+1:ℕ):ℝ)+1)*ω) := by
      intro i y _hy
      have hh := hcoeff _ s.final (Sigma.fst ∘ Sigma.fst) s.output.scale
        (htrack.mono (min_le_left _ _)) i y
      change ‖d ((s.final.m i:ℝ)/s.output.scale)-
        a (E.color ((Sigma.fst ∘ Sigma.fst) i))
          ((s.final.m i:ℝ)*s.final.V y:UnitAddCircle)‖ ≤ _
      have heq : ((((k+1:ℕ):ℝ)+1)*ω) = ((k:ℝ)+1)*ω+ω := by push_cast; ring
      rw [heq]
      exact hh
    have hdensityStep : colorL1Distance
        (fun r z => E.density r z*colorFactor a ell (N:ℤ) r z) s.output.density ≤ t := by
      rw [colorL1Distance_symm]
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun r _ => (hcolor r).2.le)
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
      change colorL1Distance s.output.density
        (fun r z => E.density r z*colorFactor a ell (N:ℤ) r z) ≤
          2*γ*(((k:ℝ)+1)*ω)*colorMass E.density+(m:ℝ)*e at hh
      have hb := mul_le_mul_of_nonneg_left hmassE (show 0 ≤ 2*γ*(((k:ℝ)+1)*ω) by positivity)
      have hs := hsubstitution k hk.le
      linarith
    refine ⟨s.output,α.trans s.chart,μ/2,half_pos hμ,hpath.snoc s,hbandNext,hcoeffNext,?_,?_,hrNext,(fun _ => hgoodNext),s.nextFrame F',?_,?_⟩
    · have hh := colorModel_step_error C.density_continuous E.density_continuous
        s.output.density_continuous ha ha3 hell hells L (N:ℤ)
      have hs := iterationError_step ht.le k
      linarith
    · intro r
      have htwo := hpath.physicalError_eq (E.vector r) (s.output.vector r ∘ s.chart)
      have hh := physicalError_triangle (C.vector_continuous r)
        ((E.vector_continuous r).comp hpath.continuous)
        ((s.output.vector_continuous r).comp (s.chart_continuous.comp hpath.continuous))
      change physicalError (C.vector r) (s.output.vector r ∘ (α.trans s.chart)) ≤
        2*physicalError (C.vector r) (E.vector r ∘ α)+
          2*physicalError (E.vector r ∘ α) ((s.output.vector r ∘ s.chart) ∘ α) at hh
      rw [htwo] at hh
      have hs := iterationError_step ht.le k
      have hp := hphysical r
      have hp' := (hcolor r).1
      linarith
    · rw [s.nextFrame_chart,hF']
      rfl
    · exact (hjets.trans hjetStep).mono (by
        have hs := iterationError_step ht.le k
        have hn := iterationError_nonneg ht.le k
        linarith)
  obtain ⟨B,hB⟩ := finite_frequency_tree Reach hzero hstep
  refine ⟨B,?_⟩
  intro L hL
  obtain ⟨E,α,μ,hμ,hpath,hbandE,hmatchE,herr,hphys,hrE,hgoodE,F',hF',hjets⟩ := hB L hL
  exact ⟨E,α,hpath,herr.trans_lt hfinal,fun r => (hphys r).trans_lt hfinal,
    μ,hμ,hbandE,hmatchE,hrE,hgoodE,F',hF',hjets.mono hfinal.le⟩

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- Accuracy requirements for the actual anchor are fixed BEFORE that anchor
is made. Given any such actual anchor, the two block tests are achieved on one
actual endpoint of a sequence of neutral/signal pairs. -/
theorem ColoredSignalControlledRealizes.block {b D γ ell : ℝ} {d : ℝ → ℂ}
    (hsignal : ColoredSignalControlledRealizes b D d γ ell)
    (hdc : Continuous d) (hds : HasCompactSupport d) (hγ : 0 < γ)
    {m n : ℕ} {p : Fin m → UnitAddCircle → ℝ}
    (hp : ∀ r z, 0 ≤ p r z) (hc : ∀ r, Continuous (p r)) (tags : Fin m → ℂ)
    (htags : ∀ r, ‖tags r‖ ≤ 1) {q A : UnitAddCircle → ℂ} (hq : Continuous q)
    (hqB : ∀ z, ‖q z‖ ≤ 2) (hA : Continuous A) (k : ℕ)
    {delta nu ε : ℝ} (hell : 0 < ell) (hells : 6*ell ≤ 1)
    (hd : 0 < delta) (hd1 : delta ≤ 1/100)
    (hn0 : delta/2 ≤ (n:ℝ)*ell^2) (hn1 : (n:ℝ)*ell^2 ≤ delta)
    (hmass : (∫ z, blockTotal p z ∂phaseHaar) ≤ 2)
    (hcenter : (∫ z, Real.sqrt (blockTotal p z)*‖blockTagMean p tags z-q z‖^2 ∂phaseHaar) ≤ delta)
    (hnu : 0 < nu) (hε : 0 < ε)
    (τR : Fin m → Fin m) (Q : PhysicalJetData) {κ : ℝ} (hκ : 0 < κ) :
    ∃ e ω : ℝ, 0 < e ∧ 0 < ω ∧
      ∀ C : ColoredState (Fin m), C.Reflection τR → colorL1Distance p C.density ≤ e →
      ∀ margin : ℝ, 0 < margin → C.InBand b D margin →
      C.Matches d (fun r z => tags r-q z) ω → ∀ F : PhysicalFrame,
      ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
        ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
          ColoredPath C L E α ∧
          (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < ε) ∧
          ((∫ z, Real.sqrt (blockTotal p z) ∂phaseHaar)-300*delta^2-nu ≤
            ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
          ((∑ r, ∫ z, E.density r z*
            ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*tags r‖^2 ∂phaseHaar) ≤
            (∫ z, blockPreviousError p tags A k z ∂phaseHaar)+4/delta+nu) ∧
          E.Reflection τR ∧
          (∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ) ∧
          ∃ F' : PhysicalFrame, F'.chart = F.chart.trans α ∧ Q.Close ε F C.packets.V F' E.packets.V := by
  obtain ⟨e0,he0,htests⟩ := block_diagonal_transfer hp hc tags htags hq hqB hA k
    hell hells hd hd1 hn0 hn1 hmass hcenter hnu
  let a : Fin m → UnitAddCircle → ℂ := fun r z => tags r-q z
  have ha : ∀ r, Continuous (a r) := fun r => continuous_const.sub hq
  have ha3 : ∀ r z, ‖a r z‖ ≤ 3 := fun r z =>
    (norm_sub_le _ _).trans (by linarith [htags r,hqB z])
  obtain ⟨ω,hω,hiteration⟩ := hsignal.iterate hdc hds hγ hell.le hells m n τR a ha ha3
    Q (M := 3) (by norm_num) (lt_min (half_pos he0) hε) hκ
  let e : ℝ := min 1 (e0/(2*2^n))
  have he : 0 < e := lt_min zero_lt_one (div_pos he0 (by positivity))
  refine ⟨e,ω,he,hω,?_⟩
  intro C hrC hclose margin hmargin hband hmatch F
  have hmassC : colorMass C.density ≤ 3 := by
    have h0 := colorMass_le_add_distance hc C.density_continuous
    rw [colorMass_eq_integral_total hc] at h0
    have he1 : e ≤ 1 := min_le_left _ _
    linarith
  obtain ⟨B,hB⟩ := hiteration C hrC hmassC margin hmargin hband hmatch F
  obtain ⟨L,hL,hLB,htest⟩ := htests B
  obtain ⟨E,α,hpath,hdensity,hphysical,_μ,_hμ,_hbandE,_hmatchE,hrE,hgoodE,F',hF',hjets⟩ := hB L hLB
  have hinitial := colorModel_initial_error hc C.density_continuous ha ha3 hell.le hells L
  have hsmall : 2^n*colorL1Distance p C.density ≤ e0/2 := by
    have he2 : e ≤ e0/(2*2^n) := min_le_right _ _
    have hprod := (le_div_iff₀ (show (0:ℝ) < 2*2^n by positivity)).1 (hclose.trans he2)
    nlinarith
  have hmodels := colorL1Distance_triangle (continuous_colorModel hc ha ell L)
    (continuous_colorModel C.density_continuous ha ell L) E.density_continuous
  have herr : colorL1Distance (blockModelColors p tags q ell L) E.density ≤ e0 := by
    rw [← colorModel_eq_blockModelColors]
    change colorL1Distance (colorModel p a ell L) E.density ≤ e0
    have hi := hinitial.trans hsmall
    have hd' := lt_of_lt_of_le hdensity (min_le_left (e0/2) ε)
    linarith
  obtain ⟨hsqrt,hpred⟩ := htest E.density E.density_continuous E.density_nonneg herr
  have hnpos : 0 < n := by
    by_contra hh
    have hn : n = 0 := by omega
    rw [hn] at hn0
    norm_num at hn0
    linarith
  exact ⟨L,hL,E,α,hpath,(fun r => (hphysical r).trans_le (min_le_right _ _)),hsqrt,hpred,hrE,hgoodE hnpos,F',hF',hjets.mono (min_le_right _ _)⟩

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

namespace ColoredAnchor
variable {R : Type} {C : ColoredState R} {n : ℕ} (s : ColoredAnchor C n)

def nextFrame (F : PhysicalFrame) : PhysicalFrame :=
  F.next s.geometry C.packets.smooth_speed n

lemma nextFrame_chart (F : PhysicalFrame) : (s.nextFrame F).chart = F.chart.trans s.chart := rfl
end ColoredAnchor

/-- The carrier precedes the block signal and every block accuracy requirement.
The output retains the literal actual geometry and finite amplitudes. -/
theorem eventually_colored_controlled_anchor {m : ℕ} (C : ColoredState (Fin m))
    {τR : Fin m → Fin m} (hrC : C.Reflection τR) :
    ∀ᶠ c : ℕ in atTop,
      ∀ (d : ℝ → ℂ) (q : UnitAddCircle → ℂ) (tags : Fin m → ℂ), Continuous q →
      ∀ b D margin τ : ℝ, 0 < τ →
      (∀ i x, x ∈ C.packets.core i → ∀ s,
        |s-(C.packets.m i:ℝ)*((c:ℝ)+C.packets.V x)| < τ →
        d s = tags (C.color i)-q (s:UnitAddCircle) ∧ b+margin ≤ |s| ∧ |s| ≤ D-margin) →
      ∀ (Q : PhysicalJetData) (F : PhysicalFrame) (ζ : ℝ), 0 < ζ →
      ∀ ε e ω κ : ℝ, 0 < ε → 0 < e → 0 < ω → 0 < κ →
      ∀ᶠ n : ℕ in atTop, ∃ s : ColoredAnchor C n,
        Q.Close ζ F C.packets.V (s.nextFrame F) s.final.V ∧
        s.geometry.c = c ∧
        (∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ K : ℝ,
          0 < δ ∧ δ < κ ∧ 0 < K ∧ s.geometry.J₀ = neutralJitterReal cut K 0) ∧
        (∀ r, physicalError (C.vector r) (s.output.vector r ∘ s.chart) < ε) ∧
        colorL1Distance C.density s.output.density < e ∧
        s.output.InBand b D margin ∧
        s.output.Matches d (fun r z => tags r-q z) ω ∧
        s.output.Reflection τR ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < κ ∧ s.final.GoodArc δ := by
  classical
  obtain ⟨τref,hr,hτref⟩ := hrC
  filter_upwards [eventually_reflected_anchor_state C.packets C.injective C.spare hr] with c hc
  intro d q tags hq b D margin τ hτ hroom Q F ζ hζ ε e ω κ hε he hω hκ
  let K : ℝ := Fintype.card C.Index
  have hK : 0 ≤ K := Nat.cast_nonneg _
  let e' : ℝ := min (ε/(K^2+1)) (e/((m:ℝ)*K+1))
  have he' : 0 < e' := lt_min (div_pos hε (by positivity)) (div_pos he (by positivity))
  have hphysicalBudget : K^2*e' < ε := by
    have he1 : e' ≤ ε/(K^2+1) := min_le_left _ _
    have hp := (le_div_iff₀ (show 0 < K^2+1 by positivity)).1 he1
    nlinarith
  have hdensityBudget : (m:ℝ)*K*e' < e := by
    have he1 : e' ≤ e/((m:ℝ)*K+1) := min_le_right _ _
    have hp := (le_div_iff₀ (show 0 < (m:ℝ)*K+1 by positivity)).1 he1
    nlinarith
  obtain ⟨g,hgc,δ,cut,L,hδ,hδκ,hL,hgJ,S,hready⟩ := hc d q (tags ∘ C.color) hq
    b D margin τ hτ hroom e' ω κ he' hω hκ
  obtain ⟨n₀,hn₀⟩ := hready.exists
  obtain ⟨hn₀p,G₀,_hG₀i,_hG₀mod,hG₀V,_hG₀m,_tail⟩ := hn₀
  have hgJs := g.smooth_jitter_of_output G₀ hn₀p hG₀V
  filter_upwards [hready,Q.eventually_next F g C.packets.smooth_speed hgJs hζ] with n hn hjet
  obtain ⟨hnp,G,hGi,hGmod,hGV,hGm,herror,hband,hmatch,τG,hτG,hrG,hgoodG⟩ := hn
  let s : ColoredAnchor C n := ⟨g,S n,hnp,G,hGi,hGmod,hGV,hGm⟩
  refine ⟨s,?_,hgc,⟨δ,cut,L,hδ,hδκ,hL,hgJ⟩,?_,?_,hband,?_,⟨τG,hrG,?_⟩,⟨δ,hδ,hδκ,hgoodG⟩⟩
  · change Q.Close ζ F C.packets.V (F.next g C.packets.smooth_speed n) G.V
    rw [hGV]
    exact hjet
  · intro r
    have hh := colored_physical_bound
      (fun i => continuous_packet (C.packets.continuous_amplitude i))
      (fun i => (continuous_outputVector G i).comp (continuous_passageChart (g.Hcontinuous n)))
      C.color r he'.le (fun i => (herror i).1.le) hphysicalBudget
    change physicalError (C.vector r) _ < ε at hh
    have heq : (s.output.vector r ∘ s.chart) =
        (fun x => ∑ i, if C.color i = r then outputVector G i (passageChart (g.H n) x) else 0) := by
      funext x
      exact colorVector_output G C.color r _
    rw [heq]
    exact hh
  · have hcolor r : (∫ z, |C.density r z-s.output.density r z| ∂phaseHaar) ≤ K*e' := by
      have hh := colored_density_bound
        (fun i => continuous_outputDensity G i) C.packets.density_continuous C.color r
        (fun _ => 0) (γ := 0) (ω := 0) he'.le (fun i => by simpa using (herror i).2.le)
      simp only [zero_mul,zero_add] at hh
      have heq : (fun z => ∑ i, if C.color i = r then outputDensity G i z else 0) =
          s.output.density r := by
        funext z
        exact (colorDensity_output G C.color r z).symm
      change (∫ z, |(fun z => ∑ i, if C.color i = r then outputDensity G i z else 0) z-
        C.density r z| ∂phaseHaar) ≤ K*e' at hh
      rw [heq] at hh
      simpa only [abs_sub_comm] using hh
    apply (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hcolor r)).trans_lt
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] using hdensityBudget
  · intro i y _hy
    exact (hmatch i y).le
  · intro i
    change C.color ((τG i).1) = τR (C.color i.1)
    exact (congrArg C.color (hτG i)).trans (hτref i.1)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- All signal parameters and tolerances are fixed before the anchor. The
endpoint is a genuine actual state linked by its anchor and finite passage
path, and satisfies both prescribed source block inequalities. The input
reflection hypotheses are the ordinary packet reality conditions needed to
construct the real-symmetric band signal. -/
theorem actual_controlled_block_of_center {m : ℕ} (C : ColoredState (Fin m))
    (τR : Fin m → Fin m) (hrC : C.Reflection τR)
    (tags : Fin m → ℂ) (htags : ∀ r, ‖tags r‖ ≤ 1)
    (htrR : ∀ r, tags (τR r) = conj (tags r))
    {q A : UnitAddCircle → ℂ} (hq : Continuous q)
    (hqs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => q (x:UnitAddCircle)))
    (hqr : ∀ z, q (-z) = conj (q z)) (hqB : ∀ z, ‖q z‖ ≤ 2)
    (hA : Continuous A) (k : ℕ) {delta nu ε κ : ℝ}
    (hd : 0 < delta) (hd1 : delta ≤ 1/100) (hnu : 0 < nu) (hε : 0 < ε) (hκ : 0 < κ)
    (hmass : (∫ z, blockTotal C.density z ∂phaseHaar) ≤ 2)
    (hcenter : (∫ z, Real.sqrt (blockTotal C.density z)*
      ‖blockTagMean C.density tags z-q z‖^2 ∂phaseHaar) ≤ delta) (Q : PhysicalJetData) (F₀ : PhysicalFrame) :
    ∃ n : ℕ, ∃ ell : ℝ, 0 < n ∧ 0 < ell ∧ 6*ell ≤ 1 ∧
      delta/2 ≤ (n:ℝ)*ell^2 ∧ (n:ℝ)*ell^2 ≤ delta ∧
      ∃ N : ℕ, ∃ s : ColoredAnchor C N,
        (∃ δ : ℝ, ∃ cut : LawCutoffs δ, ∃ K : ℝ,
          0 < δ ∧ δ < κ ∧ 0 < K ∧ s.geometry.J₀ = neutralJitterReal cut K 0) ∧
        ∃ L : Fin n → ℤ, (∀ j, 0 < L j) ∧
          ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
            ColoredPath s.output L E α ∧
            (∀ r, physicalError (C.vector r) (E.vector r ∘ s.chart.trans α) < ε) ∧
            ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-300*delta^2-nu ≤
              ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
            ((∑ r, ∫ z, E.density r z*
              ‖A z+blockDiagonalEstimator q ell L z-((k:ℂ)+1)*tags r‖^2 ∂phaseHaar) ≤
              (∫ z, blockPreviousError C.density tags A k z ∂phaseHaar)+4/delta+nu) ∧
            E.Reflection τR ∧
            (∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ) ∧
            ∃ F' : PhysicalFrame, F'.chart = F₀.chart.trans (s.chart.trans α) ∧
              Q.Close ε F₀ C.packets.V F' E.packets.V := by
  classical
  obtain ⟨τ,hr,hτ⟩ := hrC
  have hmr := hr.index
  have hcore i : C.packets.core i ⊆ C.packets.core (τ i) := by rw [hr.core]
  have htr i : tags (C.color (τ i)) = conj (tags (C.color i)) := by rw [hτ,htrR]
  obtain ⟨c,hsep,hanchor⟩ := ((eventually_integral_speed_separation C.packets.m
    C.packets.periodic.lift C.packets.nonzero C.packets.speed_continuous).and
    (eventually_colored_controlled_anchor C ⟨τ,hr,hτ⟩)).exists
  let K : C.Index → Set ℝ := fun i =>
    (fun x => (C.packets.m i:ℝ)*((c:ℝ)+C.packets.V x)) '' C.packets.core i
  have hK i : IsCompact (K i) := (C.packets.core_compact i).image
    (continuous_const.mul (continuous_const.add C.packets.smooth_speed.continuous))
  have hK0 i : 0 ∉ K i := by
    rintro ⟨x,_hx,he⟩
    exact hsep.2.1 i (x:UnitAddCircle) he
  have hKd : Pairwise (Disjoint on K) := by
    intro i j hij
    change Disjoint (K i) (K j)
    rw [Set.disjoint_left]
    rintro z ⟨x,_hx,rfl⟩ ⟨y,_hy,he⟩
    exact hij (C.injective (hsep.2.2 i j (x:UnitAddCircle) (y:UnitAddCircle) he.symm))
  have hKr i x (hx : x ∈ K i) : -x ∈ K (τ i) := by
    obtain ⟨y,hy,rfl⟩ := hx
    refine ⟨y,hcore i hy,?_⟩
    simp only [hmr,Int.cast_neg,neg_mul]
  obtain ⟨d,hds,hdcompact,hd0,hdr,hdlocal⟩ := exists_symmetric_anchor_band K hK hKd hK0
    τ hKr (tags ∘ C.color) htr hqs hqr
  obtain ⟨b,D,μ,t,hb,hbD,hμ,ht,hdsupport,hroom⟩ := anchor_uniform_room K hK hK0 hdcompact
    (fun i y => tags (C.color i)-q (y:UnitAddCircle)) hdlocal
  obtain ⟨P,γ₀,_hP,_hPD,hγ₀,hsignal⟩ := exists_concrete_colored_controlled_signal hb hbD hds hdcompact hdr hd0 hdsupport
  let γ : ℝ := min γ₀ (delta/2)/2
  have hγ : 0 < γ := half_pos (lt_min hγ₀ (half_pos hd))
  have hγ₀' : γ ≤ γ₀ := by
    have hh := min_le_left γ₀ (delta/2)
    dsimp [γ]
    linarith [lt_min hγ₀ (half_pos hd)]
  have hγd : γ ≤ delta/2 := by
    have hh := min_le_right γ₀ (delta/2)
    dsimp [γ]
    linarith [lt_min hγ₀ (half_pos hd)]
  let ell := refreshedStrength (signalPrimeProduct P) γ
  have hell : 0 < ell := refreshedStrength_pos _ hγ
  have helg : ell ≤ γ := refreshedStrength_le _ hγ.le
  have hells : 6*ell ≤ 1 := by linarith
  have helld : ell^2 ≤ delta/2 := by
    have hel1 : ell ≤ 1 := by linarith
    nlinarith
  obtain ⟨n,hn,hn0,hn1⟩ := exists_block_length hell hd helld
  obtain ⟨_hbound,hsig⟩ := hsignal γ hγ hγ₀'
  obtain ⟨e,ω,he,hω,hblock⟩ := hsig.block hds.continuous hdcompact hγ C.density_nonneg
    C.density_continuous tags htags hq hqB hA k hell hells hd hd1 hn0 hn1 hmass hcenter hnu
    (show 0 < ε/4 by positivity) τR Q hκ
  have hanchorReady := hanchor d q tags hq b D μ t ht
    (fun i x hx s hs => hroom i _ ⟨x,hx,rfl⟩ s hs)
    Q F₀ (ε/4) (by positivity) (ε/4) e ω κ (by positivity) he hω hκ
  obtain ⟨N,s,hjetAnchor,_hsc,hjitter,hphysical,hclose,hband,hmatch,hrAnchor,_hgoodAnchor⟩ := hanchorReady.exists
  obtain ⟨L,hL,E,α,hpath,hmovement,hsqrt,hpred,hrE,hgoodE,F',hF',hjets⟩ := hblock s.output hrAnchor hclose.le μ hμ hband hmatch (s.nextFrame F₀)
  refine ⟨n,ell,hn,hell,hells,hn0,hn1,N,s,hjitter,L,hL,E,α,hpath,?_,hsqrt,hpred,hrE,hgoodE,F',?_,?_⟩
  · intro r
    have hmove : physicalError (s.output.vector r ∘ s.chart)
        ((E.vector r ∘ α) ∘ s.chart) < ε/4 := by
      change physicalError (s.output.vector r ∘ passageChart (s.geometry.H N))
        ((E.vector r ∘ α) ∘ passageChart (s.geometry.H N)) < ε/4
      rw [physicalError_chart (s.geometry.Hcontinuous N).measurable]
      exact hmovement r
    have htriangle := physicalError_triangle (C.vector_continuous r)
      ((s.output.vector_continuous r).comp s.chart_continuous)
      (((E.vector_continuous r).comp hpath.continuous).comp s.chart_continuous)
    change physicalError (C.vector r) ((E.vector r ∘ α) ∘ s.chart) < ε
    have hfirst := hphysical r
    linarith
  · rw [hF',s.nextFrame_chart]
    rfl
  · exact (hjetAnchor.trans hjets).mono (by linarith)

end ThreeTorus
end
end

section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
theorem actual_controlled_block {m : ℕ} (C : ColoredState (Fin m))
    (τR : Fin m → Fin m) (hτR : Involutive τR) (hrC : C.Reflection τR)
    (tags : Fin m → ℂ) (htags : ∀ r, ‖tags r‖ ≤ 1)
    (htrR : ∀ r, tags (τR r) = conj (tags r))
    {A : UnitAddCircle → ℂ} (hA : Continuous A) (k : ℕ) {delta nu ε κ : ℝ}
    (hd : 0 < delta) (hd1 : delta ≤ 1/100) (hnu : 0 < nu) (hε : 0 < ε) (hκ : 0 < κ)
    (hmass : (∫ z, blockTotal C.density z ∂phaseHaar) ≤ 2) (Q : PhysicalJetData) (F₀ : PhysicalFrame) :
    ∃ E : ColoredState (Fin m), ∃ β : Equiv.Perm TripleTorus, ∃ D : UnitAddCircle → ℂ,
      ActualColoredBlock C E β D ∧
      (∀ r, physicalError (C.vector r) (E.vector r ∘ β) < ε) ∧
      ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-300*delta^2-nu ≤
        ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
      ((∑ r, ∫ z, E.density r z*‖A z+D z-((k:ℂ)+1)*tags r‖^2 ∂phaseHaar) ≤
        (∫ z, blockPreviousError C.density tags A k z ∂phaseHaar)+4/delta+nu) ∧
      E.Reflection τR ∧
      (∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ) ∧
      ∃ F' : PhysicalFrame, F'.chart = F₀.chart.trans β ∧ Q.Close ε F₀ C.packets.V F' E.packets.V := by
  obtain ⟨q,hq,hqs,hqB,hqr,hcenter⟩ := C.exists_center hrC hτR htags htrR hd
  obtain ⟨n,ell,hn,hell,_hells,_hn0,_hn1,N,s,_hjitter,L,_hL,E,α,hpath,hphys,hsqrt,hpred,hr,hgood,F',hF',hjets⟩ :=
    actual_controlled_block_of_center C τR hrC tags htags htrR hq hqs hqr hqB hA k
      hd hd1 hnu hε hκ hmass hcenter.le Q F₀
  exact ⟨E,s.chart.trans α,blockDiagonalEstimator q ell L,
    ⟨n,ell,hn,hell,q,hq,hqs,hqr,N,s,L,α,hpath,rfl,rfl⟩,
    hphys,hsqrt,hpred,hr,hgood,F',hF',hjets⟩

end ThreeTorus
end
end

section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
theorem actual_controlled_repeated_blocks {m : ℕ} (C : ColoredState (Fin m))
    (τR : Fin m → Fin m) (hτR : Involutive τR) (hrC : C.Reflection τR)
    (tags : Fin m → ℂ) (htags : ∀ r, ‖tags r‖ ≤ 1)
    (htrR : ∀ r, tags (τR r) = conj (tags r))
    {delta ε κ : ℝ} (hd : 0 < delta) (hd1 : delta ≤ 1/100) (hε : 0 < ε) (hκ : 0 < κ)
    (hmass : (∫ z, blockTotal C.density z ∂phaseHaar) < 2) (K : ℕ) (Q : PhysicalJetData) (F₀ : PhysicalFrame) :
    ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus, ∃ A : UnitAddCircle → ℂ,
      ActualColoredBlocks C E K α A ∧
      (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < ε) ∧
      ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-400*(K:ℝ)*delta^2 ≤
        ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
      ((∫ z, blockPreviousError E.density tags A K z ∂phaseHaar) ≤ (K:ℝ)*(5/delta)) ∧
      (∫ z, blockTotal E.density z ∂phaseHaar) < 2 ∧ E.Reflection τR ∧
      (0 < K → ∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ) ∧
      ∃ F' : PhysicalFrame, F'.chart = F₀.chart.trans α ∧ Q.Close ε F₀ C.packets.V F' E.packets.V := by
  induction K generalizing ε with
  | zero =>
    refine ⟨C,Equiv.refl _,fun _ => 0,ActualColoredBlocks.nil,?_,?_,?_,hmass,hrC,?_,F₀,rfl,?_⟩
    · intro r
      simpa [physicalError] using hε
    · simp
    · simp [blockPreviousError]
    · omega
    · exact (Q.close_refl F₀ C.packets.V).mono hε.le
  | succ K ih =>
    obtain ⟨E,α,A,hpath,hphys,hsqrt,hpred,hmassE,hrE,_hgoodE,F₁,hF₁,hjet₁⟩ := ih (show 0 < ε/4 by positivity)
    obtain ⟨η,hη,hmassBudget⟩ := E.mass_transport_tolerance hmassE
    let e : ℝ := min η (ε/4)
    have he : 0 < e := lt_min hη (by positivity)
    obtain ⟨F,β,D,hblock,hphysB,hsqrtB,hpredB,hrF,hgoodF,F₂,hF₂,hjet₂⟩ := actual_controlled_block E
      τR hτR hrE tags htags htrR hpath.estimator_continuous K hd hd1
      (sq_pos_of_pos hd) he hκ hmassE.le Q F₁
    have hsmall r : physicalError (E.vector r) (F.vector r ∘ β) < η :=
      (hphysB r).trans_le (min_le_left _ _)
    have hmassF := hmassBudget F β D hblock hsmall
    refine ⟨F,α.trans β,fun z => A z+D z,hpath.snoc hblock,?_,?_,?_,hmassF,hrF,(fun _ => hgoodF),F₂,?_,?_⟩
    · intro r
      have hmove : physicalError (E.vector r ∘ α) ((F.vector r ∘ β) ∘ α) < ε/4 := by
        rw [hpath.physicalError_eq]
        exact (hphysB r).trans_le (min_le_right _ _)
      have htriangle := physicalError_triangle (C.vector_continuous r)
        ((E.vector_continuous r).comp hpath.continuous)
        (((F.vector_continuous r).comp hblock.continuous).comp hpath.continuous)
      change physicalError (C.vector r) ((F.vector r ∘ β) ∘ α) < ε
      have hh := hphys r
      linarith
    · push_cast
      nlinarith [sq_nonneg delta]
    · rw [integral_blockPreviousError_eq (A := fun z => A z+D z) F.density_continuous tags
        (hpath.estimator_continuous.add hblock.estimator_continuous) (K+1)]
      simp only [Nat.cast_add,Nat.cast_one] at *
      have hinc := block_increment_budget hd hd1
      nlinarith

    · rw [hF₂,hF₁]
      rfl
    · exact (hjet₁.trans hjet₂).mono (by have hh : e ≤ ε/4 := min_le_right _ _; linarith)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- The source prediction estimate, for actual reflected packet passages.
Every finite family of physical smooth restrictions is imposed in the actual
passage selections, in the required quantifier order. -/
theorem actual_controlled_density_prediction {m : ℕ} (C : ColoredState (Fin m))
    (τR : Fin m → Fin m) (hτR : Involutive τR) (hrC : C.Reflection τR)
    (tags : Fin m → ℂ) (htags : ∀ r, ‖tags r‖ ≤ 1)
    (htrR : ∀ r, tags (τR r) = conj (tags r))
    {ε τ η κ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hη : 0 < η) (hκ : 0 < κ)
    (hmass : (∫ z, blockTotal C.density z ∂phaseHaar) < 2) (Q : PhysicalJetData) (F₀ : PhysicalFrame) :
    ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
      ∃ Ψ : UnitAddCircle → ℂ, ∃ K : ℕ, ∃ A : UnitAddCircle → ℂ,
      0 < K ∧ ActualColoredBlocks C E K α A ∧ Ψ = (fun z => A z/(K:ℂ)) ∧
      (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < η) ∧
      ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-τ <
        ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
      ((∑ r, ∫ z, E.density r z*‖Ψ z-tags r‖^2 ∂phaseHaar) < ε^2) ∧
      Continuous Ψ ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => Ψ (x:UnitAddCircle)) ∧
      (∀ z, Ψ (-z) = conj (Ψ z)) ∧
      (∫ z, blockTotal E.density z ∂phaseHaar) < 2 ∧ E.Reflection τR ∧
      (∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ) ∧
      ∃ F' : PhysicalFrame, F'.chart = F₀.chart.trans α ∧ Q.Close η F₀ C.packets.V F' E.packets.V := by
  obtain ⟨δ,hd,hd1,hK,hloss,hbudget⟩ := exists_prediction_budget hε hτ
  let K := ⌈10/(ε^2*δ)⌉₊
  change 0 < K at hK
  obtain ⟨E,α,A,hpath,hphys,hsqrt,hpred,hmassE,hrE,hgood,F',hF',hjets⟩ :=
    actual_controlled_repeated_blocks C τR hτR hrC tags htags htrR hd hd1 hη hκ hmass K Q F₀
  refine ⟨E,α,fun z => A z/(K:ℂ),K,A,hK,hpath,rfl,hphys,?_,?_,
    hpath.estimator_continuous.div_const _,hpath.estimator_smooth.div_const _,?_,
    hmassE,hrE,hgood hK,F',hF',hjets⟩
  · change 400*(K:ℝ)*δ^2 < τ at hloss
    linarith
  · rw [averaged_prediction_identity E.density_continuous tags hpath.estimator_continuous hK]
    have hKr : 0 < (K:ℝ) := by exact_mod_cast hK
    have he : (K:ℝ)*(5/δ)/(K:ℝ)^2 = 5/((K:ℝ)*δ) := by field_simp
    exact (div_le_div_of_nonneg_right hpred (sq_nonneg _)).trans_lt (he ▸ hbudget)
  · intro z
    simp only [hpath.estimator_reflection]
    simp

end ThreeTorus
end
end

section
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
/-- Actual finite Laurent approximation to the OLD tagged packet sum after
reflected signal blocks. Neither a cyclic-space oracle nor a formal spectral
operator is used: the witness is a literal finite sum of twist iterates. -/
theorem actual_controlled_cyclic_prediction {m : ℕ} (C : ColoredState (Fin m))
    (τR : Fin m → Fin m) (hτR : Involutive τR) (hrC : C.Reflection τR)
    (tags : Fin m → ℂ) (htags : ∀ r, ‖tags r‖ ≤ 1)
    (htrR : ∀ r, tags (τR r) = conj (tags r))
    {ε τ η κ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hη : 0 < η) (hκ : 0 < κ)
    (hmass : (∫ z, blockTotal C.density z ∂phaseHaar) < 2) (Q : PhysicalJetData) (F₀ : PhysicalFrame) :
    ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
      ∃ c : ℤ →₀ ℂ, ∃ K : ℕ, ∃ A : UnitAddCircle → ℂ,
      0 < K ∧ ActualColoredBlocks C E K α A ∧
      (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < η) ∧
      ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-τ <
        ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
      physicalError (fun x => ∑ r, tags r*C.vector r x) (E.laurent c ∘ α) < ε^2 ∧
      (∫ z, blockTotal E.density z ∂phaseHaar) < 2 ∧ E.Reflection τR ∧
      (∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ) ∧
      ∃ F' : PhysicalFrame, F'.chart = F₀.chart.trans α ∧ Q.Close η F₀ C.packets.V F' E.packets.V := by
  let e := min η (ε^2/(16*((m:ℝ)+1)^2))
  have he : 0 < e := lt_min hη (div_pos (sq_pos_of_pos hε) (by positivity))
  obtain ⟨E,α,Ψ,K,A,hK,hpath,hΨdef,hphys,hsqrt,hpred,hΨ,_,_,hmassE,hrE,hgood,F',hF',hjets⟩ :=
    actual_controlled_density_prediction C τR hτR hrC tags htags htrR (show 0 < ε/8 by positivity)
      hτ he hκ hmass Q F₀
  obtain ⟨c,hc⟩ := E.exists_laurent_approx hΨ (show 0 < ε^2/64 by positivity)
  refine ⟨E,α,c,K,A,hK,hpath,fun r => (hphys r).trans_le (min_le_left _ _),hsqrt,?_,hmassE,hrE,hgood,F',hF',hjets.mono (min_le_left _ _)⟩
  let G : TripleTorus → ℂ := fun x => ∑ r, tags r*E.vector r x
  let F : TripleTorus → ℂ := fun x => ∑ r, tags r*C.vector r x
  let W := E.weightedVector (fun _ => Ψ)
  have hG : Continuous G := continuous_finsetSum _ (fun r _ => continuous_const.mul (E.vector_continuous r))
  have hF : Continuous F := continuous_finsetSum _ (fun r _ => continuous_const.mul (C.vector_continuous r))
  have hW : Continuous W := E.weightedVector_continuous (fun _ => hΨ)
  have hp : physicalError G W < (ε/8)^2 := by
    rw [physicalError_symm]
    exact (E.physical_prediction_energy tags hΨ).trans_lt hpred
  have ht := physicalError_triangle hG hW (E.laurent_continuous c)
  have heL : physicalError G (E.laurent c) < ε^2/16 := by linarith
  have htag : physicalError F (G ∘ α) ≤ (m:ℝ)^2*e :=
    physicalError_tagged_sum C.vector_continuous
      (fun r => (E.vector_continuous r).comp hpath.continuous) tags htags
      (fun r => (hphys r).le)
  have hsmall : (m:ℝ)^2*e < ε^2/16 := by
    have he' : e ≤ ε^2/(16*((m:ℝ)+1)^2) := min_le_right _ _
    have hm : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
    have hden : 0 < 16*((m:ℝ)+1)^2 := by positivity
    have hmul : e*(16*((m:ℝ)+1)^2) ≤ ε^2 := (le_div_iff₀ hden).1 he'
    nlinarith [sq_nonneg (m:ℝ)]
  have hlast := physicalError_triangle hF (hG.comp hpath.continuous)
    ((E.laurent_continuous c).comp hpath.continuous)
  rw [hpath.physicalError_eq] at hlast
  change physicalError F (E.laurent c ∘ α) < ε^2
  linarith [sq_pos_of_pos hε]

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma ColoredState.laurent_smul {m : ℕ} (C : ColoredState (Fin m)) (b : ℂ)
    (c : ℤ →₀ ℂ) (x : TripleTorus) : C.laurent (b • c) x = b * C.laurent c x := by
  change (b • c).sum (fun k z => z * C.totalVector
    (twistIter (fun u => (C.packets.periodic.lift u:UnitAddCircle)) k x)) = _
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _)]
  simp only [Finsupp.sum, ColoredState.laurent, mul_assoc, Finset.mul_sum]

/-- Arbitrary finite reflected tags, rescaled before any signal/jet choices. -/
theorem actual_controlled_tagged_prediction {m : ℕ} (C : ColoredState (Fin m))
    (τR : Fin m → Fin m) (hτR : Involutive τR) (hrC : C.Reflection τR)
    (tags : Fin m → ℂ) (htrR : ∀ r, tags (τR r) = conj (tags r))
    {ε τ η κ : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hη : 0 < η) (hκ : 0 < κ)
    (hmass : (∫ z, blockTotal C.density z ∂phaseHaar) < 2)
    (Q : PhysicalJetData) (F₀ : PhysicalFrame) :
    ∃ E : ColoredState (Fin m), ∃ α : Equiv.Perm TripleTorus,
      ∃ c : ℤ →₀ ℂ, ∃ K : ℕ, ∃ A : UnitAddCircle → ℂ,
      0 < K ∧ ActualColoredBlocks C E K α A ∧
      (∀ r, physicalError (C.vector r) (E.vector r ∘ α) < η) ∧
      ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-τ <
        ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar) ∧
      physicalError (fun x => ∑ r, tags r*C.vector r x) (E.laurent c ∘ α) < ε^2 ∧
      (∫ z, blockTotal E.density z ∂phaseHaar) < 2 ∧ E.Reflection τR ∧
      (∃ δ : ℝ, 0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ E.packets.GoodArc δ) ∧
      ∃ F' : PhysicalFrame, F'.chart = F₀.chart.trans α ∧
        Q.Close η F₀ C.packets.V F' E.packets.V := by
  let M : ℝ := 1 + ∑ r, ‖tags r‖
  have hM : 0 < M := by dsimp [M]; positivity
  have ht (r : Fin m) : ‖tags r‖ ≤ M := by
    have hs : ‖tags r‖ ≤ ∑ s, ‖tags s‖ :=
      Finset.single_le_sum (fun s _ => norm_nonneg (tags s)) (Finset.mem_univ r)
    dsimp [M]; linarith
  let b : Fin m → ℂ := fun r => tags r / (M:ℂ)
  have hb (r : Fin m) : ‖b r‖ ≤ 1 := by
    simp only [b, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM]
    exact (div_le_one hM).2 (ht r)
  have hbr (r : Fin m) : b (τR r) = conj (b r) := by
    simp only [b,htrR,map_div₀,Complex.conj_ofReal]
  obtain ⟨E,α,c,K,A,hK,hpath,hphys,hsqrt,hpred,hmassE,hrE,hgood,F',hF',hjets⟩ :=
    actual_controlled_cyclic_prediction C τR hτR hrC b hb hbr (div_pos hε hM)
      hτ hη hκ hmass Q F₀
  refine ⟨E,α,(M:ℂ) • c,K,A,hK,hpath,hphys,hsqrt,?_,hmassE,hrE,hgood,F',hF',hjets⟩
  have he : (fun x => ∑ r, tags r*C.vector r x) =
      (fun x => (M:ℂ) * ∑ r, b r*C.vector r x) := by
    funext x
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    dsimp [b]
    field_simp [show (M:ℂ) ≠ 0 by exact_mod_cast hM.ne']
  rw [he]
  have hl : E.laurent ((M:ℂ) • c) ∘ α = fun x => (M:ℂ) * E.laurent c (α x) := by
    funext x
    exact E.laurent_smul _ _ _
  rw [hl,physicalError_const_mul]
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]
  have hi := mul_lt_mul_of_pos_left hpred (sq_pos_of_pos hM)
  have hid : M^2 * (ε/M)^2 = ε^2 := by field_simp
  exact hi.trans_eq hid

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.Stages ===
section

namespace OAI

/-! Good-arc flattening, exact predicted whitening, unconditional one-stage construction, and stage states and successors. -/

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma PassagePackets.amplitude_supported {ι : Type*} (F : PassagePackets ι) (i : ι) :
    support (F.A i) ⊆ ((fun x : ℝ => (x : UnitAddCircle)) '' Icc F.l F.u) ×ˢ univ := by
  intro ua hua
  let x := circleRep F.o ua.1
  have hx : x ∈ Ioc F.o (F.o+1) := ((AddCircle.measurableEquivIoc 1 F.o) ua.1).2
  have he : F.A i ua = F.A₀ i ua.2 x := by
    simpa only [x,coe_circleRep] using F.lift_matches i ua.2 x hx
  have hxs : x ∈ Icc F.l F.u := Ioc_subset_Icc_self (F.support_lift i ua.2 (by change F.A₀ i ua.2 x ≠ 0; rwa [← he]))
  exact ⟨⟨x,hxs,coe_circleRep _ _⟩,mem_univ _⟩

/-- A literal spare-independent flat pair supported in the SAME good arc,
whose angular modes avoid the entire finite old family. -/
theorem PassagePackets.exists_disjoint_flat {ι : Type*} [Fintype ι]
    (F : PassagePackets ι) {δ : ℝ} (hδ : 0 < δ) (hg : F.GoodArc δ) :
    ∃ l u : ℝ, δ < l ∧ l < u ∧ u < 1-δ ∧
      (∀ i, support (F.A i) ⊆ ((fun x : ℝ => (x:UnitAddCircle)) '' Icc l u) ×ˢ univ) ∧
      ∃ k : ℤ, k ≠ 0 ∧ (∀ i, F.m i ≠ k ∧ F.m i ≠ -k) ∧
      ∃ A : UnitAddCircle × UnitAddCircle → ℂ,
        Measurable A ∧ MemLp A 2 slowVolume ∧ (∀ ua, conj (A ua) = A ua) ∧
        packetSpectralMeasure (fun z => (F.periodic.lift z:UnitAddCircle)) k A =
          ENNReal.ofReal (1/2:ℝ) • phaseHaar ∧
        packetSpectralMeasure (fun z => (F.periodic.lift z:UnitAddCircle)) (-k) A =
          ENNReal.ofReal (1/2:ℝ) • phaseHaar ∧
        support A ⊆ ((fun x : ℝ => (x:UnitAddCircle)) '' Icc l u) ×ˢ univ := by
  classical
  let l := (δ+F.l)/2
  let u := (F.u+1-δ)/2
  have hδl : δ < l := by dsimp [l]; linarith [hg.2.1]
  have hll : l < F.l := by dsimp [l]; linarith [hg.2.1]
  have huu : F.u < u := by dsimp [u]; linarith [hg.2.2.1]
  have huδ : u < 1-δ := by dsimp [u]; linarith [hg.2.2.1]
  have hlu : l < u := hll.trans_le (F.lu.trans huu.le)
  have hinc : Icc l u ⊆ Ioo δ (1-δ) := fun _ hx => ⟨hδl.trans_le hx.1,hx.2.trans_lt huδ⟩
  have he : (fun y : ℝ => F.periodic.lift (y:UnitAddCircle)) = F.V := by
    funext y
    exact F.periodic.lift_coe y
  have hD : ∀ x ∈ Icc l u, HasDerivWithinAt
      (fun y : ℝ => F.periodic.lift (y:UnitAddCircle)) (deriv F.V x) (Icc l u) x := by
    rw [he]
    intro x _
    exact (F.smooth_speed.differentiable (by simp)).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hmono : StrictMonoOn (fun y : ℝ => F.periodic.lift (y:UnitAddCircle)) (Icc l u) := by
    rw [he]
    exact strictMonoOn_of_deriv_pos (convex_Icc _ _) F.smooth_speed.continuous.continuousOn
      (fun x hx => hg.2.2.2 x (hinc (interior_subset hx)))
  let B := ∑ i, (F.m i).natAbs
  obtain ⟨k,hBk,hk,t,ht,hlt,hm,hLp,hr,hp,hn,hs⟩ := exists_flat_packet_spectra_above
    F.speed_continuous.measurable (F.smooth_speed.continuous_deriv (by simp)).measurable
    hlu hD hmono (o := 0) (fun x hx => ⟨by linarith [hinc hx |>.1],by linarith [hinc hx |>.2]⟩) B
  refine ⟨l,u,hδl,hlu,huδ,?_,(k:ℤ),by exact_mod_cast hk.ne',?_,_,hm,hLp,hr,hp,hn,?_⟩
  · intro i ua hua
    obtain ⟨⟨x,hx,hxe⟩,_⟩ := F.amplitude_supported i hua
    exact ⟨⟨x,⟨hll.le.trans hx.1,hx.2.trans huu.le⟩,hxe⟩,mem_univ _⟩
  · intro i
    have hi : (F.m i).natAbs ≤ B := Finset.single_le_sum (f := fun j => (F.m j).natAbs) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    constructor <;> intro hh <;> rw [hh] at hi <;> exact (not_le_of_gt hBk) (by simpa using hi)
  · intro ua hua
    obtain ⟨⟨x,hx,hxe⟩,_⟩ := hs hua
    exact ⟨⟨x,⟨hx.1,hx.2.trans ht.2⟩,hxe⟩,mem_univ _⟩

end ThreeTorus
end
end

section

/-! Whitening of the VERY SAME actual predicted output, retaining compact
support in its good arc, reality and literal Laurent approximation. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

lemma paddedReflection_involutive {ι : Type*} {τ : ι → ι} (hτ : Involutive τ) :
    Involutive (Sum.map τ Bool.not) := by
  intro i
  cases i with
  | inl j => exact congrArg Sum.inl (hτ j)
  | inr b => cases b <;> rfl

namespace ColoredState
variable {n : ℕ} (C : ColoredState (Fin n))

lemma laurent_finite (c : ℤ →₀ ℂ) : C.laurent c = finitePacketLaurent
    (fun u => (C.packets.periodic.lift u:UnitAddCircle)) C.packets.m C.packets.A c := by
  funext x
  simp only [laurent,finitePacketLaurent,C.totalVector_eq,finitePacketVector]

/-- This theorem is unconditional once the concrete predicted smooth packet
family has been produced. The flat filler uses fresh actual angular modes. -/
theorem exists_whitening {τR : Fin n → Fin n} (hr : C.Reflection τR)
    (hτR : Involutive τR) {δ : ℝ} (hδ : 0 < δ) (hg : C.packets.GoodArc δ) :
    ∃ W : MeasurablePackets, ∃ l u : ℝ, δ < l ∧ l < u ∧ u < 1-δ ∧
      W.Supported l u ∧ (∃ τ, W.Reflection τ) ∧
      W.spectrum (fun z => (C.packets.periodic.lift z:UnitAddCircle)) = phaseHaar ∧
      (∫ x, ‖W.vector x-C.totalVector x‖^2 ∂tripleVolume) =
        (∫ z, blockTotal C.density z ∂phaseHaar)+1-
          2*(∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar) ∧
      ∀ (c : ℤ →₀ ℂ) (ε : ℝ), 0 < ε → ∃ d : ℤ →₀ ℂ,
        physicalError (C.laurent c) (finitePacketLaurent
          (fun z => (C.packets.periodic.lift z:UnitAddCircle)) W.m W.A d) < ε^2 := by
  classical
  let : MeasurableSpace C.Index := ⊤
  let : MeasurableSingletonClass C.Index := ⟨fun _ => trivial⟩
  let : MeasurableSingletonClass (C.Index ⊕ Bool) := by
    constructor
    intro i
    cases i with
    | inl j => simpa only [Set.image_singleton] using (measurableSet_singleton j).inl_image (β := Bool)
    | inr b => simpa only [Set.image_singleton] using (measurableSet_singleton b).inr_image (α := C.Index)
  let φ : UnitAddCircle → UnitAddCircle := fun z => (C.packets.periodic.lift z:UnitAddCircle)
  have hφ : Measurable φ := AddCircle.measurable_mk'.comp C.packets.speed_continuous.measurable
  let p := blockTotal C.density
  have hp : Continuous p := continuous_finsetSum _ (fun r _ => C.density_continuous r)
  have hpn : ∀ z, 0 ≤ p z := fun z => Finset.sum_nonneg (fun r _ => C.density_nonneg r z)
  obtain ⟨l,u,hdl,hlu,hud,hAs,k,hk,havoid,V,hVm,hVlp,hVr,hVp,hVn,hVs⟩ :=
    C.packets.exists_disjoint_flat hδ hg
  let m := paddedAngular C.packets.m k
  let A := paddedOld C.packets.A
  let B := paddedFlat (ι := C.Index) V
  have hmi : Injective m := paddedAngular_injective C.injective hk havoid
  have hmn : ∀ i, m i ≠ 0 := by
    intro i
    cases i with
    | inl j => exact C.packets.nonzero j
    | inr b => cases b <;> simpa [m,paddedAngular] using hk
  have hAm : ∀ i, Measurable (A i) := by
    intro i
    cases i with
    | inl j => exact (C.packets.continuous_amplitude j).measurable
    | inr _ => exact measurable_const
  have hBm : ∀ i, Measurable (B i) := by
    intro i
    cases i with
    | inl _ => exact measurable_const
    | inr _ => exact hVm
  have hAlp : ∀ i, MemLp (A i) 2 slowVolume := by
    intro i
    cases i with
    | inl j => exact C.measurablePackets.memLp j
    | inr _ => exact MemLp.zero
  have hpush : finitePacketSpectralMeasure φ m A =
      phaseHaar.withDensity (fun z => ENNReal.ofReal (p z)) := by
    rw [finitePacketSpectralMeasure_paddedOld hφ _ _ (fun i => (C.packets.continuous_amplitude i).measurable)]
    rw [finitePacketSpectralMeasure_eq_sum hφ _ (fun i => (C.packets.continuous_amplitude i).measurable)]
    exact C.measurablePackets_spectrum
  have hflat : finitePacketSpectralMeasure φ m B = phaseHaar :=
    finitePacketSpectralMeasure_paddedFlat hφ _ _ hVm hVp hVn
  let W : MeasurablePackets := {
    Index := C.Index ⊕ Bool
    finite := inferInstance
    m := m
    injective := hmi
    nonzero := hmn
    A := whitenPackets φ m p A B
    measurable := measurable_whitenPackets hφ m hp.measurable hAm hBm
    memLp := memLp_whitenPackets hφ m hp.measurable hpn hAm hBm hpush hflat }
  have heA : finitePacketVector m A = C.totalVector :=
    (finitePacketVector_paddedOld _ _ _).trans C.measurablePackets_vector
  have hW : finitePacketSpectralMeasure φ m W.A = phaseHaar :=
    whitenPackets_flat hφ m hp.measurable hpn hAm hBm hpush hflat
  refine ⟨W,l,u,hdl,hlu,hud,?_,?_,?_,?_,?_⟩
  · apply whitenPackets_support
    · intro i
      cases i with
      | inl j => exact hAs j
      | inr _ => simp [paddedOld]
    · intro i
      cases i with
      | inl _ => simp [paddedFlat]
      | inr _ => exact hVs
  · have heven := C.totalDensity_even hr hτR
    obtain ⟨τ,hτ,hcolor⟩ := hr
    have hτi := hτ.involutive C.injective
    refine ⟨Sum.map τ Bool.not,paddedReflection_involutive hτi,?_,?_⟩
    · intro i
      cases i with
      | inl j => exact hτ.index j
      | inr b => cases b <;> simp [W,m,paddedAngular]
    · apply whitenPackets_reflection
      · intro i
        cases i with
        | inl j => exact hτ.index j
        | inr b => cases b <;> simp [m,paddedAngular]
      · exact heven
      · intro i ua
        cases i with
        | inl j => exact hτ.amplitude j ua
        | inr _ => simp [paddedOld]
      · intro i ua
        cases i with
        | inl _ => simp [paddedFlat]
        | inr _ => exact (hVr ua).symm
  · exact (W.spectrum_eq hφ).trans hW
  · have he := whitenPackets_distance_mass hφ hmi hp hpn hAm hBm hAlp hpush hflat
    rw [heA,← C.total_mass_energy] at he
    exact he
  · intro c ε hε
    let D : UnitAddCircle → ℂ := fun z => ∑ k ∈ c.support, c k*fourier k z
    have hD : Continuous D := continuous_finsetSum _ (fun k _ => continuous_const.mul (fourier k).continuous)
    obtain ⟨d,hd⟩ := exists_whitened_laurent_approx hφ hmi hp hpn hAm hBm hpush hflat hD hε
    refine ⟨d,?_⟩
    have he : finitePacketVector m (multiplyPackets φ m D A) = C.laurent c := by
      funext x
      change finitePacketVector m (multiplyPackets φ m (fun z => ∑ k ∈ c.support, c k*fourier k z) A) x = _
      rw [← finitePacketLaurent_eq_multiplier]
      simp only [finitePacketLaurent,heA,laurent]
      rfl
    rw [he] at hd
    exact hd

end ColoredState
end ThreeTorus
end
end

section

noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma MeasurablePackets.laurent_memLp (W : MeasurablePackets)
    {φ : UnitAddCircle → UnitAddCircle} (hφ : Measurable φ) (c : ℤ →₀ ℂ) :
    MemLp (finitePacketLaurent φ W.m W.A c) 2 tripleVolume := by
  have he : finitePacketLaurent φ W.m W.A c = finitePacketVector W.m
      (multiplyPackets φ W.m (fun z => ∑ k ∈ c.support, c k*fourier k z) W.A) :=
    funext (finitePacketLaurent_eq_multiplier φ W.m W.A c)
  rw [he]
  apply memLp_finitePacketVector
  exact memLp_multiplyPackets hφ W.m (continuous_finsetSum _
    (fun k _ => continuous_const.mul (fourier k).continuous)) W.measurable W.memLp

lemma ColoredState.density_integrable {n : ℕ} (C : ColoredState (Fin n)) :
    Integrable (blockTotal C.density) phaseHaar :=
  integrable_finsetSum _ (fun i _ => (C.density_continuous i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

lemma ColoredState.mass_eq_norm_sq {n : ℕ} (C : ColoredState (Fin n)) :
    (∫ z, blockTotal C.density z ∂phaseHaar)=physicalDist C.totalVector 0^2 := by
  rw [physicalDist_sq,physicalError]
  simpa only [Pi.zero_apply,sub_zero] using C.total_mass_energy

/-- The ACTUAL reflected prediction output is whitened, not replaced by an
unrelated Hilbert witness. Small input density error controls the same vector. -/
theorem exists_predicted_whitening {n : ℕ} (C : ColoredState (Fin n))
    (ρ : Fin n → Fin n) (hρ : Involutive ρ) (hr : C.Reflection ρ)
    (b : Fin n → ℂ) (hb : ∀ i, b (ρ i)=conj (b i))
    (Q : PhysicalJetData) (frame : PhysicalFrame)
    {e r η κ ζ : ℝ} (he : 0 < e) (hr0 : 0 < r) (hr1 : r < 1)
    (her : e ≤ (r^2/64)^2) (hη : 0 < η) (hκ : 0 < κ) (hζ : 0 < ζ)
    (hpC : (∫ z, |blockTotal C.density z-1| ∂phaseHaar) < e) :
    ∃ W : MeasurablePackets, ∃ V : ℝ → ℝ, ∃ hp : Periodic V 1,
      ∃ _hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V,
      ∃ δ l u : ℝ, ∃ β : Equiv.Perm TripleTorus, ∃ frame' : PhysicalFrame, ∃ d : ℤ →₀ ℂ,
      0 < δ ∧ δ < 1/8 ∧ δ < κ ∧ δ < l ∧ l < u ∧ u < 1-δ ∧
      (∀ x ∈ Ioo δ (1-δ), 0 < deriv V x) ∧ W.Supported l u ∧
      (∃ τ, W.Reflection τ) ∧ W.spectrum (fun z => (hp.lift z:UnitAddCircle))=phaseHaar ∧
      Continuous β ∧ MeasurePreserving β tripleVolume tripleVolume ∧
      frame'.chart=frame.chart.trans β ∧ Q.Close ζ frame C.packets.V frame' V ∧
      physicalDist C.totalVector (W.vector ∘ β) < e+r ∧
      physicalDist (fun x => ∑ i, b i*C.vector i x)
        (finitePacketLaurent (fun z => (hp.lift z:UnitAddCircle)) W.m W.A d ∘ β) < η := by
  classical
  let s := r^2/64
  have hs0 : 0 < s := div_pos (sq_pos_of_pos hr0) (by norm_num)
  have hs1 : s < 1 := by dsimp [s]; nlinarith
  have hes : e ≤ s := by change e ≤ s^2 at her; nlinarith
  have he1 : e < 1 := hes.trans_lt hs1
  have hsqrt : Real.sqrt e ≤ s := (Real.sqrt_le_iff).2 ⟨hs0.le,her⟩
  have hmass : (∫ z, blockTotal C.density z ∂phaseHaar) < 1+e := by
    have ht := norm_integral_le_integral_norm (fun z => blockTotal C.density z-1) (μ := phaseHaar)
    rw [integral_sub C.density_integrable (integrable_const _)] at ht
    simp only [integral_const,probReal_univ,smul_eq_mul,mul_one,Real.norm_eq_abs] at ht
    have hh := le_abs_self ((∫ z, blockTotal C.density z ∂phaseHaar)-1)
    linarith
  have hnC : physicalDist C.totalVector 0 < 1+e := by
    rw [C.mass_eq_norm_sq] at hmass
    nlinarith [physicalDist_nonneg C.totalVector 0]
  have hHellinger : 1-Real.sqrt e < ∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar := by
    have hh := density_hellinger_error C.density_integrable (integrable_const (1:ℝ))
      (Filter.Eventually.of_forall (fun z => Finset.sum_nonneg (fun i _ => C.density_nonneg i z)))
      (Filter.Eventually.of_forall (fun _ => zero_le_one))
    simp only [Real.sqrt_one,integral_const,probReal_univ,smul_eq_mul,mul_one] at hh
    have hh' := (neg_le_abs ((∫ z, Real.sqrt (blockTotal C.density z) ∂phaseHaar)-1)).trans hh
    have he' := Real.sqrt_lt_sqrt (integral_nonneg fun z => abs_nonneg _) hpC
    linarith
  let t := e/((n:ℝ)+1)
  have ht : 0 < t := div_pos he (by positivity)
  let a := min (t^2) ζ
  have ha : 0 < a := lt_min (sq_pos_of_pos ht) hζ
  obtain ⟨E,β,c,K,A,hK,hpath,hphys,hHell,hpred,hEmass,hEr,⟨δ,hδ,hδ8,hδκ,hEg⟩,frame',hfr,hjet⟩ :=
    actual_controlled_tagged_prediction C ρ hρ hr b hb (half_pos hη) hs0 ha hκ
      (hmass.trans (by linarith)) Q frame
  have hCE : physicalDist C.totalVector (E.totalVector ∘ β) < e := by
    have hg i : physicalDist (C.vector i) (E.vector i ∘ β) ≤ t := by
      apply ((physicalDist_lt_iff _ _ ht).2 ?_).le
      exact (hphys i).trans_le (min_le_left _ _)
    have hh := finite_weighted_dist_le C.vector_continuous
      (fun i => (E.vector_continuous i).comp hpath.continuous) (fun _ => (1:ℂ)) hg
    simp only [one_mul,norm_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
    refine hh.trans_lt ?_
    dsimp [t]
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
    nlinarith
  have hnE : physicalDist E.totalVector 0 < 1+2*e := by
    have hh := physicalDist_triangle (continuous_triple_memLp (E.totalVector_continuous.comp hpath.continuous))
      (continuous_triple_memLp C.totalVector_continuous) MemLp.zero
    rw [physicalDist_symm (E.totalVector ∘ β) C.totalVector] at hh
    have hz : (0 : TripleTorus → ℂ) ∘ β = 0 := rfl
    rw [← hz,physicalDist_continuous_comp β hpath.continuous hpath.preserves] at hh
    simp only [hz] at hh
    linarith
  obtain ⟨W,l,u,hdl,hlu,hud,hWs,hWr,hWflat,hWdist,hWrecon⟩ := E.exists_whitening hEr hρ hδ hEg
  have hWE : physicalDist W.vector E.totalVector < r := by
    apply (physicalDist_lt_iff _ _ hr0).2
    change physicalError W.vector E.totalVector = _ at hWdist
    rw [hWdist,E.mass_eq_norm_sq]
    have hnE0 := physicalDist_nonneg E.totalVector 0
    have he2 : e^2 ≤ e := by nlinarith
    have hnorm : physicalDist E.totalVector 0^2 < (1+2*e)^2 := by nlinarith
    have hHell' : 1-2*s < ∫ z, Real.sqrt (blockTotal E.density z) ∂phaseHaar := by linarith
    have hsdef : 64*s=r^2 := by dsimp [s]; ring
    nlinarith
  obtain ⟨d,hd⟩ := hWrecon c (η/2) (half_pos hη)
  let V := E.packets.V
  let hp := E.packets.periodic
  have hφ : Measurable (fun z => (hp.lift z:UnitAddCircle)) :=
    AddCircle.measurable_mk'.comp E.packets.speed_continuous.measurable
  refine ⟨W,V,hp,E.packets.smooth_speed,δ,l,u,β,frame',d,hδ,hδ8,hδκ,hdl,hlu,hud,
    hEg.2.2.2,hWs,hWr,hWflat,hpath.continuous,hpath.preserves,hfr,hjet.mono (min_le_right _ _),?_,?_⟩
  · have hEW : physicalDist (E.totalVector ∘ β) (W.vector ∘ β) < r := by
      rw [physicalDist_continuous_comp β hpath.continuous hpath.preserves,physicalDist_symm]
      exact hWE
    exact (physicalDist_triangle (continuous_triple_memLp C.totalVector_continuous)
      (continuous_triple_memLp (E.totalVector_continuous.comp hpath.continuous))
      (W.vector_memLp.comp_measurePreserving hpath.preserves)).trans_lt (add_lt_add hCE hEW)
  · have htag : Continuous (fun x => ∑ i, b i*C.vector i x) :=
      continuous_finsetSum _ (fun i _ => continuous_const.mul (C.vector_continuous i))
    have hpr := (physicalDist_lt_iff _ _ (half_pos hη)).2 hpred
    have hrec : physicalDist (E.laurent c ∘ β)
        (finitePacketLaurent (fun z => (hp.lift z:UnitAddCircle)) W.m W.A d ∘ β) < η/2 := by
      rw [physicalDist_continuous_comp β hpath.continuous hpath.preserves]
      exact (physicalDist_lt_iff _ _ (half_pos hη)).2 hd
    exact (physicalDist_triangle (continuous_triple_memLp htag)
      (continuous_triple_memLp ((E.laurent_continuous c).comp hpath.continuous))
      ((W.laurent_memLp hφ d).comp_measurePreserving hpath.preserves)).trans_lt (by linarith)
end ThreeTorus
end
end

section

noncomputable section
open Set Function MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- The unconditional one-stage producer (source05 Proposition `stage`). All
packets, tags, two separations, actual prediction and whitening are constructed.
The three tolerances are independent; finite physical jets include both signs. -/
theorem exists_one_stage (F : MeasurablePackets)
    {τ : F.Index → F.Index} (hr : F.Reflection τ)
    {δ l u : ℝ} (hδ : 0 ≤ δ) (hd : δ < 1/2) (hdl : δ < l) (hud : u < 1-δ)
    (hsupp : F.Supported l u)
    (V : ℝ → ℝ) (hp : Periodic V 1) (hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V)
    (hv : ∀ x ∈ Ioo δ (1-δ), 0 < deriv V x)
    (hflat : F.spectrum (fun z => (hp.lift z:UnitAddCircle))=phaseHaar)
    {h : TripleTorus → ℂ} (hh : Continuous h) (hrh : ∀ x, conj (h x)=h x)
    (hch : ∫ x, h x ∂tripleVolume=0) (hbh : ∀ x, ‖h x‖ ≤ 1)
    (Q : PhysicalJetData) (frame : PhysicalFrame)
    {ε η κ ζ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hκ : 0 < κ) (hζ : 0 < ζ) :
    ∃ W : MeasurablePackets, ∃ V' : ℝ → ℝ, ∃ hp' : Periodic V' 1,
      ∃ _hs' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V',
      ∃ δ' l' u' : ℝ, ∃ α : Equiv.Perm TripleTorus, ∃ frame' : PhysicalFrame, ∃ c : ℤ →₀ ℂ,
      0 < δ' ∧ δ' < 1/8 ∧ δ' < κ ∧ δ' < l' ∧ l' < u' ∧ u' < 1-δ' ∧
      (∀ x ∈ Ioo δ' (1-δ'), 0 < deriv V' x) ∧ W.Supported l' u' ∧
      (∃ τ', W.Reflection τ') ∧ W.spectrum (fun z => (hp'.lift z:UnitAddCircle))=phaseHaar ∧
      Continuous α ∧ MeasurePreserving α tripleVolume tripleVolume ∧
      frame'.chart=frame.chart.trans α ∧ Q.Close ζ frame V frame' V' ∧
      physicalDist F.vector (W.vector ∘ α) < ε ∧
      physicalDist h (finitePacketLaurent (fun z => (hp'.lift z:UnitAddCircle)) W.m W.A c ∘ α)
        < Real.sqrt (2*δ)+η := by
  let r := min (ε/8) (1/8)
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hrε : 8*r ≤ ε := by have := min_le_left (ε/8) (1/8); dsimp [r]; linarith
  let e := min ((r^2/64)^2) (min (η/4) (r/4))
  have he : 0 < e := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have her : e ≤ (r^2/64)^2 := min_le_left _ _
  have heη : e ≤ η/4 := (min_le_right _ _).trans (min_le_left _ _)
  have her' : e ≤ r/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨n,C,ρ,b,α,P,hαc,hαm,hP,hρ,hCr,hb,hgood,hjet,hFC,hHC,hpC⟩ :=
    exists_prediction_ready F hr hδ hd hdl hud hsupp V hp hs hv hflat hh hrh hch hbh Q frame he hκ (half_pos hζ)
  obtain ⟨W,V',hp',hs',δ',l',u',β,P',c,hδ',hδ8,hδκ,hdl',hlu',hud',hv',hWs,hWr,hWflat,
    hβc,hβm,hP',hjet',hCW,hHW⟩ := exists_predicted_whitening C ρ hρ hCr b hb Q P he hr0 hr1 her
      (half_pos hη) hκ (half_pos hζ) hpC
  have hβαc : Continuous (α.trans β) := hβc.comp hαc
  have hβαm : MeasurePreserving (α.trans β) tripleVolume tripleVolume := hβm.comp hαm
  have hφ : Measurable (fun z => (hp'.lift z:UnitAddCircle)) :=
    AddCircle.measurable_mk'.comp (continuous_of_continuous_lift (by simpa only [Periodic.lift_coe] using hs'.continuous)).measurable
  refine ⟨W,V',hp',hs',δ',l',u',α.trans β,P',c,hδ',hδ8,hδκ,hdl',hlu',hud',hv',hWs,hWr,
    hWflat,hβαc,hβαm,?_,(hjet.trans hjet').mono (by linarith),?_,?_⟩
  · rw [hP',hP]; rfl
  · have ht := physicalDist_triangle F.vector_memLp
      (continuous_triple_memLp (C.totalVector_continuous.comp hαc))
      (W.vector_memLp.comp_measurePreserving hβαm)
    have hCW' : physicalDist (C.totalVector ∘ α) (W.vector ∘ (α.trans β)) < e+r := by
      change physicalDist (C.totalVector ∘ α) ((W.vector ∘ β) ∘ α) < e+r
      rw [physicalDist_continuous_comp α hαc hαm]
      exact hCW
    linarith
  · have hctag : Continuous (fun x => ∑ i, b i*C.vector i x) :=
      continuous_finsetSum _ (fun i _ => continuous_const.mul (C.vector_continuous i))
    have hHW' : physicalDist ((fun x => ∑ i, b i*C.vector i x) ∘ α)
        (finitePacketLaurent (fun z => (hp'.lift z:UnitAddCircle)) W.m W.A c ∘ (α.trans β)) < η/2 := by
      change physicalDist ((fun x => ∑ i, b i*C.vector i x) ∘ α)
        ((finitePacketLaurent (fun z => (hp'.lift z:UnitAddCircle)) W.m W.A c ∘ β) ∘ α) < η/2
      rw [physicalDist_continuous_comp α hαc hαm]
      exact hHW
    have ht := physicalDist_triangle (continuous_triple_memLp hh)
      (continuous_triple_memLp (hctag.comp hαc))
      ((W.laurent_memLp hφ c).comp_measurePreserving hβαm)
    linarith
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

lemma measurePreserving_shear {X : Type*} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {f : X → UnitAddCircle} (hf : Measurable f) :
    MeasurePreserving (fun x : UnitAddCircle × X => (x.1+f x.2,x.2))
      (AddCircle.haarAddCircle.prod ν) (AddCircle.haarAddCircle.prod ν) := by
  have hh := (MeasurePreserving.id ν).skew_product (g := fun (x : X) (θ : UnitAddCircle) => θ+f x)
    (measurable_snd.add (hf.comp measurable_fst))
    (Filter.Eventually.of_forall (fun x => map_add_right_eq_self AddCircle.haarAddCircle (f x)))
  exact Measure.measurePreserving_swap.comp (hh.comp Measure.measurePreserving_swap)

/-- Literal admissible states in physical coordinates. No successor or basis is
part of the data; successors are produced by the unconditional stage theorem. -/
structure StageState where
  frame : PhysicalFrame
  chart_cont : Continuous frame.chart
  chart_mp : MeasurePreserving frame.chart tripleVolume tripleVolume
  packets : MeasurablePackets
  reflected : ∃ τ, packets.Reflection τ
  V : ℝ → ℝ
  periodic : Periodic V 1
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V
  δ : ℝ
  l : ℝ
  u : ℝ
  δ_pos : 0 < δ
  δ_half : δ < 1/2
  δ_l : δ < l
  l_u : l < u
  u_δ : u < 1-δ
  increasing : ∀ x ∈ Ioo δ (1-δ), 0 < deriv V x
  supported : packets.Supported l u
  flat : packets.spectrum (fun z => (periodic.lift z : UnitAddCircle)) = phaseHaar

namespace StageState
variable (s : StageState)
def speed (z : UnitAddCircle) : UnitAddCircle := (s.periodic.lift z : UnitAddCircle)
lemma speed_cont : Continuous s.speed :=
  (AddCircle.continuous_mk' 1).comp (continuous_of_continuous_lift
    (by simpa only [Periodic.lift_coe] using s.smooth.continuous))
def chartHomeo : TripleTorus ≃ₜ TripleTorus := s.chart_cont.homeoOfEquivCompactToT2
lemma chart_symm_cont : Continuous s.frame.chart.symm := s.chartHomeo.symm.continuous
lemma chart_symm_mp : MeasurePreserving s.frame.chart.symm tripleVolume tripleVolume :=
  MeasurePreserving.symm s.chartHomeo.toMeasurableEquiv s.chart_mp

def twistEquiv (φ : UnitAddCircle → UnitAddCircle) : Equiv.Perm TripleTorus where
  toFun x := (x.1+φ x.2.1,x.2)
  invFun x := (x.1-φ x.2.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

def mapPow (k : ℤ) : Equiv.Perm TripleTorus :=
  s.frame.chart.trans ((twistEquiv (fun z => k • s.speed z)).trans s.frame.chart.symm)

def vector : TripleTorus → ℂ := s.packets.vector ∘ s.frame.chart
lemma vector_memLp : MemLp s.vector 2 tripleVolume :=
  s.packets.vector_memLp.comp_measurePreserving s.chart_mp
abbrev L2 := Lp ℂ 2 tripleVolume
def vec : L2 := s.vector_memLp.toLp s.vector
lemma vec_ae : s.vec =ᵐ[tripleVolume] s.vector := MemLp.coeFn_toLp _

lemma mapPow_cont (k : ℤ) : Continuous (s.mapPow k) := by
  change Continuous (fun x => s.frame.chart.symm
    ((s.frame.chart x).1 + k • s.speed (s.frame.chart x).2.1,
      (s.frame.chart x).2))
  exact s.chart_symm_cont.comp ((s.chart_cont.fst.add
    ((s.speed_cont.comp s.chart_cont.snd.fst).const_smul k)).prodMk s.chart_cont.snd)
lemma mapPow_mp (k : ℤ) : MeasurePreserving (s.mapPow k) tripleVolume tripleVolume :=
  s.chart_symm_mp.comp ((measurePreserving_shear ((s.speed_cont.measurable.const_smul k).comp measurable_fst)).comp s.chart_mp)

lemma mapPow_apply (k : ℤ) (x : TripleTorus) :
    s.mapPow k x = s.frame.chart.symm (twistIter s.speed k (s.frame.chart x)) := by
  rfl
lemma mapPow_add (k j : ℤ) (x : TripleTorus) :
    s.mapPow (k+j) x = s.mapPow k (s.mapPow j x) := by
  simp only [mapPow_apply,s.frame.chart.apply_symm_apply,twistIter_add]
lemma mapPow_zero (x : TripleTorus) : s.mapPow 0 x = x := by
  simp [mapPow_apply,twistIter]
lemma mapPow_graph (k : ℤ) (x : Cover) :
    tripleProject (s.frame.mapLift s.V k x) = s.mapPow k (tripleProject x) := by
  rw [PhysicalFrame.mapLift,Function.comp_apply,Function.comp_apply,s.frame.backward_graph]
  rw [mapPow_apply,← s.frame.forward_graph]
  congr 1
  change (((s.frame.forward x 0+(k:ℝ)*s.V (s.frame.forward x 1):ℝ):UnitAddCircle),
    (s.frame.forward x 1:UnitAddCircle),(s.frame.forward x 2:UnitAddCircle)) = _
  change (((s.frame.forward x 0+(k:ℝ)*s.V (s.frame.forward x 1):ℝ):UnitAddCircle),
    (s.frame.forward x 1:UnitAddCircle),(s.frame.forward x 2:UnitAddCircle)) =
    ((s.frame.forward x 0:UnitAddCircle)+k • (s.V (s.frame.forward x 1):UnitAddCircle),
      (s.frame.forward x 1:UnitAddCircle),(s.frame.forward x 2:UnitAddCircle))
  simp only [AddCircle.coe_add,← zsmul_eq_mul,AddCircle.coe_zsmul]

lemma vector_centered : ∫ x, s.vector x ∂tripleVolume = 0 := by
  simp only [vector,Function.comp_apply]
  rw [s.chart_mp.integral_comp s.chartHomeo.toMeasurableEquiv.measurableEmbedding]
  exact s.packets.vector_centered
lemma vector_real (x : TripleTorus) : conj (s.vector x)=s.vector x := by
  obtain ⟨τ,hτ⟩ := s.reflected
  exact s.packets.vector_real hτ _

def orbit (k : ℤ) : L2 := Lp.compMeasurePreserving (s.mapPow k) (s.mapPow_mp k) s.vec
lemma orbit_ae (k : ℤ) : s.orbit k =ᵐ[tripleVolume] fun x => s.vector (s.mapPow k x) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving s.vec (s.mapPow_mp k),
    (s.mapPow_mp k).quasiMeasurePreserving.ae s.vec_ae] with x hx hy
  exact hx.trans hy

def laurent (c : ℤ →₀ ℂ) : L2 := c.sum (fun k a => a • s.orbit k)
lemma laurent_ae (c : ℤ →₀ ℂ) : s.laurent c =ᵐ[tripleVolume]
    finitePacketLaurent s.speed s.packets.m s.packets.A c ∘ s.frame.chart := by
  classical
  have ha := ae_all_iff.mpr (fun k => s.orbit_ae k)
  filter_upwards [Lp.coeFn_finsetSum (c.support) (fun k => c k • s.orbit k),ha,
    ae_all_iff.mpr (fun k => Lp.coeFn_smul (c k) (s.orbit k))] with x hx hy hz
  change (∑ k ∈ c.support, c k • s.orbit k) x = _ at hx ⊢
  rw [hx]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hz,hy,vector,mapPow_apply,
    Function.comp_apply,s.frame.chart.apply_symm_apply,finitePacketLaurent,MeasurablePackets.vector]

end StageState
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- A real bounded physical test. The dense test family will be constructed
explicitly; this structure only records the hypotheses of the one-stage lemma. -/
structure PhysicalTest where
  fn : C(TripleTorus,ℂ)
  real : ∀ x, conj (fn x)=fn x
  centered : ∫ x, fn x ∂tripleVolume=0
  bound : ∀ x, ‖fn x‖ ≤ 1
namespace PhysicalTest
variable (h : PhysicalTest)
lemma memLp : MemLp h.fn 2 tripleVolume := continuous_triple_memLp h.fn.continuous
def vec : StageState.L2 := h.memLp.toLp h.fn
lemma vec_ae : h.vec =ᵐ[tripleVolume] h.fn := MemLp.coeFn_toLp _
end PhysicalTest

lemma physicalDist_reps {f g : TripleTorus → ℂ} {F G : StageState.L2}
    (hf : F =ᵐ[tripleVolume] f) (hg : G =ᵐ[tripleVolume] g) :
    physicalDist f g = dist F G := by
  have hfl : MemLp f 2 tripleVolume := (Lp.memLp F).ae_eq hf
  have hgl : MemLp g 2 tripleVolume := (Lp.memLp G).ae_eq hg
  have hF : hfl.toLp f=F := Lp.ext (hfl.coeFn_toLp.trans hf.symm)
  have hG : hgl.toLp g=G := Lp.ext (hgl.coeFn_toLp.trans hg.symm)
  rw [physicalDist_eq_norm hfl hgl,hF,hG,dist_eq_norm]

namespace StageState
/-- The already proved stage producer, transferred to the SAME global physical
coordinates. Real tests are pulled back only to apply that producer. -/
theorem exists_step (s : StageState) (h : PhysicalTest) (Q : PhysicalJetData)
    {ε η κ ζ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hκ : 0 < κ) (hζ : 0 < ζ) :
    ∃ t : StageState, ∃ c : ℤ →₀ ℂ,
      t.δ < κ ∧ Q.Close ζ s.frame s.V t.frame t.V ∧
      dist s.vec t.vec < ε ∧ dist h.vec (t.laurent c) < Real.sqrt (2*s.δ)+η := by
  obtain ⟨τ,hr⟩ := s.reflected
  let h' := h.fn ∘ s.frame.chart.symm
  have hc : Continuous h' := h.fn.continuous.comp s.chart_symm_cont
  have hcen : ∫ x, h' x ∂tripleVolume=0 := by
    change ∫ x, h.fn (s.frame.chart.symm x) ∂tripleVolume=0
    rw [s.chart_symm_mp.integral_comp s.chartHomeo.symm.toMeasurableEquiv.measurableEmbedding,h.centered]
  obtain ⟨W,V,hp,hs,δ,l,u,α,P,c,hδ,hδ8,hδκ,hdl,hlu,hud,hv,hWs,hWr,hflat,
    hαc,hαm,hP,hjet,hFW,hHW⟩ := exists_one_stage s.packets hr s.δ_pos.le s.δ_half
      s.δ_l s.u_δ s.supported s.V s.periodic s.smooth s.increasing s.flat hc
      (fun x => h.real _) hcen (fun x => h.bound _) Q s.frame hε hη hκ hζ
  have hPc : Continuous P.chart := by
    rw [hP]; exact hαc.comp s.chart_cont
  have hPm : MeasurePreserving P.chart tripleVolume tripleVolume := by
    rw [hP]; exact hαm.comp s.chart_mp
  let t : StageState := {
    frame := P, chart_cont := hPc, chart_mp := hPm, packets := W,
    reflected := hWr, V := V, periodic := hp, smooth := hs,
    δ := δ, l := l, u := u, δ_pos := hδ, δ_half := by linarith,
    δ_l := hdl, l_u := hlu, u_δ := hud, increasing := hv, supported := hWs, flat := hflat }
  refine ⟨t,c,hδκ,hjet,?_,?_⟩
  · rw [← physicalDist_reps s.vec_ae t.vec_ae]
    change physicalDist (s.packets.vector ∘ s.frame.chart) (W.vector ∘ P.chart) < ε
    rw [hP]
    change physicalDist (s.packets.vector ∘ s.frame.chart) ((W.vector ∘ α) ∘ s.frame.chart) < ε
    rw [physicalDist_continuous_comp s.frame.chart s.chart_cont s.chart_mp]
    exact hFW
  · rw [← physicalDist_reps h.vec_ae (t.laurent_ae c)]
    change physicalDist h.fn (finitePacketLaurent (fun z => (hp.lift z:UnitAddCircle)) W.m W.A c ∘ P.chart) < _
    rw [hP]
    have he : (h.fn : TripleTorus → ℂ)=h' ∘ s.frame.chart := by
      funext x; exact congrArg h.fn (s.frame.chart.symm_apply_apply x).symm
    rw [he]
    change physicalDist (h' ∘ s.frame.chart)
      ((finitePacketLaurent (fun z => (hp.lift z:UnitAddCircle)) W.m W.A c ∘ α) ∘ s.frame.chart) < _
    rw [physicalDist_continuous_comp s.frame.chart s.chart_cont s.chart_mp]
    exact hHW

end StageState
end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.SmoothLimits ===
section

namespace OAI

/-! All-order local smooth jet limits, positive and negative iterate diagonal, cover descent, and volume preservation. -/

section

noncomputable section
open Set Function Filter
open scoped Topology ContDiff
namespace ThreeTorus

/-- Locally uniform limits of EVERY actual spatial jet are a smooth map.
The limiting derivative data are not an assumed smooth diagonal. -/
theorem smooth_of_jet_limits {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℕ → E → F) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (q : (d : ℕ) → E → E [×d]→L[ℝ] F)
    (hq : ∀ d, TendstoLocallyUniformly (fun n => iteratedFDeriv ℝ d (f n)) (q d) atTop) :
    ContDiff ℝ ∞ (fun x => (q 0 x).curry0) := by
  refine ⟨fun x d => q d x, ?_⟩
  refine ⟨fun _ => rfl,?_,?_⟩
  · intro d hd x
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (d+1) => E) F
    have hconv := e.isometry.uniformContinuous.comp_tendstoLocallyUniformly (hq (d+1))
    apply hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
      hconv.tendstoLocallyUniformlyOn
    · intro n y _
      exact (hf n).ftaylorSeries.fderiv d hd y
    · intro y _
      exact (hq d).tendstoLocallyUniformlyOn.tendsto_at (mem_univ y)
    · trivial
  · intro d hd
    exact (hq d).continuous (.of_forall fun n => (hf n).continuous_iteratedFDeriv hd)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter
open scoped Topology BigOperators ContDiff
namespace ThreeTorus

/-- A canonical local limit; no pointwise convergence or smooth limit is assumed. -/
def incrementLimit {X F : Type*} [NormedAddCommGroup F] (f : ℕ → X → F) (x : X) : F :=
  f 0 x + ∑' n, (f (n+1) x-f n x)

lemma uniform_incrementLimit {X F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    (f : ℕ → X → F) {s : Set X} {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ᶠ n in atTop, ∀ x ∈ s, dist (f (n+1) x) (f n x) ≤ b n) :
    TendstoUniformlyOn f (incrementLimit f) atTop s := by
  have ht := tendstoUniformlyOn_tsum_nat_eventually hb (h.mono fun n hn x hx =>
    show ‖f (n+1) x-f n x‖ ≤ b n by simpa only [dist_eq_norm] using hn x hx)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn
  intro x hx
  specialize hn x hx
  rw [Finset.sum_range_sub (fun k => f k x)] at hn
  convert hn using 1
  rw [dist_eq_norm,dist_eq_norm,incrementLimit]
  congr 1
  abel

/-- Summable changes on increasing balls and increasing derivative orders
produce a genuine smooth diagonal with locally uniform convergence of ALL
jets. This is the completeness step used after the finite-stage producer. -/
theorem smooth_diagonal_of_summable_jets {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [LocallyCompactSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : ℕ → E → F) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    {b : ℕ → ℝ} (hb : Summable b)
    (hstep : ∀ (n d : ℕ), d ≤ n → ∀ x : E, ‖x‖ ≤ (n:ℝ) →
      dist (iteratedFDeriv ℝ d (f (n+1)) x) (iteratedFDeriv ℝ d (f n) x) ≤ b n) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ TendstoLocallyUniformly f g atTop ∧
      ∀ d : ℕ, TendstoLocallyUniformly (fun n => iteratedFDeriv ℝ d (f n))
        (incrementLimit (fun n => iteratedFDeriv ℝ d (f n))) atTop := by
  let q (d : ℕ) := incrementLimit (fun n => iteratedFDeriv ℝ d (f n))
  have hq (d : ℕ) : TendstoLocallyUniformly (fun n => iteratedFDeriv ℝ d (f n)) (q d) atTop := by
    apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
    intro K hK
    obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall (0:E)
    apply uniform_incrementLimit _ hb
    have hn : ∀ᶠ n : ℕ in atTop, r ≤ (n:ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [hn,eventually_ge_atTop d] with n hn hnd
    intro x hx
    apply hstep n d hnd x
    have hxnorm : ‖x‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hr hx
    exact hxnorm.trans hn
  refine ⟨fun x => (q 0 x).curry0,smooth_of_jet_limits f hf q hq,?_,hq⟩
  have hh := (continuousMultilinearCurryFin0 ℝ E F).isometry.uniformContinuous.comp_tendstoLocallyUniformly (hq 0)
  simpa only [Function.comp_def,continuousMultilinearCurryFin0_apply,ContinuousMultilinearMap.curry0_apply,iteratedFDeriv_zero_apply] using hh

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
namespace ThreeTorus

lemma continuous_tripleProject : Continuous tripleProject := by
  change Continuous (fun x : Cover => ((x 0:UnitAddCircle),(x 1:UnitAddCircle),(x 2:UnitAddCircle)))
  exact ((AddCircle.continuous_mk' 1).comp (continuous_apply 0)).prodMk
    (((AddCircle.continuous_mk' 1).comp (continuous_apply 1)).prodMk
      ((AddCircle.continuous_mk' 1).comp (continuous_apply 2)))

lemma circle_dist_coe_le (x y : ℝ) : dist (x:UnitAddCircle) (y:UnitAddCircle) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

lemma tripleProject_dist_le (x y : Cover) : dist (tripleProject x) (tripleProject y) ≤ dist x y := by
  change max (dist (x 0:UnitAddCircle) (y 0:UnitAddCircle))
    (max (dist (x 1:UnitAddCircle) (y 1:UnitAddCircle)) (dist (x 2:UnitAddCircle) (y 2:UnitAddCircle))) ≤ _
  exact max_le ((circle_dist_coe_le _ _).trans (dist_le_pi_dist x y 0))
    (max_le ((circle_dist_coe_le _ _).trans (dist_le_pi_dist x y 1))
      ((circle_dist_coe_le _ _).trans (dist_le_pi_dist x y 2)))

def tripleSection (z : TripleTorus) : Cover :=
  ![circleRep 0 z.1,circleRep 0 z.2.1,circleRep 0 z.2.2]
lemma tripleProject_section (z : TripleTorus) : tripleProject (tripleSection z)=z := by
  change ((circleRep 0 z.1:UnitAddCircle),(circleRep 0 z.2.1:UnitAddCircle),(circleRep 0 z.2.2:UnitAddCircle))=z
  simp only [coe_circleRep]
lemma tripleSection_norm (z : TripleTorus) : ‖tripleSection z‖ ≤ 1 := by
  apply pi_norm_le_iff_of_nonneg zero_le_one |>.2
  intro i
  have h (w : UnitAddCircle) : ‖circleRep 0 w‖ ≤ 1 := by
    have hw := ((AddCircle.measurableEquivIoc 1 0) w).2
    change 0 < circleRep 0 w ∧ circleRep 0 w ≤ 0+1 at hw
    simpa only [Real.norm_eq_abs,abs_of_pos hw.1,zero_add] using hw.2
  fin_cases i <;> exact h _

/-- Local uniform cover convergence, plus the exact graph equations, descends
uniformly on the compact torus. The section is only a proof device; no
continuity of the measurable representatives is asserted. -/
lemma descend_uniform_limit (f : ℕ → Cover → Cover) (g : Cover → Cover)
    (F : ℕ → TripleTorus → TripleTorus)
    (hg : TendstoLocallyUniformly f g atTop)
    (hgraph : ∀ n x, tripleProject (f n x) = F n (tripleProject x)) :
    TendstoUniformly F (fun z => tripleProject (g (tripleSection z))) atTop := by
  have hc : IsCompact (Metric.closedBall (0:Cover) 1) := isCompact_closedBall _ _
  have hu := (tendstoLocallyUniformly_iff_forall_isCompact.mp hg) _ hc
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with n hn
  intro z
  have hz : tripleSection z ∈ Metric.closedBall (0:Cover) 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using tripleSection_norm z
  have hh := (tripleProject_dist_le (g (tripleSection z)) (f n (tripleSection z))).trans_lt (hn _ hz)
  simpa only [hgraph,tripleProject_section] using hh

lemma descend_limit_graph (f : ℕ → Cover → Cover) (g : Cover → Cover)
    (F : ℕ → TripleTorus → TripleTorus)
    (hg : TendstoLocallyUniformly f g atTop)
    (hgraph : ∀ n x, tripleProject (f n x) = F n (tripleProject x)) (x : Cover) :
    tripleProject (g (tripleSection (tripleProject x))) = tripleProject (g x) := by
  have h₁ := (descend_uniform_limit f g F hg hgraph).tendsto_at (tripleProject x)
  have h₂ := continuous_tripleProject.continuousAt.tendsto.comp (((tendstoLocallyUniformly_iff_forall_isCompact.mp hg) {x} (isCompact_singleton)).tendsto_at (mem_singleton x))
  have he : (fun n => tripleProject (f n x)) = (fun n => F n (tripleProject x)) := by
    funext n; exact hgraph n x
  change Tendsto (fun n => tripleProject (f n x)) atTop (𝓝 (tripleProject (g x))) at h₂
  rw [he] at h₂
  exact tendsto_nhds_unique h₁ h₂

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

def jetIndices (N : ℕ) : Finset (ℤ × ℕ) :=
  (Finset.Icc (-(N:ℤ)) N).product (Finset.range (N+1))

def jetExhaustion (N : ℕ) : PhysicalJetData where
  size := Fintype.card ↥(jetIndices N)
  sign i := ((Fintype.equivFin ↥(jetIndices N)).symm i).val.1
  order i := ((Fintype.equivFin ↥(jetIndices N)).symm i).val.2
  domain _ := Metric.closedBall (0:Cover) (N+1)
  compact _ := isCompact_closedBall _ _

lemma mem_jetIndices {N : ℕ} {k : ℤ} {d : ℕ} :
    (k,d) ∈ jetIndices N ↔ k.natAbs ≤ N ∧ d ≤ N := by
  simp only [jetIndices,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Icc,Finset.mem_range]
  omega

lemma jetExhaustion_close_iff {N : ℕ} {ε : ℝ} {F G : PhysicalFrame} {V W : ℝ → ℝ} :
    (jetExhaustion N).Close ε F V G W ↔
      ∀ k : ℤ, k.natAbs ≤ N → ∀ d : ℕ, d ≤ N → ∀ x : Cover, ‖x‖ ≤ (N:ℝ)+1 →
        dist (iteratedFDeriv ℝ d (G.mapLift W k) x)
          (iteratedFDeriv ℝ d (F.mapLift V k) x) ≤ ε := by
  constructor
  · intro h k hk d hd x hx
    let j : ↥(jetIndices N) := ⟨(k,d),mem_jetIndices.mpr ⟨hk,hd⟩⟩
    let P (q : ℤ × ℕ) : Prop := ∀ y : Cover, ‖y‖ ≤ (N:ℝ)+1 →
      dist (iteratedFDeriv ℝ q.2 (G.mapLift W q.1) y)
        (iteratedFDeriv ℝ q.2 (F.mapLift V q.1) y) ≤ ε
    have hh : P (((Fintype.equivFin ↥(jetIndices N)).symm
        ((Fintype.equivFin ↥(jetIndices N)) j)).val) := by
      intro y hy
      exact h _ y (by simpa only [jetExhaustion,Metric.mem_closedBall,dist_zero_right] using hy)
    have he : ((Fintype.equivFin ↥(jetIndices N)).symm
        ((Fintype.equivFin ↥(jetIndices N)) j)).val = (k,d) :=
      congrArg Subtype.val ((Fintype.equivFin ↥(jetIndices N)).symm_apply_apply j)
    exact (Eq.mp (congrArg P he) hh) x hx
  · intro h i x hx
    let j := (Fintype.equivFin ↥(jetIndices N)).symm i
    have hj := mem_jetIndices.mp j.property
    exact h j.val.1 hj.1 j.val.2 hj.2 x
      (by simpa only [jetExhaustion,Metric.mem_closedBall,dist_zero_right] using hx)

lemma jetExhaustion_mono {M N : ℕ} (hMN : M ≤ N) {ε : ℝ}
    {F G : PhysicalFrame} {V W : ℝ → ℝ}
    (h : (jetExhaustion N).Close ε F V G W) :
    (jetExhaustion M).Close ε F V G W := by
  rw [jetExhaustion_close_iff] at h ⊢
  intro k hk d hd x hx
  exact h k (hk.trans hMN) d (hd.trans hMN) x
    (hx.trans (by exact_mod_cast Nat.add_le_add_right hMN 1))

namespace StageState

def mapCont (s : StageState) (k : ℤ) : C(TripleTorus,TripleTorus) :=
  ⟨s.mapPow k,s.mapPow_cont k⟩

lemma mapCont_dist_of_jets {s t : StageState} {N : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hj : (jetExhaustion N).Close ε s.frame s.V t.frame t.V)
    {k : ℤ} (hk : k.natAbs ≤ N) : dist (mapCont s k) (mapCont t k) ≤ ε := by
  apply (ContinuousMap.dist_le hε).mpr
  intro z
  have hx : ‖tripleSection z‖ ≤ (N:ℝ)+1 :=
    (tripleSection_norm z).trans (le_add_of_nonneg_left (Nat.cast_nonneg N))
  have hh := jetExhaustion_close_iff.mp hj k hk 0 (Nat.zero_le _) (tripleSection z) hx
  have h0 (F : Cover → Cover) :
      (continuousMultilinearCurryFin0 ℝ Cover Cover) (iteratedFDeriv ℝ 0 F (tripleSection z)) =
        F (tripleSection z) := by simp
  have hd := (continuousMultilinearCurryFin0 ℝ Cover Cover).dist_map
    (iteratedFDeriv ℝ 0 (t.frame.mapLift t.V k) (tripleSection z))
    (iteratedFDeriv ℝ 0 (s.frame.mapLift s.V k) (tripleSection z))
  rw [h0,h0] at hd
  rw [← hd] at hh
  have he := (tripleProject_dist_le _ _).trans hh
  change dist (s.mapPow k z) (t.mapPow k z) ≤ ε
  simpa only [t.mapPow_graph,s.mapPow_graph,tripleProject_section,dist_comm] using he

end StageState
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
namespace ThreeTorus

instance tripleVolume_regular : tripleVolume.Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure tripleVolume

/-- Volume invariance is closed under uniform convergence of continuous maps
on the actual compact torus. No invertibility of the limit is assumed here. -/
lemma measurePreserving_uniform_limit {F : ℕ → C(TripleTorus,TripleTorus)}
    {G : C(TripleTorus,TripleTorus)} (hG : Tendsto F atTop (𝓝 G))
    (hF : ∀ n, MeasurePreserving (F n) tripleVolume tripleVolume) :
    MeasurePreserving G tripleVolume tripleVolume := by
  let : (Measure.map G tripleVolume).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  refine ⟨G.continuous.measurable,?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have ht : Tendsto (fun n => ∫ x, f (F n x) ∂tripleVolume) atTop
      (𝓝 (∫ x, f (G x) ∂tripleVolume)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f.toContinuousMap‖)
    · intro n
      exact (f.continuous.comp (F n).continuous).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ (fun x => f.toContinuousMap.norm_coe_le_norm (F n x))
    · exact ae_of_all _ (fun x => f.continuous.continuousAt.tendsto.comp (hG.eval_const x))
  have hconst (n : ℕ) : (∫ x, f (F n x) ∂tripleVolume)=∫ x, f x ∂tripleVolume := by
    change (∫ x, f.toContinuousMap (F n x) ∂tripleVolume)=∫ x, f.toContinuousMap x ∂tripleVolume
    rw [← integral_map (hF n).measurable.aemeasurable f.continuous.aestronglyMeasurable,(hF n).map_eq]
  simp only [hconst] at ht
  change (∫ x, f.toContinuousMap x ∂Measure.map G tripleVolume)=∫ x, f.toContinuousMap x ∂tripleVolume
  rw [integral_map G.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique ht tendsto_const_nhds

end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.DynamicsLimit ===
section

namespace OAI

/-! Stage topology, genuine smooth limiting dynamics, initial stage, unconditional diagonal, and limiting moments. -/

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus
namespace StageState

def coordinate (s : StageState) : L2 × (ℤ → C(TripleTorus,TripleTorus)) :=
  (s.vec,s.mapCont)
instance : TopologicalSpace StageState := TopologicalSpace.induced coordinate inferInstance

lemma continuous_coordinate : Continuous coordinate := continuous_induced_dom
lemma continuous_vec : Continuous (fun s : StageState => s.vec) := continuous_coordinate.fst
lemma continuous_mapCont (k : ℤ) : Continuous (fun s : StageState => s.mapCont k) :=
  (continuous_apply k).comp continuous_coordinate.snd
lemma continuous_orbit (k : ℤ) : Continuous (fun s : StageState => s.orbit k) :=
  continuous_vec.compMeasurePreservingLp (continuous_mapCont k) (fun s => s.mapPow_mp k) (by norm_num)
lemma continuous_laurent (c : ℤ →₀ ℂ) : Continuous (fun s : StageState => s.laurent c) := by
  classical
  exact continuous_finsetSum _ (fun k _ => (continuous_orbit k).const_smul (c k))

/-- Finite jets and a physical vector tolerance reach every neighborhood needed
for retaining previously chosen Laurent polynomials. -/
lemma finite_neighborhood_control (s : StageState) {U : Set StageState} (hU : U ∈ 𝓝 s) :
    ∃ N : ℕ, ∃ ε > 0, ∀ t : StageState,
      dist s.vec t.vec < ε → (jetExhaustion N).Close ε s.frame s.V t.frame t.V → t ∈ U := by
  classical
  by_contra hh
  push Not at hh
  have hp (n : ℕ) : 0 < (1/2:ℝ)^n := pow_pos (by norm_num) _
  choose t hvt hjt hut using fun n => hh n ((1/2:ℝ)^n) (hp n)
  have hz : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hv : Tendsto (fun n => (t n).vec) atTop (𝓝 s.vec) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds hε))
    exact ⟨N,fun n hn => by simpa only [dist_comm] using (hvt n).trans (hN n hn)⟩
  have hm (k : ℤ) : Tendsto (fun n => (t n).mapCont k) atTop (𝓝 (s.mapCont k)) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds hε))
    refine ⟨max N k.natAbs,fun n hn => ?_⟩
    have hh' := mapCont_dist_of_jets (hp n).le (hjt n) (le_trans (le_max_right _ _) hn)
    have hh'' : dist ((t n).mapCont k) (s.mapCont k) ≤ (1/2:ℝ)^n := by
      simpa only [dist_comm] using hh'
    exact hh''.trans_lt (hN n (le_trans (le_max_left _ _) hn))
  have ht : Tendsto t atTop (𝓝 s) := by
    apply (Topology.IsInducing.induced coordinate).tendsto_nhds_iff.mpr
    exact hv.prodMk_nhds (tendsto_pi_nhds.mpr hm)
  obtain ⟨n,hn⟩ := (ht.eventually hU).exists
  exact hut n hn

end StageState
end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ContDiff
namespace ThreeTorus

lemma smooth_diagonal_eventual_jets (f : ℕ → Cover → Cover)
    (hf : ∀ n, ContDiff ℝ ∞ (f n)) {b : ℕ → ℝ} (hb : Summable b)
    (hstep : ∀ (d : ℕ) (R : ℝ), ∀ᶠ n in atTop, ∀ x : Cover, ‖x‖ ≤ R →
      dist (iteratedFDeriv ℝ d (f (n+1)) x) (iteratedFDeriv ℝ d (f n) x) ≤ b n) :
    ∃ g : Cover → Cover, ContDiff ℝ ∞ g ∧ TendstoLocallyUniformly f g atTop := by
  let q (d : ℕ) := incrementLimit (fun n => iteratedFDeriv ℝ d (f n))
  have hq (d : ℕ) : TendstoLocallyUniformly (fun n => iteratedFDeriv ℝ d (f n)) (q d) atTop := by
    apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
    intro K hK
    obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:Cover)
    apply uniform_incrementLimit _ hb
    filter_upwards [hstep d R] with n hn
    intro x hx
    exact hn x (by simpa only [Metric.mem_closedBall,dist_zero_right] using hR hx)
  refine ⟨fun x => (q 0 x).curry0,smooth_of_jet_limits f hf q hq,?_⟩
  have hh := (continuousMultilinearCurryFin0 ℝ Cover Cover).isometry.uniformContinuous.comp_tendstoLocallyUniformly (hq 0)
  simpa only [Function.comp_def,continuousMultilinearCurryFin0_apply,ContinuousMultilinearMap.curry0_apply,iteratedFDeriv_zero_apply] using hh

/-- An actual smooth, volume preserving integer action on the physical torus.
This is limit DATA constructed below, not an assumption on a stage. -/
structure SmoothDynamics where
  map : ℤ → C(TripleTorus,TripleTorus)
  zero : ∀ x, map 0 x=x
  add : ∀ k j x, map (k+j) x=map k (map j x)
  mp : ∀ k, MeasurePreserving (map k) tripleVolume tripleVolume
  lift : ℤ → Cover → Cover
  smooth : ∀ k, ContDiff ℝ ∞ (lift k)
  graph : ∀ k x, tripleProject (lift k x)=map k (tripleProject x)

/-- Mere summable finite jet changes suffice for the genuine smooth action,
including the inverse and standard volume; every fixed integer power is kept. -/
theorem smooth_dynamics_of_jets (s : ℕ → StageState) {b : ℕ → ℝ} (hb : Summable b)
    (hj : ∀ n, (jetExhaustion n).Close (b n) (s n).frame (s n).V (s (n+1)).frame (s (n+1)).V) :
    ∃ D : SmoothDynamics, ∀ k : ℤ, Tendsto (fun n => (s n).mapCont k) atTop (𝓝 (D.map k)) := by
  have hh (k : ℤ) : ∃ g : Cover → Cover, ContDiff ℝ ∞ g ∧
      TendstoLocallyUniformly (fun n => (s n).frame.mapLift (s n).V k) g atTop := by
    apply smooth_diagonal_eventual_jets _ (fun n => (s n).frame.mapLift_smooth (s n).smooth k) hb
    intro d R
    obtain ⟨N,hN⟩ := exists_nat_ge R
    filter_upwards [eventually_ge_atTop (max N (max k.natAbs d))] with n hn
    intro x hx
    apply jetExhaustion_close_iff.mp (hj n) k (by omega) d (by omega) x
    have hNn : (N:ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
    linarith
  choose G hGs hGc using hh
  have hu (k : ℤ) := descend_uniform_limit _ (G k) (fun n => (s n).mapPow k) (hGc k)
    (fun n => (s n).mapPow_graph k)
  let T (k : ℤ) : C(TripleTorus,TripleTorus) :=
    ⟨fun z => tripleProject (G k (tripleSection z)),
      (hu k).continuous ((Eventually.of_forall (fun n => (s n).mapPow_cont k)).frequently)⟩
  have hT (k : ℤ) : Tendsto (fun n => (s n).mapCont k) atTop (𝓝 (T k)) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mpr (hu k)
  have h0 (x : TripleTorus) : T 0 x=x := by
    have hh := (hT 0).eval_const x
    have he (n : ℕ) : (s n).mapCont 0 x=x := (s n).mapPow_zero x
    simp only [he] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds
  have hadd (k j : ℤ) (x : TripleTorus) : T (k+j) x=T k (T j x) := by
    have h₁ := (hT (k+j)).eval_const x
    have h₂ := (hT k).eval ((hT j).eval_const x)
    have he : (fun n => (s n).mapCont (k+j) x)=
        (fun n => (s n).mapCont k ((s n).mapCont j x)) := by
      funext n; exact (s n).mapPow_add k j x
    rw [he] at h₁
    exact tendsto_nhds_unique h₁ h₂
  refine ⟨{
    map := T, zero := h0, add := hadd,
    mp := fun k => measurePreserving_uniform_limit (hT k) (fun n => (s n).mapPow_mp k),
    lift := G, smooth := hGs,
    graph := fun k x => (descend_limit_graph _ _ _ (hGc k) (fun n => (s n).mapPow_graph k) x).symm },hT⟩

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal
namespace ThreeTorus

/-- Starting the actual construction needs no dynamical oracle: two reflected
angular packets on a single affine good arc have exactly Haar spectrum. -/
theorem exists_initial_stage {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/8) :
    ∃ s : StageState, s.δ = δ := by
  let cut := lawCutoffs δ hδ hδ'
  let V := neutralJitterReal cut 1 0
  let p := neutralJitterReal_periodic cut 1 0
  let φ := p.lift
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) V := neutralJitterReal_smooth cut 1 0
  have hc : Continuous φ := continuous_neutralJitter cut 1 0
  have hv (x : ℝ) (hx : x ∈ Icc (1/4:ℝ) (3/4)) : φ (x:UnitAddCircle)=x := by
    change V x=x
    simpa only [one_mul,add_zero] using neutralJitterReal_affine cut hδ 1 0
      (a := x) (show x ∈ Icc δ (1-δ) by constructor <;> linarith [hx.1,hx.2])
  have hd (x : ℝ) (hx : x ∈ Icc (1/4:ℝ) (3/4)) :
      HasDerivWithinAt (fun y : ℝ => φ (y:UnitAddCircle)) 1 (Icc (1/4:ℝ) (3/4)) x := by
    have he : deriv V x=1 := neutralJitterReal_deriv cut hδ 1 0
      (show x ∈ Ioo δ (1-δ) by constructor <;> linarith [hx.1,hx.2])
    change HasDerivWithinAt V 1 _ x
    rw [← he]
    exact ((hs.differentiable (by simp)).differentiableAt.hasDerivAt).hasDerivWithinAt
  obtain ⟨m,_,hm,t,ht,hlt,hA,hAL,hAr,hp,hn,hAs⟩ := exists_flat_packet_spectra_above
    hc.measurable (measurable_const : Measurable (fun _ : ℝ => (1:ℝ)))
    (show (1/4:ℝ)<3/4 by norm_num) hd
    (by intro x hx y hy hxy; simpa only [hv x hx,hv y hy] using hxy)
    (show Icc (1/4:ℝ) (3/4) ⊆ Ioc (0:ℝ) (0+1) by intro x hx; constructor <;> linarith [hx.1,hx.2]) 0
  let A := fun ua : UnitAddCircle × UnitAddCircle =>
    flatAmplitude 0 (1/4) t (fun _ => (m:ℝ)*1) ua.1
  have hmz : (m:ℤ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  let F : MeasurablePackets := {
    Index := Bool, finite := inferInstance,
    m := fun b => if b then (m:ℤ) else -(m:ℤ),
    injective := by intro b c h; cases b <;> cases c <;> simp_all,
    nonzero := by intro b; cases b <;> simpa using hmz,
    A := fun _ => A, measurable := fun _ => hA, memLp := fun _ => hAL }
  have hr : F.Reflection Bool.not := by
    refine ⟨(by intro b; cases b <;> rfl),?_,?_⟩
    · intro b; cases b <;> simp [F]
    · intro b ua; exact (hAr ua).symm
  have hflat : F.spectrum (fun z => (φ z:UnitAddCircle))=phaseHaar := by
    change (∑ b : Bool, packetSpectralMeasure (fun z => (φ z:UnitAddCircle))
      (if b then (m:ℤ) else -(m:ℤ)) A)=phaseHaar
    simp only [A,Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,hp,hn,← add_smul]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hsupport : F.Supported (1/4) (3/4) := by
    intro b ua hua
    obtain ⟨x,hx,hxe⟩ := (hAs hua).1
    exact ⟨⟨x,⟨hx.1,hx.2.trans ht.2⟩,hxe⟩,mem_univ _⟩
  refine ⟨{
    frame := PhysicalFrame.ident,
    chart_cont := continuous_id,
    chart_mp := MeasurePreserving.id _,
    packets := F, reflected := ⟨Bool.not,hr⟩,
    V := V, periodic := p, smooth := hs,
    δ := δ, l := 1/4, u := 3/4, δ_pos := hδ, δ_half := by linarith,
    δ_l := by linarith, l_u := by norm_num, u_δ := by linarith,
    increasing := by intro x hx; rw [neutralJitterReal_deriv cut hδ 1 0 hx]; norm_num,
    supported := hsupport, flat := hflat },rfl⟩

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators
namespace ThreeTorus

/-- The finite history is kept at every successor; no density or limit is
part of this bookkeeping data. -/
structure StageHistory (test : ℕ → PhysicalTest) (e : ℕ → ℝ) (n : ℕ) where
  stage : StageState
  coeff : ℕ → (ℤ →₀ ℂ)
  small : stage.δ < (e n)^2/8
  retained : ∀ i < n, dist (test i).vec (stage.laurent (coeff i)) < e i

namespace StageHistory
variable {test : ℕ → PhysicalTest} {e : ℕ → ℝ} (he : ∀ n, 0 < e n)
include he

lemma exists_start : Nonempty (StageHistory test e 0) := by
  let δ := min ((e 0)^2/16) (1/16:ℝ)
  have hδ : 0 < δ := lt_min (div_pos (sq_pos_of_pos (he 0)) (by norm_num)) (by norm_num)
  obtain ⟨s,hs⟩ := exists_initial_stage hδ (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  refine ⟨⟨s,fun _ => 0,?_,by omega⟩⟩
  rw [hs]
  have hh := min_le_left ((e 0)^2/16) (1/16:ℝ)
  have hp := sq_pos_of_pos (he 0)
  dsimp [δ] at *
  linarith

lemma exists_next {n : ℕ} (a : StageHistory test e n) {b : ℝ} (hb : 0 < b) :
    ∃ t : StageHistory test e (n+1),
      (∀ i < n, t.coeff i=a.coeff i) ∧
      dist a.stage.vec t.stage.vec < b ∧
      (jetExhaustion n).Close b a.stage.frame a.stage.V t.stage.frame t.stage.V := by
  classical
  let U : Set StageState := {s | ∀ i : Fin n,
    dist (test i).vec (s.laurent (a.coeff i)) < e i}
  have hUo : IsOpen U := by
    have hUeq : U = ⋂ i : Fin n, {s : StageState | dist (test i).vec (s.laurent (a.coeff i)) < e i} := by
      ext s; simp only [U,mem_ofPred_eq,mem_iInter]
    rw [hUeq]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt
      (continuous_const.dist (StageState.continuous_laurent (a.coeff i))) continuous_const)
  have hUa : a.stage ∈ U := fun i => a.retained i i.isLt
  obtain ⟨N,ε,hε,hcontrol⟩ := a.stage.finite_neighborhood_control (hUo.mem_nhds hUa)
  let z := min b (ε/2)
  have hz : 0 < z := lt_min hb (half_pos hε)
  obtain ⟨s,c,hsδ,hjs,hvs,hcs⟩ := a.stage.exists_step (test n)
    (jetExhaustion (max n N)) (ε := z) (η := e n/2) (κ := (e (n+1))^2/8) (ζ := z) hz (half_pos (he n))
    (div_pos (sq_pos_of_pos (he (n+1))) (by norm_num)) hz
  have hsU : s ∈ U := hcontrol s
    (hvs.trans_le ((min_le_right _ _).trans (by linarith)))
    ((jetExhaustion_mono (le_max_right n N) hjs).mono
      ((min_le_right _ _).trans (by linarith)))
  have hsq : Real.sqrt (2*a.stage.δ) < e n/2 := by
    apply (Real.sqrt_lt' (half_pos (he n))).mpr
    nlinarith [a.small]
  let t : StageHistory test e (n+1) := {
    stage := s,
    coeff := Function.update a.coeff n c,
    small := hsδ,
    retained := by
      intro i hi
      by_cases hin : i=n
      · subst i
        simp only [Function.update_self]
        exact hcs.trans (by linarith)
      · rw [Function.update_of_ne hin]
        exact hsU ⟨i,by omega⟩ }
  refine ⟨t,?_,hvs.trans_le (min_le_left _ _),
    (jetExhaustion_mono (le_max_left n N) hjs).mono (min_le_left _ _)⟩
  intro i hi
  exact Function.update_of_ne (by omega : i ≠ n) c a.coeff

end StageHistory

/-- A literal diagonal of actual stage states with simultaneously retained
finite polynomials. Only the externally selected real tests occur in the input;
all dynamics, packets and coefficient choices are produced by the stage. -/
theorem exists_stage_diagonal (test : ℕ → PhysicalTest) (e b : ℕ → ℝ)
    (he : ∀ n, 0 < e n) (hb : ∀ n, 0 < b n) :
    ∃ s : ℕ → StageState, ∃ c : ℕ → (ℤ →₀ ℂ),
      (∀ n, dist (s n).vec (s (n+1)).vec < b n) ∧
      (∀ n, (jetExhaustion n).Close (b n) (s n).frame (s n).V
        (s (n+1)).frame (s (n+1)).V) ∧
      (∀ i n, i < n → dist (test i).vec ((s n).laurent (c i)) < e i) := by
  classical
  let next {n : ℕ} (a : StageHistory test e n) : StageHistory test e (n+1) :=
    Classical.choose (a.exists_next he (hb n))
  have hn {n : ℕ} (a : StageHistory test e n) :=
    Classical.choose_spec (a.exists_next he (hb n))
  let a : (n : ℕ) → StageHistory test e n :=
    fun n => Nat.rec (Classical.choice (StageHistory.exists_start (test := test) he))
      (fun _ an => next an) n
  have has (n : ℕ) : a (n+1)=next (a n) := rfl
  have hc (i n : ℕ) (hin : i<n) : (a n).coeff i=(a (i+1)).coeff i := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : i=n
      · subst i; rfl
      · rw [has,(hn (a n)).1 i (by omega)]
        exact ih (by omega)
  refine ⟨fun n => (a n).stage,fun i => (a (i+1)).coeff i,?_,?_,?_⟩
  · intro n; exact (hn (a n)).2.1
  · intro n; exact (hn (a n)).2.2
  · intro i n hin
    change dist (test i).vec ((a n).stage.laurent ((a (i+1)).coeff i)) < e i
    rw [← hc i n hin]
    exact (a n).retained i hin

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
namespace StageState
variable (s : StageState)

lemma orbit_zero : s.orbit 0=s.vec := by
  apply Lp.ext
  filter_upwards [s.orbit_ae 0,s.vec_ae] with x hx hy
  simpa only [s.mapPow_zero,hy] using hx

lemma orbit_comp (k j : ℤ) :
    Lp.compMeasurePreserving (s.mapPow j) (s.mapPow_mp j) (s.orbit k)=s.orbit (k+j) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (s.orbit k) (s.mapPow_mp j),
    (s.mapPow_mp j).quasiMeasurePreserving.ae (s.orbit_ae k),s.orbit_ae (k+j)] with x hx hy hz
  simpa only [Function.comp_apply,hy,hz,s.mapPow_add] using hx

lemma inner_vec_orbit (k : ℤ) : inner ℂ s.vec (s.orbit k)=if k=0 then 1 else 0 := by
  rw [L2.inner_def]
  have he : (fun x => inner ℂ (s.vec x) (s.orbit k x)) =ᵐ[tripleVolume]
      fun x => conj (s.packets.vector (s.frame.chart x))*
        s.packets.vector (twistIter s.speed k (s.frame.chart x)) := by
    filter_upwards [s.vec_ae,s.orbit_ae k] with x hx hy
    rw [hx,hy]
    simp only [vector,mapPow_apply,Function.comp_apply,s.frame.chart.apply_symm_apply,
      RCLike.inner_apply,mul_comm]
  rw [integral_congr_ae he,
    s.chart_mp.integral_comp s.chartHomeo.toMeasurableEquiv.measurableEmbedding
      (g := fun x => conj (s.packets.vector x)*s.packets.vector (twistIter s.speed k x))]
  exact s.packets.flat_moment s.speed_cont.measurable s.flat k

lemma orbit_orthonormal : Orthonormal ℂ s.orbit := by
  rw [orthonormal_iff_ite]
  intro k j
  have hh := (Lp.compMeasurePreservingₗᵢ ℂ (s.mapPow k) (s.mapPow_mp k)).inner_map_map
    s.vec (s.orbit (j-k))
  change inner ℂ (s.orbit k)
    (Lp.compMeasurePreserving (s.mapPow k) (s.mapPow_mp k) (s.orbit (j-k))) = _ at hh
  rw [s.orbit_comp,sub_add_cancel,s.inner_vec_orbit] at hh
  simpa only [sub_eq_zero,eq_comm] using hh

lemma vec_norm : ‖s.vec‖=1 := by
  have hh := s.orbit_orthonormal.norm_eq_one 0
  rwa [s.orbit_zero] at hh

end StageState
end ThreeTorus
end
end

end OAI
end


-- === MOD: OAI.Dynamics.ThreeTorus.PhysicalBasis ===
section

namespace OAI

/-! Physical Hilbert space, L2 limiting real orbit, full test density, and complete physical basis. -/

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace ThreeTorus

abbrev PhysicalL2 := StageState.L2

def physicalIntegral : PhysicalL2 →L[ℂ] ℂ := innerSL ℂ (Lp.const 2 tripleVolume (1:ℂ))
lemma physicalIntegral_apply (f : PhysicalL2) : physicalIntegral f=∫ x, f x ∂tripleVolume := by
  change inner ℂ (Lp.const 2 tripleVolume (1:ℂ)) f = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 tripleVolume (1:ℂ)] with x hx
  simp only [hx,Function.const_apply,RCLike.inner_apply,map_one,mul_one]

def physicalMeanZero : Submodule ℂ PhysicalL2 := physicalIntegral.ker
lemma mem_physicalMeanZero (f : PhysicalL2) : f ∈ physicalMeanZero ↔ ∫ x, f x ∂tripleVolume=0 := by
  change physicalIntegral f=0 ↔ _
  rw [physicalIntegral_apply]
lemma physicalMeanZero_closed : IsClosed (physicalMeanZero : Set PhysicalL2) := physicalIntegral.isClosed_ker

def physicalCenter (f : PhysicalL2) : PhysicalL2 :=
  f - physicalIntegral f • Lp.const 2 tripleVolume (1:ℂ)
lemma continuous_physicalCenter : Continuous physicalCenter :=
  continuous_id.sub (physicalIntegral.continuous.smul continuous_const)
lemma physicalCenter_ae (f : PhysicalL2) : physicalCenter f =ᵐ[tripleVolume]
    fun x => f x-physicalIntegral f := by
  filter_upwards [Lp.coeFn_sub f (physicalIntegral f • Lp.const 2 tripleVolume (1:ℂ)),
    Lp.coeFn_smul (physicalIntegral f) (Lp.const 2 tripleVolume (1:ℂ)),
    Lp.coeFn_const 2 tripleVolume (1:ℂ)] with x hx hy hz
  simpa only [physicalCenter,Pi.sub_apply,Pi.smul_apply,hy,hz,Function.const_apply,smul_eq_mul,mul_one] using hx
lemma physicalCenter_mem (f : PhysicalL2) : physicalCenter f ∈ physicalMeanZero := by
  rw [mem_physicalMeanZero,integral_congr_ae (physicalCenter_ae f),
    integral_sub ((Lp.memLp f).integrable (by norm_num)) (integrable_const _)]
  simp [physicalIntegral_apply]
lemma physicalCenter_eq_self {f : PhysicalL2} (hf : f ∈ physicalMeanZero) : physicalCenter f=f := by
  change physicalIntegral f=0 at hf
  simp only [physicalCenter,hf,zero_smul,sub_zero]

def continuousCenter (g : C(TripleTorus,ℂ)) : C(TripleTorus,ℂ) :=
  g - ContinuousMap.const _ (∫ x, g x ∂tripleVolume)
lemma continuousCenter_centered (g : C(TripleTorus,ℂ)) :
    ∫ x, continuousCenter g x ∂tripleVolume=0 := by
  change (∫ x, g x-(∫ y, g y ∂tripleVolume) ∂tripleVolume)=0
  rw [integral_sub ((continuous_triple_memLp g.continuous).integrable (by norm_num)) (integrable_const _)]
  simp
lemma toLp_continuousCenter (g : C(TripleTorus,ℂ)) :
    ContinuousMap.toLp 2 tripleVolume ℂ (continuousCenter g)=
      physicalCenter (ContinuousMap.toLp 2 tripleVolume ℂ g) := by
  apply Lp.ext
  have hg := ContinuousMap.coeFn_toLp tripleVolume (𝕜 := ℂ) (p := 2) g
  have hi : physicalIntegral (ContinuousMap.toLp 2 tripleVolume ℂ g)=∫ x, g x ∂tripleVolume := by
    rw [physicalIntegral_apply,integral_congr_ae hg]
  filter_upwards [ContinuousMap.coeFn_toLp tripleVolume (𝕜 := ℂ) (p := 2) (continuousCenter g),
    physicalCenter_ae (ContinuousMap.toLp 2 tripleVolume ℂ g),hg] with x hx hy hz
  rw [hx,hy]
  change g x - (∫ y, g y ∂tripleVolume)=_
  rw [hi,hz]

lemma physical_real_closed : IsClosed {f : PhysicalL2 | ∀ᵐ x ∂tripleVolume, (f x).im=0} := by
  let I : PhysicalL2 →L[ℝ] Lp ℝ 2 tripleVolume := Complex.imCLM.compLpL 2 tripleVolume
  have he : {f : PhysicalL2 | ∀ᵐ x ∂tripleVolume, (f x).im=0}={f | I f=0} := by
    ext f
    constructor
    · intro h
      apply Lp.ext
      filter_upwards [Complex.imCLM.coeFn_compLp f,h,Lp.coeFn_zero ℝ 2 tripleVolume] with x hx hy hz
      exact hx.trans (hy.trans hz.symm)
    · intro h
      filter_upwards [Complex.imCLM.coeFn_compLp f,Lp.coeFn_zero ℝ 2 tripleVolume] with x hx hz
      change I f x=(f x).im at hx
      rw [h,hz] at hx
      exact hx.symm
  rw [he]
  exact isClosed_eq I.continuous continuous_const

namespace PhysicalTest
instance : TopologicalSpace PhysicalTest := TopologicalSpace.induced PhysicalTest.fn ContinuousMap.compactOpen
instance : SecondCountableTopology PhysicalTest :=
  (Topology.IsInducing.induced PhysicalTest.fn).secondCountableTopology
instance : Nonempty PhysicalTest := ⟨{
  fn := 0, real := by simp, centered := by simp, bound := by simp }⟩
lemma vec_eq_toLp (h : PhysicalTest) : h.vec=ContinuousMap.toLp 2 tripleVolume ℂ h.fn := by
  apply Lp.ext
  exact h.vec_ae.trans (ContinuousMap.coeFn_toLp tripleVolume h.fn).symm
lemma continuous_vec : Continuous (fun h : PhysicalTest => h.vec) := by
  have hh : Continuous (fun h : PhysicalTest => ContinuousMap.toLp 2 tripleVolume ℂ h.fn) :=
    (ContinuousMap.toLp 2 tripleVolume ℂ).continuous.comp
      (continuous_induced_dom : Continuous PhysicalTest.fn)
  convert hh using 1
  exact funext vec_eq_toLp
lemma vec_centered (h : PhysicalTest) : h.vec ∈ physicalMeanZero := by
  rw [mem_physicalMeanZero,integral_congr_ae h.vec_ae,h.centered]
end PhysicalTest

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus
namespace SmoothDynamics
variable (D : SmoothDynamics)

def homeo (k : ℤ) : TripleTorus ≃ₜ TripleTorus where
  toFun := D.map k
  invFun := D.map (-k)
  left_inv := by intro x; rw [← D.add,neg_add_cancel,D.zero]
  right_inv := by intro x; rw [← D.add,add_neg_cancel,D.zero]
  continuous_toFun := (D.map k).continuous
  continuous_invFun := (D.map (-k)).continuous

def orbit (f : PhysicalL2) (k : ℤ) : PhysicalL2 :=
  Lp.compMeasurePreserving (D.map k) (D.mp k) f
lemma orbit_ae (f : PhysicalL2) (k : ℤ) : D.orbit f k =ᵐ[tripleVolume]
    fun x => f (D.map k x) := Lp.coeFn_compMeasurePreserving f (D.mp k)
lemma orbit_centered {f : PhysicalL2} (hf : f ∈ physicalMeanZero) (k : ℤ) :
    D.orbit f k ∈ physicalMeanZero := by
  rw [mem_physicalMeanZero,integral_congr_ae (D.orbit_ae f k),
    (D.mp k).integral_comp (D.homeo k).toMeasurableEquiv.measurableEmbedding]
  exact (mem_physicalMeanZero f).mp hf

def laurent (f : PhysicalL2) (c : ℤ →₀ ℂ) : PhysicalL2 := c.sum (fun k a => a • D.orbit f k)
lemma laurent_mem_span (f : PhysicalL2) (c : ℤ →₀ ℂ) :
    D.laurent f c ∈ Submodule.span ℂ (Set.range (D.orbit f)) := by
  classical
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k,rfl⟩))

lemma tendsto_orbit {s : ℕ → StageState} {f : PhysicalL2}
    (hf : Tendsto (fun n => (s n).vec) atTop (𝓝 f))
    (hT : ∀ k, Tendsto (fun n => (s n).mapCont k) atTop (𝓝 (D.map k))) (k : ℤ) :
    Tendsto (fun n => (s n).orbit k) atTop (𝓝 (D.orbit f k)) :=
  hf.compMeasurePreservingLp (hT k) (fun n => (s n).mapPow_mp k) (D.mp k) (by norm_num)
lemma tendsto_laurent {s : ℕ → StageState} {f : PhysicalL2}
    (hf : Tendsto (fun n => (s n).vec) atTop (𝓝 f))
    (hT : ∀ k, Tendsto (fun n => (s n).mapCont k) atTop (𝓝 (D.map k))) (c : ℤ →₀ ℂ) :
    Tendsto (fun n => (s n).laurent c) atTop (𝓝 (D.laurent f c)) := by
  classical
  exact tendsto_finsetSum _ (fun k _ => (D.tendsto_orbit hf hT k).const_smul (c k))
end SmoothDynamics

/-- The diagonal produces an actual real centered vector and exact bilateral
orthonormality, while retaining EVERY earlier polynomial in the same limit map. -/
theorem exists_physical_limit (test : ℕ → PhysicalTest) (e : ℕ → ℝ)
    (he : ∀ n, 0 < e n) :
    ∃ D : SmoothDynamics, ∃ f : PhysicalL2,
      f ∈ physicalMeanZero ∧ (∀ᵐ x ∂tripleVolume, (f x).im=0) ∧
      Orthonormal ℂ (D.orbit f) ∧
      ∃ c : ℕ → (ℤ →₀ ℂ), ∀ i, dist (test i).vec (D.laurent f (c i)) ≤ e i := by
  let b (n : ℕ) : ℝ := (1/2)^n
  have hb (n : ℕ) : 0 < b n := pow_pos (by norm_num) _
  have hbs : Summable b := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨s,c,hv,hj,hc⟩ := exists_stage_diagonal test e b he hb
  have hC : CauchySeq (fun n => (s n).vec) :=
    cauchySeq_of_dist_le_of_summable b (fun n => (hv n).le) hbs
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hC
  obtain ⟨D,hT⟩ := smooth_dynamics_of_jets s hbs hj
  have hf0 : f ∈ physicalMeanZero := physicalMeanZero_closed.mem_of_tendsto hf
    (Eventually.of_forall (fun n => by
      change (s n).vec ∈ physicalMeanZero
      rw [mem_physicalMeanZero,integral_congr_ae (s n).vec_ae,(s n).vector_centered]))
  have hfr : ∀ᵐ x ∂tripleVolume, (f x).im=0 := physical_real_closed.mem_of_tendsto hf
    (Eventually.of_forall (fun n => by
      filter_upwards [(s n).vec_ae] with x hx
      rw [hx]
      exact Complex.conj_eq_iff_im.mp ((s n).vector_real x)))
  have ho : Orthonormal ℂ (D.orbit f) := by
    rw [orthonormal_iff_ite]
    intro k j
    have hL := (D.tendsto_orbit hf hT k).inner (𝕜 := ℂ) (D.tendsto_orbit hf hT j)
    have hE (n : ℕ) : inner ℂ ((s n).orbit k) ((s n).orbit j)=if k=j then 1 else 0 :=
      orthonormal_iff_ite.mp (s n).orbit_orthonormal k j
    simp only [hE] at hL
    exact tendsto_nhds_unique hL tendsto_const_nhds
  refine ⟨D,f,hf0,hfr,ho,c,fun i => ?_⟩
  exact le_of_tendsto (tendsto_const_nhds.dist (D.tendsto_laurent hf hT (c i)))
    (eventually_atTop.mpr ⟨i+1,fun n hn => (hc i n (by omega)).le⟩)

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace ThreeTorus

/-- Every real centered continuous vector belongs to the linear span of the
bounded physical tests, with its actual normalization scalar. -/
lemma continuous_real_mem_of_tests (K : Submodule ℂ PhysicalL2)
    (hK : ∀ h : PhysicalTest, h.vec ∈ K)
    (g : C(TripleTorus,ℂ)) (hg : ∀ x, conj (g x)=g x)
    (hgc : ∫ x, g x ∂tripleVolume=0) : ContinuousMap.toLp 2 tripleVolume ℂ g ∈ K := by
  let M : ℝ := ‖g‖+1
  have hM : 0 < M := by dsimp [M]; positivity
  have hMc : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  let h : PhysicalTest := {
    fn := (M:ℂ)⁻¹ • g,
    real := by
      intro x
      simp only [ContinuousMap.smul_apply,smul_eq_mul,map_mul,map_inv₀,Complex.conj_ofReal,hg],
    centered := by
      change (∫ x, (M:ℂ)⁻¹ • g x ∂tripleVolume)=0
      rw [integral_smul,hgc,smul_zero],
    bound := by
      intro x
      simp only [ContinuousMap.smul_apply,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]
      have hx := g.norm_coe_le_norm x
      rw [inv_mul_eq_div]
      exact (div_le_one hM).mpr (hx.trans (by dsimp [M]; linarith)) }
  have hh : h.vec=(M:ℂ)⁻¹ • ContinuousMap.toLp 2 tripleVolume ℂ g := by
    rw [PhysicalTest.vec_eq_toLp]
    exact map_smul (ContinuousMap.toLp 2 tripleVolume ℂ) _ _
  have hm := K.smul_mem (M:ℂ) (hK h)
  rw [hh,smul_smul,mul_inv_cancel₀ hMc,one_smul] at hm
  exact hm

lemma continuous_centered_mem_of_tests (K : Submodule ℂ PhysicalL2)
    (hK : ∀ h : PhysicalTest, h.vec ∈ K)
    (g : C(TripleTorus,ℂ)) (hgc : ∫ x, g x ∂tripleVolume=0) :
    ContinuousMap.toLp 2 tripleVolume ℂ g ∈ K := by
  let r : C(TripleTorus,ℂ) := ⟨fun x => ((g x).re:ℂ),
    Complex.continuous_ofReal.comp (Complex.continuous_re.comp g.continuous)⟩
  let j : C(TripleTorus,ℂ) := ⟨fun x => ((g x).im:ℂ),
    Complex.continuous_ofReal.comp (Complex.continuous_im.comp g.continuous)⟩
  have hi : Integrable g tripleVolume := (continuous_triple_memLp g.continuous).integrable (by norm_num)
  have hr : ∫ x, r x ∂tripleVolume=0 := by
    change (∫ x, ((g x).re:ℂ) ∂tripleVolume)=0
    rw [integral_complex_ofReal]
    have hh := integral_re hi
    change (∫ x, (g x).re ∂tripleVolume)=(∫ x, g x ∂tripleVolume).re at hh
    rw [hh,hgc]
    simp
  have hj : ∫ x, j x ∂tripleVolume=0 := by
    change (∫ x, ((g x).im:ℂ) ∂tripleVolume)=0
    rw [integral_complex_ofReal]
    have hh := integral_im hi
    change (∫ x, (g x).im ∂tripleVolume)=(∫ x, g x ∂tripleVolume).im at hh
    rw [hh,hgc]
    simp
  have he : g=r+Complex.I • j := by
    ext x
    change g x=((g x).re:ℂ)+Complex.I*((g x).im:ℂ)
    simpa only [mul_comm] using (Complex.re_add_im (g x)).symm
  rw [he,map_add,map_smul]
  exact K.add_mem (continuous_real_mem_of_tests K hK r (by intro x; exact Complex.conj_ofReal _) hr)
    (K.smul_mem Complex.I (continuous_real_mem_of_tests K hK j (by intro x; exact Complex.conj_ofReal _) hj))

/-- Bounded real tests exhaust the FULL complex centered L2 space, not just a
real or cyclic subspace. -/
lemma physical_tests_total (K : Submodule ℂ PhysicalL2) (hclosed : IsClosed (K : Set PhysicalL2))
    (hK : ∀ h : PhysicalTest, h.vec ∈ K) {f : PhysicalL2} (hf : f ∈ physicalMeanZero) : f ∈ K := by
  have hd : DenseRange (ContinuousMap.toLp 2 tripleVolume ℂ : C(TripleTorus,ℂ) →L[ℂ] PhysicalL2) :=
    ContinuousMap.toLp_denseRange ℂ tripleVolume ℂ (p := 2) (by norm_num)
  have hh : physicalCenter f ∈ K := by
    apply hd.induction_on (p := fun x => physicalCenter x ∈ K) f (hclosed.preimage continuous_physicalCenter)
    intro g
    rw [← toLp_continuousCenter]
    exact continuous_centered_mem_of_tests K hK _ (continuousCenter_centered g)
  rwa [physicalCenter_eq_self hf] at hh

/-- A single honest countable family of real bounded centered continuous tests
suffices. Its full complex span is dense after closure. -/
theorem exists_total_physical_tests : ∃ test : ℕ → PhysicalTest,
    ∀ K : Submodule ℂ PhysicalL2, IsClosed (K : Set PhysicalL2) →
      (∀ n, (test n).vec ∈ K) → ∀ f ∈ physicalMeanZero, f ∈ K := by
  obtain ⟨test,htest⟩ := TopologicalSpace.exists_dense_seq PhysicalTest
  refine ⟨test,fun K hclosed hK f hf => physical_tests_total K hclosed ?_ hf⟩
  intro h
  exact htest.induction_on h (hclosed.preimage PhysicalTest.continuous_vec) hK

end ThreeTorus
end
end

section

noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate
namespace ThreeTorus

/-- Unconditional geometric spectral basis on the physical product torus.
The closure here is exactly the FULL complex kernel of the volume integral. -/
theorem exists_physical_basis : ∃ D : SmoothDynamics, ∃ f : PhysicalL2,
    f ∈ physicalMeanZero ∧ (∀ᵐ x ∂tripleVolume, (f x).im=0) ∧
    Orthonormal ℂ (D.orbit f) ∧
    (Submodule.span ℂ (Set.range (D.orbit f))).topologicalClosure=physicalMeanZero := by
  obtain ⟨test,htest⟩ := exists_total_physical_tests
  let a (n : ℕ) := test (Nat.unpair n).1
  let e (n : ℕ) : ℝ := (1/2)^((Nat.unpair n).2)
  have he (n : ℕ) : 0 < e n := pow_pos (by norm_num) _
  obtain ⟨D,f,hf,hfr,ho,c,hc⟩ := exists_physical_limit a e he
  let S := Submodule.span ℂ (Set.range (D.orbit f))
  have htestmem (i : ℕ) : (test i).vec ∈ S.topologicalClosure := by
    change (test i).vec ∈ closure (S : Set PhysicalL2)
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    have hz : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨m,hm⟩ := (hz.eventually (gt_mem_nhds hε)).exists
    refine ⟨D.laurent f (c (Nat.pair i m)),D.laurent_mem_span f _,?_⟩
    have hh := hc (Nat.pair i m)
    simp only [a,e,Nat.unpair_pair] at hh
    exact hh.trans_lt hm
  refine ⟨D,f,hf,hfr,ho,le_antisymm ?_ ?_⟩
  · exact S.topologicalClosure_minimal
      (Submodule.span_le.mpr (by rintro _ ⟨k,rfl⟩; exact D.orbit_centered hf k))
      physicalMeanZero_closed
  · exact fun g hg => htest S.topologicalClosure S.isClosed_topologicalClosure htestmem g hg

end ThreeTorus
end
end

end OAI
end


section BanachBridge
open MeasureTheory Set Function
open OAI.ThreeTorus

private theorem physicalMeanZero_eq_L2zero :
    physicalMeanZero = OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.L2zero tripleVolume := by
  ext f
  rw [mem_physicalMeanZero]
  change (∫ x, f x ∂tripleVolume = 0) ↔
    f ∈ (Submodule.span ℂ {(memLp_const (1 : ℂ) : MemLp (fun _ : TripleTorus => (1 : ℂ)) 2 tripleVolume).toLp _})ᗮ
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have h1 : (memLp_const (1 : ℂ) : MemLp (fun _ : TripleTorus => (1 : ℂ)) 2 tripleVolume).toLp _ =
      Lp.const 2 tripleVolume (1 : ℂ) := rfl
  rw [h1]
  have h2 : inner ℂ (Lp.const 2 tripleVolume (1 : ℂ)) f = ∫ x, f x ∂tripleVolume :=
    physicalIntegral_apply f
  rw [h2]

private def dynamicsEquiv (D : SmoothDynamics) : TripleTorus ≃ᵐ TripleTorus where
  toFun := D.map 1
  invFun := D.map (-1)
  left_inv x := by
    have h := D.add (-1) 1 x
    simp only [neg_add_cancel, D.zero] at h
    exact h.symm
  right_inv x := by
    have h := D.add 1 (-1) x
    simp only [add_neg_cancel, D.zero] at h
    exact h.symm
  measurable_toFun := (D.map 1).continuous.measurable
  measurable_invFun := (D.map (-1)).continuous.measurable

private theorem orbit_eq_D_orbit (D : SmoothDynamics) (f : PhysicalL2) :
    OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.orbit (dynamicsEquiv D) (D.mp 1) f = D.orbit f := by
  let T := dynamicsEquiv D
  have hT : MeasurePreserving T tripleVolume tripleVolume := D.mp 1
  have hTinv : MeasurePreserving T.symm tripleVolume tripleVolume := hT.symm T
  funext k
  cases k with
  | ofNat n =>
    change (OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.koopman T hT)^[n] f = D.orbit f (n : ℤ)
    induction n with
    | zero =>
      simp only [Function.iterate_zero_apply, Nat.cast_zero]
      unfold SmoothDynamics.orbit
      apply Lp.ext_iff.mpr
      filter_upwards [Lp.coeFn_compMeasurePreserving f (D.mp 0)] with x hx
      rw [hx, Function.comp_apply, D.zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.koopman SmoothDynamics.orbit
      apply Lp.ext_iff.mpr
      filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (D.map (n : ℤ)) (D.mp (n : ℤ)) f) hT,
        hT.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (D.mp (n : ℤ))),
        Lp.coeFn_compMeasurePreserving f (D.mp ((n + 1 : ℕ) : ℤ))] with x hx1 hx2 hx3
      rw [hx1, hx3]
      simp only [Function.comp_apply]
      have hx2' : (Lp.compMeasurePreserving (D.map (n : ℤ)) (D.mp (n : ℤ)) f) (T x) = f (D.map (n : ℤ) (T x)) := hx2
      rw [hx2']
      change f (D.map (n : ℤ) (D.map 1 x)) = f (D.map ((n + 1 : ℕ) : ℤ) x)
      rw [← D.add (n : ℤ) 1 x, Nat.cast_succ]
  | negSucc n =>
    change (OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.koopman T.symm hTinv)^[n + 1] f = D.orbit f (Int.negSucc n)
    induction n with
    | zero =>
      rw [Function.iterate_one]
      unfold OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.koopman SmoothDynamics.orbit
      apply Lp.ext_iff.mpr
      filter_upwards [Lp.coeFn_compMeasurePreserving f hTinv,
        Lp.coeFn_compMeasurePreserving f (D.mp (Int.negSucc 0))] with x hx1 hx2
      rw [hx1, hx2]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      unfold OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.koopman SmoothDynamics.orbit
      apply Lp.ext_iff.mpr
      filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving (D.map (Int.negSucc n)) (D.mp (Int.negSucc n)) f) hTinv,
        hTinv.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (D.mp (Int.negSucc n))),
        Lp.coeFn_compMeasurePreserving f (D.mp (Int.negSucc (n + 1)))] with x hx1 hx2 hx3
      rw [hx1, hx3]
      simp only [Function.comp_apply]
      have hx2' : (Lp.compMeasurePreserving (D.map (Int.negSucc n)) (D.mp (Int.negSucc n)) f) (T.symm x) =
          f (D.map (Int.negSucc n) (T.symm x)) := hx2
      rw [hx2']
      change f (D.map (Int.negSucc n) (D.map (-1) x)) = f (D.map (Int.negSucc (n + 1)) x)
      rw [← D.add (Int.negSucc n) (-1) x]
      exact congrArg (fun m => f (D.map m x)) (by omega)

private theorem banach_target_proof : OAI.ThreeTorus._banachTarget := by
  intro a ha
  obtain ⟨D, f, hf, _, ho, hspan⟩ := exists_physical_basis
  let T := dynamicsEquiv D
  have horb : OMA.S_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum.orbit T (D.mp 1) f = D.orbit f := orbit_eq_D_orbit D f
  refine ⟨T, D.mp 1, f, ?_, ?_, ?_⟩
  · rw [horb]; exact ho
  · exact le_of_eq (by rw [horb, hspan, physicalMeanZero_eq_L2zero])
  · intro i
    rw [horb, hspan, mem_physicalMeanZero]
    have hcoe := ContinuousMap.coeFn_toLp (p := 2) (μ := tripleVolume) (𝕜 := ℂ) (a i)
    rw [integral_congr_ae hcoe]
    exact ha.2.1 i

end BanachBridge

theorem OMA.solution : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro _
  exact banach_target_proof
