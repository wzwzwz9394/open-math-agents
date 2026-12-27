import OMAStatements.S_mo_447820
import Mathlib

-- Credit: @treybeathard-jpg

namespace OMA.S_mo_447820

open Matrix Complex
open scoped ComplexOrder

private theorem rho_entry (t w : ℝ) (i j : Fin 3) :
    rho t w i j = (6 : ℂ)⁻¹ * ((1 : Mat) i j + Complex.exp
      (I * (((alpha i - alpha j) * t + (beta i - beta j) * w : ℝ) : ℂ))) := by
  rw [rho, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.vecMulVec_apply]
  change _ * ((1 : Mat) i j + phase t w i * star (phase t w j)) = _
  rw [phase, phase, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  push_cast
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_add]
  congr 3
  ring

theorem rho_posDef (t w : ℝ) : (rho t w).PosDef := by
  have h := Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_vecMulVec_self_star (phase t w))
  convert h.smul (α := ℝ) (a := (6 : ℝ)⁻¹) (by positivity) using 1
  ext i j
  simp [rho, Complex.real_smul, mul_add]

theorem rho_trace (t w : ℝ) : (rho t w).trace = 1 := by
  change (∑ i : Fin 3, rho t w i i) = 1
  rw [Fin.sum_univ_three]
  simp only [rho_entry, sub_self, zero_mul, add_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, Matrix.one_apply_eq]
  norm_num

theorem rho_time (t w : ℝ) : 6 * rho t w 1 0 = Complex.exp (I * t) := by
  norm_num [rho_entry, alpha, beta, Matrix.one_apply_ne,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

theorem rho_noise (t w : ℝ) : 6 * rho t w 2 0 = Complex.exp (I * w) := by
  norm_num [rho_entry, alpha, beta, Matrix.one_apply_ne,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

theorem rho_continuous (t : ℝ) : Continuous (rho t) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [rho_entry]
  fun_prop

theorem rho_smooth_entry (n : ℕ∞) (i j : Fin 3) :
    ContDiff ℝ n (fun p : ℝ × ℝ => rho p.1 p.2 i j) := by
  simp only [rho_entry]
  change ContDiff ℝ n (fun p : ℝ × ℝ => (6 : ℂ)⁻¹ * ((1 : Mat) i j +
    Complex.exp (I * Complex.ofRealCLM ((alpha i - alpha j) * p.1 + (beta i - beta j) * p.2))))
  fun_prop

theorem hamiltonian_hermitian : hamiltonian.IsHermitian := by
  rw [hamiltonian, Matrix.isHermitian_diagonal_iff]
  intro i
  simp [IsSelfAdjoint]

end OMA.S_mo_447820
namespace OMA.S_mo_447820

open Matrix Complex

private lemma rho_affine_deriv (d : ℂ) (a b x : ℝ) :
    HasDerivAt (fun u : ℝ => (6 : ℂ)⁻¹ * (d + Complex.exp (I * ((a*u+b : ℝ) : ℂ))))
      ((6 : ℂ)⁻¹ * (Complex.exp (I * ((a*x+b : ℝ) : ℂ)) * (I * (a : ℂ)))) x := by
  have h : HasDerivAt (fun u : ℝ => a*u+b) a x := (hasDerivAt_const_mul a).add_const b
  exact ((h.ofReal_comp.const_mul I).cexp.const_add d).const_mul _

theorem rho_dt (t w : ℝ) (i j : Fin 3) :
    HasDerivAt (fun u : ℝ => rho u w i j)
      (I * ((alpha i - alpha j : ℝ) : ℂ) * rho t w i j) t := by
  simp only [rho_entry]
  convert rho_affine_deriv ((1 : Mat) i j) (alpha i-alpha j) ((beta i-beta j)*w) t using 1
  by_cases hij : i = j
  · subst j
    simp
  · simp [Matrix.one_apply_ne hij]
    ring

theorem rho_dw (t w : ℝ) (i j : Fin 3) :
    HasDerivAt (fun u : ℝ => rho t u i j)
      (I * ((beta i - beta j : ℝ) : ℂ) * rho t w i j) w := by
  simp only [rho_entry, add_comm ((alpha i - alpha j) * t)]
  convert rho_affine_deriv ((1 : Mat) i j) (beta i-beta j) ((alpha i-alpha j)*t) w using 1
  by_cases hij : i = j
  · subst j
    simp
  · simp [Matrix.one_apply_ne hij]
    ring

theorem rho_dww (t w : ℝ) (i j : Fin 3) :
    HasDerivAt (deriv (fun u : ℝ => rho t u i j))
      (-((beta i - beta j : ℝ) : ℂ)^2 * rho t w i j) w := by
  simp_rw [show deriv (fun u : ℝ => rho t u i j) =
    fun u => I * ((beta i - beta j : ℝ) : ℂ) * rho t u i j from
    funext fun u => (rho_dw t u i j).deriv]
  have he : I * ((beta i - beta j : ℝ) : ℂ) *
      (I * ((beta i - beta j : ℝ) : ℂ) * rho t w i j) =
      -((beta i - beta j : ℝ) : ℂ)^2 * rho t w i j := by
    rw [show I * ((beta i - beta j : ℝ) : ℂ) * (I * ((beta i - beta j : ℝ) : ℂ) * rho t w i j) =
      I^2 * ((beta i - beta j : ℝ) : ℂ)^2 * rho t w i j by ring, Complex.I_sq]
    ring
  exact he ▸ (rho_dw t w i j).const_mul (I * ((beta i - beta j : ℝ) : ℂ))

private theorem noise_star : noiseᴴ = -noise := by
  rw [noise, Matrix.diagonal_conjTranspose, Matrix.diagonal_neg]
  congr 1
  funext i
  simp

private theorem noise_norm : noiseᴴ * noise = Matrix.diagonal (fun i => (beta i : ℂ)) := by
  rw [noise_star, neg_mul, noise, Matrix.diagonal_mul_diagonal, Matrix.diagonal_neg]
  congr 1
  funext i
  by_cases hi : i = 2 <;> simp [beta, hi, ← pow_two]

theorem diffusion_entry (X : Mat) (i j : Fin 3) :
    diffusion X i j = I * ((beta i - beta j : ℝ) : ℂ) * X i j := by
  rw [diffusion, noise_star, add_neg_cancel, zero_mul, Matrix.trace_zero, zero_smul, sub_zero,
    mul_neg, ← sub_eq_add_neg, Matrix.sub_apply, noise, Matrix.diagonal_mul, Matrix.mul_diagonal]
  push_cast
  ring

theorem drift_entry (X : Mat) (i j : Fin 3) :
    drift X i j = (I * ((alpha i - alpha j : ℝ) : ℂ) -
      (2 : ℂ)⁻¹ * ((beta i - beta j : ℝ) : ℂ)^2) * X i j := by
  have hb (n : Fin 3) : (beta n : ℂ)^2 = (beta n : ℂ) := by
    by_cases h : n = 2 <;> simp [beta, h]
  rw [drift, noise_norm, noise_star, mul_neg, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, hamiltonian, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.neg_apply, noise, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  push_cast
  simp only [smul_eq_mul, sub_sq]
  rw [hb i, hb j]
  rw [show I * (beta i : ℂ) * X i j * (I * (beta j : ℂ)) =
    I^2 * (beta i : ℂ) * (beta j : ℂ) * X i j by ring, I_sq]
  ring

theorem diffusion_ne_zero (t w : ℝ) : diffusion (rho t w) ≠ 0 := by
  intro h
  have he := congrArg (fun M : Mat => M 2 0) h
  change diffusion (rho t w) 2 0 = 0 at he
  rw [diffusion_entry] at he
  have h2 : beta 2 = 1 := by simp [beta]
  have h0 : beta 0 = 0 := by simp [beta, show (0 : Fin 3) ≠ 2 by decide]
  rw [h2, h0] at he
  simp only [sub_zero, ofReal_one, mul_one] at he
  have hz := (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  exact Complex.exp_ne_zero (I * w) (by simpa [hz] using (rho_noise t w).symm)

theorem rho_ito (t w : ℝ) (i j : Fin 3) :
    deriv (fun u : ℝ => rho u w i j) t + (2 : ℂ)⁻¹ *
        deriv (deriv (fun u : ℝ => rho t u i j)) w = drift (rho t w) i j ∧
    deriv (fun u : ℝ => rho t u i j) w = diffusion (rho t w) i j := by
  rw [(rho_dt t w i j).deriv, (rho_dww t w i j).deriv, (rho_dw t w i j).deriv,
    drift_entry, diffusion_entry]
  constructor
  · ring
  · rfl

end OMA.S_mo_447820
namespace OMA.S_mo_447820

open MeasureTheory Set
open scoped ENNReal

theorem no_sigmaFinite_domination {X : Type*} [MeasurableSpace X]
    (μ : ℝ → Measure X) (S : ℝ → Set X)
    (hμ : ∀ t ∈ Ioo (0 : ℝ) 1, IsProbabilityMeasure (μ t))
    (hS : ∀ t ∈ Ioo (0 : ℝ) 1, MeasurableSet (S t))
    (hdis : (Ioo (0 : ℝ) 1).PairwiseDisjoint S)
    (hconc : ∀ t ∈ Ioo (0 : ℝ) 1, μ t (S t)ᶜ = 0) :
    ¬ ∃ ν : Measure X, SigmaFinite ν ∧ ∀ t ∈ Ioo (0 : ℝ) 1, μ t ≪ ν := by
  classical
  rintro ⟨ν, hν, hdom⟩
  let _ := hν
  let R (t : ℝ) := if t ∈ Ioo (0 : ℝ) 1 then S t else ∅
  have hR (t : ℝ) : MeasurableSet (R t) := by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simpa only [R, if_pos ht] using hS t ht
    · simpa only [R, if_neg ht] using (MeasurableSet.empty : MeasurableSet (∅ : Set X))
  have hd : Pairwise (fun a b => Disjoint (R a) (R b)) := by
    intro a b hab
    by_cases ha : a ∈ Ioo (0 : ℝ) 1
    · by_cases hb : b ∈ Ioo (0 : ℝ) 1
      · simpa only [R, if_pos ha, if_pos hb] using hdis ha hb hab
      · simp only [R, if_neg hb]
        simp
    · simp only [R, if_neg ha, empty_disjoint]
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) hR hd
  have hsub : Ioo (0 : ℝ) 1 ⊆ {t | 0 < ν (R t)} := by
    intro t ht
    let _ := hμ t ht
    have htone := (prob_compl_eq_zero_iff (hS t ht)).mp (hconc t ht)
    have hsne : ν (S t) ≠ 0 := by
      intro hzero
      exact one_ne_zero (htone.symm.trans (hdom t ht hzero))
    simpa only [Set.mem_ofPred_eq, R, if_pos ht] using (pos_iff_ne_zero.2 hsne)
  have hz := (hc.mono hsub).measure_zero volume
  simp [Real.volume_Ioo] at hz

theorem no_continuous_densities {X : Type*} [MeasurableSpace X]
    (μ : ℝ → Measure X) (S : ℝ → Set X)
    (hμ : ∀ t ∈ Ioo (0 : ℝ) 1, IsProbabilityMeasure (μ t))
    (hS : ∀ t ∈ Ioo (0 : ℝ) 1, MeasurableSet (S t))
    (hdis : (Ioo (0 : ℝ) 1).PairwiseDisjoint S)
    (hconc : ∀ t ∈ Ioo (0 : ℝ) 1, μ t (S t)ᶜ = 0) :
    ¬ ∃ (ν : Measure X) (p : ℝ → X → ℝ≥0∞),
      (∀ t ∈ Ioo (0 : ℝ) 1, Measurable (p t) ∧ μ t = ν.withDensity (p t)) ∧
      ∀ᵐ x ∂ν, ContinuousOn (fun t => p t x) (Ioo (0 : ℝ) 1) := by
  rintro ⟨ν, p, hdens, hcont⟩
  have hvanish (q : ℚ) :
      ∀ᵐ x ∂ν, (q : ℝ) ∈ Ioo (0 : ℝ) 1 → x ∉ S q → p q x = 0 := by
    by_cases hq : (q : ℝ) ∈ Ioo (0 : ℝ) 1
    · have hz := hconc q hq
      rw [(hdens q hq).2, withDensity_apply _ (hS q hq).compl] at hz
      have he := (lintegral_eq_zero_iff (hdens q hq).1).mp hz
      have hp : ∀ᵐ x ∂ν, x ∈ (S q)ᶜ → p q x = 0 :=
        (ae_restrict_iff' (hS q hq).compl).mp he
      exact hp.mono (fun _ hx _ hxs => hx hxs)
    · exact ae_of_all _ (fun _ hx => (hq hx).elim)
  have hzero : ∀ᵐ x ∂ν, ∀ t ∈ Ioo (0 : ℝ) 1, p t x = 0 := by
    filter_upwards [ae_all_iff.mpr hvanish, hcont] with x hx hc t ht
    by_contra hp
    let U := Ioo (0 : ℝ) 1 ∩ (fun s => p s x) ⁻¹' Ioi 0
    have hu : IsOpen U := hc.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    have htU : t ∈ U := ⟨ht, pos_iff_ne_zero.2 hp⟩
    obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp hu t htU
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self t he)
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (lt_add_of_pos_right t he)
    have hqU : (q : ℝ) ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have hrU : (r : ℝ) ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith)
    have hqx : x ∈ S q := by
      by_contra hn
      exact (ne_of_gt hqU.2) (hx q hqU.1 hn)
    have hrx : x ∈ S r := by
      by_contra hn
      exact (ne_of_gt hrU.2) (hx r hrU.1 hn)
    exact Set.disjoint_left.mp (hdis hqU.1 hrU.1 (hq₂.trans hr₁).ne) hqx hrx
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
  let _ := hμ _ hhalf
  have hz : ν.withDensity (p (1 / 2)) = 0 :=
    (withDensity_eq_zero_iff (hdens _ hhalf).1.aemeasurable).mpr
      (hzero.mono (fun _ hx => hx _ hhalf))
  have hnone : μ (1 / 2) = 0 := (hdens _ hhalf).2.trans hz
  have hone : μ (1 / 2) univ = 1 := measure_univ
  rw [hnone] at hone
  simp at hone

end OMA.S_mo_447820

namespace OMA.S_mo_447820

open Complex MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexOrder

private lemma slot (i : Fin 3) : Measurable (fun X : State => 6 * X.val i 0) :=
  measurable_const.mul ((measurable_pi_apply 0).comp
    ((measurable_pi_apply i).comp measurable_subtype_coe))

private lemma transform (R : ℝ → ℝ → State)
    (hc : ∀ t, Continuous (R t))
    (ha : ∀ t w, 6 * (R t w).val 1 0 = exp (I * t))
    (hb : ∀ t w, 6 * (R t w).val 2 0 = exp (I * w))
    (k l : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    fourier R k l t = exp (((k:ℂ) * I - (l:ℂ)^2 / 2) * t) := by
  have hm : Measurable (fun X : State => (6 * X.val 1 0)^k * (6 * X.val 2 0)^l) :=
    ((slot 1).pow_const k).mul ((slot 2).pow_const l)
  unfold fourier law
  rw [integral_map (hc t).measurable.aemeasurable hm.aestronglyMeasurable]
  simp only [ha, hb, ← exp_int_mul]
  have hfun : ∀ w : ℝ, (l:ℂ) * (I * w) = ((l:ℝ):ℂ) * w * I := by
    intro w
    push_cast
    ring
  simp_rw [hfun]
  rw [integral_const_mul, ← charFun_apply_real, charFun_gaussianReal, Real.coe_toNNReal _ ht,
    ← exp_add]
  congr 1
  push_cast
  ring

private lemma forward (R : ℝ → ℝ → State)
    (hc : ∀ t, Continuous (R t))
    (ha : ∀ t w, 6 * (R t w).val 1 0 = exp (I * t))
    (hb : ∀ t w, 6 * (R t w).val 2 0 = exp (I * w))
    (k l : ℤ) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fourier R k l)
      (((k:ℂ) * I - (l:ℂ)^2 / 2) * fourier R k l t) t := by
  let z := (k:ℂ) * I - (l:ℂ)^2 / 2
  have h := ((hasDerivAt_id' t).ofReal_comp.const_mul z).cexp
  rw [transform R hc ha hb k l t ht.le, mul_comm]
  simp only [ofReal_one, mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  exact transform R hc ha hb k l s hs.le

private def level (t : ℝ) : Set State := {X | 6 * X.val 1 0 = exp (I * t)}

private lemma level_meas (t : ℝ) : MeasurableSet (level t) :=
  (slot 1) (measurableSet_singleton (exp (I * t)))

private lemma level_disj : (Ioo (0:ℝ) 1).PairwiseDisjoint level := by
  intro t ht s hs hts
  refine disjoint_left.mpr ?_
  intro X hx hy
  have he : exp (I * t) = exp (I * s) := (Eq.symm hx).trans hy
  have hπ := Real.pi_gt_three
  obtain ⟨ht0,ht1⟩ := ht
  obtain ⟨hs0,hs1⟩ := hs
  have hh := exp_inj_of_neg_pi_lt_of_le_pi
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith) he
  exact hts (by simpa using congrArg Complex.im hh)

private lemma law_prob (R : ℝ → ℝ → State) (hc : ∀ t, Continuous (R t))
    (t : ℝ) : IsProbabilityMeasure (law R t) :=
  Measure.isProbabilityMeasure_map (hc t).measurable.aemeasurable

private lemma law_level (R : ℝ → ℝ → State) (hc : ∀ t, Continuous (R t))
    (ha : ∀ t w, 6 * (R t w).val 1 0 = exp (I * t)) (t : ℝ) :
    law R t (level t)ᶜ = 0 := by
  unfold law
  rw [Measure.map_apply (hc t).measurable (level_meas t).compl]
  have he : R t ⁻¹' (level t)ᶜ = ∅ := by
    ext w
    simp [level, ha]
  rw [he, measure_empty]

private lemma rough_ref (R : ℝ → ℝ → State) (hc : ∀ t, Continuous (R t))
    (ha : ∀ t w, 6 * (R t w).val 1 0 = exp (I * t)) :
    ∃ (ν : Measure State) (p : ℝ → State → ℝ≥0∞),
      ∀ t ∈ Ioo (0:ℝ) 1, Measurable (p t) ∧ law R t = ν.withDensity (p t) := by
  let μ : Ioo (0:ℝ) 1 → Measure State := fun t => law R t
  refine ⟨Measure.sum μ, fun t => (level t).indicator 1, ?_⟩
  intro t ht
  refine ⟨measurable_const.indicator (level_meas t), ?_⟩
  rw [withDensity_indicator (level_meas t), withDensity_one]
  ext A hA
  rw [Measure.restrict_apply hA, Measure.sum_apply μ (hA.inter (level_meas t))]
  rw [tsum_eq_single (⟨t,ht⟩ : Ioo (0:ℝ) 1)]
  · change law R t A = law R t (A ∩ level t)
    rw [← Measure.restrict_apply hA, Measure.restrict_eq_self_of_ae_mem
      (show ∀ᵐ X ∂law R t, X ∈ level t from ae_iff.mpr (law_level R hc ha t))]
  · intro s hs
    have hd : Disjoint (level s) (level t) :=
      level_disj s.property ht (fun h => hs (Subtype.ext h))
    refine measure_mono_null ?_ (law_level R hc ha s)
    exact fun X hX hsX => disjoint_left.mp hd hsX hX.2

end OMA.S_mo_447820

open OMA.S_mo_447820 Complex MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_447820.main := by
  let R : ℝ → ℝ → State := fun t w =>
    ⟨fun i j => rho t w i j, (rho_posDef t w).posSemidef, rho_trace t w⟩
  have hc : ∀ t, Continuous (R t) := fun t => (rho_continuous t).subtype_mk _
  have ha : ∀ t w, 6 * (R t w).val 1 0 = exp (I * t) := rho_time
  have hb : ∀ t w, 6 * (R t w).val 2 0 = exp (I * w) := rho_noise
  have h₀ : law R 0 = Measure.dirac (R 0 0) := by
    rw [law, Real.toNNReal_zero, gaussianReal_zero_var, Measure.map_dirac' (hc 0).measurable]
  have hp : ∀ t ∈ Ioo (0:ℝ) 1, IsProbabilityMeasure (law R t) := fun t _ => law_prob R hc t
  have hs : ∀ t ∈ Ioo (0:ℝ) 1, MeasurableSet (level t) := fun t _ => level_meas t
  have hcon : ∀ t ∈ Ioo (0:ℝ) 1, law R t (level t)ᶜ = 0 := fun t _ => law_level R hc ha t
  exact ⟨hamiltonian_hermitian, rho_smooth_entry 2,
    fun t w => ⟨rho_posDef t w, rho_trace t w, diffusion_ne_zero t w⟩,
    fun t w i j => ⟨rho_dt t w i j, rho_dw t w i j, rho_dww t w i j, rho_ito t w i j⟩,
    R, fun _ _ => rfl, hc, h₀, law_prob R hc, transform R hc ha hb, forward R hc ha hb,
    no_sigmaFinite_domination (law R) level hp hs level_disj hcon,
    no_continuous_densities (law R) level hp hs level_disj hcon,
    rough_ref R hc ha⟩
