import OMAReductions.R_arxiv_2504_03562_R3
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Distribution.Sobolev

/-!
# Proof of `arxiv-2504.03562.R3.H1`: weak-* compactness of the bounded graph image

For `s ≥ 0`, `besselPotential (E n) ℂ (-s)` multiplies Fourier transforms by
`x ↦ (1 + ‖x‖ ^ 2) ^ (-s / 2)`, which is bounded in norm by `1`, so Plancherel gives
`‖g J‖₂ ≤ ‖h J‖₂` whenever `besselPotential s (g J) = h J`. Placing the Riesz
functionals of `(h, g, du, au)` in a product of closed balls in `WeakDual ℂ (AmbientL2 n)`
and `WeakDual ℂ (Lp ℂ 2 (volume.restrict Ω))`, Banach–Alaoglu (`WeakDual.isCompact_closedBall`)
gives compactness. The `L²`-sum energy bounds, the Bessel potential identity, the degree
vanishing constraints, `dbarGraph`, and `adjointGraph` are all closed conditions in the
weak-* product topology, and the evaluation map `L t = pairing Ω du t.2.1 + pairing Ω au t.2.2`
is continuous. Hence its image is compact.
-/

open Set MeasureTheory FourierTransform TemperedDistribution
open scoped ContDiff SchwartzMap ComplexConjugate InnerProductSpace ENNReal

namespace OMA.P_arxiv_2504_03562_R3_H1

open OMA.S_arxiv_2504_03562

private noncomputable abbrev L2Amb (n : ℕ) := Lp ℂ 2 (volume : Measure (E n))
private noncomputable abbrev L2Dom (n : ℕ) (Ω : Set (E n)) :=
  Lp ℂ 2 ((volume : Measure (E n)).restrict Ω)

/-- Complex conjugation preserves `MemLp 2`. -/
private lemma memLp_conj {n : ℕ} {μ : Measure (E n)} {f : E n → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun z => conj (f z)) 2 μ := by
  refine ⟨Complex.conjCLE.continuous.comp_aestronglyMeasurable hf.1, ?_⟩
  have hnorm : eLpNorm (fun z => conj (f z)) 2 μ = eLpNorm f 2 μ :=
    eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun z => by simp)
  rw [hnorm]
  exact hf.2

/-- Complex conjugation on Schwartz functions `𝓢(E n, ℂ)`. -/
private noncomputable def conjSchwartz {n : ℕ} (φ : 𝓢(E n, ℂ)) : 𝓢(E n, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE.toContinuousLinearMap) φ

@[simp]
private lemma conjSchwartz_apply {n : ℕ} (φ : 𝓢(E n, ℂ)) (x : E n) :
    conjSchwartz φ x = conj (φ x) := rfl

/-- Bessel potential test function for a Schwartz function `φ`. -/
private noncomputable def besselTest {n : ℕ} (s : ℝ) (φ : 𝓢(E n, ℂ)) : 𝓢(E n, ℂ) :=
  𝓕 (SchwartzMap.smulLeftCLM ℂ
    (fun x : E n => (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) (𝓕⁻ φ))

/-- Pairing in `L²(μ)` written using `toDual`. -/
private lemma toDual_lp_apply {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℂ 2 μ) :
    (InnerProductSpace.toDual ℂ (Lp ℂ 2 μ) u) v = ∫ z, v z * conj (u z) ∂μ := by
  rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [RCLike.inner_apply]

/-- Helper: `pairing Ω u v = ∑ J, conj (toDual (u_Lp J) (v_Lp J))`. -/
private lemma pairing_eq_sum_conj_toDual {n : ℕ} {Ω : Set (E n)}
    (u v : Form n) (hu : ∀ J, MemLp (u J) 2 (volume.restrict Ω))
    (hv : ∀ J, MemLp (v J) 2 (volume.restrict Ω)) :
    pairing Ω u v =
      ∑ J : Finset (Fin n),
        conj ((InnerProductSpace.toDual ℂ (L2Dom n Ω) ((hu J).toLp (u J))) ((hv J).toLp (v J))) := by
  unfold pairing
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [toDual_lp_apply, ← integral_conj]
  refine integral_congr_ae (((hu J).coeFn_toLp.and (hv J).coeFn_toLp).mono fun z ⟨huz, hvz⟩ => ?_)
  dsimp only
  rw [huz, hvz]
  simp [map_mul, mul_comm]

/-- Helper: `(pairing Ω u u).re = ∑ J, ‖u_Lp J‖ ^ 2`. -/
private lemma pairing_self_re {n : ℕ} {Ω : Set (E n)}
    (u : Form n) (hu : ∀ J, MemLp (u J) 2 (volume.restrict Ω)) :
    (pairing Ω u u).re = ∑ J : Finset (Fin n), ‖(hu J).toLp (u J)‖ ^ 2 := by
  rw [pairing_eq_sum_conj_toDual u u hu hu, Complex.re_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [InnerProductSpace.toDual_apply_apply, Complex.conj_re]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) ((hu J).toLp (u J))

/-- Evaluation of an `L²` tempered distribution via `toDual`. -/
private lemma lp_toTD_eq_conj_toDual {n : ℕ} (f : L2Amb n) (ψ : 𝓢(E n, ℂ)) :
    (f : 𝓢'(E n, ℂ)) ψ =
      conj ((InnerProductSpace.toDual ℂ (L2Amb n) f) ((conjSchwartz ψ).toLp 2 volume)) := by
  rw [Lp.toTemperedDistribution_apply, toDual_lp_apply, ← integral_conj]
  refine integral_congr_ae (((conjSchwartz ψ).coeFn_toLp 2 volume).mono fun x hx => ?_)
  dsimp only
  rw [hx, conjSchwartz_apply]
  simp [smul_eq_mul, mul_comm, map_mul]

/-- Injectivity of `Lp.toTemperedDistribution` on `L²(E n, ℂ)`. -/
private lemma lp_eq_of_toTemperedDistribution_eq {n : ℕ} {u v : L2Amb n}
    (h : (u : 𝓢'(E n, ℂ)) = (v : 𝓢'(E n, ℂ))) : u = v := by
  have hzero : ∀ φ : 𝓢(E n, ℂ), ⟪φ.toLp 2 volume, u - v⟫_ℂ = 0 := by
    intro φ
    have hφ := congr_arg (fun T : 𝓢'(E n, ℂ) => T (conjSchwartz φ)) h
    rw [lp_toTD_eq_conj_toDual u, lp_toTD_eq_conj_toDual v] at hφ
    have hφ' : (InnerProductSpace.toDual ℂ (L2Amb n) u) ((conjSchwartz (conjSchwartz φ)).toLp 2 volume) =
        (InnerProductSpace.toDual ℂ (L2Amb n) v) ((conjSchwartz (conjSchwartz φ)).toLp 2 volume) :=
      (starRingEnd ℂ).injective hφ
    have hcc : conjSchwartz (conjSchwartz φ) = φ := by ext x; simp
    rw [hcc, InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply] at hφ'
    rw [inner_sub_right]
    have hsub : ⟪u, φ.toLp 2 volume⟫_ℂ = ⟪v, φ.toLp 2 volume⟫_ℂ := hφ'
    have hsub' : ⟪φ.toLp 2 volume, u⟫_ℂ = ⟪φ.toLp 2 volume, v⟫_ℂ := by
      have := congr_arg conj hsub
      simpa [inner_conj_symm] using this
    exact sub_eq_zero.mpr hsub'
  have hcont : IsClosed {w : L2Amb n | ⟪w, u - v⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub_all : ∀ w : L2Amb n, ⟪w, u - v⟫_ℂ = 0 := fun w =>
    DenseRange.induction_on (p := fun w => ⟪w, u - v⟫_ℂ = 0)
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) w hcont hzero
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hsub_all (u - v)))

/-- Characterization of `besselPotential s (g : 𝓢') = (h : 𝓢')` via weak-* testing. -/
private lemma besselPotential_eq_iff_toDual {n : ℕ} (s : ℝ) (g h : L2Amb n) :
    besselPotential (E n) ℂ s (g : 𝓢'(E n, ℂ)) = (h : 𝓢'(E n, ℂ)) ↔
      ∀ φ : 𝓢(E n, ℂ),
        (InnerProductSpace.toDual ℂ (L2Amb n) h) ((conjSchwartz φ).toLp 2 volume) =
        (InnerProductSpace.toDual ℂ (L2Amb n) g) ((conjSchwartz (besselTest s φ)).toLp 2 volume) := by
  constructor
  · intro heq φ
    have hφ := congr_arg (fun T : 𝓢'(E n, ℂ) => T φ) heq
    rw [besselPotential, fourierMultiplierCLM_apply_apply] at hφ
    change (g : 𝓢'(E n, ℂ)) (besselTest s φ) = (h : 𝓢'(E n, ℂ)) φ at hφ
    rw [lp_toTD_eq_conj_toDual g, lp_toTD_eq_conj_toDual h] at hφ
    exact (starRingEnd ℂ).injective hφ.symm
  · intro hall
    ext φ
    rw [besselPotential, fourierMultiplierCLM_apply_apply]
    change (g : 𝓢'(E n, ℂ)) (besselTest s φ) = (h : 𝓢'(E n, ℂ)) φ
    rw [lp_toTD_eq_conj_toDual g, lp_toTD_eq_conj_toDual h]
    exact congr_arg conj (hall φ).symm

/-- For `s ≥ 0`, `besselPotential s (g : 𝓢') = (h : 𝓢')` implies `‖g‖₂ ≤ ‖h‖₂`. -/
private lemma norm_le_of_besselPotential_eq {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (g h : L2Amb n)
    (heq : besselPotential (E n) ℂ s (g : 𝓢'(E n, ℂ)) = (h : 𝓢'(E n, ℂ))) :
    ‖g‖ ≤ ‖h‖ := by
  have hneg : besselPotential (E n) ℂ (-s) (h : 𝓢'(E n, ℂ)) = (g : 𝓢'(E n, ℂ)) :=
    (besselPotential_neg_apply_eq_iff s (h : 𝓢'(E n, ℂ)) (g : 𝓢'(E n, ℂ))).mpr heq
  let m : E n → ℂ := fun x => (((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)
  have hm_tg : m.HasTemperateGrowth := by fun_prop
  have hm_bound : ∀ x : E n, ‖m x‖ ≤ 1 := by
    intro x
    change ‖(((1 + ‖x‖ ^ 2) ^ (-s / 2) : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖]) (by linarith)
  have hm_mem : MemLp m ⊤ (volume : Measure (E n)) :=
    memLp_top_of_bound hm_tg.1.continuous.aestronglyMeasurable 1
      (Filter.Eventually.of_forall hm_bound)
  have hf_eq : smulLeftCLM ℂ m ((𝓕 h : L2Amb n) : 𝓢'(E n, ℂ)) = ((𝓕 g : L2Amb n) : 𝓢'(E n, ℂ)) := by
    have := congr_arg (fun T : 𝓢'(E n, ℂ) => 𝓕 T) hneg
    rw [fourier_besselPotential_eq_smulLeftCLM_fourier_apply,
      Lp.fourier_toTemperedDistribution_eq h, Lp.fourier_toTemperedDistribution_eq g] at this
    exact this
  have hsmul_dist : ((hm_mem.toLp m • 𝓕 h : L2Amb n) : 𝓢'(E n, ℂ)) = ((𝓕 g : L2Amb n) : 𝓢'(E n, ℂ)) := by
    rw [MeasureTheory.Lp.toTemperedDistribution_smul_eq (p := ⊤) (q := 2) (r := 2) hm_tg hm_mem (𝓕 h)]
    exact hf_eq
  have hlp_eq : hm_mem.toLp m • 𝓕 h = 𝓕 g := lp_eq_of_toTemperedDistribution_eq hsmul_dist
  have hnorm_smul : ‖hm_mem.toLp m • 𝓕 h‖ ≤ ‖𝓕 h‖ := by
    have hpt : ∀ᵐ x ∂(volume : Measure (E n)),
        ‖(hm_mem.toLp m • 𝓕 h) x‖ ≤ ‖(𝓕 h) x‖ := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (hm_mem.toLp m) (𝓕 h), hm_mem.coeFn_toLp]
        with x hx1 hx2
      rw [hx1]
      change ‖(hm_mem.toLp m) x • (𝓕 h) x‖ ≤ ‖(𝓕 h) x‖
      rw [hx2, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hm_bound x)
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top (𝓕 h)).ne (eLpNorm_mono_ae hpt)
  calc ‖g‖ = ‖𝓕 g‖ := (Lp.norm_fourier_eq g).symm
    _ = ‖hm_mem.toLp m • 𝓕 h‖ := by rw [hlp_eq]
    _ ≤ ‖𝓕 h‖ := hnorm_smul
    _ = ‖h‖ := Lp.norm_fourier_eq h

/-- Extension by zero from `L²(Ω)` to `L²(E n)`. -/
private noncomputable def extendZero {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (v : L2Dom n Ω) : L2Amb n :=
  have hmem : MemLp (Ω.indicator (v : E n → ℂ)) 2 (volume : Measure (E n)) :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr (Lp.memLp v)
  hmem.toLp (Ω.indicator (v : E n → ℂ))

private lemma toDual_extendZero {n : ℕ} {Ω : Set (E n)} (hΩ : IsOpen Ω)
    (g : L2Amb n) (v : L2Dom n Ω) :
    (InnerProductSpace.toDual ℂ (L2Amb n) g) (extendZero hΩ v) =
      ∫ z in Ω, v z * conj (g z) := by
  rw [toDual_lp_apply, ← integral_indicator hΩ.measurableSet]
  have hmem : MemLp (Ω.indicator (v : E n → ℂ)) 2 (volume : Measure (E n)) :=
    (memLp_indicator_iff_restrict hΩ.measurableSet).mpr (Lp.memLp v)
  refine integral_congr_ae (hmem.coeFn_toLp.mono fun z hz => ?_)
  dsimp only
  change (hmem.toLp (Ω.indicator (v : E n → ℂ))) z * conj (g z) = _
  rw [hz]
  by_cases h : z ∈ Ω <;> simp [h]

/-- Smooth compactly supported functions have `MemLp 2` on `volume.restrict Ω`. -/
private lemma memLp_of_contDiff_compact {n : ℕ} {Ω : Set (E n)} {φ : E n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    MemLp φ 2 ((volume : Measure (E n)).restrict Ω) := by
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  exact (hsupp.memLp_of_bound hφ.continuous.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)).restrict Ω

/-- `dbarCoeff j φ` has `MemLp 2` on `volume.restrict Ω` when `φ` is `C^∞` with compact support. -/
private lemma memLp_dbarCoeff {n : ℕ} {Ω : Set (E n)} (j : Fin n) {φ : E n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    MemLp (dbarCoeff j φ) 2 ((volume : Measure (E n)).restrict Ω) := by
  have hfd_cont : Continuous (fun z => fderiv ℝ φ z) := hφ.continuous_fderiv (by simp)
  have hcont : Continuous (dbarCoeff j φ) := by
    unfold dbarCoeff
    fun_prop
  have hsupp_d : HasCompactSupport (dbarCoeff j φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hsupp.isCompact ?_
    intro z hz
    by_contra hnot
    apply hz
    have hev : φ =ᶠ[nhds z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hf0 : fderiv ℝ φ z = 0 := by rw [hev.fderiv_eq]; simp
    simp [dbarCoeff, hf0]
  obtain ⟨C, hC⟩ := hsupp_d.exists_bound_of_continuous hcont
  exact (hsupp_d.memLp_of_bound hcont.aestronglyMeasurable C
    (Filter.Eventually.of_forall hC)).restrict Ω

/-- Closedness of the `L²`-sum energy bound in a product of `WeakDual` spaces. -/
private lemma sum_norm_sq_le_iff_weak {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : ι → WeakDual ℂ H) {C : ℝ} (hC : 0 ≤ C) :
    ∑ J : ι, ‖(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (L J))‖ ^ 2 ≤ C ↔
      ∀ x : ι → H,
        (∑ J : ι, (L J (x J)).re) ≤ Real.sqrt C * Real.sqrt (∑ J : ι, ‖x J‖ ^ 2) := by
  set u : ι → H := fun J => (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (L J))
  have hL : ∀ J (y : H), L J y = ⟪u J, y⟫_ℂ := fun J y => by
    change WeakDual.toStrongDual (L J) y = _
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ) (E := H), LinearIsometryEquiv.apply_symm_apply]
  constructor
  · intro hsum x
    have h1 : ∑ J : ι, (L J (x J)).re ≤ ∑ J : ι, ‖u J‖ * ‖x J‖ :=
      Finset.sum_le_sum fun J _ => by
        rw [hL]
        exact (Complex.re_le_norm _).trans (norm_inner_le_norm (u J) (x J))
    have hcs : (∑ J : ι, ‖u J‖ * ‖x J‖) ^ 2 ≤
        (∑ J : ι, ‖u J‖ ^ 2) * (∑ J : ι, ‖x J‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun J => ‖u J‖) (fun J => ‖x J‖)
    have hnn1 : 0 ≤ ∑ J : ι, ‖u J‖ * ‖x J‖ :=
      Finset.sum_nonneg fun J _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hnn2 : 0 ≤ Real.sqrt C * Real.sqrt (∑ J : ι, ‖x J‖ ^ 2) := by positivity
    have h2 : ∑ J : ι, ‖u J‖ * ‖x J‖ ≤ Real.sqrt C * Real.sqrt (∑ J : ι, ‖x J‖ ^ 2) := by
      have hsq : (∑ J : ι, ‖u J‖ * ‖x J‖) ^ 2 ≤
          (Real.sqrt C * Real.sqrt (∑ J : ι, ‖x J‖ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hC, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hcs.trans (mul_le_mul_of_nonneg_right hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      nlinarith
    exact h1.trans h2
  · intro hall
    have hx := hall u
    have hself : ∑ J : ι, (L J (u J)).re = ∑ J : ι, ‖u J‖ ^ 2 :=
      Finset.sum_congr rfl fun J _ => by
        rw [hL]
        exact inner_self_eq_norm_sq (𝕜 := ℂ) (u J)
    rw [hself] at hx
    set S := ∑ J : ι, ‖u J‖ ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : Real.sqrt S * Real.sqrt S ≤ Real.sqrt C * Real.sqrt S := by
      simpa [Real.mul_self_sqrt hS] using hx
    by_cases h0 : Real.sqrt S = 0
    · have : S = 0 := by nlinarith [Real.sq_sqrt hS]
      linarith
    · have hpos : 0 < Real.sqrt S := lt_of_le_of_ne (Real.sqrt_nonneg S) (Ne.symm h0)
      have hle : Real.sqrt S ≤ Real.sqrt C := le_of_mul_le_mul_right this hpos
      exact (Real.sqrt_le_sqrt_iff hC).mp hle

private lemma isClosed_sum_norm_sq_le {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℝ} (hC : 0 ≤ C) :
    IsClosed {L : ι → WeakDual ℂ H |
      ∑ J : ι, ‖(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (L J))‖ ^ 2 ≤ C} := by
  have heq : {L : ι → WeakDual ℂ H |
      ∑ J : ι, ‖(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (L J))‖ ^ 2 ≤ C} =
      ⋂ x : ι → H, {L : ι → WeakDual ℂ H |
        (∑ J : ι, (L J (x J)).re) ≤ Real.sqrt C * Real.sqrt (∑ J : ι, ‖x J‖ ^ 2)} := by
    ext L
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact sum_norm_sq_le_iff_weak L hC
  rw [heq]
  refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
  exact continuous_finsetSum Finset.univ fun J _ =>
    Complex.continuous_re.comp ((WeakDual.eval_continuous (x J)).comp (continuous_apply J))

/-- Pairwise energy bound closedness for `(du, au)`. -/
private lemma isClosed_pair_sum_norm_sq_le {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℝ} (hC : 0 ≤ C) :
    IsClosed {p : (ι → WeakDual ℂ H) × (ι → WeakDual ℂ H) |
      ∑ J : ι, ‖(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (p.1 J))‖ ^ 2 +
      ∑ J : ι, ‖(InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual (p.2 J))‖ ^ 2 ≤ C} := by
  let f : (ι → WeakDual ℂ H) × (ι → WeakDual ℂ H) → (ι ⊕ ι → WeakDual ℂ H) :=
    fun p => Sum.elim p.1 p.2
  have hf : Continuous f := by
    refine continuous_pi fun s => ?_
    cases s with
    | inl J => exact (continuous_apply J).comp continuous_fst
    | inr J => exact (continuous_apply J).comp continuous_snd
  have hpre := (isClosed_sum_norm_sq_le (ι := ι ⊕ ι) (H := H) hC).preimage hf
  convert hpre using 1
  ext p
  simp [f, Fintype.sum_sum_type]

/-- Convenience helper to build `WeakDual` from a Hilbert vector. -/
private noncomputable def rieszW {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : H) : WeakDual ℂ H :=
  StrongDual.toWeakDual (InnerProductSpace.toDual ℂ H u)

private noncomputable def rieszW_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : WeakDual ℂ H) : H :=
  (InnerProductSpace.toDual ℂ H).symm (WeakDual.toStrongDual L)

@[simp]
private lemma rieszW_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u v : H) : rieszW u v = ⟪u, v⟫_ℂ := by
  simp [rieszW, InnerProductSpace.toDual_apply_apply]

@[simp]
private lemma rieszW_symm_rieszW {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : H) : rieszW_symm (rieszW u) = u := by
  simp [rieszW, rieszW_symm]

@[simp]
private lemma rieszW_rieszW_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L : WeakDual ℂ H) : rieszW (rieszW_symm L) = L := by
  simp [rieszW, rieszW_symm]

/-- Helper: `IsClosed` for a single continuous equality in `WeakDual` product. -/
private lemma isClosed_forall_eq {X : Type*} [TopologicalSpace X] {α : Sort*}
    {f g : α → X → ℂ} (hf : ∀ a, Continuous (f a)) (hg : ∀ a, Continuous (g a)) :
    IsClosed {x : X | ∀ a, f a x = g a x} := by
  have heq : {x : X | ∀ a, f a x = g a x} = ⋂ a, {x : X | f a x = g a x} := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun a => isClosed_eq (hf a) (hg a)

end OMA.P_arxiv_2504_03562_R3_H1

open OMA.P_arxiv_2504_03562_R3_H1 OMA.S_arxiv_2504_03562 in
theorem OMA.solution : OMA.R_arxiv_2504_03562_R3.H1 := by
  classical
  intro n Ω hΩ _ q _ _ s hs R M hR hM
  let H_amb := L2Amb n
  let H_dom := L2Dom n Ω
  let ι := Finset (Fin n)
  let T := {t : Form n × Form n × Form n //
    dbarGraph Ω q t.1 t.2.1 ∧ adjointGraph Ω q t.1 t.2.2}
  let Ambient :=
    (ι → WeakDual ℂ H_amb) × (ι → WeakDual ℂ H_amb) ×
    (ι → WeakDual ℂ H_dom) × (ι → WeakDual ℂ H_dom)
  have h_ballA : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H_amb) R) :=
    WeakDual.isCompact_closedBall 0 R
  have h_ballD : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℂ H_dom) (Real.sqrt M)) :=
    WeakDual.isCompact_closedBall 0 (Real.sqrt M)
  let Box : Set Ambient :=
    (Set.univ.pi fun _ => WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R) ×ˢ
    (Set.univ.pi fun _ => WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 R) ×ˢ
    (Set.univ.pi fun _ => WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (Real.sqrt M)) ×ˢ
    (Set.univ.pi fun _ => WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (Real.sqrt M))
  have hBox_cpt : IsCompact Box :=
    (isCompact_univ_pi fun _ => h_ballA).prod
      ((isCompact_univ_pi fun _ => h_ballA).prod
        ((isCompact_univ_pi fun _ => h_ballD).prod
          (isCompact_univ_pi fun _ => h_ballD)))
  have hBox_cl : IsClosed Box :=
    (isClosed_set_pi fun _ _ => WeakDual.isClosed_closedBall 0 R).prod
      ((isClosed_set_pi fun _ _ => WeakDual.isClosed_closedBall 0 R).prod
        ((isClosed_set_pi fun _ _ => WeakDual.isClosed_closedBall 0 (Real.sqrt M)).prod
          (isClosed_set_pi fun _ _ => WeakDual.isClosed_closedBall 0 (Real.sqrt M))))
  have hcH : ∀ J : ι, Continuous (fun p : Ambient => p.1 J) :=
    fun J => (continuous_apply J).comp continuous_fst
  have hcG : ∀ J : ι, Continuous (fun p : Ambient => p.2.1 J) :=
    fun J => (continuous_apply J).comp (continuous_fst.comp continuous_snd)
  have hcDu : ∀ J : ι, Continuous (fun p : Ambient => p.2.2.1 J) :=
    fun J => (continuous_apply J).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hcAu : ∀ J : ι, Continuous (fun p : Ambient => p.2.2.2 J) :=
    fun J => (continuous_apply J).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  let S1 : Set Ambient := {p | ∑ J : ι, ‖rieszW_symm (p.1 J)‖ ^ 2 ≤ R ^ 2}
  let S2 : Set Ambient :=
    {p | ∑ J : ι, ‖rieszW_symm (p.2.2.1 J)‖ ^ 2 + ∑ J : ι, ‖rieszW_symm (p.2.2.2 J)‖ ^ 2 ≤ M}
  let S3 : Set Ambient :=
    {p | ∀ t : ι × 𝓢(E n, ℂ),
      p.1 t.1 ((conjSchwartz t.2).toLp 2 volume) =
      p.2.1 t.1 ((conjSchwartz (besselTest s t.2)).toLp 2 volume)}
  let S4 : Set Ambient :=
    {p | ∀ t : {J : ι // J.card ≠ q} × H_dom, p.2.1 t.1.1 (extendZero hΩ t.2) = 0}
  let S5 : Set Ambient :=
    {p | ∀ t : {J : ι // J.card ≠ q + 1} × H_dom, p.2.2.1 t.1.1 t.2 = 0}
  let S6 : Set Ambient :=
    {p | ∀ t : {J : ι // J.card ≠ q - 1} × H_dom, p.2.2.2 t.1.1 t.2 = 0}
  let S7 : Set Ambient :=
    {p | ∀ t : {J : ι // J.card = q + 1} ×
        {φ : E n → ℂ // ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω},
      let hφ := memLp_of_contDiff_compact (Ω := Ω) t.2.2.1 t.2.2.2.1
      let hψ := fun j => memLp_dbarCoeff (Ω := Ω) j t.2.2.1 t.2.2.2.1
      conj (p.2.2.1 t.1.1 ((memLp_conj hφ).toLp (fun z => conj (t.2.1 z)))) =
        -(∑ j ∈ t.1.1, ((-1 : ℂ) ^ (t.1.1.filter (fun k => k < j)).card) *
          conj (p.2.1 (t.1.1.erase j)
            (extendZero hΩ ((memLp_conj (hψ j)).toLp (fun z => conj (dbarCoeff j t.2.1 z))))))}
  let S8 : Set Ambient :=
    {p | ∀ t : {vw : Form n × Form n // dbarGraph Ω (q - 1) vw.1 vw.2},
      (∑ J : ι, p.2.1 J (extendZero hΩ ((t.2.2.1.1 J).toLp (t.1.2 J)))) =
        ∑ J : ι, p.2.2.2 J ((t.2.1.1 J).toLp (t.1.1 J))}
  let K : Set Ambient := Box ∩ (S1 ∩ (S2 ∩ (S3 ∩ (S4 ∩ (S5 ∩ (S6 ∩ (S7 ∩ S8)))))))
  have hS1 : IsClosed S1 :=
    (isClosed_sum_norm_sq_le (ι := ι) (H := H_amb) (sq_nonneg R)).preimage continuous_fst
  have hS2 : IsClosed S2 :=
    (isClosed_pair_sum_norm_sq_le (ι := ι) (H := H_dom) hM.le).preimage
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
       (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hS3 : IsClosed S3 :=
    isClosed_forall_eq
      (fun t => (WeakDual.eval_continuous _).comp (hcH t.1))
      (fun t => (WeakDual.eval_continuous _).comp (hcG t.1))
  have hS4 : IsClosed S4 :=
    isClosed_forall_eq
      (fun t => (WeakDual.eval_continuous _).comp (hcG t.1.1))
      (fun _ => continuous_const)
  have hS5 : IsClosed S5 :=
    isClosed_forall_eq
      (fun t => (WeakDual.eval_continuous _).comp (hcDu t.1.1))
      (fun _ => continuous_const)
  have hS6 : IsClosed S6 :=
    isClosed_forall_eq
      (fun t => (WeakDual.eval_continuous _).comp (hcAu t.1.1))
      (fun _ => continuous_const)
  have hS7 : IsClosed S7 :=
    isClosed_forall_eq
      (fun t => Complex.continuous_conj.comp ((WeakDual.eval_continuous _).comp (hcDu t.1.1)))
      (fun t => Continuous.neg (continuous_finsetSum t.1.1 fun j _ => continuous_const.mul
        (Complex.continuous_conj.comp ((WeakDual.eval_continuous _).comp (hcG (t.1.1.erase j))))))
  have hS8 : IsClosed S8 :=
    isClosed_forall_eq
      (fun t => continuous_finsetSum Finset.univ fun J _ =>
        (WeakDual.eval_continuous _).comp (hcG J))
      (fun t => continuous_finsetSum Finset.univ fun J _ =>
        (WeakDual.eval_continuous _).comp (hcAu J))
  have hK_cl : IsClosed K :=
    hBox_cl.inter (hS1.inter (hS2.inter (hS3.inter (hS4.inter (hS5.inter (hS6.inter (hS7.inter hS8)))))))
  have hK_cpt : IsCompact K := hBox_cpt.of_isClosed_subset hK_cl Set.inter_subset_left
  let Φ : Ambient → (T → ℂ) := fun p t =>
    (∑ J : ι, conj (p.2.2.1 J ((t.2.1.2.1.1 J).toLp (t.1.2.1 J)))) +
    (∑ J : ι, conj (p.2.2.2 J ((t.2.2.2.1.1 J).toLp (t.1.2.2 J))))
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun t =>
      (continuous_finsetSum Finset.univ fun J _ =>
        Complex.continuous_conj.comp ((WeakDual.eval_continuous _).comp (hcDu J))).add
      (continuous_finsetSum Finset.univ fun J _ =>
        Complex.continuous_conj.comp ((WeakDual.eval_continuous _).comp (hcAu J)))
  suffices heq_set : {L : T → ℂ |
      ∃ u du au : Form n, dbarGraph Ω q u du ∧ adjointGraph Ω q u au ∧
        sobolevBound Ω s u R ∧ (pairing Ω du du + pairing Ω au au).re ≤ M ∧
        ∀ t, L t = pairing Ω du t.val.2.1 + pairing Ω au t.val.2.2} = Φ '' K by
    rw [heq_set]
    exact hK_cpt.image hΦ_cont
  ext L
  constructor
  · rintro ⟨u, du, au, hdu, hau, ⟨g, h, hgh, hsumH⟩, hsumE, hL⟩
    have hdu_m : ∀ J, MemLp (du J) 2 (volume.restrict Ω) := hdu.2.1.1
    have hau_m : ∀ J, MemLp (au J) 2 (volume.restrict Ω) := hau.2.1.1
    let duL : ι → H_dom := fun J => (hdu_m J).toLp (du J)
    let auL : ι → H_dom := fun J => (hau_m J).toLp (au J)
    let p : Ambient := (fun J => rieszW (h J), fun J => rieszW (g J),
                        fun J => rieszW (duL J), fun J => rieszW (auL J))
    have hnorm_g : ∀ J, ‖g J‖ ≤ ‖h J‖ := fun J =>
      norm_le_of_besselPotential_eq hs (g J) (h J) (hgh J).2
    have hsumE' : ∑ J : ι, ‖duL J‖ ^ 2 + ∑ J : ι, ‖auL J‖ ^ 2 ≤ M := by
      rw [Complex.add_re, pairing_self_re du hdu_m, pairing_self_re au hau_m] at hsumE
      exact hsumE
    refine ⟨p, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro J _
          simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
          change ‖InnerProductSpace.toDual ℂ H_amb (h J)‖ ≤ R
          rw [LinearIsometryEquiv.norm_map]
          have hle : ‖h J‖ ^ 2 ≤ R ^ 2 :=
            (Finset.single_le_sum (f := fun K => ‖h K‖ ^ 2)
              (fun K _ => sq_nonneg ‖h K‖) (Finset.mem_univ J)).trans hsumH
          nlinarith [norm_nonneg (h J)]
        · intro J _
          simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
          change ‖InnerProductSpace.toDual ℂ H_amb (g J)‖ ≤ R
          rw [LinearIsometryEquiv.norm_map]
          have hle : ‖h J‖ ^ 2 ≤ R ^ 2 :=
            (Finset.single_le_sum (f := fun K => ‖h K‖ ^ 2)
              (fun K _ => sq_nonneg ‖h K‖) (Finset.mem_univ J)).trans hsumH
          have : ‖h J‖ ≤ R := by nlinarith [norm_nonneg (h J)]
          exact (hnorm_g J).trans this
        · intro J _
          simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
          change ‖InnerProductSpace.toDual ℂ H_dom (duL J)‖ ≤ Real.sqrt M
          rw [LinearIsometryEquiv.norm_map]
          have hle : ‖duL J‖ ^ 2 ≤ M :=
            (Finset.single_le_sum (f := fun K => ‖duL K‖ ^ 2)
              (fun K _ => sq_nonneg ‖duL K‖) (Finset.mem_univ J)).trans
              (le_trans (le_add_of_nonneg_right
                (Finset.sum_nonneg fun K _ => sq_nonneg ‖auL K‖)) hsumE')
          exact Real.le_sqrt_of_sq_le hle
        · intro J _
          simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
          change ‖InnerProductSpace.toDual ℂ H_dom (auL J)‖ ≤ Real.sqrt M
          rw [LinearIsometryEquiv.norm_map]
          have hle : ‖auL J‖ ^ 2 ≤ M :=
            (Finset.single_le_sum (f := fun K => ‖auL K‖ ^ 2)
              (fun K _ => sq_nonneg ‖auL K‖) (Finset.mem_univ J)).trans
              (le_trans (le_add_of_nonneg_left
                (Finset.sum_nonneg fun K _ => sq_nonneg ‖duL K‖)) hsumE')
          exact Real.le_sqrt_of_sq_le hle
      · show ∑ J : ι, ‖rieszW_symm (rieszW (h J))‖ ^ 2 ≤ R ^ 2
        simp_rw [rieszW_symm_rieszW]; exact hsumH
      · show ∑ J : ι, ‖rieszW_symm (rieszW (duL J))‖ ^ 2 +
            ∑ J : ι, ‖rieszW_symm (rieszW (auL J))‖ ^ 2 ≤ M
        simp_rw [rieszW_symm_rieszW]; exact hsumE'
      · intro ⟨J, φ⟩
        exact (besselPotential_eq_iff_toDual s (g J) (h J)).mp (hgh J).2 φ
      · intro ⟨⟨J, hJ⟩, v⟩
        change (InnerProductSpace.toDual ℂ H_amb (g J)) (extendZero hΩ v) = 0
        rw [toDual_extendZero hΩ]
        refine (integral_congr_ae (((hgh J).1.and (hdu.1.2 J hJ)).mono fun z ⟨h1, h2⟩ => ?_)).trans
          (integral_zero (E n) ℂ)
        rw [h1, h2]; simp
      · intro ⟨⟨J, hJ⟩, v⟩
        change (InnerProductSpace.toDual ℂ H_dom (duL J)) v = 0
        rw [toDual_lp_apply]
        refine (integral_congr_ae (((hdu_m J).coeFn_toLp.and (hdu.2.1.2 J hJ)).mono fun z ⟨h1, h2⟩ => ?_)).trans
          (integral_zero (E n) ℂ)
        rw [h1, h2]; simp
      · intro ⟨⟨J, hJ⟩, v⟩
        change (InnerProductSpace.toDual ℂ H_dom (auL J)) v = 0
        rw [toDual_lp_apply]
        refine (integral_congr_ae (((hau_m J).coeFn_toLp.and (hau.2.1.2 J hJ)).mono fun z ⟨h1, h2⟩ => ?_)).trans
          (integral_zero (E n) ℂ)
        rw [h1, h2]; simp
      · intro ⟨⟨J, hJ⟩, ⟨φ, hφc, hφs, hφsub⟩⟩
        have hφm := memLp_of_contDiff_compact (Ω := Ω) hφc hφs
        have hψm := fun j => memLp_dbarCoeff (Ω := Ω) j hφc hφs
        have hlhs : conj (p.2.2.1 J ((memLp_conj hφm).toLp (fun z => conj (φ z)))) =
            ∫ z in Ω, du J z * φ z := by
          change conj ((InnerProductSpace.toDual ℂ H_dom (duL J)) _) = _
          rw [toDual_lp_apply, ← integral_conj]
          refine integral_congr_ae
            (((hdu_m J).coeFn_toLp.and (memLp_conj hφm).coeFn_toLp).mono fun z ⟨h1, h2⟩ => ?_)
          dsimp only; rw [h1, h2]; simp [map_mul, mul_comm]
        change conj (p.2.2.1 J ((memLp_conj hφm).toLp (fun z => conj (φ z)))) = _
        rw [hlhs, hdu.2.2 J hJ φ hφc hφs hφsub]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        change ∫ z in Ω, u (J.erase j) z * dbarCoeff j φ z =
          conj ((InnerProductSpace.toDual ℂ H_amb (g (J.erase j))) (extendZero hΩ _))
        rw [toDual_extendZero hΩ, ← integral_conj]
        refine integral_congr_ae
          (((hgh (J.erase j)).1.and (memLp_conj (hψm j)).coeFn_toLp).mono fun z ⟨h1, h2⟩ => ?_)
        dsimp only; rw [h1, h2]; simp [map_mul, mul_comm]
      · intro ⟨⟨v, w⟩, hvw⟩
        have hvm := hvw.1.1
        have hwm := hvw.2.1.1
        have hlhs : ∑ J : ι, p.2.1 J (extendZero hΩ ((hwm J).toLp (w J))) = pairing Ω w u := by
          unfold pairing
          refine Finset.sum_congr rfl fun J _ => ?_
          change (InnerProductSpace.toDual ℂ H_amb (g J)) (extendZero hΩ _) = _
          rw [toDual_extendZero hΩ]
          refine integral_congr_ae (((hgh J).1.and (hwm J).coeFn_toLp).mono fun z ⟨h1, h2⟩ => ?_)
          dsimp only; rw [h1, h2]
        have hrhs : ∑ J : ι, p.2.2.2 J ((hvm J).toLp (v J)) = pairing Ω v au := by
          unfold pairing
          refine Finset.sum_congr rfl fun J _ => ?_
          change (InnerProductSpace.toDual ℂ H_dom (auL J)) ((hvm J).toLp (v J)) = _
          rw [toDual_lp_apply]
          refine integral_congr_ae (((hau_m J).coeFn_toLp.and (hvm J).coeFn_toLp).mono fun z ⟨h1, h2⟩ => ?_)
          dsimp only; rw [h1, h2]
        rw [hlhs, hrhs]
        exact hau.2.2 v w hvw
    · funext t
      rw [hL t, pairing_eq_sum_conj_toDual du t.1.2.1 hdu_m t.2.1.2.1.1,
          pairing_eq_sum_conj_toDual au t.1.2.2 hau_m t.2.2.2.1.1]
      rfl
  · rintro ⟨p, ⟨_, hh_sum, he_sum, hbessel, hg0, hdu0, hau0, hdbar, hadj⟩, rfl⟩
    let h : ι → H_amb := fun J => rieszW_symm (p.1 J)
    let g : ι → H_amb := fun J => rieszW_symm (p.2.1 J)
    let duL : ι → H_dom := fun J => rieszW_symm (p.2.2.1 J)
    let auL : ι → H_dom := fun J => rieszW_symm (p.2.2.2 J)
    let u : Form n := fun J => (g J : E n → ℂ)
    let du : Form n := fun J => (duL J : E n → ℂ)
    let au : Form n := fun J => (auL J : E n → ℂ)
    have hdu_m : ∀ J, MemLp (du J) 2 (volume.restrict Ω) := fun J => Lp.memLp (duL J)
    have hau_m : ∀ J, MemLp (au J) 2 (volume.restrict Ω) := fun J => Lp.memLp (auL J)
    have hu_m : ∀ J, MemLp (u J) 2 (volume.restrict Ω) := fun J => (Lp.memLp (g J)).restrict Ω
    have hpH : ∀ J, p.1 J = rieszW (h J) := fun J => (rieszW_rieszW_symm (p.1 J)).symm
    have hpG : ∀ J, p.2.1 J = rieszW (g J) := fun J => (rieszW_rieszW_symm (p.2.1 J)).symm
    have hpDu : ∀ J, p.2.2.1 J = rieszW (duL J) := fun J => (rieszW_rieszW_symm (p.2.2.1 J)).symm
    have hpAu : ∀ J, p.2.2.2 J = rieszW (auL J) := fun J => (rieszW_rieszW_symm (p.2.2.2 J)).symm
    have hsq_u : squareIntegrableForm Ω q u := by
      refine ⟨hu_m, fun J hJ => ?_⟩
      let w : H_dom := (hu_m J).toLp (u J)
      have h0 := hg0 ⟨⟨J, hJ⟩, w⟩
      rw [hpG J] at h0
      change (InnerProductSpace.toDual ℂ H_amb (g J)) (extendZero hΩ w) = 0 at h0
      rw [toDual_extendZero hΩ] at h0
      have hself : ⟪w, w⟫_ℂ = 0 := by
        rw [L2.inner_def]
        refine (integral_congr_ae ((hu_m J).coeFn_toLp.mono fun z hz => ?_)).trans h0
        rw [RCLike.inner_apply, hz]
      have hw0 : w = 0 := inner_self_eq_zero.mp hself
      have hae : (w : E n → ℂ) =ᵐ[volume.restrict Ω] (0 : E n → ℂ) := by
        rw [hw0]; exact Lp.coeFn_zero _ _ _
      exact (hu_m J).coeFn_toLp.symm.trans hae
    have hsq_du : squareIntegrableForm Ω (q + 1) du := by
      refine ⟨hdu_m, fun J hJ => ?_⟩
      have h0 := hdu0 ⟨⟨J, hJ⟩, duL J⟩
      rw [hpDu J, rieszW_apply] at h0
      have hduL0 : duL J = 0 := inner_self_eq_zero.mp h0
      show (duL J : E n → ℂ) =ᵐ[volume.restrict Ω] 0
      rw [hduL0]; exact Lp.coeFn_zero _ _ _
    have hsq_au : squareIntegrableForm Ω (q - 1) au := by
      refine ⟨hau_m, fun J hJ => ?_⟩
      have h0 := hau0 ⟨⟨J, hJ⟩, auL J⟩
      rw [hpAu J, rieszW_apply] at h0
      have hauL0 : auL J = 0 := inner_self_eq_zero.mp h0
      show (auL J : E n → ℂ) =ᵐ[volume.restrict Ω] 0
      rw [hauL0]; exact Lp.coeFn_zero _ _ _
    have hdu_eq : ∀ J, (hdu_m J).toLp (du J) = duL J := fun J => Lp.ext (hdu_m J).coeFn_toLp
    have hau_eq : ∀ J, (hau_m J).toLp (au J) = auL J := fun J => Lp.ext (hau_m J).coeFn_toLp
    refine ⟨u, du, au, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨hsq_u, hsq_du, fun J hJ φ hφc hφs hφsub => ?_⟩
      have hφm := memLp_of_contDiff_compact (Ω := Ω) hφc hφs
      have hψm := fun j => memLp_dbarCoeff (Ω := Ω) j hφc hφs
      have hstep := hdbar ⟨⟨J, hJ⟩, ⟨φ, hφc, hφs, hφsub⟩⟩
      change conj (p.2.2.1 J ((memLp_conj hφm).toLp (fun z => conj (φ z)))) = _ at hstep
      rw [hpDu J] at hstep
      have hlhs : conj (rieszW (duL J) ((memLp_conj hφm).toLp (fun z => conj (φ z)))) =
          ∫ z in Ω, du J z * φ z := by
        change conj ((InnerProductSpace.toDual ℂ H_dom (duL J)) _) = _
        rw [toDual_lp_apply, ← integral_conj]
        refine integral_congr_ae ((memLp_conj hφm).coeFn_toLp.mono fun z hz => ?_)
        dsimp only; rw [hz]; simp [map_mul, mul_comm, du]
      rw [hlhs] at hstep
      rw [hstep]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      rw [hpG (J.erase j)]
      change conj ((InnerProductSpace.toDual ℂ H_amb (g (J.erase j))) (extendZero hΩ _)) = _
      rw [toDual_extendZero hΩ, ← integral_conj]
      refine integral_congr_ae ((memLp_conj (hψm j)).coeFn_toLp.mono fun z hz => ?_)
      dsimp only; rw [hz]; simp [map_mul, mul_comm, u]
    · refine ⟨hsq_u, hsq_au, fun v w hvw => ?_⟩
      have hvm := hvw.1.1
      have hwm := hvw.2.1.1
      have hstep := hadj ⟨⟨v, w⟩, hvw⟩
      have hlhs : ∑ J : ι, p.2.1 J (extendZero hΩ ((hwm J).toLp (w J))) = pairing Ω w u := by
        unfold pairing
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [hpG J]
        change (InnerProductSpace.toDual ℂ H_amb (g J)) (extendZero hΩ _) = _
        rw [toDual_extendZero hΩ]
        refine integral_congr_ae ((hwm J).coeFn_toLp.mono fun z hz => ?_)
        dsimp only; rw [hz]
      have hrhs : ∑ J : ι, p.2.2.2 J ((hvm J).toLp (v J)) = pairing Ω v au := by
        unfold pairing
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [hpAu J]
        change (InnerProductSpace.toDual ℂ H_dom (auL J)) ((hvm J).toLp (v J)) = _
        rw [toDual_lp_apply]
        refine integral_congr_ae ((hvm J).coeFn_toLp.mono fun z hz => ?_)
        dsimp only; rw [hz]
      rw [hlhs, hrhs] at hstep
      exact hstep
    · refine ⟨g, h, fun J => ⟨Filter.EventuallyEq.rfl, ?_⟩, hh_sum⟩
      rw [besselPotential_eq_iff_toDual s (g J) (h J)]
      intro φ
      have := hbessel ⟨J, φ⟩
      rw [hpH J, hpG J] at this
      exact this
    · rw [Complex.add_re, pairing_self_re du hdu_m, pairing_self_re au hau_m]
      have hhe : ∑ J : ι, ‖duL J‖ ^ 2 + ∑ J : ι, ‖auL J‖ ^ 2 ≤ M := he_sum
      simpa only [hdu_eq, hau_eq] using hhe
    · intro t
      rw [pairing_eq_sum_conj_toDual du t.1.2.1 hdu_m t.2.1.2.1.1,
          pairing_eq_sum_conj_toDual au t.1.2.2 hau_m t.2.2.2.1.1]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun J _ => congrArg conj ?_
        have h1 := congrArg (fun (q : WeakDual ℂ H_dom) => q ((t.2.1.2.1.1 J).toLp (t.1.2.1 J))) (hpDu J).symm
        exact ((congrArg (fun x => (InnerProductSpace.toDual ℂ H_dom x)
          ((t.2.1.2.1.1 J).toLp (t.1.2.1 J))) (hdu_eq J)).trans h1).symm
      · refine Finset.sum_congr rfl fun J _ => congrArg conj ?_
        have h1 := congrArg (fun (q : WeakDual ℂ H_dom) => q ((t.2.2.2.1.1 J).toLp (t.1.2.2 J))) (hpAu J).symm
        exact ((congrArg (fun x => (InnerProductSpace.toDual ℂ H_dom x)
          ((t.2.2.2.1.1 J).toLp (t.1.2.2 J))) (hau_eq J)).trans h1).symm
