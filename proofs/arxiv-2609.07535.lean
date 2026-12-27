import OMAStatements.S_arxiv_2609_07535

/-!
# Reflection symmetry of real-line dispersion-managed optimizers

Source https://arxiv.org/abs/2609.07535, Conjecture 1.5.
Credit @ywb10150011

We move the origin of time to the midpoint of the dispersion interval.
The normalized Gaussian at width 1131/340 gives the trial value C.
For a finite coherent superposition f, rotate the two copies in f ⊗ f
by 45 degrees. Write p(f) for the squared norm of its relative vacuum
coefficient. The main global inequality proved below is

  J(f) ≤ C ((391/500) ‖f‖⁴ + (6/25) p(f)).

A positive correction obtained by integrating a squared displacement
correlation against a nonnegative Gaussian times a polynomial makes the
estimate possible on equal factors. The coefficients of the correction
and of a rational Gram factor are supplied explicitly. All arithmetic
checks are proved by reduction in the Lean kernel.

The coherent overlap attains a maximum. Moving it to zero kills the
linear coefficient. A separate bound on p then localizes the Gaussian
mass. If an odd component remained, scaling it up to one seventh of the
even mass would contradict the global inequality by quartic expansion.

The argument for general L² data uses density, continuous extension
of the vacuum projection, and lower semicontinuity of the spacetime
integral. No regularity hypothesis on an optimizer is used.
-/

open MeasureTheory Filter Topology OMA.S_arxiv_2609_07535
open scoped ENNReal ComplexConjugate FourierTransform InnerProductSpace
noncomputable section
namespace DMS

/-! ## Free evolution and its symmetries -/

abbrev F := Lp.fourierTransformₗᵢ ℝ ℂ

lemma phase_norm (s : ℝ) : ‖phase s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma flow_F (t : ℝ) (f : Data) :
    ∀ᵐ ξ : ℝ, F (evolve t f) ξ =
      phase (-4 * Real.pi ^ 2 * t * ξ ^ 2) * F f ξ := by
  unfold evolve
  dsimp only
  rw [show F = Lp.fourierTransformₗᵢ ℝ ℂ from rfl,
    LinearIsometryEquiv.apply_symm_apply]
  exact MemLp.coeFn_toLp _

lemma flow_norm (t : ℝ) (f : Data) : ‖evolve t f‖ = ‖f‖ := by
  rw [← F.norm_map (evolve t f), ← F.norm_map f, Lp.norm_def, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  filter_upwards [flow_F t f] with ξ h
  rw [h, norm_mul, phase_norm, one_mul]

lemma flow_zero (f : Data) : evolve 0 f = f := by
  apply F.injective
  apply Lp.ext
  filter_upwards [flow_F 0 f] with ξ h
  simpa only [mul_zero, zero_mul, phase_zero, one_mul] using h

lemma flow_add (s t : ℝ) (f : Data) : evolve (s+t) f = evolve s (evolve t f) := by
  apply F.injective
  apply Lp.ext
  filter_upwards [flow_F (s+t) f, flow_F s (evolve t f), flow_F t f] with ξ h h' h''
  rw [h, h', h'', mul_add, add_mul, phase_add, mul_assoc]

lemma flow_linear (t : ℝ) (f g : Data) : evolve t (f+g) = evolve t f + evolve t g := by
  apply F.injective
  rw [map_add]
  apply Lp.ext
  filter_upwards [flow_F t (f+g), flow_F t f, flow_F t g,
    Lp.coeFn_add (F f) (F g), Lp.coeFn_add (F (evolve t f)) (F (evolve t g))] with ξ h a b c d
  rw [h, map_add, c, d]
  simp only [Pi.add_apply, a, b, mul_add]

lemma flow_smul (t : ℝ) (z : ℂ) (f : Data) : evolve t (z • f) = z • evolve t f := by
  apply F.injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [flow_F t (z • f), flow_F t f, Lp.coeFn_smul z (F f),
    Lp.coeFn_smul z (F (evolve t f))] with ξ h a c d
  rw [h, map_smul, c, d]
  simp only [Pi.smul_apply, smul_eq_mul, a, mul_left_comm]

def flip : Data →ₗᵢ[ℂ] Data :=
  Lp.compMeasurePreservingₗᵢ ℂ Neg.neg (Measure.measurePreserving_neg volume)

lemma flip_ae (u : Data) : ∀ᵐ x : ℝ, flip u x = u (-x) :=
  Lp.coeFn_compMeasurePreserving u (Measure.measurePreserving_neg volume)

lemma flip_sq (u : Data) : flip (flip u) = u := by
  apply Lp.ext
  filter_upwards [flip_ae (flip u), (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
    (flip_ae u)] with x h j
  simpa using h.trans j

lemma inverse_flip (u : Data) : F.symm u = flip (F u) := by
  have h : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM (by simp)
  refine congrFun (h.equalizer (g := F.symm) (h := fun x => flip (F x))
    F.symm.continuous (flip.continuous.comp F.continuous) ?_) u
  funext v
  change 𝓕⁻ (v.toLp 2 volume) = flip (𝓕 (v.toLp 2 volume))
  rw [SchwartzMap.toLp_fourierInv_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕⁻ v).coeFn_toLp 2 volume, flip_ae ((𝓕 v).toLp 2 volume),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
      ((𝓕 v).coeFn_toLp 2 volume)] with x hx hy hz
  change (((𝓕 v).toLp 2 volume : Data) (-x)) = (𝓕 v) (-x) at hz
  rw [hx, hy, hz,
    SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]

lemma fourier_flip (u : Data) : F (flip u) = flip (F u) := by
  have h (v : Data) : flip v = F (F v) := by
    have e := inverse_flip (F v)
    rw [LinearIsometryEquiv.symm_apply_apply] at e
    conv => lhs; rw [e, flip_sq]
  rw [h u, h (F u)]

lemma flow_flip (t : ℝ) (u : Data) : evolve t (flip u) = flip (evolve t u) := by
  apply F.injective
  rw [fourier_flip]
  apply Lp.ext
  filter_upwards [flow_F t (flip u), flip_ae (F u), flip_ae (F (evolve t u)),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae (flow_F t u)]
    with x a b c d
  rw [a, fourier_flip, b, c, d, neg_sq]

lemma flip_even {u : Data} (h : flip u = u) : EvenUpToTranslationAndModulation u := by
  refine ⟨0,0,?_⟩
  have h' := flip_ae u
  rw [h] at h'
  filter_upwards [h'] with x e
  simpa only [zero_add, zero_sub, mul_zero, zero_mul, phase_zero, one_mul] using e

def ev (u : Data) : Data := (2 : ℂ)⁻¹ • (u + flip u)
def od (u : Data) : Data := (2 : ℂ)⁻¹ • (u - flip u)

lemma ev_add_od (u : Data) : ev u + od u = u := by
  unfold ev od
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma ev_flip (u : Data) : flip (ev u) = ev u := by
  rw [ev, map_smul, map_add, flip_sq, add_comm]

lemma od_flip (u : Data) : flip (od u) = -od u := by
  rw [od, map_smul, map_sub, flip_sq, ← neg_sub, smul_neg]

lemma ev_od_mass (u : Data) : ‖ev u‖^2 + ‖od u‖^2 = ‖u‖^2 := by
  have h := parallelogram_law_with_norm ℂ u (flip u)
  rw [flip.norm_map] at h
  rw [ev, od, norm_smul, norm_smul, norm_inv, Complex.norm_ofNat]
  linarith

lemma od_zero {u : Data} (h : ‖od u‖ ^ 2 = 0) : flip u = u := by
  have h' : od u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  have e := ev_add_od u
  rw [h', add_zero] at e
  exact e ▸ ev_flip u

def slice (u : Data) : ℝ≥0∞ := ∫⁻ x : ℝ, ‖u x‖ₑ ^ 4

lemma slice_flip (u : Data) : slice (flip u) = slice u := by
  refine (lintegral_congr_ae ?_).trans
    (lintegral_neg_eq_self (μ := volume) (fun x : ℝ => ‖u x‖ₑ ^ 4))
  filter_upwards [flip_ae u] with x h
  rw [h]

lemma objective_flip (u : Data) : objective (flip u) = objective u := by
  apply lintegral_congr_ae
  refine Eventually.of_forall fun t => ?_
  change slice (evolve t (flip u)) = slice (evolve t u)
  rw [flow_flip, slice_flip]

lemma slice_smul (z : ℂ) (u : Data) : slice (z • u) = ‖z‖ₑ^4 * slice u := by
  refine (lintegral_congr_ae ?_).trans
    (lintegral_const_mul' (μ := volume) (‖z‖ₑ ^ 4)
      (fun x : ℝ => ‖u x‖ₑ ^ 4) (by finiteness))
  filter_upwards [Lp.coeFn_smul z u] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow]

lemma objective_smul (z : ℂ) (u : Data) :
    objective (z • u) = ‖z‖ₑ^4 * objective u := by
  refine (lintegral_congr_ae ?_).trans
    (lintegral_const_mul' (μ := volume.restrict (Set.Icc (0:ℝ) 1))
      (‖z‖ₑ^4) (fun t => slice (evolve t u)) (by finiteness))
  refine Eventually.of_forall fun t => ?_
  change slice (evolve t (z • u)) = ‖z‖ₑ^4 * slice (evolve t u)
  rw [flow_smul, slice_smul]

def shift (a : ℝ) : Data →ₗᵢ[ℂ] Data :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => a + x) (measurePreserving_add_left volume a)

lemma shift_ae (a : ℝ) (u : Data) : ∀ᵐ x : ℝ, shift a u x = u (a+x) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_left volume a)

def pw (a x : ℝ) := phase (2 * Real.pi * a * x)

lemma pw_lp (a : ℝ) (u : Data) : MemLp (fun x => pw a x * u x) 2 volume := by
  have h : Continuous (pw a) := by unfold pw phase; fun_prop
  exact (Lp.memLp u).congr_norm (h.aestronglyMeasurable.mul (Lp.memLp u).aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_mul, pw, phase_norm, one_mul])

def modF (a : ℝ) (u : Data) : Data := (pw_lp a u).toLp _

lemma modF_ae (a : ℝ) (u : Data) : ∀ᵐ x : ℝ, modF a u x = pw a x * u x :=
  (pw_lp a u).coeFn_toLp

lemma modF_norm (a : ℝ) (u : Data) : ‖modF a u‖ = ‖u‖ := by
  rw [modF, Lp.norm_toLp, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  exact Eventually.of_forall fun x => by rw [norm_mul, pw, phase_norm, one_mul]

lemma modF_cont (a : ℝ) : Continuous (modF a) := by
  suffices Isometry (modF a) from this.continuous
  apply Isometry.of_dist_eq
  intro u v
  have h : modF a u - modF a v = modF a (u - v) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (modF a u) (modF a v), modF_ae a u, modF_ae a v,
      modF_ae a (u-v), Lp.coeFn_sub u v] with x hx hu hv h' h''
    rw [hx, h', h'', Pi.sub_apply, Pi.sub_apply, hu, hv, mul_sub]
  rw [dist_eq_norm, h, modF_norm, dist_eq_norm]

lemma shift_schwartz (a : ℝ) (f : SchwartzMap ℝ ℂ) :
    ∃ g : SchwartzMap ℝ ℂ, ∀ x, g x = f (a+x) := by
  have t : Function.HasTemperateGrowth (fun x : ℝ => a + x) := by fun_prop
  have b : ∃ (k : ℕ) (C : ℝ), ∀ x : ℝ, ‖x‖ ≤ C * (1 + ‖a+x‖) ^ k := by
    refine ⟨1,1+‖a‖,fun x => ?_⟩
    have h := norm_sub_le (a+x) a
    rw [add_sub_cancel_left] at h
    rw [pow_one]
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg (a+x))]
  exact ⟨SchwartzMap.compCLM ℂ t b f, fun x => by rw [SchwartzMap.compCLM_apply]; rfl⟩

lemma schwartz_shift_F (a : ℝ) (f : SchwartzMap ℝ ℂ) :
    F (shift a (f.toLp 2 volume)) = modF a (F (f.toLp 2 volume)) := by
  obtain ⟨g,hg⟩ := shift_schwartz a f
  have se : shift a (f.toLp 2 volume) = g.toLp 2 volume := by
    apply Lp.ext
    filter_upwards [shift_ae a (f.toLp 2 volume),g.coeFn_toLp 2 volume,
      (measurePreserving_add_left volume a).quasiMeasurePreserving.ae_eq_comp
        (f.coeFn_toLp 2 volume)] with x h j k
    rw [h,j,hg]
    exact k
  rw [se]
  change 𝓕 (g.toLp 2 volume) = modF a (𝓕 (f.toLp 2 volume))
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(𝓕 g).coeFn_toLp 2 volume, modF_ae a ((𝓕 f).toLp 2 volume),
    (𝓕 f).coeFn_toLp 2 volume] with ξ h k j
  rw [h,k,j,SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,
    Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  rw [← integral_add_left_eq_self (μ := volume)
    (fun x => Complex.exp ((↑(-2*Real.pi*x*ξ : ℝ):ℂ)*Complex.I) • f x) a,
    ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [hg, smul_eq_mul]
  change phase (-2*Real.pi*x*ξ) * f (a+x) =
    phase (2*Real.pi*a*ξ) * (phase (-2*Real.pi*(a+x)*ξ) * f (a+x))
  rw [← mul_assoc, ← phase_add]
  congr 2
  ring

lemma shift_F (a : ℝ) (f : Data) : F (shift a f) = modF a (F f) := by
  have h : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM (by simp)
  refine congrFun (h.equalizer (g := fun x => F (shift a x)) (h := fun x => modF a (F x))
    (F.continuous.comp (shift a).continuous) ((modF_cont a).comp F.continuous) ?_) f
  funext v
  exact schwartz_shift_F a v

lemma mod_F (a : ℝ) (f : Data) : F (modF a f) = shift (-a) (F f) := by
  have h : F (F.symm f) = f := F.apply_symm_apply _
  calc
    F (modF a f) = F (F (shift a (F.symm f))) := by rw [shift_F,h]
    _ = flip (shift a (F.symm f)) := by
      have e := inverse_flip (F (shift a (F.symm f)))
      rw [LinearIsometryEquiv.symm_apply_apply] at e
      exact (congrArg flip e |>.trans (flip_sq _)).symm
    _ = _ := by
      rw [inverse_flip]
      apply Lp.ext
      have r := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
      have t := (measurePreserving_add_left (volume : Measure ℝ) a).quasiMeasurePreserving
      filter_upwards [flip_ae (shift a (flip (F f))), r.ae (shift_ae a (flip (F f))),
        r.ae (t.ae (flip_ae (F f))), shift_ae (-a) (F f)] with x hx hy hz hw
      rw [hx,hy,hz,hw]
      congr 1
      ring

def center (a b : ℝ) (f : Data) := modF (-b) (shift a f)

lemma center_norm (a b : ℝ) (f : Data) : ‖center a b f‖ = ‖f‖ := by
  rw [center, modF_norm, LinearIsometry.norm_map]

lemma center_ae (a b : ℝ) (f : Data) :
    ∀ᵐ x : ℝ, center a b f x = phase (2*Real.pi*(-b)*x) * f (a+x) := by
  filter_upwards [modF_ae (-b) (shift a f), shift_ae a f] with x h j
  rw [center, h, j, pw]

lemma center_F (a b : ℝ) (f : Data) :
    ∀ᵐ x : ℝ, F (center a b f) x = phase (2*Real.pi*a*(b+x)) * F f (b+x) := by
  rw [center, mod_F, neg_neg, shift_F]
  filter_upwards [shift_ae b (modF a (F f)),
    (measurePreserving_add_left volume b).quasiMeasurePreserving.ae (modF_ae a (F f))]
    with x h j
  rw [h, j, pw]

lemma flow_center (t a b : ℝ) (f : Data) :
    evolve t (center a b f) = phase (-4*Real.pi^2*t*b^2) •
      center (a + 4*Real.pi*t*b) b (evolve t f) := by
  apply F.injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [flow_F t (center a b f),center_F a b f,
    Lp.coeFn_smul (phase (-4*Real.pi^2*t*b^2)) (F (center (a + 4*Real.pi*t*b) b (evolve t f))),
    center_F (a + 4*Real.pi*t*b) b (evolve t f),
    (measurePreserving_add_left volume b).quasiMeasurePreserving.ae (flow_F t f)]
    with x h k j l m
  rw [h,k,j,Pi.smul_apply,smul_eq_mul,l,m]
  simp only [← mul_assoc, ← phase_add]
  congr 2
  ring

lemma phase_enorm (t : ℝ) : ‖phase t‖ₑ = 1 := by
  rw [← ofReal_norm, phase_norm, ENNReal.ofReal_one]

lemma slice_center (a b : ℝ) (u : Data) : slice (center a b u) = slice u := by
  refine (lintegral_congr_ae ?_).trans
    (lintegral_add_left_eq_self (μ := volume) (fun x : ℝ => ‖u x‖ₑ^4) a)
  filter_upwards [center_ae a b u] with x h
  rw [h, enorm_mul, phase_enorm, one_mul]

lemma objective_center (a b : ℝ) (u : Data) :
    objective (center a b u) = objective u := by
  apply lintegral_congr_ae
  refine Eventually.of_forall fun t => ?_
  change slice (evolve t (center a b u)) = slice (evolve t u)
  rw [flow_center, slice_smul, phase_enorm, one_pow, one_mul, slice_center]

lemma center_to_even (a b : ℝ) (u : Data) (h : flip (center a b u) = center a b u) :
    EvenUpToTranslationAndModulation u := by
  let r := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  have he := flip_ae (center a b u)
  rw [h] at he
  refine ⟨a, 2*Real.pi*b, ?_⟩
  filter_upwards [he, center_ae a b u, r.ae (center_ae a b u)] with x hx hy hz
  rw [hy,hz] at hx
  have g : phase (2*Real.pi*(-b)*x) ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ g
  rw [hx, ← mul_assoc, ← phase_add, ← sub_eq_add_neg]
  congr 2
  ring

lemma center_flow_even (t a b : ℝ) (u : Data)
    (h : flip (evolve t (center a b u)) = evolve t (center a b u)) :
    EvenUpToTranslationAndModulation u := by
  apply center_to_even a b
  rw [← flow_flip] at h
  apply_fun evolve (-t) at h
  rwa [← flow_add, ← flow_add, neg_add_cancel, flow_zero, flow_zero] at h

/-! ## Lower semicontinuity and comparison along the odd component -/

lemma slice_lsc : LowerSemicontinuous slice := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  apply IsSeqClosed.isClosed
  intro f u h hlim
  obtain ⟨n, -, hn⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  let g := fun i (x : ℝ) => ‖f (n i) x‖ₑ ^ 4
  have hm : ∀ i, AEMeasurable (g i) volume := fun i =>
    (Lp.aestronglyMeasurable (f (n i))).aemeasurable.enorm.pow_const _
  change slice u ≤ y
  calc
    _ = ∫⁻ x : ℝ, liminf (fun i => g i x) atTop := by
      apply lintegral_congr_ae
      filter_upwards [hn] with x hx
      exact (((ENNReal.continuous_pow 4).tendsto _).comp hx.enorm).liminf_eq.symm
    _ ≤ liminf (fun i => ∫⁻ x : ℝ, g i x) atTop := lintegral_liminf_le' hm
    _ ≤ y := liminf_le_of_frequently_le
      (Eventually.of_forall (fun i => show slice (f (n i)) ≤ y from h (n i))).frequently
lemma continuous_inner_flow (u v : Data) : Continuous fun t => ⟪evolve t u, v⟫_ℂ := by
  let g := fun t (ξ : ℝ) => ⟪phase (-4 * Real.pi ^ 2 * t * ξ ^ 2) * F u ξ, F v ξ⟫_ℂ
  have h (t : ℝ) : ⟪evolve t u, v⟫_ℂ = ∫ ξ : ℝ, g t ξ := by
    rw [← F.inner_map_map, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [flow_F t u] with ξ hξ
    rw [hξ]
  simp_rw [h]
  refine continuous_of_dominated (F := g) (bound := fun ξ => ‖⟪F u ξ, F v ξ⟫_ℂ‖)
    (fun t => ?_) (fun t => ?_) (L2.integrable_inner (𝕜 := ℂ) (F u) (F v)).norm ?_
  · apply (L2.integrable_inner (𝕜 := ℂ) (F (evolve t u)) (F v)).aestronglyMeasurable.congr
    filter_upwards [flow_F t u] with ξ hξ
    dsimp [g]
    rw [hξ]
  · exact Eventually.of_forall fun ξ => by
      simp only [g, RCLike.inner_apply, map_mul, norm_mul, RCLike.norm_conj, phase_norm, one_mul,
        le_refl]
  · exact Eventually.of_forall fun ξ => by unfold g phase; fun_prop

lemma norm_sq_cont {X : Type*} [TopologicalSpace X] {g : X → Data}
    (hg : Continuous (fun x => ‖g x‖^2))
    (hi : ∀ v : Data, Continuous fun x => ⟪g x, v⟫_ℂ) : Continuous g := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Continuous (fun y => ‖g y - g x‖^2) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ)]
    exact (hg.sub (continuous_const.mul (Complex.continuous_re.comp (hi (g x))))).add continuous_const
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have d := (h.sqrt.tendsto x)
  simpa only [Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), Real.sqrt_zero] using d

lemma flow_time (u : Data) : Continuous fun t => evolve t u :=
  norm_sq_cont (by simp only [flow_norm]; exact continuous_const) (continuous_inner_flow u)

lemma flow_cont (t : ℝ) : Continuous (evolve t) := by
  refine Isometry.continuous (isometry_iff_dist_eq.mpr fun u v => ?_)
  have h : evolve t (u - v) = evolve t u - evolve t v := by
    rw [eq_sub_iff_add_eq, ← flow_linear, sub_add_cancel]
  rw [dist_eq_norm, dist_eq_norm, ← h, flow_norm]

lemma slice_meas (u : Data) : Measurable (fun t => slice (evolve t u)) :=
  (slice_lsc.comp (flow_time u)).measurable

lemma objective_lsc : LowerSemicontinuous objective := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro u
  apply le_trans _ (lintegral_liminf_le (f := fun v t => slice (evolve t v))
    (u := 𝓝 u) (μ := volume.restrict (Set.Icc 0 1)) slice_meas)
  exact lintegral_mono fun t =>
    lowerSemicontinuous_iff_le_liminf.mp (slice_lsc.comp (flow_cont t)) u

lemma quartic_growth (x y : ℂ) (s : ℝ) (hs : 1 ≤ s) :
    ENNReal.ofReal (s^2) * (‖x+y‖ₑ^4 + ‖x-y‖ₑ^4) ≤
    ‖x+(s:ℂ)*y‖ₑ^4 + ‖x-(s:ℂ)*y‖ₑ^4 + ENNReal.ofReal (2*(s^2-1)) * ‖x‖ₑ^4 := by
  have h : 0 ≤ s^2-1 := by nlinarith
  simp (disch := positivity) only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add,
    ← ENNReal.ofReal_mul]
  apply ENNReal.ofReal_le_ofReal
  have hq : ∀ z : ℂ, ‖z‖^4 = (Complex.normSq z)^2 := fun z => by
    rw [Complex.normSq_eq_norm_sq]; ring
  have idn : ‖x+(s:ℂ)*y‖^4 + ‖x-(s:ℂ)*y‖^4 + 2*(s^2-1) * ‖x‖^4 =
      s^2*(‖x+y‖^4 + ‖x-y‖^4) + 2*s^2*(s^2-1) * ‖y‖^4 := by
    simp only [hq, Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [idn]
  exact le_add_of_nonneg_right (by positivity)

lemma integrate_growth {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c d e : X → ℝ≥0∞} {s : ℝ}
    (ha : AEMeasurable a μ) (hc : AEMeasurable c μ) (hd : AEMeasurable d μ)
    (h : ∀ᵐ x ∂μ, ENNReal.ofReal (s^2) * (a x + b x) ≤
      c x + d x + ENNReal.ofReal (2*(s^2-1)) * e x) :
    ENNReal.ofReal (s^2) * ((∫⁻ x, a x ∂μ) + ∫⁻ x, b x ∂μ) ≤
      (∫⁻ x, c x ∂μ) + (∫⁻ x, d x ∂μ) + ENNReal.ofReal (2*(s^2-1)) * ∫⁻ x, e x ∂μ := by
  rw [← lintegral_add_left' ha, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' hc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left' (f := fun x => c x + d x) (hc.add hd)]
  exact lintegral_mono_ae h

lemma slice_growth (u v : Data) (s : ℝ) (hs : 1 ≤ s) :
    ENNReal.ofReal (s^2) * (slice (u+v) + slice (u-v)) ≤
    slice (u+(s:ℂ) • v) + slice (u-(s:ℂ) • v) + ENNReal.ofReal (2*(s^2-1)) * slice u := by
  have m (w : Data) : AEMeasurable (fun x : ℝ => ‖w x‖ₑ^4) volume :=
    (Lp.aestronglyMeasurable w).aemeasurable.enorm.pow_const _
  apply integrate_growth (m _) (m _) (m _)
  filter_upwards [Lp.coeFn_add u v, Lp.coeFn_sub u v, Lp.coeFn_add u ((s:ℂ) • v),
    Lp.coeFn_sub u ((s:ℂ) • v), Lp.coeFn_smul (s:ℂ) v] with x a b c d e
  simp only [a, b, c, d, Pi.add_apply, Pi.sub_apply, e, Pi.smul_apply, smul_eq_mul]
  exact quartic_growth _ _ s hs
lemma flow_sub (t : ℝ) (u v : Data) :
    evolve t (u-v) = evolve t u - evolve t v := by
  rw [eq_sub_iff_add_eq, ← flow_linear, sub_add_cancel]

lemma objective_growth (u v : Data) (s : ℝ) (hs : 1 ≤ s) :
    ENNReal.ofReal (s^2) * (objective (u+v) + objective (u-v)) ≤
    objective (u+(s:ℂ) • v) + objective (u-(s:ℂ) • v) + ENNReal.ofReal (2*(s^2-1)) * objective u := by
  apply integrate_growth (slice_meas _ |>.aemeasurable) (slice_meas _ |>.aemeasurable)
    (slice_meas _ |>.aemeasurable)
  refine Eventually.of_forall fun t => ?_
  simp only [flow_sub, flow_linear, flow_smul]
  exact slice_growth _ _ s hs

def J (u : Data) : ℝ≥0∞ := objective (evolve (-(1/2)) u)

lemma J_lsc : LowerSemicontinuous J := objective_lsc.comp (flow_cont _)

lemma J_smul (z : ℂ) (u : Data) : J (z • u) = ‖z‖ₑ^4 * J u := by
  rw [J, J, flow_smul, objective_smul]

lemma J_flip (u : Data) : J (flip u) = J u := by
  rw [J, J, flow_flip, objective_flip]

def stretch (s : ℝ) (u : Data) : Data := ev u + (s:ℂ) • od u

lemma stretch_flip (s : ℝ) (u : Data) : flip (stretch s u) = ev u - (s:ℂ) • od u := by
  rw [stretch, map_add, ev_flip, map_smul, od_flip, smul_neg, sub_eq_add_neg]

lemma stretch_mass (s : ℝ) (u : Data) :
    ‖stretch s u‖^2 = ‖ev u‖^2 + s^2 * ‖od u‖^2 := by
  have h := parallelogram_law_with_norm ℂ (ev u) ((s:ℂ) • od u)
  rw [← stretch_flip, flip.norm_map, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at h
  change ‖stretch s u‖^2 + ‖stretch s u‖^2 = _ at h
  linarith

lemma J_stretch (s : ℝ) (hs : 1 ≤ s) (u : Data) :
    ENNReal.ofReal (s^2) * (J u + J u) ≤
    J (stretch s u) + J (stretch s u) + ENNReal.ofReal (2*(s^2-1)) * J (ev u) := by
  have h : ENNReal.ofReal (s^2) * (J (ev u + od u) + J (ev u - od u)) ≤
      J (stretch s u) + J (ev u - (s:ℂ) • od u) + ENNReal.ofReal (2*(s^2-1)) * J (ev u) := by
    simp only [stretch, J, flow_sub, flow_linear, flow_smul]
    exact objective_growth _ _ s hs
  have h' : flip (ev u + od u) = ev u - od u := by rw [map_add, ev_flip, od_flip, sub_eq_add_neg]
  rwa [← h', ← stretch_flip, J_flip, J_flip, ev_add_od] at h

def topAt (u : Data) : Prop := ‖u‖ = 1 ∧ ∀ v : Data, ‖v‖ = 1 → J v ≤ J u

lemma top_flow (u : Data) (hu : ‖u‖ = 1)
    (h : ∀ v : Data, ‖v‖ = 1 → objective v ≤ objective u) :
    topAt (evolve (1/2) u) := by
  refine ⟨(flow_norm _ _).trans hu, fun v hv => ?_⟩
  rw [J, J, ← flow_add, neg_add_cancel, flow_zero]
  exact h _ ((flow_norm _ _).trans hv)

lemma J_center (a b : ℝ) (u : Data) : J (center a b u) = J u := by
  rw [J, J, flow_center, objective_smul, phase_enorm, one_pow, one_mul, objective_center]

lemma top_center (a b : ℝ) {u : Data} (h : topAt u) : topAt (center a b u) :=
  ⟨(center_norm a b u).trans h.1, fun v hv => (h.2 v hv).trans_eq (J_center _ _ _).symm⟩

lemma J_top_bound {u : Data} (h : topAt u) (fin : J u ≠ ∞) (v : Data) :
    (J v).toReal ≤ ‖v‖^4 * (J u).toReal := by
  by_cases h0 : v = 0
  · have h1 : J (0 : Data) = 0 := by simpa using J_smul 0 u
    simp [h0, h1]
  have hp := norm_pos_iff.mpr h0
  have c : ‖(‖v‖ : ℂ)‖ = ‖v‖ := by simp
  have h1 := h.2 ((‖v‖:ℂ)⁻¹ • v)
    (by rw [norm_smul, norm_inv, c, inv_mul_cancel₀ hp.ne'])
  have h2 := ENNReal.toReal_mono fin h1
  rw [J_smul, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm, norm_inv, c,
    inv_pow, inv_mul_le_iff₀ (by positivity)] at h2
  exact h2

lemma J_stretch_lb {u : Data} (h : topAt u) (fin : ∀ v, J v ≠ ∞)
    (s : ℝ) (hs : 1 ≤ s) :
    (J u).toReal * ((‖ev u‖^2)^2 + 2*‖ev u‖^2*(s^2*‖od u‖^2)) ≤
      (J (stretch s u)).toReal := by
  have he := ev_od_mass u
  rw [h.1, one_pow] at he
  have hx : 0 ≤ s^2-1 := by nlinarith
  have b := J_top_bound h (fin u) (ev u)
  have g := ENNReal.toReal_mono (by have := fin (stretch s u); have := fin (ev u); finiteness)
    (J_stretch s hs u)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_add (fin _) (fin _),
    ENNReal.toReal_add (by have := fin (stretch s u); finiteness) (by have := fin (ev u); finiteness),
    ENNReal.toReal_add (fin _) (fin _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at g
  have aux : (‖ev u‖^2 + ‖od u‖^2)^2 * s^2 * (J u).toReal = s^2 * (J u).toReal := by
    rw [he, one_pow, one_mul]
  linarith only [g, aux, mul_le_mul_of_nonneg_left b hx,
    show 0 ≤ s^2 * ‖od u‖^4 * (J u).toReal by positivity]

lemma peak_bound {p P : ℝ} (hp : 1 ≤ 391/500 + 6/25*p)
    (hp' : p ≤ 2*P)
    (hp'' : p ≤ P^2 + P*(1-P) + 4/3*(1-P)^2) : 7/8 < P := by
  have h : 9/20 ≤ P := by linarith
  by_contra! g
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr g)]

lemma peak_stretch {E P p : ℝ} (he : 0 ≤ E) (h : 7/8*E ≤ P) (hp : P ≤ E)
    (h' : p ≤ P^2 + P*(E-P+E/7/2) + 4/3*(E-P+E/7)^2) :
    p ≤ (323/294)*E^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h),
    mul_nonneg he (sub_nonneg.mpr hp)]

lemma force_even (C : ℝ) (hC : 0 < C) (p : Data → ℝ)
    (upper : ∀ v : Data, J v ≤ ENNReal.ofReal (C*(391/500*‖v‖^4 + 6/25*p v)))
    (lower : ∀ u : Data, topAt u → C ≤ (J u).toReal)
    (pos : ∀ v : Data, 0 ≤ p v)
    {u : Data} (h : topAt u) (P : ℝ) (hP : P ≤ ‖ev u‖^2) (hpeak : p u ≤ 2*P)
    (hlocal : ∀ s : ℝ, p (stretch s u) ≤ P^2 + P*(‖ev u‖^2-P+s^2*‖od u‖^2/2)
      + 4/3*(‖ev u‖^2-P+s^2*‖od u‖^2)^2) : flip u = u := by
  have ub (v : Data) : (J v).toReal ≤ C*(391/500*‖v‖^4 + 6/25*p v) := by
    have := pos v
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ C*(391/500*‖v‖^4 + 6/25*p v) by positivity)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top (upper v)
  have hw := (lower u h).trans (ub u)
  rw [h.1, one_pow, mul_one] at hw
  have he := ev_od_mass u
  rw [h.1, one_pow] at he
  have h0 := hlocal 1
  rw [show stretch 1 u = u by simp [stretch, ev_add_od], one_pow, one_mul] at h0
  have peak : 7/8 < P := by
    apply peak_bound ((mul_le_mul_iff_right₀ hC).mp (show C*1 ≤ _ by simpa using hw)) hpeak
    rw [show 1-P = ‖ev u‖^2-P+‖od u‖^2 by linarith]
    linarith [mul_nonneg (show 0 ≤ P by linarith [pos u]) (sq_nonneg ‖od u‖)]
  apply od_zero
  by_contra hn
  have ho := lt_of_le_of_ne (sq_nonneg ‖od u‖) (Ne.symm hn)
  let s := Real.sqrt ((‖ev u‖^2/7)/‖od u‖^2)
  have hs : 1 ≤ s := by
    apply Real.one_le_sqrt.mpr
    rw [le_div_iff₀ ho]
    linarith
  have eq : s^2*‖od u‖^2 = ‖ev u‖^2/7 := by
    rw [show s^2 = _ by exact Real.sq_sqrt (show 0 ≤ ‖ev u‖^2/7/‖od u‖^2 by positivity),
      div_mul_cancel₀ _ ho.ne']
  have ps := hlocal s
  rw [eq] at ps
  have hp := peak_stretch (sq_nonneg _) (by linarith) hP ps
  have g := J_stretch_lb h (fun v => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (upper v)) s hs
  rw [eq] at g
  have ug := ub (stretch s u)
  rw [show ‖stretch s u‖^4 = (‖stretch s u‖^2)^2 by ring, stretch_mass, eq] at ug
  have H := (mul_le_mul_of_nonneg_right (lower u h)
    (show 0 ≤ (‖ev u‖^2)^2 + 2*‖ev u‖^2*(‖ev u‖^2/7) by positivity)).trans (g.trans ug)
  have H' := (mul_le_mul_iff_right₀ hC).mp H
  linarith only [H', hp, show 0 < (‖ev u‖^2)^2 from sq_pos_of_pos (by linarith)]

/-! ## Coherent packets and completeness -/

lemma conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  simp [phase, ← Complex.exp_conj]

lemma test_F (f : Data) (a : ℝ → ℂ) (ha : Integrable a)
    (hf : ∀ᵐ x : ℝ, f x = a x) (φ : SchwartzMap ℝ ℂ) :
    ⟪φ.toLp 2 volume, F f⟫_ℂ = ∫ ξ : ℝ, 𝓕 a ξ * conj (φ ξ) := by
  let k := fun x ξ : ℝ => (a x * conj (φ ξ)) * phase (-2 * Real.pi * x * ξ)
  have hi : Integrable (Function.uncurry k) ((volume : Measure ℝ).prod volume) := by
    have hp : Integrable (fun x => conj (φ x)) volume := by
      exact (φ.integrable (μ := volume)).mono (by fun_prop) (Eventually.of_forall fun x => by simp)
    have h := ha.mul_prod hp
    have hg : Continuous (fun z : ℝ × ℝ => phase (-2 * Real.pi * z.1 * z.2)) :=
      by unfold phase; fun_prop
    apply h.mono (h.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    exact Eventually.of_forall fun z => by simp [phase_norm]
  rw [show ⟪φ.toLp 2 volume, F f⟫_ℂ = ⟪F.symm (φ.toLp 2 volume), f⟫_ℂ from
    by rw [← F.inner_map_map (F.symm _) f, F.apply_symm_apply]]
  rw [inverse_flip, show F (φ.toLp 2 volume) = (𝓕 φ).toLp 2 volume from SchwartzMap.toLp_fourier_eq _,
    L2.inner_def]
  calc
    _ = ∫ x : ℝ, ∫ ξ : ℝ, k x ξ := by
      apply integral_congr_ae
      filter_upwards [hf, flip_ae ((𝓕 φ).toLp 2 volume),
        (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
          ((𝓕 φ).coeFn_toLp 2 volume)] with x hx hy hz
      change (𝓕 φ).toLp 2 volume (-x) = (𝓕 φ) (-x) at hz
      rw [RCLike.inner_apply, hx, hy, hz, SchwartzMap.fourier_coe,
        Real.fourier_real_eq_integral_exp_smul, ← integral_conj, ← integral_const_mul]
      apply integral_congr_ae
      refine Eventually.of_forall fun ξ => ?_
      change a x * conj (phase (-2 * Real.pi * ξ * -x) * φ ξ) = k x ξ
      rw [map_mul, conj_phase, show -(-2 * Real.pi * ξ * -x) = -2 * Real.pi * x * ξ by ring]
      unfold k
      ring
    _ = _ := by
      rw [integral_integral_swap hi]
      apply integral_congr_ae
      refine Eventually.of_forall fun ξ => ?_
      change (∫ x : ℝ, k x ξ) = 𝓕 a ξ * conj (φ ξ)
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_mul_const]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      change k x ξ = phase (-2 * Real.pi * x * ξ) * a x * conj (φ ξ)
      unfold k
      ring

lemma F_eq_of_integrable (f g : Data) (a : ℝ → ℂ) (ha : Integrable a)
    (hf : ∀ᵐ x : ℝ, f x = a x) (hg : ∀ᵐ ξ : ℝ, g ξ = 𝓕 a ξ) : F f = g := by
  have d : DenseRange (SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM (by simp)
  have h : ∀ v : Data, ⟪v, F f⟫_ℂ = ⟪v, g⟫_ℂ := by
    refine congrFun (d.equalizer (g := fun v => ⟪v, F f⟫_ℂ) (h := fun v => ⟪v, g⟫_ℂ)
      (by fun_prop) (by fun_prop) ?_)
    funext φ
    change ⟪φ.toLp 2 volume, F f⟫_ℂ = ⟪φ.toLp 2 volume, g⟫_ℂ
    rw [test_F f a ha hf, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg, φ.coeFn_toLp 2 volume] with ξ hx hy
    rw [hx, hy, RCLike.inner_apply]
  exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℂ) |>.mp
    (by rw [inner_sub_right, h, sub_self]))

def width : ℝ := 1131/340
def wid : ℝ := Real.sqrt (2*width)
def mass : ℝ := Real.sqrt (Real.pi/width)
def amp : ℝ := Real.sqrt (mass⁻¹)
def rt : ℝ := Real.sqrt 2

lemma width_pos : 0 < width := by norm_num [width]
lemma wid_pos : 0 < wid := by unfold wid; have := width_pos; positivity
lemma mass_pos : 0 < mass := by unfold mass; have := width_pos; positivity
lemma amp_pos : 0 < amp := by unfold amp; have := mass_pos; positivity
lemma rt_pos : 0 < rt := by unfold rt; positivity
lemma wid_sq : (wid : ℂ)^2 = 2*width := by
  rw [← Complex.ofReal_pow, wid, Real.sq_sqrt (by have := width_pos; positivity)]
  push_cast
  rfl
lemma rt_sq : (rt : ℂ)^2 = 2 := by
  rw [← Complex.ofReal_pow, rt, Real.sq_sqrt (by norm_num)]
  norm_num
lemma amp_sq : amp^2 = mass⁻¹ := Real.sq_sqrt (by have := mass_pos; positivity)
lemma cwidth : (width:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr width_pos.ne'
lemma cwid : (wid:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr wid_pos.ne'
lemma crt : (rt:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr rt_pos.ne'

def quad (b c d : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-b*(x:ℂ)^2 + c*x + d)

lemma quad_Lp {b : ℂ} (hb : 0 < b.re) (c d : ℂ) : MemLp (quad b c d) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (by unfold quad; fun_prop)]
  have h : 0 < (b+conj b).re := by simpa using add_pos hb hb
  apply (integrable_cexp_quadratic h (c+conj c) (d+conj d)).re.congr
  refine Eventually.of_forall fun x => ?_
  have e : Complex.exp (-(b+conj b)*(x:ℂ)^2 + (c+conj c)*x + (d+conj d)) =
      quad b c d x * conj (quad b c d x) := by
    simp only [quad, ← Complex.exp_conj, ← Complex.exp_add, map_add, map_neg, map_mul,
      map_pow, Complex.conj_ofReal]
    congr 1
    ring
  dsimp only
  rw [e, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rfl

def packet (z : ℂ) (x : ℝ) : ℂ :=
  (amp:ℂ) * quad (width/2) (wid*z) (-(z^2)/2) x

lemma width_half : 0 < ((width:ℂ)/2).re := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
  exact half_pos width_pos

lemma packet_Lp (z : ℂ) : MemLp (packet z) 2 volume :=
  (quad_Lp width_half (wid*z) (-(z^2)/2)).const_mul _

def coh (z : ℂ) : Data := (packet_Lp z).toLp _

lemma coh_ae (z : ℂ) : ∀ᵐ x : ℝ, coh z x = packet z x := (packet_Lp z).coeFn_toLp

lemma integral_quad_real {r : ℝ} (hr : 0 < r) (c d : ℂ) :
    (∫ x : ℝ, quad r c d x) = (Real.sqrt (Real.pi/r) : ℂ) * Complex.exp (d + c^2/(4*r)) := by
  unfold quad
  rw [integral_cexp_quadratic (by simp [hr] : (-(r:ℂ)).re < 0), neg_neg,
    Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 2
  ring

lemma coh_inner (z w : ℂ) : ⟪coh z, coh w⟫_ℂ = Complex.exp (conj z * w) := by
  rw [L2.inner_def]
  let c : ℂ := wid*(w+conj z)
  let d : ℂ := -(w^2+conj z^2)/2
  have g : (∫ x : ℝ, ⟪coh z x, coh w x⟫_ℂ) =
      (amp:ℂ)^2 * ∫ x : ℝ, quad width c d x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [coh_ae z, coh_ae w] with x hx hy
    rw [hx,hy,RCLike.inner_apply]
    simp only [packet, quad, c, d, map_mul, ← Complex.exp_conj, map_add, map_neg, map_pow,
      map_div₀, Complex.conj_ofReal, map_ofNat]
    rw [mul_mul_mul_comm, ← Complex.exp_add, ← sq]
    congr 2
    ring
  rw [g, integral_quad_real width_pos, ← mul_assoc, ← show mass = Real.sqrt (Real.pi/width) from rfl,
    show (amp:ℂ)^2 * (mass:ℂ) = 1 by
      rw [← Complex.ofReal_pow, amp_sq, Complex.ofReal_inv, inv_mul_cancel₀
        (Complex.ofReal_ne_zero.mpr mass_pos.ne')], one_mul]
  congr 1
  unfold c d
  rw [mul_pow, wid_sq]
  rw [show (2:ℂ)*width*(w+conj z)^2/(4*width) = (w+conj z)^2/2 by
    rw [div_eq_div_iff (mul_ne_zero (by norm_num) cwidth) (by norm_num : (2:ℂ) ≠ 0)]
    ring]
  ring

lemma coh_norm (z : ℂ) : ‖coh z‖^2 = Real.exp (‖z‖^2) := by
  apply Complex.ofReal_injective
  have h : ⟪coh z, coh z⟫_ℂ = (‖coh z‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  rw [Complex.ofReal_pow, ← h, coh_inner, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_exp]

lemma coh_unit : ‖coh 0‖ = 1 := by
  have h := coh_norm 0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.exp_zero] at h
  nlinarith [norm_nonneg (coh 0)]

lemma coh_flip (z : ℂ) : flip (coh z) = coh (-z) := by
  apply Lp.ext
  filter_upwards [flip_ae (coh z),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae (coh_ae z),
    coh_ae (-z)] with x hx hy hz
  rw [hx,hy,hz]
  simp [packet, quad]

def spanC := Submodule.span ℂ (Set.range coh)

lemma memC (z : ℂ) : coh z ∈ spanC := Submodule.subset_span (Set.mem_range_self z)

lemma packet_bound (x : ℝ) : ‖packet 0 x‖ ≤ amp := by
  rw [packet, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos amp_pos]
  apply mul_le_of_le_one_right amp_pos.le
  rw [quad, Complex.norm_exp, Real.exp_le_one_iff]
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
    zero_div, zero_mul, add_zero]
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_neg,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (half_pos width_pos).le) (sq_nonneg x)

lemma packet_mod (z : ℂ) (x : ℝ) :
    conj (packet (conj z) x) = packet 0 x * Complex.exp (wid*z*x - z^2/2) := by
  simp only [packet, quad, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_add, map_neg,
    map_pow, map_div₀, map_ofNat, starRingEnd_self_apply, mul_assoc, ← Complex.exp_add]
  congr 2
  ring

lemma denseC : Dense (spanC : Set Data) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro u hu
  let a : ℝ → ℂ := fun x => packet 0 x * u x
  have ha : Integrable a := (packet_Lp 0).integrable_mul (Lp.memLp u)
  have hL : MemLp a 2 volume := by
    apply ((Lp.memLp u).norm.const_mul amp).mono' ha.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      dsimp [a]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (packet_bound x) (norm_nonneg _)
  have ht : F (hL.toLp a) = 0 := by
    apply F_eq_of_integrable _ _ a ha hL.coeFn_toLp
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with ξ hξ
    let z : ℂ := (-2*Real.pi*ξ*Complex.I)/wid
    have hh := (spanC.mem_orthogonal u).mp hu (coh (conj z)) (memC _)
    rw [hξ, Pi.zero_apply]
    symm
    calc
      _ = Complex.exp (z^2/2) * ⟪coh (conj z), u⟫_ℂ := by
        rw [L2.inner_def, ← integral_const_mul, Real.fourier_real_eq_integral_exp_smul]
        apply integral_congr_ae
        filter_upwards [coh_ae (conj z)] with x hx
        rw [hx, RCLike.inner_apply, packet_mod, smul_eq_mul]
        have e : Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) =
            Complex.exp (z^2/2) * Complex.exp (wid*z*x - z^2/2) := by
          rw [← Complex.exp_add, show (wid:ℂ)*z = -2*Real.pi*ξ*Complex.I from
            mul_div_cancel₀ _ cwid]
          push_cast
          congr 1
          ring
        rw [e]
        unfold a
        ring
      _ = 0 := by rw [hh, mul_zero]
  have hz : hL.toLp a = 0 := F.injective (ht.trans (map_zero _).symm)
  apply Lp.ext
  have e := hL.coeFn_toLp
  rw [hz] at e
  filter_upwards [e, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hx hy
  have hne : packet 0 x ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr amp_pos.ne')
    (Complex.exp_ne_zero _)
  rw [hy, Pi.zero_apply] at hx
  rw [hy, Pi.zero_apply]
  exact (mul_eq_zero.mp hx.symm).resolve_left hne

/-! ## Center and relative coordinates for two packets -/

abbrev Cloud := ℂ →₀ ℂ
def atom (z : ℂ) : Cloud := Finsupp.single z 1
def valC : Cloud →ₗ[ℂ] Data := Finsupp.linearCombination ℂ coh
def mom (n : ℕ) : Cloud →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (fun z => z^n)
def revC : Cloud →ₗ[ℂ] Cloud := Finsupp.linearCombination ℂ (fun z => atom (-z))
def vac : Cloud →ₗ[ℂ] Cloud →ₗ[ℂ] Cloud := Finsupp.linearCombination ℂ
  (fun z => Finsupp.linearCombination ℂ (fun w => atom ((z+w)/rt)))
def rel (n : ℕ) : Cloud →ₗ[ℂ] Cloud →ₗ[ℂ] Data := Finsupp.linearCombination ℂ
  (fun z => Finsupp.linearCombination ℂ (fun w => ((z-w)/(rt:ℂ))^n • coh ((z+w)/rt)))

lemma val_atom (z : ℂ) : valC (atom z) = coh z := by
  simp [valC, atom, Finsupp.linearCombination_single]

lemma mom_atom (n : ℕ) (z : ℂ) : mom n (atom z) = z^n := by
  simp [mom, atom, Finsupp.linearCombination_single]

lemma rev_atom (z : ℂ) : revC (atom z) = atom (-z) := by
  simp [revC, atom, Finsupp.linearCombination_single]

lemma vac_atom (z w : ℂ) : vac (atom z) (atom w) = atom ((z+w)/rt) := by
  simp [vac, atom, Finsupp.linearCombination_single]

lemma rel_atom (n : ℕ) (z w : ℂ) :
    rel n (atom z) (atom w) = ((z-w)/(rt:ℂ))^n • coh ((z+w)/rt) := by
  simp [rel, atom, Finsupp.linearCombination_single]

lemma dense_valC : DenseRange valC := by
  rw [DenseRange, ← LinearMap.coe_range, valC, Finsupp.range_linearCombination]
  exact denseC

lemma cloud_ind {p : Cloud → Prop} (a : Cloud) (add : ∀ u v, p u → p v → p (u+v))
    (mk : ∀ (t z : ℂ), p (t • atom z)) : p a := by
  have g (z t : ℂ) : p (Finsupp.single z t) := by
    simpa [atom, ← Finsupp.single_smul] using mk t z
  exact Finsupp.induction_linear a (by simpa using g 0 0) add g

lemma val_rev (a : Cloud) : valC (revC a) = flip (valC a) := by
  induction a using cloud_ind with
  | add u v h k => rw [map_add, map_add, h, k, map_add, map_add]
  | mk t z => rw [map_smul, map_smul, rev_atom, val_atom, map_smul, val_atom, map_smul, coh_flip]

lemma mom_rev (n : ℕ) (a : Cloud) : mom n (revC a) = (-1:ℂ)^n * mom n a := by
  induction a using cloud_ind with
  | add u v h k => rw [map_add, map_add, h, k, map_add, mul_add]
  | mk t z =>
    rw [map_smul, map_smul, rev_atom, mom_atom, map_smul, mom_atom, smul_eq_mul, smul_eq_mul,
      neg_pow]
    ring

lemma exp_series (z : ℂ) : HasSum (fun n : ℕ => z^n/n.factorial) (Complex.exp z) :=
  Complex.exp_eq_exp_ℂ.symm ▸ NormedSpace.expSeries_div_hasSum_exp z

lemma has_mom_inner (a b : Cloud) :
    HasSum (fun n => conj (mom n a) * mom n b / n.factorial) ⟪valC a, valC b⟫_ℂ := by
  induction a using cloud_ind with
  | add u v h k =>
    simpa only [map_add, add_mul, add_div, inner_add_left] using h.add k
  | mk t z =>
    induction b using cloud_ind with
    | add u v h k =>
      simpa only [map_add, mul_add, add_div, inner_add_right] using h.add k
    | mk s w =>
      simp only [map_smul, val_atom, mom_atom, smul_eq_mul, map_mul, map_pow, inner_smul_left,
        inner_smul_right, coh_inner]
      convert (exp_series (conj z*w)).mul_left (conj t*s) using 1 <;> try rfl
      · funext n
        simp only [mul_pow]
        ring
      · ring
lemma has_mom (a : Cloud) :
    HasSum (fun n => ‖mom n a‖^2 / (n.factorial:ℝ)) (‖valC a‖^2) := by
  rw [← Complex.hasSum_ofReal]
  convert has_mom_inner a a using 1
  · funext n
    rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.sq_norm, ← Complex.mul_conj, mul_comm]
  · rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (valC a)).symm

lemma has_vac_mom (a : Cloud) : mom 0 a = ⟪coh 0, valC a⟫_ℂ := by
  induction a using cloud_ind with
  | add u v h k => rw [map_add, h, k, map_add, inner_add_right]
  | mk t z =>
    simp [map_smul, val_atom, mom_atom, inner_smul_right, coh_inner]

lemma mom_le (n : ℕ) (a : Cloud) :
    ‖mom n a‖^2 / (n.factorial:ℝ) ≤ ‖valC a‖^2 := by
  have h := has_mom a
  rw [← h.tsum_eq]
  exact h.summable.le_tsum n (fun i hi => by positivity)

lemma rotate_dot (z w x y : ℂ) :
    conj ((z+w)/(rt:ℂ))*((x+y)/rt) + conj ((z-w)/(rt:ℂ))*((x-y)/rt) =
    conj z*x + conj w*y := by
  rw [map_div₀, map_div₀, map_add, map_sub, Complex.conj_ofReal, div_mul_div_comm,
    div_mul_div_comm, ← sq, rt_sq]
  ring

lemma has_rel_atom (z w x y : ℂ) :
    HasSum (fun n => ⟪rel n (atom z) (atom w), rel n (atom x) (atom y)⟫_ℂ/n.factorial)
      (⟪coh z, coh x⟫_ℂ * ⟪coh w, coh y⟫_ℂ) := by
  simp only [rel_atom, inner_smul_left, inner_smul_right, map_pow, coh_inner]
  rw [← Complex.exp_add, ← rotate_dot, Complex.exp_add]
  convert (exp_series (conj ((z-w)/(rt:ℂ))*((x-y)/rt))).mul_left
    (Complex.exp (conj ((z+w)/(rt:ℂ))*((x+y)/rt))) using 1 <;> try rfl
  funext n
  rw [mul_pow]
  ring

lemma has_rel_inner (a b c d : Cloud) :
    HasSum (fun n => ⟪rel n a b, rel n c d⟫_ℂ/n.factorial)
      (⟪valC a, valC c⟫_ℂ * ⟪valC b, valC d⟫_ℂ) := by
  induction a using cloud_ind with
  | add u v h k =>
    simpa only [map_add, LinearMap.add_apply, inner_add_left, add_div, add_mul] using h.add k
  | mk i z =>
    induction b using cloud_ind with
    | add u v h k =>
      simpa only [map_add, inner_add_left, mul_add, add_div] using h.add k
    | mk j w =>
      induction c using cloud_ind with
      | add u v h k =>
        simpa only [map_add, LinearMap.add_apply, inner_add_right, add_div, add_mul] using h.add k
      | mk r x =>
        induction d using cloud_ind with
        | add u v h k =>
          simpa only [map_add, inner_add_right, mul_add, add_div] using h.add k
        | mk s y =>
          simp only [map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right, val_atom]
          convert (has_rel_atom z w x y).mul_left (conj i*conj j*r*s) using 1 <;> try rfl
          · funext n
            ring
          · ring

lemma has_rel (a b : Cloud) :
    HasSum (fun n => ‖rel n a b‖^2 / (n.factorial:ℝ))
      (‖valC a‖^2 * ‖valC b‖^2) := by
  have sqC (u : Data) : ⟪u,u⟫_ℂ = ((‖u‖^2 : ℝ):ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K _
  rw [← Complex.hasSum_ofReal]
  simpa only [sqC, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_mul]
    using has_rel_inner a b a b

lemma rel_vac (a b : Cloud) : rel 0 a b = valC (vac a b) := by
  induction a using cloud_ind with
  | add u v h k => rw [map_add, LinearMap.add_apply, h, k, map_add, LinearMap.add_apply, map_add]
  | mk i z =>
    induction b using cloud_ind with
    | add u v h k => rw [map_add, h, k, map_add, map_add]
    | mk j w => simp [map_smul, rel_atom, vac_atom, val_atom]

lemma vac_le (a b : Cloud) :
    ‖valC (vac a b)‖^2 ≤ ‖valC a‖^2 * ‖valC b‖^2 := by
  have h := has_rel a b
  have g := h.summable.le_tsum 0 (fun i hi => by positivity)
  simpa only [rel_vac, Nat.factorial_zero, Nat.cast_one, div_one, h.tsum_eq] using g

lemma rel_swap (n : ℕ) (a b : Cloud) : rel n b a = (-1:ℂ)^n • rel n a b := by
  induction a using cloud_ind with
  | add u v h k => rw [map_add, h, k, map_add, LinearMap.add_apply, smul_add]
  | mk i z =>
    induction b using cloud_ind with
    | add u v h k => rw [map_add, LinearMap.add_apply, h, k, map_add, smul_add]
    | mk j w =>
      simp only [map_smul, LinearMap.smul_apply, rel_atom, add_comm w z, ← neg_sub z w,
        neg_div, smul_smul]
      rw [neg_pow ((z-w)/(rt:ℂ))]
      congr 1
      ring

/-! ## Quantitative estimates for the relative vacuum projection -/

def evenC (a : Cloud) := (2:ℂ)⁻¹ • (a + revC a)
def oddC (a : Cloud) := (2:ℂ)⁻¹ • (a - revC a)
def stretchC (s : ℝ) (a : Cloud) := evenC a + (s:ℂ) • oddC a
def P0 (v : Data) := ‖⟪coh 0,v⟫_ℂ‖^2

lemma val_even (a : Cloud) : valC (evenC a) = ev (valC a) := by
  rw [evenC, map_smul, map_add, val_rev, ev]

lemma val_odd (a : Cloud) : valC (oddC a) = od (valC a) := by
  rw [oddC, map_smul, map_sub, val_rev, od]

lemma val_stretch (a : Cloud) (s : ℝ) : valC (stretchC s a) = stretch s (valC a) := by
  rw [stretchC, map_add, map_smul, val_even, val_odd, stretch]

lemma mom_even {n : ℕ} (hn : Even n) (a : Cloud) : mom n (evenC a) = mom n a := by
  rw [evenC, map_smul, map_add, mom_rev, hn.neg_one_pow, smul_eq_mul]
  ring

lemma mom_odd {n : ℕ} (hn : Odd n) (a : Cloud) : mom n (oddC a) = mom n a := by
  rw [oddC, map_smul, map_sub, mom_rev, hn.neg_one_pow, smul_eq_mul]
  ring

lemma mom_stretch0 (a : Cloud) (s : ℝ) : mom 0 (stretchC s a) = mom 0 a := by
  rw [stretchC, map_add, mom_even (show Even 0 from ⟨0,rfl⟩), map_smul, oddC, map_smul, map_sub, mom_rev]
  simp

lemma mom_stretch1 (a : Cloud) (s : ℝ) : mom 1 (stretchC s a) = s * mom 1 a := by
  rw [stretchC, map_add, map_smul, mom_odd odd_one, evenC, map_smul, map_add, mom_rev]
  simp

lemma P0_eq (a : Cloud) : P0 (valC a) = ‖mom 0 a‖^2 := by rw [P0, has_vac_mom]

lemma vac_swap (a b : Cloud) : vac a b = vac b a := by
  induction a using cloud_ind with
  | add u v h k => rw [map_add, LinearMap.add_apply, h, k, map_add]
  | mk i z =>
    induction b using cloud_ind with
    | add u v h k => rw [map_add, h, k, map_add, LinearMap.add_apply]
    | mk j w => simp only [map_smul, LinearMap.smul_apply, vac_atom, add_comm w z, smul_comm j i]

lemma vac_shift (n : ℕ) (a : Cloud) :
    mom n (vac (atom 0) a) = mom n a / (rt:ℂ)^n := by
  induction a using cloud_ind with
  | add u v h k => rw [map_add, map_add, h, k, map_add, add_div]
  | mk t z =>
    rw [map_smul, map_smul, vac_atom, mom_atom, map_smul, mom_atom, zero_add, div_pow,
      smul_eq_mul, smul_eq_mul, mul_div_assoc]

lemma vac_low (a b : Cloud) :
    mom 0 (vac a b) = mom 0 a*mom 0 b ∧
    mom 1 (vac a b) = (mom 0 a*mom 1 b+mom 1 a*mom 0 b)/rt ∧
    mom 2 (vac a b) = (mom 0 a*mom 2 b+2*mom 1 a*mom 1 b+mom 2 a*mom 0 b)/(rt:ℂ)^2 ∧
    mom 3 (vac a b) = (mom 0 a*mom 3 b+3*mom 1 a*mom 2 b+
      3*mom 2 a*mom 1 b+mom 3 a*mom 0 b)/(rt:ℂ)^3 := by
  induction a using cloud_ind with
  | add u v h k =>
    rcases h with ⟨h₀,h₁,h₂,h₃⟩
    rcases k with ⟨k₀,k₁,k₂,k₃⟩
    simp only [map_add, LinearMap.add_apply, h₀,h₁,h₂,h₃,k₀,k₁,k₂,k₃]
    refine ⟨by ring, by ring, by ring, by ring⟩
  | mk i z =>
    induction b using cloud_ind with
    | add u v h k =>
      rcases h with ⟨h₀,h₁,h₂,h₃⟩
      rcases k with ⟨k₀,k₁,k₂,k₃⟩
      simp only [map_add, h₀,h₁,h₂,h₃,k₀,k₁,k₂,k₃]
      refine ⟨by ring, by ring, by ring, by ring⟩
    | mk j w =>
      simp only [map_smul, LinearMap.smul_apply, vac_atom, mom_atom, smul_eq_mul]
      refine ⟨by ring, by ring, by ring, by ring⟩

lemma twice_bound (x y : ℂ) :
    ‖x+y‖^2 ≤ 4*‖x‖^2 + 4/3*‖y‖^2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  nlinarith [sq_nonneg (3*‖x‖ - ‖y‖)]

lemma lin_sq (n : ℕ) (x y : ℂ) :
    ‖2*x*(y/(rt:ℂ)^n)‖^2 = 4/(2:ℝ)^n * ‖x‖^2 * ‖y‖^2 := by
  rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos rt_pos, mul_pow, mul_pow, div_pow, ← pow_mul, mul_comm n 2,
    pow_mul, show rt^2 = 2 from Real.sq_sqrt (by norm_num)]
  ring

lemma vac_tail (n : ℕ) (hn : 4 ≤ n) (x : ℂ) (b : Cloud) :
    4 * ‖2*x*(mom n b/(rt:ℂ)^n)‖^2 ≤
      ‖x‖^2 * (‖mom n (evenC b)‖^2 + (1/2)*‖mom n (oddC b)‖^2) := by
  rw [lin_sq, show ∀ q r t : ℝ, 4 * (q * r * t) = r * (4*q*t) by intros; ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases Nat.even_or_odd n with he | ho
  · rw [mom_even he]
    have h : 4*(4/(2:ℝ)^n) ≤ 1 := by
      have q := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    exact (mul_le_of_le_one_left (sq_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  · rw [mom_odd ho]
    have h : 4*(4/(2:ℝ)^n) ≤ 1/2 := by
      have hn' : 5 ≤ n := by obtain ⟨k,hk⟩ := ho; omega
      have q := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn'
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans (le_add_of_nonneg_left (sq_nonneg _))

lemma vac_cross (n : ℕ) (hn : n ≠ 0) (x : ℂ) (b : Cloud) :
    mom n (vac (x • atom 0+b) (x • atom 0+b)) =
      2*x*(mom n b/(rt:ℂ)^n) + mom n (vac b b) := by
  rw [map_add vac, LinearMap.add_apply, map_add (vac (x • atom 0)),
    map_add (vac b), vac_swap b (x • atom 0)]
  simp only [map_smul, LinearMap.smul_apply, map_add, vac_shift, mom_atom, zero_pow hn, smul_eq_mul]
  ring

lemma vac_pad (n : ℕ) (x : ℂ) (b : Cloud) (h₀ : mom 0 b = 0) (h₁ : mom 1 b = 0) :
    ‖mom n (vac (x • atom 0+b) (x • atom 0+b))‖^2 ≤
      (if n = 0 then (‖x‖^2)^2 else 0) +
      ‖x‖^2*(‖mom n (evenC b)‖^2 + (1/2)*‖mom n (oddC b)‖^2) +
      4/3*‖mom n (vac b b)‖^2 := by
  by_cases hn : n = 0
  · subst n
    rw [if_pos rfl, (vac_low _ _).1, map_add, map_smul, mom_atom, pow_zero, h₀, add_zero,
      smul_eq_mul, mul_one, norm_mul, mul_pow, ← sq]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  rw [if_neg hn, zero_add, vac_cross n hn]
  by_cases ht : 4 ≤ n
  · exact (twice_bound _ _).trans (add_le_add_left (vac_tail n ht x b) _)
  have hl : mom n (vac b b) = 0 := by
    rcases vac_low b b with ⟨_,h,j,k⟩
    interval_cases n <;> simp_all
  rw [hl, add_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, lin_sq]
  interval_cases n
  · contradiction
  · rw [h₁, norm_zero]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  · rw [mom_even (by decide : Even 2)]
    nlinarith [mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖mom 2 (oddC b)‖)]
  · rw [mom_odd (by decide : Odd 3)]
    nlinarith [mul_nonneg (sq_nonneg ‖x‖) (sq_nonneg ‖mom 3 (evenC b)‖)]

lemma vac_sum (x : ℂ) (b : Cloud) (h₀ : mom 0 b = 0) (h₁ : mom 1 b = 0) :
    ‖valC (vac (x • atom 0+b) (x • atom 0+b))‖^2 ≤
      (‖x‖^2)^2 + ‖x‖^2*(‖ev (valC b)‖^2 + (1/2)*‖od (valC b)‖^2) +
      4/3*‖valC b‖^4 := by
  have h := ((hasSum_ite_eq 0 ((‖x‖^2)^2)).add (((has_mom (evenC b)).add
    ((has_mom (oddC b)).mul_left (1/2))).mul_left (‖x‖^2))).add
    ((has_mom (vac b b)).mul_left (4/3))
  rw [val_even, val_odd] at h
  refine le_trans (hasSum_le ?_ (has_mom _) h) (add_le_add_right
    (mul_le_mul_of_nonneg_left ((vac_le b b).trans_eq (by ring)) (by norm_num)) _)
  intro n
  refine (div_le_div_of_nonneg_right (vac_pad n x b h₀ h₁)
    (Nat.cast_nonneg (α := ℝ) n.factorial)).trans_eq ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [if_neg hn]
    ring

lemma ev_coeff (u : Data) : ⟪coh 0, ev u⟫_ℂ = ⟪coh 0, u⟫_ℂ := by
  have h := flip.inner_map_map (coh 0) u
  rw [coh_flip, neg_zero] at h
  rw [ev, inner_smul_right, inner_add_right, h]
  ring

lemma remove_vac (u : Data) :
    ‖u - ⟪coh 0,u⟫_ℂ • coh 0‖^2 = ‖u‖^2 - P0 u := by
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, ← inner_conj_symm u (coh 0),
    Complex.mul_conj, norm_smul, coh_unit, mul_one, Complex.normSq_eq_norm_sq, P0]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  ring

lemma ev_sub_vac (u : Data) (z : ℂ) :
    ev (u-z • coh 0) = ev u - z • coh 0 := by
  rw [ev, ev, map_sub, map_smul, coh_flip, neg_zero,
    show u-z • coh 0+(flip u-z • coh 0) = u+flip u - (2:ℂ) • (z • coh 0) by
      rw [two_smul]; abel, smul_sub, inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma od_sub_vac (u : Data) (z : ℂ) : od (u-z • coh 0) = od u := by
  rw [od, od, map_sub, map_smul, coh_flip, neg_zero, sub_sub_sub_cancel_right]

lemma vac_local (a : Cloud) (h : mom 1 a = 0) :
    ‖valC (vac a a)‖^2 ≤ (P0 (valC a))^2 +
      P0 (valC a) * (‖ev (valC a)‖^2 - P0 (valC a) + ‖od (valC a)‖^2/2) +
      4/3*(‖valC a‖^2 - P0 (valC a))^2 := by
  let b := a - mom 0 a • atom 0
  have h₀ : mom 0 b = 0 := by simp [b, map_sub, mom_atom]
  have h₁ : mom 1 b = 0 := by simp [b, map_sub, mom_atom, h]
  have k := vac_sum (mom 0 a) b h₀ h₁
  rw [show mom 0 a • atom 0 + b = a by unfold b; abel,
    show valC b = valC a - ⟪coh 0,valC a⟫_ℂ • coh 0 by
      rw [show b = _ from rfl, map_sub, map_smul, val_atom, has_vac_mom],
    ev_sub_vac, od_sub_vac, show ‖valC a - _‖^4 = (‖valC a - ⟪coh 0,valC a⟫_ℂ • coh 0‖^2)^2 by ring,
    remove_vac, ← P0_eq, ← ev_coeff (valC a), remove_vac,
    show P0 (ev (valC a)) = P0 (valC a) by rw [P0, ev_coeff, P0]] at k
  linarith

lemma extend_cloud {Y : Type} [MetricSpace Y] [CompleteSpace Y] (f : Cloud → Y)
    (h : ∀ a b, dist (f a) (f b) ≤ dist (valC a) (valC b) * (‖valC a‖ + ‖valC b‖ + 1)) :
    ∃ g : Data → Y, Continuous g ∧ ∀ a, g (valC a) = f a := by
  let : PseudoMetricSpace Cloud := PseudoMetricSpace.induced valC inferInstance
  have hi : Isometry valC := isometry_iff_dist_eq.mpr (fun _ _ => rfl)
  have hd := hi.isUniformInducing.isDenseInducing dense_valC
  have ht {A : Type} {l : Filter A} {u v : A → Cloud} {x : Data}
      (hu : Tendsto (fun a => valC (u a)) l (𝓝 x))
      (hv : Tendsto (fun a => valC (v a)) l (𝓝 x)) :
      Tendsto (fun a => dist (f (u a)) (f (v a))) l (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun i => h (u i) (v i))
    simpa only [dist_self, zero_mul] using
      (hu.dist hv).mul ((hu.norm.add hv.norm).add (tendsto_const_nhds (x := (1:ℝ))))
  refine ⟨hd.extend f, hd.continuous_extend (fun x => ?_), hd.extend_eq ?_⟩
  · apply CompleteSpace.complete
    rw [cauchy_map_iff, tendsto_uniformity_iff_dist_tendsto_zero]
    exact ⟨hd.comap_nhds_neBot x, ht (u := Prod.fst) (v := Prod.snd) (x := x)
      (tendsto_comap.comp tendsto_fst) (tendsto_comap.comp tendsto_snd)⟩
  · rw [continuous_iff_continuousAt]
    intro a
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    exact ht (u := id) (v := fun _ => a) (hi.continuous.tendsto _) tendsto_const_nhds

lemma first_ext : ∃ g : Data → ℂ, Continuous g ∧ ∀ a, g (valC a) = mom 1 a := by
  apply extend_cloud
  intro a b
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
  have h := mom_le 1 (a-b)
  simp only [Nat.factorial_one, Nat.cast_one, div_one] at h
  exact (le_of_sq_le_sq h (norm_nonneg _)).trans
    (le_mul_of_one_le_right (norm_nonneg _) (by linarith [norm_nonneg (valC a), norm_nonneg (valC b)]))

lemma vac_ext : ∃ g : Data → Data, Continuous g ∧ ∀ a, g (valC a) = valC (vac a a) := by
  apply extend_cloud
  intro a b
  have hn (u v : Cloud) : ‖valC (vac u v)‖ ≤ ‖valC u‖ * ‖valC v‖ :=
    le_of_sq_le_sq (by rw [mul_pow]; exact vac_le u v) (by positivity)
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub,
    show vac a a - vac b b = vac (a-b) a + vac (a-b) b by
      rw [map_sub, LinearMap.sub_apply, LinearMap.sub_apply, vac_swap b a]; abel, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (hn _ _) (hn _ _)).trans ?_)
  rw [← mul_add, mul_add _ _ 1]
  exact le_add_of_nonneg_right (by positivity)

def first : Data → ℂ := first_ext.choose
def V0 : Data → Data := vac_ext.choose
def pVac (u : Data) := ‖V0 u‖^2

lemma first_cont : Continuous first := first_ext.choose_spec.1
lemma pVac_cont : Continuous pVac := vac_ext.choose_spec.1.norm.pow _
lemma first_val (a : Cloud) : first (valC a) = mom 1 a := first_ext.choose_spec.2 a
lemma pVac_val (a : Cloud) : pVac (valC a) = ‖valC (vac a a)‖^2 := by
  unfold pVac V0
  rw [vac_ext.choose_spec.2]

lemma P0_cont : Continuous P0 :=
  (continuous_const.inner continuous_id).norm.pow _

lemma ev_cont : Continuous ev := (continuous_const (y := (2:ℂ)⁻¹)).smul (continuous_id.add flip.continuous)
lemma od_cont : Continuous od := (continuous_const (y := (2:ℂ)⁻¹)).smul (continuous_id.sub flip.continuous)

lemma stretch_cont (s : ℝ) : Continuous (stretch s) :=
  ev_cont.add ((continuous_const (y := (s:ℂ))).smul od_cont)

lemma ev_stretch (u : Data) (s : ℝ) : ev (stretch s u) = ev u := by
  rw [ev, stretch_flip, stretch,
    show ev u+(s:ℂ) • od u+(ev u-(s:ℂ) • od u) = (2:ℂ) • ev u by rw [two_smul]; abel,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma od_stretch (u : Data) (s : ℝ) : od (stretch s u) = (s:ℂ) • od u := by
  rw [od, stretch_flip, stretch,
    show ev u+(s:ℂ) • od u-(ev u-(s:ℂ) • od u) = (2:ℂ) • ((s:ℂ) • od u) by rw [two_smul]; abel,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

lemma first_stretch (u : Data) (s : ℝ) : first (stretch s u) = s * first u := by
  refine dense_valC.induction_on (p := fun v => first (stretch s v) = s * first v) u
    (isClosed_eq (first_cont.comp (stretch_cont s)) (continuous_const.mul first_cont)) ?_
  intro a
  rw [← val_stretch, first_val, first_val, mom_stretch1]

lemma P0_ev (u : Data) : P0 (ev u) = P0 u := by rw [P0, P0, ev_coeff]

lemma P0_le (u : Data) : P0 u ≤ ‖ev u‖^2 := by
  rw [← P0_ev u, P0]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [coh_unit, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (coh 0) (ev u)

lemma pVac_local (u : Data) (h : first u = 0) :
    pVac u ≤ (P0 u)^2 + P0 u * (‖ev u‖^2 - P0 u + ‖od u‖^2/2) +
      4/3*(‖u‖^2 - P0 u)^2 := by
  let L := fun v : Data => v - first v • coh 1
  have hl : Continuous L := continuous_id.sub (first_cont.smul continuous_const)
  have hb : Continuous (fun v : Data => (P0 v)^2 + P0 v * (‖ev v‖^2 - P0 v + ‖od v‖^2/2) +
      4/3*(‖v‖^2 - P0 v)^2) := by
    have := P0_cont
    have := ev_cont
    have := od_cont
    fun_prop
  have k : ∀ v : Data, pVac (L v) ≤ (P0 (L v))^2 +
      P0 (L v)*(‖ev (L v)‖^2 - P0 (L v) + ‖od (L v)‖^2/2) + 4/3*(‖L v‖^2 - P0 (L v))^2 := by
    intro v
    refine dense_valC.induction_on (p := fun x => pVac (L x) ≤ (P0 (L x))^2 + P0 (L x)*(‖ev (L x)‖^2 - P0 (L x) + ‖od (L x)‖^2/2) + 4/3*(‖L x‖^2 - P0 (L x))^2) v
      (isClosed_le (pVac_cont.comp hl) (hb.comp hl)) ?_
    intro a
    have e : L (valC a) = valC (a - mom 1 a • atom 1) := by
      simp only [L, first_val, map_sub, map_smul, val_atom]
    rw [e, pVac_val]
    exact vac_local (a - mom 1 a • atom 1) (by simp [map_sub, mom_atom])
  simpa only [L, h, zero_smul, sub_zero] using k u

lemma pVac_stretch (u : Data) (h : first u = 0) (s : ℝ) :
    pVac (stretch s u) ≤ (P0 u)^2 + P0 u*(‖ev u‖^2-P0 u+s^2*‖od u‖^2/2)
      + 4/3*(‖ev u‖^2-P0 u+s^2*‖od u‖^2)^2 := by
  have g := pVac_local (stretch s u) (by rw [first_stretch, h, mul_zero])
  rw [← P0_ev, ev_stretch, P0_ev, od_stretch, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, stretch_mass, add_sub_right_comm] at g
  exact g

/-! ## Choice of the center and phase from a maximal overlap -/

lemma first_le (u : Data) : ‖first u‖ ≤ ‖u‖ := by
  refine dense_valC.induction_on (p := fun v => ‖first v‖ ≤ ‖v‖) u
    (isClosed_le first_cont.norm continuous_norm) ?_
  intro a
  rw [first_val]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simpa using mom_le 1 a

def firstCL : Data →L[ℂ] ℂ where
  toFun := first
  map_add' := by
    intro u v
    refine dense_valC.induction_on (p := fun x => first (x+v) = first x + first v) u
      (isClosed_eq (first_cont.comp (continuous_id.add continuous_const))
        (first_cont.add continuous_const)) ?_
    intro a
    refine dense_valC.induction_on (p := fun y => first (valC a+y) = first (valC a) + first y) v
      (isClosed_eq (first_cont.comp (continuous_const.add continuous_id))
        (continuous_const.add first_cont)) ?_
    intro b
    rw [← map_add, first_val, first_val, first_val, map_add]
  map_smul' := by
    intro z u
    change first (z • u) = z • first u
    refine dense_valC.induction_on (p := fun x => first (z • x) = z • first x) u
      (isClosed_eq (first_cont.comp (continuous_id.const_smul z)) (first_cont.const_smul z)) ?_
    intro a
    rw [← map_smul, first_val, first_val, map_smul]
  cont := first_cont

def hOne : Data := (InnerProductSpace.toDual ℂ Data).symm firstCL

lemma hOne_inner (u : Data) : ⟪hOne,u⟫_ℂ = first u := InnerProductSpace.toDual_symm_apply
lemma hOne_norm : ‖hOne‖ ≤ 1 := by
  rw [hOne, LinearIsometryEquiv.norm_map]
  exact firstCL.opNorm_le_bound (by norm_num) (fun u => by rw [one_mul]; exact first_le u)

lemma first_coh (z : ℂ) : first (coh z) = z := by
  rw [← val_atom z, first_val, mom_atom, pow_one]

def hus (z : ℂ) (u : Data) : ℝ :=
  Real.exp (-(‖z‖^2)/2) * ‖⟪coh z,u⟫_ℂ‖

lemma hus_zero (u : Data) : hus 0 u = ‖⟪coh 0,u⟫_ℂ‖ := by simp [hus]

lemma exp_small {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) :
    Real.exp x ≤ 1+x+2*x^2 := by
  apply (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-2*x by linarith)]

lemma coh_error (z : ℂ) (hz : ‖z‖^2 ≤ 1/2) :
    ‖coh z - coh 0 - z • hOne‖ ≤ 2*‖z‖^2 := by
  have gg : ‖coh z - coh 0‖^2 = Real.exp (‖z‖^2) - 1 := by
    rw [norm_sub_sq (𝕜 := ℂ), coh_norm, coh_unit, coh_inner]
    simp
    ring
  have hi : ⟪coh z - coh 0,z • hOne⟫_ℂ = ((‖z‖^2 : ℝ):ℂ) := by
    rw [inner_smul_right, ← inner_conj_symm _ hOne, inner_sub_right, hOne_inner, hOne_inner,
      first_coh, first_coh, sub_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq (𝕜 := ℂ), gg, hi, norm_smul, mul_pow]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  have h := pow_le_pow_left₀ (norm_nonneg _) hOne_norm 2
  nlinarith [exp_small (sq_nonneg _) hz, mul_le_mul_of_nonneg_left h (sq_nonneg ‖z‖)]

lemma hus_le (z : ℂ) (u : Data) : hus z u ≤ ‖u‖ := by
  have hn : ‖coh z‖ = Real.exp (‖z‖^2/2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
    rw [coh_norm, sq (Real.exp _), ← Real.exp_add, add_halves]
  unfold hus
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℂ) _ _) (Real.exp_pos _).le).trans_eq ?_
  rw [hn, ← mul_assoc, ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero, one_mul]

lemma hus_approx (u : Data) (hu : ‖u‖ = 1) (hm : ∀ z, hus z u ≤ hus 0 u)
    {z : ℂ} (hz : ‖z‖^2 ≤ 1/2) :
    ‖⟪coh 0,u⟫_ℂ + conj z * first u‖ ≤ hus 0 u + 4*‖z‖^2 := by
  have ha := norm_inner_le_norm (𝕜 := ℂ) (coh z - coh 0 - z • hOne) u
  rw [inner_sub_left, inner_sub_left, inner_smul_left, hOne_inner, hu, mul_one,
    sub_sub, norm_sub_rev] at ha
  have hk := hm z
  rw [hus, neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hk
  have he : Real.exp (‖z‖^2/2) ≤ 1 + 2*‖z‖^2 := by
    nlinarith [exp_small (show 0 ≤ ‖z‖^2/2 by positivity) (by linarith)]
  have ht : hus 0 u ≤ 1 := (hus_le _ _).trans_eq hu
  have hp : 0 ≤ hus 0 u := by rw [hus_zero]; exact norm_nonneg _
  refine (norm_le_norm_sub_add _ ⟪coh z,u⟫_ℂ).trans ((add_le_add (ha.trans (coh_error z hz))
    (hk.trans (mul_le_mul_of_nonneg_right he hp))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖z‖)]

lemma peak_first (u : Data) (hu : ‖u‖ = 1) (hm : ∀ z, hus z u ≤ hus 0 u) (hp : 0 < hus 0 u) :
    first u = 0 := by
  let a := ⟪coh 0,u⟫_ℂ
  let z := (1/8:ℂ)*first u*conj a
  have h₀ : hus 0 u = ‖a‖ := hus_zero u
  have hl : ‖a‖ ≤ 1 := by rw [← h₀]; exact (hus_le _ _).trans_eq hu
  have h₁ : ‖first u‖ ≤ 1 := (first_le _).trans_eq hu
  have hn : ‖z‖^2 = 1/64 * ‖first u‖^2 * ‖a‖^2 := by
    simp only [z, norm_mul, mul_pow, RCLike.norm_conj, norm_div, norm_one, Complex.norm_ofNat]
    ring
  have hm' : ‖z‖^2 ≤ 1/2 := by
    have hsq := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
      (pow_le_pow_left₀ (norm_nonneg _) hl 2) (sq_nonneg _) (by positivity)
    nlinarith
  have g := hus_approx u hu hm hm'
  have he : a + conj z*first u = ((1+1/8*‖first u‖^2 : ℝ):ℂ) * a := by
    unfold z
    rw [map_mul, map_mul, starRingEnd_self_apply, map_div₀, map_one, map_ofNat,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj]
    push_cast
    ring
  change ‖a + conj z*first u‖ ≤ _ at g
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), h₀, hn] at g
  by_contra h
  have t : 0 < ‖a‖ := h₀ ▸ hp
  have h2 := mul_le_mul_of_nonneg_left (show ‖a‖^2 ≤ ‖a‖ by nlinarith) (sq_nonneg ‖first u‖)
  nlinarith [mul_pos (sq_pos_of_pos (norm_pos_iff.mpr h)) t]

lemma coh_cont : Continuous coh := by
  rw [continuous_iff_continuousAt]
  intro x
  have h : Continuous fun z => ‖coh z - coh x‖^2 := by
    simp only [norm_sub_sq (𝕜 := ℂ), coh_norm, coh_inner, RCLike.re_to_complex]
    fun_prop
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), sub_self, norm_zero,
    zero_pow (by decide : 2 ≠ 0), Real.sqrt_zero] using h.sqrt.tendsto x

lemma hus_nonneg (z : ℂ) (u : Data) : 0 ≤ hus z u := by unfold hus; positivity
lemma hus_subadd (z : ℂ) (u v : Data) : hus z (u+v) ≤ hus z u + hus z v := by
  rw [hus, hus, hus, ← mul_add, inner_add_right]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le

lemma hus_atom_zero (w : ℂ) :
    Tendsto (fun z => hus z (coh w)) (cocompact ℂ) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun z => hus_nonneg z _) ?_
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_norm_cocompact_atTop))
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (2*(‖w‖+1)))]
    with z hz
  change hus z (coh w) ≤ Real.exp (-‖z‖)
  rw [hus, coh_inner, Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp]
  have hs := Complex.re_le_norm (conj z*w)
  rw [norm_mul, RCLike.norm_conj] at hs
  nlinarith [mul_le_mul_of_nonneg_left hz (norm_nonneg z)]

lemma hus_cloud_zero (a : Cloud) :
    Tendsto (fun z => hus z (valC a)) (cocompact ℂ) (𝓝 0) := by
  induction a using cloud_ind with
  | add u v h k =>
    rw [map_add]
    apply squeeze_zero' (Eventually.of_forall fun z => hus_nonneg z _)
      (Eventually.of_forall fun z => hus_subadd z _ _)
    simpa only [zero_add] using h.add k
  | mk t w =>
    rw [map_smul, val_atom]
    simpa only [hus, inner_smul_right, norm_mul, mul_left_comm ‖t‖, mul_zero] using
      (hus_atom_zero w).const_mul ‖t‖

lemma hus_some (u : Data) (hu : ‖u‖ = 1) : ∃ z, 0 < hus z u := by
  by_contra! h
  have g (a : Cloud) : ⟪valC a,u⟫_ℂ = 0 := by
    induction a using cloud_ind with
    | add a b i j => rw [map_add, inner_add_left, i, j, add_zero]
    | mk t z =>
      have hx := h z
      have hx := norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hx (Real.exp_pos _)) (norm_nonneg _))
      rw [map_smul, val_atom, inner_smul_left, hx, mul_zero]
  have e := dense_valC.induction_on (p := fun v => ⟪v,u⟫_ℂ = 0) u
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) g
  rw [inner_self_eq_zero] at e
  simp [e] at hu

lemma hus_max (u : Data) (hu : ‖u‖ = 1) :
    ∃ w : ℂ, (∀ z, hus z u ≤ hus w u) ∧ 0 < hus w u := by
  obtain ⟨z,hz⟩ := hus_some u hu
  obtain ⟨a,ha⟩ := dense_valC.exists_dist_lt u (half_pos hz)
  obtain ⟨s,hs,hc⟩ := mem_cocompact.mp ((hus_cloud_zero a).eventually_lt_const (half_pos hz))
  have hh : Continuous fun w => hus w u := by unfold hus; have := coh_cont; fun_prop
  obtain ⟨w,_,hw⟩ := (hs.insert z).exists_isMaxOn (Set.insert_nonempty z _) hh.continuousOn
  have hwz : hus z u ≤ hus w u := hw (Set.mem_insert _ _)
  refine ⟨w,fun x => ?_,hz.trans_le hwz⟩
  by_cases hx : x ∈ s
  · exact hw (Set.mem_insert_of_mem z hx)
  have hb : hus x (valC a) < hus z u/2 := hc hx
  rw [dist_eq_norm] at ha
  have t := hus_subadd x (u-valC a) (valC a)
  rw [sub_add_cancel] at t
  linarith [hus_le x (u-valC a)]

lemma center_inner (a b : ℝ) (u v : Data) :
    ⟪center a b u,center a b v⟫_ℂ = ⟪u,v⟫_ℂ := by
  rw [← (shift a).inner_map_map u v, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [center_ae a b u, center_ae a b v, shift_ae a u, shift_ae a v] with x h k i j
  rw [h,k,i,j,RCLike.inner_apply,RCLike.inner_apply,map_mul,conj_phase,mul_mul_mul_comm,
    ← phase_add, add_neg_cancel, phase_zero, one_mul]

lemma center_params (w : ℂ) : ∃ a b : ℝ,
    (width:ℂ)*a + 2*Real.pi*b*Complex.I = wid*w := by
  refine ⟨wid*w.re/width, wid*w.im/(2*Real.pi), ?_⟩
  rw [← Complex.ofReal_mul, mul_div_cancel₀ _ width_pos.ne', ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, ← mul_add, Complex.re_add_im]

lemma center_packet (z w : ℂ) {a b : ℝ}
    (h : (width:ℂ)*a + 2*Real.pi*b*Complex.I = wid*w) :
    ∃ c : ℂ, center a b (coh z) = c • coh (z-w) := by
  let d := -(width:ℂ)/2*a^2 + wid*z*a - z^2/2 + (z-w)^2/2
  refine ⟨Complex.exp d, Lp.ext ?_⟩
  filter_upwards [center_ae a b (coh z),
    (measurePreserving_add_left volume a).quasiMeasurePreserving.ae (coh_ae z),
    Lp.coeFn_smul (Complex.exp d) (coh (z-w)), coh_ae (z-w)] with x hx hy hz hg
  rw [hx,hy,hz, Pi.smul_apply, smul_eq_mul,hg, packet, packet, mul_left_comm _ (amp:ℂ),
    mul_left_comm (Complex.exp d) (amp:ℂ)]
  unfold phase quad d
  rw [← Complex.exp_add, ← Complex.exp_add]
  push_cast
  congr 2
  linear_combination - (x:ℂ) * h

lemma hus_mul (z : ℂ) (u : Data) : ‖coh z‖ * hus z u = ‖⟪coh z,u⟫_ℂ‖ := by
  have hn : ‖coh z‖ = Real.exp (‖z‖^2/2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp
    rw [coh_norm, sq (Real.exp _), ← Real.exp_add, add_halves]
  rw [hus, hn, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_mul]

lemma hus_move (z w : ℂ) {a b : ℝ}
    (h : (width:ℂ)*a + 2*Real.pi*b*Complex.I = wid*w) (u : Data) :
    hus (z-w) (center a b u) = hus z u := by
  obtain ⟨c,hc⟩ := center_packet z w h
  have hn : ‖coh z‖ ≠ 0 := by
    intro he
    have g := coh_norm z
    rw [he, zero_pow (by norm_num : 2 ≠ 0)] at g
    exact (Real.exp_pos _).ne g
  apply mul_left_cancel₀ hn
  rw [hus_mul z, ← center_inner a b (coh z) u, hc, inner_smul_left, norm_mul, RCLike.norm_conj,
    ← center_norm a b (coh z), hc, norm_smul, mul_assoc, hus_mul]

lemma exists_center (u : Data) (hu : ‖u‖ = 1) :
    ∃ a b : ℝ, first (center a b u) = 0 ∧
      ∀ z, hus z (center a b u) ≤ hus 0 (center a b u) := by
  obtain ⟨w,hw,hp⟩ := hus_max u hu
  obtain ⟨a,b,hh⟩ := center_params w
  have eq := hus_move w w hh u
  rw [sub_self] at eq
  have hh' (z : ℂ) : hus z (center a b u) ≤ hus 0 (center a b u) := by
    have ht := hus_move (z+w) w hh u
    rw [add_sub_cancel_right] at ht
    rw [ht,eq]
    exact hw _
  exact ⟨a,b,peak_first _ ((center_norm a b u).trans hu) hh' (eq.symm ▸ hp),hh'⟩

/-! ## Resolution of the identity and the global peak bound -/

def kernelC (r : ℝ) (a b z : ℂ) : ℂ :=
  Complex.exp (-(r:ℂ)*z*conj z + a*z + b*conj z)

lemma kernelC_split (r : ℝ) (a b : ℂ) (p : ℝ × ℝ) :
    kernelC r a b (Complex.measurableEquivRealProd.symm p) =
    quad r (a+b) 0 p.1 * quad r ((a-b)*Complex.I) 0 p.2 := by
  have he : Complex.measurableEquivRealProd.symm p = (p.1:ℂ)+p.2*Complex.I := by
    apply Complex.ext <;> simp
  rw [he, kernelC, quad, quad, ← Complex.exp_add, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  linear_combination (r:ℂ)*p.2^2 * Complex.I_sq

lemma kernelC_int {r : ℝ} (hr : 0 < r) (a b : ℂ) : Integrable (kernelC r a b) := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integrable_comp
    (by unfold kernelC; fun_prop)]
  simp only [Function.comp_def, kernelC_split, Measure.volume_eq_prod]
  exact (integrable_cexp_quadratic (by simpa : 0 < (r:ℂ).re) _ _).mul_prod
    (integrable_cexp_quadratic (by simpa : 0 < (r:ℂ).re) _ _)

lemma kernelC_eval {r : ℝ} (hr : 0 < r) (a b : ℂ) :
    (∫ z, kernelC r a b z) = Real.pi/(r:ℂ)*Complex.exp (a*b/r) := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp' (kernelC r a b),
    Measure.volume_eq_prod]
  simp only [kernelC_split]
  rw [integral_prod_mul, integral_quad_real hr, integral_quad_real hr, mul_mul_mul_comm,
    ← Complex.exp_add, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
    Complex.ofReal_div]
  congr 2
  rw [mul_pow, Complex.I_sq]
  ring

lemma kernelC_vac (r : ℝ) (z : ℂ) :
    kernelC r 0 0 z = (Real.exp (-r*‖z‖^2) : ℂ) := by
  rw [kernelC, zero_mul, zero_mul, add_zero, add_zero, mul_assoc, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]

lemma gauss2_int {r : ℝ} (hr : 0 < r) :
    Integrable (fun z : ℂ => Real.exp (-r*‖z‖^2)) volume := by
  simpa only [kernelC_vac, RCLike.re_to_complex, Complex.ofReal_re] using (kernelC_int hr 0 0).re

def Evaluates {X : Type} [MeasureSpace X] (f : X → ℂ) (s : ℂ) : Prop :=
  Integrable f ∧ (∫ x, f x) = s

lemma Evaluates.plus {X : Type} [MeasureSpace X] {f g : X → ℂ} {s t : ℂ}
    (hf : Evaluates f s) (hg : Evaluates g t) : Evaluates (fun x => f x + g x) (s+t) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

lemma Evaluates.scale {X : Type} [MeasureSpace X] {f : X → ℂ} {s : ℂ}
    (hf : Evaluates f s) (t : ℂ) : Evaluates (fun x => t*f x) (t*s) :=
  ⟨hf.1.const_mul t, by rw [integral_const_mul, hf.2]⟩

lemma Evaluates.transfer {X : Type} [MeasureSpace X] {f g : X → ℂ} {s t : ℂ}
    (hf : Evaluates f s) (h : ∀ x, g x = f x) (e : t = s) : Evaluates g t := by
  rw [funext h,e]
  exact hf

lemma trace_pair {d : ℝ} (hd : 0 < d) (a b : Cloud) :
    Evaluates (fun z : ℂ => kernelC (d^2) 0 0 z *
      conj ⟪coh (d*z),valC a⟫_ℂ * ⟪coh (d*z),valC b⟫_ℂ)
      (Real.pi/(d:ℂ)^2 * ⟪valC a,valC b⟫_ℂ) := by
  induction a using cloud_ind with
  | add u v h k =>
    refine (h.plus k).transfer (fun x => ?_) ?_
    · rw [map_add, inner_add_right, map_add, mul_add, add_mul]
    · rw [map_add, inner_add_left, mul_add]
  | mk t z =>
    induction b using cloud_ind with
    | add u v h k =>
      refine (h.plus k).transfer (fun x => ?_) ?_
      · rw [map_add, inner_add_right, mul_add]
      · rw [map_add, inner_add_right, mul_add]
    | mk s w =>
      have hp : 0 < d^2 := by positivity
      have h : Evaluates (kernelC (d^2) (d*conj z) (d*w))
          (Real.pi/((d^2:ℝ):ℂ)*Complex.exp (d*conj z*(d*w)/((d^2:ℝ):ℂ))) :=
        ⟨kernelC_int hp _ _, kernelC_eval hp _ _⟩
      refine (h.scale (conj t*s)).transfer (fun x => ?_) ?_
      · simp only [map_smul, val_atom, inner_smul_right, coh_inner, map_mul, ← Complex.exp_conj,
          starRingEnd_self_apply, Complex.conj_ofReal, kernelC, zero_mul, add_zero]
        have idn : Complex.exp (-((d^2:ℝ):ℂ)*x*conj x + d*conj z*x + d*w*conj x) =
            Complex.exp (-((d^2:ℝ):ℂ)*x*conj x) * Complex.exp (d*x*conj z) *
              Complex.exp (d*conj x*w) := by
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring
        rw [idn]
        ring
      · rw [map_smul, map_smul, val_atom, val_atom, inner_smul_left, inner_smul_right,
          coh_inner, Complex.ofReal_pow, show (d:ℂ)*conj z*(d*w)/(d:ℂ)^2 = conj z*w by
            apply (div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hd.ne'))).mpr; ring]
        ring

lemma vac_product (a b : Cloud) (z : ℂ) :
    ⟪coh (rt*z),valC (vac a b)⟫_ℂ = ⟪coh z,valC a⟫_ℂ * ⟪coh z,valC b⟫_ℂ := by
  induction a using cloud_ind with
  | add u v h k =>
    rw [map_add, LinearMap.add_apply, map_add, inner_add_right, h, k, map_add, inner_add_right,
      add_mul]
  | mk t x =>
    induction b using cloud_ind with
    | add u v h k => rw [map_add, map_add, inner_add_right, h, k, map_add, inner_add_right, mul_add]
    | mk s y =>
      simp only [map_smul, LinearMap.smul_apply, vac_atom, val_atom, inner_smul_right, coh_inner,
        map_mul, Complex.conj_ofReal]
      rw [show (rt:ℂ)*conj z*((x+y)/rt) = conj z*x + conj z*y by
        rw [← mul_div_assoc, div_eq_iff crt]; ring, Complex.exp_add]
      ring

lemma trace_sq {d : ℝ} (hd : 0 < d) (a : Cloud) :
    let f := fun z : ℂ => Real.exp (-(d^2)*‖z‖^2) * ‖⟪coh (d*z),valC a⟫_ℂ‖^2
    Integrable f ∧ (∫ z, f z) = Real.pi/d^2 * ‖valC a‖^2 := by
  have h := trace_pair hd a a
  have e (x : ℂ) (y : ℂ) : kernelC (d^2) 0 0 x * conj y * y =
      ((Real.exp (-(d^2)*‖x‖^2)*‖y‖^2:ℝ):ℂ) := by
    rw [kernelC_vac, mul_assoc, mul_comm (conj y), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hv : ⟪valC a,valC a⟫_ℂ = (‖valC a‖:ℂ)^2 := inner_self_eq_norm_sq_to_K _
  simp only [e, hv] at h
  have ht := (integral_re h.1).trans (congrArg RCLike.re h.2)
  rw [← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at ht
  simpa only [RCLike.re_to_complex, Complex.ofReal_re] using And.intro h.1.re ht

lemma trace_two (a : Cloud) :
    Integrable (fun z => (hus z (valC a))^2) volume ∧
    (∫ z, (hus z (valC a))^2) = Real.pi * ‖valC a‖^2 := by
  have e (z : ℂ) (u : Data) : hus z u ^ 2 = Real.exp (-(1^2)*‖z‖^2) * ‖⟪coh z,u⟫_ℂ‖^2 := by
    rw [hus, mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  simp only [e]
  simpa only [Complex.ofReal_one, one_mul, one_pow, div_one] using trace_sq (by norm_num : (0:ℝ)<1) a

lemma trace_four (a : Cloud) :
    Integrable (fun z => (hus z (valC a))^4) volume ∧
    (∫ z, (hus z (valC a))^4) = Real.pi/2 * pVac (valC a) := by
  have e (z : ℂ) : hus z (valC a) ^ 4 =
      Real.exp (-(rt^2)*‖z‖^2) * ‖⟪coh (rt*z),valC (vac a a)⟫_ℂ‖^2 := by
    rw [vac_product, norm_mul, hus, mul_pow, ← sq,
      show ∀ x : ℝ, Real.exp x ^ 4 = Real.exp (x+x+x+x) by
        intro x; simp only [Real.exp_add]; ring]
    congr 1
    · rw [show rt^2 = 2 from Real.sq_sqrt (by norm_num)]
      congr 1
      ring
    · ring
  simp only [e,pVac_val]
  have h := trace_sq rt_pos (vac a a)
  rw [show (2:ℝ) = rt^2 from (Real.sq_sqrt (by norm_num)).symm]
  exact h

lemma trace_le (a : Cloud) {m : ℝ} (h : ∀ z, hus z (valC a) ≤ m) :
    pVac (valC a) ≤ 2*m^2*‖valC a‖^2 := by
  have ht := integral_mono (trace_four a).1 ((trace_two a).1.const_mul (m^2)) (fun z => by
    change hus z (valC a) ^ 4 ≤ m^2 * hus z (valC a)^2
    rw [show ∀ x : ℝ, x^4=x^2*x^2 by intro x; ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hus_nonneg _ _) (h z) _) (sq_nonneg _))
  rw [(trace_four a).2, integral_const_mul, (trace_two a).2] at ht
  apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
  linarith

lemma pVac_peak (u : Data) (hu : ‖u‖ = 1) (h : ∀ z, hus z u ≤ hus 0 u) :
    pVac u ≤ 2 * P0 u := by
  have k (v : Data) : pVac v ≤ 2*(‖v-u‖+hus 0 u)^2 * ‖v‖^2 := by
    refine dense_valC.induction_on (p := fun x => pVac x ≤ 2*(‖x-u‖+hus 0 u)^2*‖x‖^2) v
      (isClosed_le pVac_cont (by fun_prop)) (fun a => trace_le a (fun z => ?_))
    have ht := hus_subadd z (valC a-u) u
    rw [sub_add_cancel] at ht
    exact ht.trans (add_le_add (hus_le z _) (h z))
  simpa [P0, hus_zero, hu] using k u

/-! ## Reduction to the quartic estimate on a dense subspace -/

lemma transfer_J (g : Data → ℝ) (hg : Continuous g)
    (h : ∀ a, J (valC a) ≤ ENNReal.ofReal (g (valC a))) (v : Data) :
    J v ≤ ENNReal.ofReal (g v) := by
  by_contra! e
  obtain ⟨t,ht,hj⟩ := exists_between e
  have h₁ := (J_lsc.isOpen_preimage t)
  have h₂ := isOpen_lt (ENNReal.continuous_ofReal.comp hg) (continuous_const (y := t))
  obtain ⟨x,⟨hx,hx'⟩,a,rfl⟩ := dense_valC.inter_open_nonempty _ (h₁.inter h₂)
    ⟨v,hj,ht⟩
  exact (not_lt_of_ge (h a)) (lt_trans hx' hx)

lemma reduce_to_cloud {C : ℝ} (hc : 0 < C)
    (trial : J (coh 0) = ENNReal.ofReal C)
    (bound : ∀ a : Cloud, J (valC a) ≤ ENNReal.ofReal
      (C * (391/500*‖valC a‖^4 + 6/25*‖valC (vac a a)‖^2)))
    (u : Data) (hu : ‖u‖ = 1)
    (h : ∀ v : Data, ‖v‖ = 1 → objective v ≤ objective u) :
    EvenUpToTranslationAndModulation u := by
  have hb (v : Data) : J v ≤ ENNReal.ofReal (C*(391/500*‖v‖^4 + 6/25*pVac v)) := by
    exact transfer_J (fun x => C*(391/500*‖x‖^4 + 6/25*pVac x))
      (by have := pVac_cont; fun_prop) (fun a => by rw [pVac_val]; exact bound a) v
  have ht : ∀ v : Data, topAt v → C ≤ (J v).toReal := by
    intro v hv
    have hv' := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb v))
      (hv.2 _ coh_unit)
    rwa [trial, ENNReal.toReal_ofReal hc.le] at hv'
  let f := evolve (1/2) u
  have htop := top_flow u hu h
  obtain ⟨a,b,h₁,h₂⟩ := exists_center f htop.1
  have htop' := top_center a b htop
  have he : flip (center a b f) = center a b f :=
    force_even C hc pVac hb ht (fun x => sq_nonneg _) htop' _ (P0_le _)
      (pVac_peak _ htop'.1 h₂) (pVac_stretch _ h₁)
  apply center_flow_even (1/2) (a - 4*Real.pi*(1/2)*b) b
  rw [flow_center, sub_add_cancel, map_smul, he]

/-! ## Propagation of packets and restriction to the spatial diagonal -/

def rootAmp (b : ℂ) := ((Real.pi : ℂ)/b) ^ (1/2 : ℂ)
def freqB (b : ℂ) := (Real.pi:ℂ)^2/b
def freqC (b c : ℂ) := -(Real.pi:ℂ)*Complex.I*c/b
def freqD (b c d : ℂ) := d+c^2/(4*b)

lemma rootAmp_sq (b : ℂ) : rootAmp b ^ 2 = (Real.pi:ℂ)/b := by
  rw [rootAmp, ← Complex.cpow_mul_nat]
  norm_num

lemma freqB_pos {b : ℂ} (hb : 0 < b.re) : 0 < (freqB b).re := by
  rw [freqB, ← Complex.ofReal_pow, div_eq_mul_inv, Complex.re_ofReal_mul, Complex.inv_re]
  have hb' : b ≠ 0 := fun h => by rw [h] at hb; exact (lt_irrefl _ hb)
  exact mul_pos (by positivity) (div_pos hb (Complex.normSq_pos.mpr hb'))

lemma fourier_quad {b : ℂ} (hb : 0 < b.re) (c d : ℂ) (ξ : ℝ) :
    𝓕 (quad b c d) ξ = rootAmp b * quad (freqB b) (freqC b c) (freqD b c d) ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hb' : b ≠ 0 := fun h => by rw [h] at hb; exact (lt_irrefl _ hb)
  calc
    _ = ∫ x : ℝ, quad b (c-2*Real.pi*ξ*Complex.I) d x := by
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      dsimp only [quad, smul_eq_mul]
      rw [← Complex.exp_add]
      push_cast
      congr 1
      ring
    _ = _ := by
      unfold rootAmp freqB freqC freqD quad
      rw [integral_cexp_quadratic (by simpa : (-b).re < 0), neg_neg]
      congr 2
      rw [sub_sq, mul_pow, Complex.I_sq]
      ring

lemma F_quad (f : Data) (p b c d : ℂ) (hb : 0 < b.re)
    (h : ∀ᵐ x : ℝ, f x = p * quad b c d x) :
    ∀ᵐ ξ : ℝ, F f ξ = p * rootAmp b * quad (freqB b) (freqC b c) (freqD b c d) ξ := by
  let g := fun ξ => p * rootAmp b * quad (freqB b) (freqC b c) (freqD b c d) ξ
  have hg : MemLp g 2 volume := (quad_Lp (freqB_pos hb) _ _).const_mul _
  have hf : F f = hg.toLp g := by
    apply F_eq_of_integrable _ _ _ ((integrable_cexp_quadratic hb c d).const_mul p) h
    filter_upwards [hg.coeFn_toLp] with ξ hξ
    rw [hξ]
    change p * rootAmp b * _ = 𝓕 (fun x => p * quad b c d x) ξ
    rw [mul_assoc, ← fourier_quad hb, Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only [smul_eq_mul]; ring
  rw [hf]
  exact hg.coeFn_toLp

def lens (t : ℝ) : ℂ := 1+2*width*t*Complex.I
def rot (t : ℝ) : ℂ := conj (lens t) / lens t
def halfW : ℂ := width/2
def fW (t : ℝ) := freqB halfW * lens t
def dispers (t : ℝ) : ℂ := (amp:ℂ) * rootAmp halfW * rootAmp (fW t)
def beam (t : ℝ) (z : ℂ) (x : ℝ) := dispers t *
  quad (halfW/lens t) (wid*z/lens t) (-rot t*z^2/2) x

lemma lens_re (t : ℝ) : (lens t).re = 1 := by simp [lens]
lemma lens_ne (t : ℝ) : lens t ≠ 0 := by
  intro h
  have ht := lens_re t
  rw [h, Complex.zero_re] at ht
  exact zero_ne_one ht

lemma lens_conj (t : ℝ) : conj (lens t) = 2-lens t := by
  simp only [lens, map_add, map_one, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma halfW_ne : halfW ≠ 0 := div_ne_zero cwidth (by norm_num)
lemma cpi : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'

lemma fW_eq (t : ℝ) : fW t = freqB halfW + 4*(Real.pi:ℂ)^2*t*Complex.I := by
  rw [fW, lens, mul_add, mul_one, freqB, halfW]
  congr 1
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_eq_iff cwidth]
  ring

lemma fW_pos (t : ℝ) : 0 < (fW t).re := by
  rw [fW_eq, sq (Real.pi:ℂ)]
  simpa [Complex.mul_re, Complex.mul_im,halfW] using (freqB_pos width_half)

lemma forward_packet (t : ℝ) (z : ℂ) :
    ∀ᵐ ξ : ℝ, F (evolve t (coh z)) ξ = (amp:ℂ)*rootAmp halfW *
      quad (fW t) (freqC halfW (wid*z)) (freqD halfW (wid*z) (-z^2/2)) ξ := by
  have h := F_quad (coh z) amp halfW (wid*z) (-z^2/2) width_half (coh_ae z)
  filter_upwards [flow_F t (coh z),h] with ξ hx hg
  rw [hx, hg, mul_left_comm, phase, quad, quad, ← Complex.exp_add, fW_eq]
  push_cast
  congr 2
  ring

lemma back_params {l : ℂ} (hl : l ≠ 0) (z : ℂ) :
    freqB (freqB halfW*l) = halfW/l ∧
    -freqC (freqB halfW*l) (freqC halfW (wid*z)) = wid*z/l ∧
    freqD (freqB halfW*l) (freqC halfW (wid*z)) (freqD halfW (wid*z) (-z^2/2)) =
      -((2-l)/l)*z^2/2 := by
  have hb := halfW_ne
  have hp := cpi
  have hw : (wid:ℂ)^2 = 4*halfW := by rw [wid_sq, halfW]; ring
  unfold freqB freqC freqD
  refine ⟨?_,?_,?_⟩
  · field_simp
  · field_simp
    ring_nf
    simp [Complex.I_sq]
  · simp only [div_pow, mul_pow, Complex.I_sq, hw, neg_sq]
    field_simp
    ring

lemma beam_ae (t : ℝ) (z : ℂ) :
    ∀ᵐ x : ℝ, evolve t (coh z) x = beam t z x := by
  have h := F_quad (F (evolve t (coh z))) (amp*rootAmp halfW) (fW t) _ _
    (fW_pos t) (forward_packet t z)
  have h' : flip (F (F (evolve t (coh z)))) = evolve t (coh z) := by
    rw [← inverse_flip, F.symm_apply_apply]
  have k := flip_ae (F (F (evolve t (coh z))))
  rw [h'] at k
  obtain ⟨e₁,e₂,e₃⟩ := back_params (lens_ne t) z
  filter_upwards [k, (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h]
    with x hx hy
  rw [hx,hy,beam,dispers,rot,lens_conj,fW,e₁,e₃,quad,quad,Complex.ofReal_neg,neg_sq,
    ← neg_mul_eq_mul_neg, ← neg_mul,e₂]
lemma dispers_square (t : ℝ) : dispers t ^ 2 = (amp:ℂ)^2/lens t := by
  have hl := lens_ne t
  have hp := cpi
  have hb := halfW_ne
  rw [dispers,mul_pow,mul_pow,rootAmp_sq,rootAmp_sq,fW,freqB]
  field_simp

lemma dispers_norm (t : ℝ) : ‖dispers t‖^2 = amp^2/‖lens t‖ := by
  rw [← norm_pow, dispers_square, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma beam_prod (t : ℝ) (z w : ℂ) (x : ℝ) :
    beam t z x * beam t w x = dispers t *
      (Complex.exp (-rot t * ((z-w)/rt)^2 / 2) * beam t ((z+w)/rt) (rt*x)) := by
  unfold beam quad
  rw [mul_mul_mul_comm, mul_left_comm (Complex.exp _), ← mul_assoc (dispers t) (dispers t), ← Complex.exp_add,
    ← Complex.exp_add, Complex.ofReal_mul]
  congr 2
  rw [mul_pow (rt:ℂ), rt_sq, div_pow, div_pow, rt_sq]
  have e (a : ℂ) : (wid:ℂ)*((z+w)/rt)/lens t*(rt*a) = (wid:ℂ)*(z+w)/lens t*a := by
    have hl := lens_ne t
    have ht := crt
    field_simp
  rw [e]
  ring

def diagC (r : ℂ) : Cloud →ₗ[ℂ] Cloud →ₗ[ℂ] Cloud := Finsupp.linearCombination ℂ
  (fun z => Finsupp.linearCombination ℂ
    (fun w => Complex.exp (-r*((z-w)/rt)^2/2) • atom ((z+w)/rt)))

def diagonal (r : ℂ) (a b : Cloud) := valC (diagC r a b)

lemma diag_atom (r z w : ℂ) :
    diagC r (atom z) (atom w) = Complex.exp (-r*((z-w)/rt)^2/2) • atom ((z+w)/rt) := by
  simp [diagC, atom, Finsupp.linearCombination_single]

lemma diagonal_cont (a b : Cloud) : Continuous (fun r => diagonal r a b) := by
  unfold diagonal
  induction a using cloud_ind with
  | add u v h k =>
    simp only [map_add, LinearMap.add_apply]
    exact h.add k
  | mk s z =>
    induction b using cloud_ind with
    | add u v h k =>
      simp only [map_add]
      exact h.add k
    | mk t w =>
      simp only [map_smul, LinearMap.smul_apply, diag_atom, val_atom]
      fun_prop

lemma flow_cloud_prod (t : ℝ) (a b : Cloud) :
    ∀ᵐ x : ℝ, evolve t (valC a) x * evolve t (valC b) x =
      dispers t * evolve t (diagonal (rot t) a b) (rt*x) := by
  have q := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) rt_pos.ne'
  have s (u v : Data) : ∀ᵐ x : ℝ, (u+v) (rt*x) = u (rt*x) + v (rt*x) :=
    q.ae (Lp.coeFn_add u v)
  have r (c : ℂ) (u : Data) : ∀ᵐ x : ℝ, (c • u) (rt*x) = c * u (rt*x) :=
    q.ae (Lp.coeFn_smul c u)
  unfold diagonal
  induction a using cloud_ind with
  | add u v h k =>
    simp only [map_add, LinearMap.add_apply, flow_linear]
    filter_upwards [h,k, Lp.coeFn_add (evolve t (valC u)) (evolve t (valC v)),
      s (evolve t (diagonal (rot t) u b)) (evolve t (diagonal (rot t) v b))] with x hx hy he hf
    unfold diagonal at hf
    rw [he,Pi.add_apply,add_mul,hx,hy,hf,mul_add]
  | mk c z =>
    induction b using cloud_ind with
    | add u v h k =>
      simp only [map_add, flow_linear]
      filter_upwards [h,k, Lp.coeFn_add (evolve t (valC u)) (evolve t (valC v)),
        s (evolve t (diagonal (rot t) (c • atom z) u)) (evolve t (diagonal (rot t) (c • atom z) v))]
        with x hx hy he hf
      unfold diagonal at hf
      rw [he,Pi.add_apply,mul_add,hx,hy,hf,mul_add]
    | mk d w =>
      let y : ℂ := (z+w)/rt
      let e := Complex.exp (-rot t*((z-w)/rt)^2/2)
      simp only [map_smul, LinearMap.smul_apply, diag_atom, val_atom, flow_smul]
      filter_upwards [Lp.coeFn_smul c (evolve t (coh z)), Lp.coeFn_smul d (evolve t (coh w)),
        r d (c • e • evolve t (coh y)), r c (e • evolve t (coh y)), r e (evolve t (coh y)),
        beam_ae t z, beam_ae t w, q.ae (beam_ae t y)] with x h k j i l m n o
      change evolve t (coh y) (rt*x) = _ at o
      change _ = dispers t * (d • c • e • evolve t (coh y) : Data) (rt*x)
      rw [h,k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, j,i,l,m,n,o,
        mul_mul_mul_comm c, beam_prod]
      change _ = dispers t * (d * (c * (e * beam t y (rt*x))))
      unfold y e
      ring

lemma lintegral_sq (u : Data) : (∫⁻ x : ℝ, ‖u x‖ₑ ^ 2) = ‖u‖ₑ ^ 2 := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul_natCast]
  norm_num

lemma lintegral_scaled_sq (u : Data) :
    (∫⁻ x : ℝ, ‖u (rt*x)‖ₑ^2) = ENNReal.ofReal (rt⁻¹) * ‖u‖ₑ^2 := by
  have q := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) rt_pos.ne'
  have h : AEMeasurable (fun x => ‖u x‖ₑ^2) (Measure.map (fun x : ℝ => rt • x) volume) :=
    ((Lp.aestronglyMeasurable u).aemeasurable.enorm.pow_const _).mono_ac q.absolutelyContinuous
  change (∫⁻ x : ℝ, ‖u (rt • x)‖ₑ^2) = _
  rw [← lintegral_map' h q.measurable.aemeasurable, Measure.map_addHaar_smul _ rt_pos.ne',
    Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr rt_pos), lintegral_smul_measure,
    lintegral_sq, smul_eq_mul]

def rate (t : ℝ) := amp^2 / (rt * ‖lens t‖)

lemma rate_pos (t : ℝ) : 0 < rate t := by
  unfold rate
  have := amp_pos
  have := rt_pos
  have := norm_pos_iff.mpr (lens_ne t)
  positivity

lemma slice_diagonal (t : ℝ) (a : Cloud) :
    slice (evolve t (valC a)) =
    ENNReal.ofReal (rate t * ‖diagonal (rot t) a a‖^2) := by
  let v := evolve t (diagonal (rot t) a a)
  calc
    _ = ∫⁻ x : ℝ, ‖dispers t‖ₑ^2 * ‖v (rt*x)‖ₑ^2 := by
      apply lintegral_congr_ae
      filter_upwards [flow_cloud_prod t a a] with x hx
      change _ = ‖dispers t‖ₑ^2 * ‖evolve t (diagonal (rot t) a a) (rt*x)‖ₑ^2
      rw [← mul_pow, ← enorm_mul, ← hx, enorm_mul]
      ring
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_scaled_sq,
        ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), dispers_norm,
        ← ENNReal.ofReal_mul (by exact inv_nonneg.mpr rt_pos.le),
        ← ENNReal.ofReal_mul (by positivity), show ‖v‖ = _ from flow_norm t (diagonal (rot t) a a)]
      unfold rate
      congr 1
      ring

/-! ## Change of time variable and the Gaussian trial value -/

def angle : ℝ := Real.arctan width
def tau (x : ℝ) : ℝ := Real.tan x/(2*width)+1/2
def tauD (x : ℝ) : ℝ := (1/Real.cos x^2)/(2*width)
def arc := Set.Icc (-angle) angle
def secA (x : ℝ) : ℝ := 1/Real.cos x

lemma angle_pos : 0 < angle := Real.arctan_pos.mpr width_pos
lemma angle_lt : angle < Real.pi/2 := Real.arctan_lt_pi_div_two _
lemma arc_eq : Set.uIcc (-angle) angle = arc := Set.uIcc_of_le (neg_le_self angle_pos.le)

lemma cos_pos {x : ℝ} (hx : x ∈ arc) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨(neg_lt_neg angle_lt).trans_le hx.1, hx.2.trans_lt angle_lt⟩

lemma secA_pos {x : ℝ} (hx : x ∈ arc) : 0 < secA x := one_div_pos.mpr (cos_pos hx)
lemma secA_cont : ContinuousOn secA arc :=
  continuousOn_const.div Real.continuous_cos.continuousOn (fun _ h => (cos_pos h).ne')

lemma secA_int : IntegrableOn secA arc :=
  secA_cont.integrableOn_compact isCompact_Icc

lemma tau_lo : tau (-angle) = 0 := by
  rw [tau, angle, Real.tan_neg, Real.tan_arctan]
  field_simp [width_pos.ne']
  ring

lemma tau_hi : tau angle = 1 := by
  rw [tau, angle, Real.tan_arctan]
  field_simp [width_pos.ne']
  ring

lemma tau_deriv {x : ℝ} (hx : x ∈ arc) : HasDerivAt tau (tauD x) x :=
  ((Real.hasDerivAt_tan (cos_pos hx).ne').div_const (2*width)).add_const (1/2)

lemma tauD_cont : ContinuousOn tauD arc := by
  exact (continuousOn_const.div (Real.continuous_cos.pow 2).continuousOn
    (fun _ h => pow_ne_zero 2 (cos_pos h).ne')).div_const _

lemma lens_tau {x : ℝ} (hx : x ∈ arc) :
    lens (tau x + -(1/2)) = phase x / Real.cos x := by
  rw [lens, tau, add_neg_cancel_right, phase, Complex.exp_mul_I, Real.tan_eq_sin_div_cos,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  have hc := Complex.ofReal_ne_zero.mpr (cos_pos hx).ne'
  rw [← Complex.ofReal_cos]
  have hk := cwidth
  field_simp

lemma rot_tau {x : ℝ} (hx : x ∈ arc) :
    rot (tau x + -(1/2)) = phase (-2*x) := by
  rw [rot, lens_tau hx, map_div₀, Complex.conj_ofReal, conj_phase, div_div_div_cancel_right₀
    (Complex.ofReal_ne_zero.mpr (cos_pos hx).ne'), div_eq_iff (show phase x ≠ 0 from Complex.exp_ne_zero _),
    ← phase_add, show -2*x+x = -x by ring]

def baseWt := amp^2/(rt*(2*width))
lemma baseWt_pos : 0 < baseWt := by
  have := width_pos
  have := rt_pos
  have := amp_pos
  unfold baseWt
  positivity

lemma rate_tau {x : ℝ} (hx : x ∈ arc) :
    rate (tau x + -(1/2))*tauD x = baseWt * secA x := by
  rw [rate,lens_tau hx,norm_div,phase_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cos_pos hx),
    tauD,baseWt,secA]
  have hc := (cos_pos hx).ne'
  field_simp

def arcNorm (a : Cloud) (x : ℝ) := ‖diagonal (phase (-2*x)) a a‖^2
def arcValue (a : Cloud) := ∫ x in arc, secA x * arcNorm a x
def timeSlice (a : Cloud) (t : ℝ) :=
  rate (t + -(1/2)) * ‖diagonal (rot (t + -(1/2))) a a‖^2

lemma arcNorm_cont (a : Cloud) : Continuous (arcNorm a) :=
  ((diagonal_cont a a).comp (by unfold phase; fun_prop : Continuous (fun x : ℝ => phase (-2*x)))).norm.pow _

lemma timeSlice_cont (a : Cloud) : Continuous (timeSlice a) := by
  have h : Continuous lens := by unfold lens; fun_prop
  have h₁ : Continuous rot := by unfold rot; exact (continuous_star.comp h).div h lens_ne
  have h₂ : Continuous rate :=
    continuous_const.div (continuous_const.mul h.norm) (fun t =>
      mul_ne_zero rt_pos.ne' (norm_ne_zero_iff.mpr (lens_ne t)))
  have hd := (diagonal_cont a a).comp h₁
  exact (h₂.mul (hd.norm.pow 2)).comp (continuous_id.add continuous_const)

lemma arc_time (a : Cloud) :
    (∫ t in Set.Icc (0:ℝ) 1, timeSlice a t) = baseWt * arcValue a := by
  have h := intervalIntegral.integral_comp_mul_deriv
    (a := -angle) (b := angle) (f := tau) (f' := tauD)
    (fun x hx => tau_deriv (arc_eq ▸ hx)) (arc_eq.symm ▸ tauD_cont) (timeSlice_cont a)
  rw [tau_lo, tau_hi, intervalIntegral.integral_of_le (neg_le_self angle_pos.le),
    intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc] at h
  rw [← h, arcValue, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  change timeSlice a (tau x) * tauD x = _
  rw [timeSlice, rot_tau hx, mul_right_comm, rate_tau hx, mul_assoc]
  rfl

lemma J_arc (a : Cloud) :
    J (valC a) = ENNReal.ofReal (baseWt * arcValue a) := by
  rw [← arc_time, ofReal_integral_eq_lintegral_ofReal
    ((timeSlice_cont a).integrableOn_Icc) (Eventually.of_forall fun x =>
      show 0 ≤ timeSlice a x from mul_nonneg (rate_pos _).le (sq_nonneg _))]
  apply lintegral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change slice (evolve x (evolve (-(1/2)) (valC a))) = ENNReal.ofReal (timeSlice a x)
  rw [← flow_add, slice_diagonal]
  rfl

def area : ℝ := Real.log (34/5)
lemma area_pos : 0 < area := Real.log_pos (by norm_num)
def trialVal := baseWt * (2*area)
lemma trialVal_pos : 0 < trialVal := mul_pos baseWt_pos (by have := area_pos; positivity)

lemma width_sqrt : Real.sqrt (1+width^2) = 1181/340 := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 1181/340)).mp
  rw [Real.sq_sqrt (by positivity)]
  norm_num [width]

lemma cos_angle : Real.cos angle = 340/1181 := by
  rw [angle, Real.cos_arctan,width_sqrt]
  norm_num

lemma sin_angle : Real.sin angle = 1131/1181 := by
  rw [angle, Real.sin_arctan,width_sqrt]
  norm_num [width]

lemma secA_bound {x : ℝ} (h : x ∈ arc) : secA x ≤ 1181/340 := by
  have hc : Real.cos angle ≤ Real.cos x := by
    rw [← Real.cos_abs x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [angle_lt,Real.pi_pos])
      (abs_le.mpr h)
  rw [cos_angle] at hc
  rw [secA, div_le_iff₀ (cos_pos h)]
  linarith

lemma arc_FTC {f g : ℝ → ℝ} (h : ∀ x ∈ arc, HasDerivAt f (g x) x) (hg : ContinuousOn g arc) :
    (∫ x in arc, g x) = f angle - f (-angle) := by
  have h1 : IntervalIntegrable g volume (-angle) angle :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (neg_le_self angle_pos.le)).mpr
      (hg.integrableOn_compact isCompact_Icc)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => h x (arc_eq ▸ hx)) h1
  rwa [intervalIntegral.integral_of_le (neg_le_self angle_pos.le), setIntegral_congr_set Ioc_ae_eq_Icc] at e

lemma sec_anti {x : ℝ} (hx : x ∈ arc) :
    HasDerivAt (fun y => Real.log ((1+Real.sin y)/Real.cos y)) (secA x) x := by
  have hc := cos_pos hx
  have h₁ : 0 < 1 + Real.sin x := by
    nlinarith [Real.sin_sq_add_cos_sq x, sq_pos_of_pos hc]
  have h := (((Real.hasDerivAt_sin x).const_add 1).div (Real.hasDerivAt_cos x) hc.ne').log
    (div_pos h₁ hc).ne'
  convert h using 1 <;> try rfl
  simp only [secA, Pi.div_apply]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq x]

lemma sec_total : (∫ x in arc, secA x) = 2*area := by
  rw [arc_FTC (fun _ hx => sec_anti hx) secA_cont, Real.sin_neg, Real.cos_neg, cos_angle, sin_angle]
  rw [show (1+(1131:ℝ)/1181)/(340/1181) = 34/5 by norm_num,
    show (1+ -((1131:ℝ)/1181))/(340/1181) = (34/5)⁻¹ by norm_num, Real.log_inv, area]
  ring

lemma J_trial : J (coh 0) = ENNReal.ofReal trialVal := by
  rw [← val_atom, J_arc]
  have e (x : ℝ) : arcNorm (atom 0) x = 1 := by
    simp only [arcNorm, diagonal, diag_atom, map_smul, val_atom]
    simp [coh_unit]
  simp only [trialVal, arcValue, e, mul_one, sec_total]

/-! ## Passage from finite trigonometric sums to the full inequality -/

def divisor (n : ℕ) : ℝ := (-2:ℝ)^n * n.factorial
def weight (n : ℕ) : ℝ := divisor n ^ 2 / (2*n).factorial
def mode (a b : Cloud) (n : ℕ) : Data := (divisor n : ℂ)⁻¹ • rel (2*n) a b

lemma divisor_ne (n : ℕ) : divisor n ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
lemma weight_pos (n : ℕ) : 0 < weight n :=
  div_pos (sq_pos_of_ne_zero (divisor_ne _)) (by positivity)

lemma weight_succ (n : ℕ) : weight (n+1) = weight n * ((2*n+2)/(2*(n:ℝ)+1)) := by
  unfold weight divisor
  rw [show 2*(n+1)=2*n+1+1 by omega, Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n),
    Nat.factorial_succ n, pow_succ]
  push_cast
  field_simp
  ring

lemma weight_mono : Monotone weight := by
  apply monotone_nat_of_le_succ
  intro n
  rw [weight_succ]
  apply le_mul_of_one_le_right (weight_pos n).le
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma mode_energy (a b : Cloud) (n : ℕ) :
    weight n * ‖mode a b n‖^2 = ‖rel (2*n) a b‖^2 / ((2*n).factorial:ℝ) := by
  rw [weight, mode, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, mul_pow,
    inv_pow, sq_abs]
  have := divisor_ne n
  field_simp

lemma mode_sum (a b : Cloud) (s : Finset ℕ) :
    ∑ n ∈ s, weight n * ‖mode a b n‖^2 ≤ ‖valC a‖^2 * ‖valC b‖^2 := by
  simp_rw [mode_energy]
  have h := has_rel a b
  rw [← h.tsum_eq]
  have g := h.summable.sum_le_tsum (s.image (fun n => 2*n)) (fun i _ => by positivity)
  rwa [Finset.sum_image (fun i _ j _ he => by omega)] at g

lemma mode_zero (a b : Cloud) : mode a b 0 = valC (vac a b) := by
  simp [mode, divisor, rel_vac]

lemma mode_sum_atom (r z w : ℂ) :
    HasSum (fun n => r^n • mode (atom z) (atom w) n) (diagonal r (atom z) (atom w)) := by
  simp only [mode, rel_atom, diagonal, diag_atom, map_smul, val_atom, smul_smul]
  convert (exp_series (-r * ((z-w)/rt)^2 / 2)).smul_const (coh ((z+w)/rt)) using 1
  funext n
  congr 1
  unfold divisor
  push_cast
  rw [pow_mul, show -r*((z-w)/rt)^2/2 = (r/(-2))*((z-w)/rt)^2 by ring, mul_pow (r/(-2)),
    div_pow r, mul_inv]
  ring

lemma mode_exp (a b : Cloud) (r : ℂ) :
    HasSum (fun n => r^n • mode a b n) (diagonal r a b) := by
  unfold mode diagonal
  induction a using cloud_ind with
  | add u v h k =>
    simpa only [map_add, LinearMap.add_apply, smul_add] using h.add k
  | mk t z =>
    induction b using cloud_ind with
    | add u v h k =>
      simpa only [map_add, smul_add] using h.add k
    | mk s w =>
      simp only [map_smul, LinearMap.smul_apply]
      convert ((mode_sum_atom r z w).const_smul t).const_smul s using 1 <;> try rfl
      funext n
      simp only [mode,smul_smul]
      congr 1
      ring

def polyV (N : ℕ) (v : ℕ → Data) (x : ℝ) :=
  ∑ n ∈ Finset.range N, phase (-2*x)^n • v n

def arcEnergy (N : ℕ) (v : ℕ → Data) :=
  (∫ x in arc, secA x * ‖polyV N v x‖^2) / (2*area)

lemma polyV_cont (N : ℕ) (v : ℕ → Data) : Continuous (polyV N v) := by
  unfold polyV phase
  fun_prop

lemma arc_line (f : ℝ → Data) (h : Continuous f) :
    ENNReal.ofReal (∫ x in arc, secA x * ‖f x‖^2) =
      ∫⁻ x in arc, ENNReal.ofReal (secA x * ‖f x‖^2) := by
  apply ofReal_integral_eq_lintegral_ofReal
  · exact (secA_cont.mul (h.norm.pow 2).continuousOn).integrableOn_compact isCompact_Icc
  · filter_upwards [ae_restrict_mem (show MeasurableSet arc from measurableSet_Icc)] with x hx
    exact mul_nonneg (secA_pos hx).le (sq_nonneg _)

lemma arc_fatou (a : Cloud) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ᶠ N in atTop, arcEnergy N (mode a a) ≤ d) :
    arcValue a ≤ 2*area*d := by
  have ha := area_pos
  let g := fun (N : ℕ) (x : ℝ) => ENNReal.ofReal (secA x * ‖polyV N (mode a a) x‖^2)
  have hm : ∀ n, Measurable (g n) := fun n =>
    ENNReal.measurable_ofReal.comp ((measurable_const.div Real.continuous_cos.measurable).mul
      ((polyV_cont n _).norm.pow 2).measurable)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  have hc : Continuous (fun x : ℝ => diagonal (phase (-2*x)) a a) :=
    (diagonal_cont a a).comp (by unfold phase; fun_prop : Continuous (fun x : ℝ => phase (-2*x)))
  unfold arcValue arcNorm
  rw [arc_line _ hc]
  apply le_trans _ (le_trans (lintegral_liminf_le (μ := volume.restrict arc) (u := atTop) hm) ?_)
  · refine lintegral_mono fun x => le_of_eq ?_
    exact (ENNReal.tendsto_ofReal (tendsto_const_nhds.mul
      ((mode_exp a a (phase (-2*x))).tendsto_sum_nat.norm.pow 2))).liminf_eq.symm
  · refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [h] with n hn
    change (∫⁻ x in arc, ENNReal.ofReal (secA x * ‖polyV n (mode a a) x‖^2)) ≤ _
    rw [← arc_line _ (polyV_cont _ _)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < 2*area)).mp hn

def targetRHS (N : ℕ) (v : ℕ → Data) :=
  391/500 * (∑ n ∈ Finset.range N, weight n * ‖v n‖^2) + 6/25 * ‖v 0‖^2

lemma reduce_to_forms {L : ℕ} (Q : (ℕ → Data) → ℝ)
    (pos : ∀ a : Cloud, 0 ≤ Q (mode a a))
    (ub : ∀ N, L ≤ N → ∀ v, arcEnergy N v + Q v ≤ targetRHS N v)
    (u : Data) (hu : ‖u‖ = 1)
    (h : ∀ v : Data, ‖v‖ = 1 → objective v ≤ objective u) :
    EvenUpToTranslationAndModulation u := by
  refine reduce_to_cloud trialVal_pos J_trial (fun a => ?_) u hu h
  rw [J_arc, trialVal, mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ baseWt_pos.le
  apply arc_fatou _ _ (by positivity)
  filter_upwards [eventually_ge_atTop L] with n hn
  have h1 := ub n hn (mode a a)
  rw [targetRHS, mode_zero] at h1
  linarith only [pos a, mode_sum a a (Finset.range n), h1]

/-! ## Gaussian moments and the nonnegative correction -/

def gaussMon (m n : ℕ) (a b z : ℂ) := z^m * conj z^n * kernelC 1 a b z
def gaussCap (d : ℝ) (z : ℂ) := Real.exp (d^2/2) * Real.exp (-(1/2)*‖z‖^2)

lemma gaussCap_int (d : ℝ) : Integrable (gaussCap d) :=
  (gauss2_int (by norm_num : (0:ℝ) < 1/2)).const_mul _

lemma gaussMon_meas (m n : ℕ) (a b : ℂ) : AEStronglyMeasurable (gaussMon m n a b) volume := by
  unfold gaussMon kernelC
  fun_prop

lemma gaussMon_bound (m n : ℕ) (a b z : ℂ) {d : ℝ}
    (hd : (m:ℝ)+n+‖a‖+‖b‖ ≤ d) : ‖gaussMon m n a b z‖ ≤ gaussCap d z := by
  have hr : ‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
  have ha := Complex.re_le_norm (a*z)
  have hb := Complex.re_le_norm (b*conj z)
  rw [norm_mul] at ha
  rw [norm_mul, RCLike.norm_conj] at hb
  rw [gaussMon, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj, kernelC,
    Complex.norm_exp, gaussCap, ← Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hr m)
    (pow_le_pow_left₀ (norm_nonneg _) hr n) (by positivity) (by positivity))
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    Complex.ofReal_one, neg_one_mul, neg_mul, Complex.mul_conj, Complex.add_re,
    Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  nlinarith [mul_le_mul_of_nonneg_right hd (norm_nonneg z), sq_nonneg (d-‖z‖)]

lemma gaussMon_int (m n : ℕ) (a b : ℂ) : Integrable (gaussMon m n a b) :=
  (gaussCap_int (m+n+‖a‖+‖b‖)).mono' (gaussMon_meas _ _ _ _)
    (Eventually.of_forall fun z => gaussMon_bound _ _ _ _ z le_rfl)

def gaussMoment (m n : ℕ) (a b : ℂ) := ∫ z : ℂ, gaussMon m n a b z

lemma gaussMoment_left (m n : ℕ) (a b : ℂ) :
    HasDerivAt (fun x => gaussMoment m n x b) (gaussMoment (m+1) n a b) a := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x => gaussMon m n x b) (F' := fun x => gaussMon (m+1) n x b)
    (Metric.ball_mem_nhds a zero_lt_one) (Eventually.of_forall fun _ => gaussMon_meas _ _ _ _)
    (gaussMon_int _ _ _ _) (gaussMon_meas _ _ _ _) ?_
    (gaussCap_int (m+n+‖a‖+‖b‖+2)) ?_).2
  · refine Eventually.of_forall fun z x hx => gaussMon_bound _ _ _ _ z ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx
    push_cast
    linarith [norm_le_norm_sub_add x a]
  · refine Eventually.of_forall fun z x _ => ?_
    have h := (((hasDerivAt_const x (-(↑(1:ℝ):ℂ)*z*conj z)).add
      ((hasDerivAt_id' x).mul_const z)).add_const (b*conj z)).cexp.const_mul (z^m*conj z^n)
    convert h using 1 <;> try rfl
    unfold gaussMon kernelC
    rw [pow_succ, Pi.add_apply]
    ring

lemma gaussMoment_right (m n : ℕ) (a b : ℂ) :
    HasDerivAt (fun x => gaussMoment m n a x) (gaussMoment m (n+1) a b) b := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x => gaussMon m n a x) (F' := fun x => gaussMon m (n+1) a x)
    (Metric.ball_mem_nhds b zero_lt_one) (Eventually.of_forall fun _ => gaussMon_meas _ _ _ _)
    (gaussMon_int _ _ _ _) (gaussMon_meas _ _ _ _) ?_
    (gaussCap_int (m+n+‖a‖+‖b‖+2)) ?_).2
  · refine Eventually.of_forall fun z x hx => gaussMon_bound _ _ _ _ z ?_
    rw [Metric.mem_ball, dist_eq_norm] at hx
    push_cast
    linarith [norm_le_norm_sub_add x b]
  · refine Eventually.of_forall fun z x _ => ?_
    have h := ((hasDerivAt_const x (-(↑(1:ℝ):ℂ)*z*conj z + a*z)).add
      ((hasDerivAt_id' x).mul_const (conj z))).cexp.const_mul (z^m*conj z^n)
    convert h using 1 <;> try rfl
    unfold gaussMon kernelC
    rw [pow_succ, Pi.add_apply]
    ring

lemma gaussMoment_left_only (m : ℕ) (a b : ℂ) :
    gaussMoment m 0 a b = Real.pi * (b^m * Complex.exp (a*b)) := by
  induction m generalizing a with
  | zero =>
    simp only [gaussMoment, gaussMon, pow_zero, one_mul]
    rw [kernelC_eval (by norm_num)]
    simp
  | succ m h =>
    have e := gaussMoment_left m 0 a b
    simp_rw [h] at e
    have d := (((hasDerivAt_id' a).mul_const b).cexp.const_mul (b^m)).const_mul (Real.pi:ℂ)
    rw [e.unique d, pow_succ]
    ring

lemma exp_iter (n : ℕ) (a b : ℂ) :
    iteratedDeriv n (fun x => Complex.exp (a*x)) b = a^n * Complex.exp (a*b) := by
  induction n generalizing b with
  | zero => simp
  | succ n h =>
    rw [iteratedDeriv_succ, funext h]
    rw [(((hasDerivAt_id' b).const_mul a).cexp.const_mul (a^n)).deriv, pow_succ]
    ring

lemma gaussMoment_formula (m n : ℕ) (a b : ℂ) :
    gaussMoment m n a b = Real.pi * ∑ k ∈ Finset.range (n+1),
      (n.choose k:ℂ) * (m.descFactorial k:ℂ) *
        (b^(m-k) * a^(n-k) * Complex.exp (a*b)) := by
  have e (l : ℕ) : (fun x => gaussMoment m l a x) =
      iteratedDeriv l (fun x => (Real.pi:ℂ) * (x^m * Complex.exp (a*x))) := by
    induction l with
    | zero =>
      rw [iteratedDeriv_zero]
      exact funext fun b => gaussMoment_left_only _ _ _
    | succ l h =>
      rw [iteratedDeriv_succ, ← h]
      exact funext fun b => (gaussMoment_right m l a b).deriv.symm
  have h := congrFun (e n) b
  rw [h, iteratedDeriv_const_mul _ (by fun_prop)]
  congr 1
  change iteratedDeriv n ((fun x : ℂ => x^m) * fun x => Complex.exp (a*x)) b = _
  rw [iteratedDeriv_mul (by fun_prop) (by fun_prop)]
  apply Finset.sum_congr rfl
  intro k _
  rw [iteratedDeriv_pow, exp_iter]
  ring

def tilted (z : ℂ) : Cloud →ₗ[ℂ] Data := Finsupp.linearCombination ℂ
  (fun w => Complex.exp (conj z*w/rt) • coh w)

def chiC (a b : Cloud) (z : ℂ) : ℂ := ⟪tilted z a, tilted (-z) b⟫_ℂ

lemma chiC_neg (a : Cloud) (z : ℂ) : chiC a a (-z) = conj (chiC a a z) := by
  rw [chiC, neg_neg, chiC, inner_conj_symm]

lemma chiC_atom (x y z : ℂ) :
    chiC (atom x) (atom y) z = Complex.exp (conj x*y + (z*conj x-conj z*y)/rt) := by
  simp only [chiC, tilted, atom, Finsupp.linearCombination_single, one_smul, inner_smul_left,
    inner_smul_right, coh_inner, ← Complex.exp_conj, ← Complex.exp_add, map_div₀,
    Complex.conj_ofReal, map_mul, map_neg, starRingEnd_self_apply]
  congr 1
  ring

def mcoef (m n k : ℕ) : ℕ := n.choose k * m.descFactorial k

def pairMom (m n : ℕ) (a b c d : Cloud) : ℂ :=
  ∑ k ∈ Finset.range (n+1),
    (mcoef m n k:ℂ) * (-1:ℂ)^(m-k) * ⟪rel (n-k) a b,rel (m-k) c d⟫_ℂ

lemma chiC_pair (u v x y z : ℂ) :
    chiC (atom u) (atom x) z * chiC (atom v) (atom y) (-z) =
      Complex.exp (conj u*x + conj v*y) *
        Complex.exp (conj ((u-v)/rt)*z + (-((x-y)/rt))*conj z) := by
  rw [chiC_atom,chiC_atom,← Complex.exp_add, ← Complex.exp_add, map_neg, map_div₀,
    map_sub, Complex.conj_ofReal]
  congr 1
  ring

lemma pairMom_atom (m n : ℕ) (u v x y : ℂ) :
    Evaluates (fun z => gaussMon m n 0 0 z *
      (chiC (atom u) (atom x) z * chiC (atom v) (atom y) (-z)))
      (Real.pi * pairMom m n (atom u) (atom v) (atom x) (atom y)) := by
  let a := conj ((u-v)/rt)
  let b := -((x-y)/rt)
  have h : Evaluates (gaussMon m n a b) (gaussMoment m n a b) := ⟨gaussMon_int _ _ _ _,rfl⟩
  refine (h.scale (Complex.exp (conj u*x+conj v*y))).transfer (fun z => ?_) ?_
  · rw [chiC_pair, gaussMon, gaussMon, kernelC, kernelC]
    simp only [zero_mul, add_zero]
    rw [show Complex.exp (-((1:ℝ):ℂ)*z*conj z + a*z+b*conj z) =
      Complex.exp (-((1:ℝ):ℂ)*z*conj z)*Complex.exp (a*z+b*conj z) by
        rw [← Complex.exp_add,add_assoc]]
    unfold a b
    ring
  · rw [pairMom, gaussMoment_formula, mul_left_comm (Complex.exp _)]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [rel_atom,rel_atom,inner_smul_left,inner_smul_right,coh_inner,map_pow]
    have e : Complex.exp (conj ((u+v)/rt)*((x+y)/rt)) =
        Complex.exp (conj u*x+conj v*y) * Complex.exp (a*b) := by
      rw [← Complex.exp_add, ← rotate_dot u v x y]
      unfold a b
      congr 1
      ring
    rw [e]
    unfold a b mcoef
    rw [neg_pow ((x-y)/rt),Nat.cast_mul]
    ring

lemma pairMom_eval (m n : ℕ) (a b c d : Cloud) :
    Evaluates (fun z => gaussMon m n 0 0 z * (chiC a c z * chiC b d (-z)))
      (Real.pi * pairMom m n a b c d) := by
  induction a using cloud_ind with
  | add u v h k =>
    refine (h.plus k).transfer (fun z => ?_) ?_
    · simp only [chiC,map_add,inner_add_left,add_mul,mul_add]
    · simp only [pairMom,map_add,LinearMap.add_apply,inner_add_left,mul_add,Finset.sum_add_distrib]
  | mk s w =>
    induction b using cloud_ind with
    | add u v h k =>
      refine (h.plus k).transfer (fun z => ?_) ?_
      · simp only [chiC,map_add,inner_add_left,mul_add]
      · simp only [pairMom,map_add,inner_add_left,mul_add,Finset.sum_add_distrib]
    | mk t x =>
      induction c using cloud_ind with
      | add u v h k =>
        refine (h.plus k).transfer (fun z => ?_) ?_
        · simp only [chiC,map_add,inner_add_right,add_mul,mul_add]
        · simp only [pairMom,map_add,LinearMap.add_apply,inner_add_right,mul_add,
            Finset.sum_add_distrib]
      | mk r y =>
        induction d using cloud_ind with
        | add u v h k =>
          refine (h.plus k).transfer (fun z => ?_) ?_
          · simp only [chiC,map_add,inner_add_right,mul_add]
          · simp only [pairMom,map_add,inner_add_right,mul_add,Finset.sum_add_distrib]
        | mk p z =>
          refine ((pairMom_atom m n w x y z).scale (conj s*conj t*r*p)).transfer (fun ξ => ?_) ?_
          · simp only [chiC,map_smul,inner_smul_left,inner_smul_right]
            ring
          · rw [mul_left_comm (conj s*conj t*r*p)]
            congr 1
            unfold pairMom
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            simp only [map_smul,LinearMap.smul_apply,inner_smul_left,inner_smul_right]
            ring

lemma eval_finset {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ) (g : ι → ℂ)
    (h : ∀ i ∈ s, Evaluates (f i) (g i)) :
    Evaluates (fun z => ∑ i ∈ s, f i z) (∑ i ∈ s, g i) := by
  refine ⟨integrable_finsetSum _ (fun i hi => (h i hi).1), ?_⟩
  rw [integral_finsetSum _ (fun i hi => (h i hi).1)]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2

lemma rel_odd {n : ℕ} (h : Odd n) (a : Cloud) : rel n a a = 0 := by
  have g := rel_swap n a a
  rw [h.neg_one_pow, neg_one_smul] at g
  have e : (2:ℂ) • rel n a a = 0 := by rw [two_smul, ← sub_neg_eq_add, ← g, sub_self]
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

lemma rel_even_mode (i : ℕ) (a : Cloud) :
    rel (2*i) a a = (divisor i:ℂ) • mode a a i := by
  rw [mode,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr (divisor_ne _))]

def box (n : ℕ) := (Finset.range n) ×ˢ (Finset.range n)

def convolution (p : ℕ → ℕ → ℤ) (m n : ℕ) : ℤ :=
  ∑ a ∈ box 25, ∑ b ∈ box 25,
    if (a.1+b.1,a.2+b.2) = (m,n) then p a.1 a.2 * p b.2 b.1 else 0

lemma conv_identity {R : Type} [CommRing R] (p : ℕ → ℕ → ℤ) (f : ℕ → ℕ → R) :
    (∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, (convolution p i j : R)*f i j) =
      ∑ a ∈ box 25, ∑ b ∈ box 25,
        (p a.1 a.2 : R)*(p b.2 b.1:R)*f (a.1+b.1) (a.2+b.2) := by
  let g := fun c : ℕ × ℕ => (convolution p c.1 c.2 : R) * f c.1 c.2
  change (∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, g (i,j)) = _
  rw [← Finset.sum_product]
  simp only [g, convolution, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  have hk : (a.1+b.1,a.2+b.2) ∈ box 49 := by
    simp only [box, Finset.mem_product, Finset.mem_range] at *
    omega
  unfold box at hk
  simp only [Prod.mk.eta, apply_ite ((↑) : ℤ → R), Int.cast_zero, Int.cast_mul, ite_mul,
    zero_mul, Finset.sum_ite_eq, if_pos hk]

lemma conv_bound (p : ℕ → ℕ → ℤ) (h : ∀ i j, (p i j).natAbs ≤ 10^23) (m n : ℕ) :
    (convolution p m n).natAbs ≤ 25^4 * (10^23)^2 := by
  have hcard : (box 25).card = 25^2 := by simp [box]
  unfold convolution
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _a ∈ box 25, ∑ _b ∈ box 25, (10^23)^2 := by
      refine Finset.sum_le_sum fun a _ => (Int.natAbs_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun b _ => ?_
      split
      · rw [Int.natAbs_mul, sq (10^23)]
        exact Nat.mul_le_mul (h _ _) (h _ _)
      · simp
    _ = _ := by simp [hcard]

def symbolP (p : ℕ → ℕ → ℤ) (z : ℂ) :=
  ∑ i ∈ Finset.range 25, ∑ j ∈ Finset.range 25, (p i j:ℂ) * (z^i*conj z^j)

lemma conv_square (p : ℕ → ℕ → ℤ) (z : ℂ) :
    (∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49, (convolution p i j:ℂ) * (z^i*conj z^j)) =
    symbolP p z * conj (symbolP p z) := by
  have e : conj (symbolP p z) = ∑ b ∈ box 25, (p b.2 b.1:ℂ)*(z^b.1*conj z^b.2) := by
    rw [symbolP, box, Finset.sum_product, Finset.sum_comm]
    simp only [map_sum, map_mul, map_pow, map_intCast, starRingEnd_self_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [conv_identity p (fun i j => z^i*conj z^j),e]
  have h : symbolP p z = ∑ a ∈ box 25, (p a.1 a.2:ℂ)*(z^a.1*conj z^a.2) :=
    by rw [box, Finset.sum_product]; rfl
  rw [h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [pow_add,pow_add]
  ring

def wignerSum (p : ℕ → ℕ → ℤ) (a : Cloud) : ℂ :=
  ∑ i ∈ Finset.range 49, ∑ j ∈ Finset.range 49,
    (convolution p i j:ℂ) * pairMom i j a a a a

lemma wigner_eval (p : ℕ → ℕ → ℤ) (a : Cloud) :
    Evaluates (fun z => kernelC 1 0 0 z * (symbolP p z * conj (symbolP p z)) *
      (chiC a a z * conj (chiC a a z))) (Real.pi * wignerSum p a) := by
  let f := fun i j z => (convolution p i j:ℂ) *
    (gaussMon i j 0 0 z * (chiC a a z * chiC a a (-z)))
  let g := fun i j => (convolution p i j:ℂ) * (Real.pi * pairMom i j a a a a)
  have h (i j : ℕ) : Evaluates (f i j) (g i j) :=
    (pairMom_eval i j a a a a).scale _
  have e := eval_finset (Finset.range 49) (fun i z => ∑ j ∈ Finset.range 49, f i j z)
    (fun i => ∑ j ∈ Finset.range 49, g i j) (fun i _ => eval_finset _ _ _ (fun j _ => h i j))
  refine e.transfer (fun z => ?_) ?_
  · rw [← conv_square, ← chiC_neg]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold f gaussMon
    ring
  · simp only [wignerSum, g, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

lemma wigner_nonneg (p : ℕ → ℕ → ℤ) (a : Cloud) : 0 ≤ (wignerSum p a).re := by
  have h := wigner_eval p a
  have e := (integral_re h.1).trans (congrArg RCLike.re h.2)
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul] at e
  apply nonneg_of_mul_nonneg_right _ Real.pi_pos
  rw [← e]
  apply integral_nonneg
  intro z
  simp only [Pi.zero_apply,kernelC_vac,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  positivity

/-! ## Matrix coefficients of the correction on even relative modes -/

lemma sum_shift_even (k : ℕ) (f : ℕ → ℂ) (h₁ : ∀ i, 49 ≤ i → f i = 0)
    (h₂ : ∀ i, i < k → f i = 0) (h₃ : ∀ i, Odd (i-k) → f i = 0) :
    ∑ i ∈ Finset.range 49, f i = ∑ j ∈ Finset.range 25, f (2*j+k) := by
  rw [Finset.sum_subset (Finset.range_mono (show 49 ≤ 49+k by omega))
    (fun i _ hi => h₁ i (by simp at hi; omega))]
  symm
  apply Finset.sum_of_injOn (fun j => 2*j+k)
  · intro i _ j _ h
    change 2*i+k = 2*j+k at h
    omega
  · intro j h
    simp only [Finset.mem_coe, Finset.mem_range] at *
    omega
  · intro i hi h
    by_cases ht : i < k
    · exact h₂ i ht
    rcases Nat.even_or_odd (i-k) with ⟨j,hj⟩|ho
    · apply False.elim
      apply h
      rw [Finset.mem_range] at hi
      exact ⟨j, Finset.mem_range.mpr (by omega), show 2*j+k=i by omega⟩
    · exact h₃ i ho
  · exact fun _ _ => rfl

def tri (p : ℕ → ℕ → ℤ) (a : Cloud) (m n k : ℕ) : ℂ :=
  if m < 49 ∧ n < 49 then
    (convolution p m n:ℂ) * ((mcoef m n k:ℂ)*(-1:ℂ)^(m-k) *
      ⟪rel (n-k) a a, rel (m-k) a a⟫_ℂ)
  else 0

lemma tri_low {m n k : ℕ} (p : ℕ → ℕ → ℤ) (a : Cloud)
    (h : m < k ∨ n < k) : tri p a m n k = 0 := by
  have g : mcoef m n k = 0 := by
    rw [mcoef]
    rcases h with h|h
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h,mul_zero]
    · rw [Nat.choose_eq_zero_of_lt h, zero_mul]
  simp [tri,g]

lemma wigner_tri (p : ℕ → ℕ → ℤ) (a : Cloud) :
    wignerSum p a =
      ∑ i ∈ Finset.range 25, ∑ j ∈ Finset.range 25, ∑ k ∈ Finset.range 49,
        tri p a (2*i+k) (2*j+k) k := by
  have e (k : ℕ) :
      (∑ m ∈ Finset.range 49, ∑ n ∈ Finset.range 49, tri p a m n k) =
      ∑ i ∈ Finset.range 25, ∑ j ∈ Finset.range 25, tri p a (2*i+k) (2*j+k) k := by
    have e1 (m : ℕ) :
        (∑ n ∈ Finset.range 49, tri p a m n k) =
        ∑ j ∈ Finset.range 25, tri p a m (2*j+k) k :=
      sum_shift_even k (fun n => tri p a m n k) (fun n hn => by simp [tri,not_lt.mpr hn])
        (fun _ h => tri_low p a (.inr h)) (fun n h => by simp [tri,rel_odd h a])
    simp_rw [e1]
    apply sum_shift_even k
    · intro m h
      simp [tri,not_lt.mpr h]
    · intro m h
      exact Finset.sum_eq_zero fun _ _ => tri_low p a (.inl h)
    · intro m h
      simp [tri,rel_odd h a]
  have turn {M : Type} [AddCommMonoid M] (r : ℕ) (f : ℕ → ℕ → ℕ → M) :
      (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, ∑ k ∈ Finset.range 49, f i j k) =
      ∑ k ∈ Finset.range 49, ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, f i j k := by
    rw [Finset.sum_comm (s := Finset.range 49) (t := Finset.range r)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [turn 25 (fun i j k => tri p a (2*i+k) (2*j+k) k)]
  simp_rw [← e]
  rw [← turn 49 (tri p a)]
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  rw [pairMom, Finset.mul_sum]
  have ha := Finset.mem_range.mp hm
  have hb := Finset.mem_range.mp hn
  refine (Finset.sum_congr rfl (g := fun k => tri p a m n k) (fun k _ => by
    rw [tri,if_pos ⟨ha,hb⟩])).trans ?_
  apply Finset.sum_subset (Finset.range_mono hb)
  intro k _ hk
  exact tri_low p a (.inr (by simp only [Finset.mem_range] at hk; omega))

lemma real_pair (a b : Data) : ⟪a,b⟫_ℝ = (⟪a,b⟫_ℂ).re := by
  rw [L2.inner_def,L2.inner_def]
  have e := integral_re (L2.integrable_inner (𝕜 := ℂ) a b)
  rw [RCLike.re_to_complex] at e
  rw [← e]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => real_inner_eq_re_inner ℂ (a x) (b x)

def gaussK (p : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (49-2*max i j),
    convolution p (2*i+k) (2*j+k) * (mcoef (2*i+k) (2*j+k) k:ℤ)

def vEntry (p : ℕ → ℕ → ℤ) (i j : ℕ) : ℝ :=
  (gaussK p i j : ℝ) * divisor i * divisor j / 10^44

def form (L : ℕ) (M : ℕ → ℕ → ℝ) (v : ℕ → Data) : ℝ :=
  ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L, M i j * ⟪v i,v j⟫_ℝ

lemma tri_sum (p : ℕ → ℕ → ℤ) (a : Cloud) (i j : ℕ) :
    (∑ k ∈ Finset.range 49, tri p a (2*i+k) (2*j+k) k).re =
      (gaussK p i j:ℝ) * divisor i * divisor j * ⟪mode a a i,mode a a j⟫_ℝ := by
  have h : ∑ k ∈ Finset.range (49-2*max i j), tri p a (2*i+k) (2*j+k) k =
      ∑ k ∈ Finset.range 49, tri p a (2*i+k) (2*j+k) k := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    rw [Finset.mem_range] at hk
    rw [tri, if_neg (by omega)]
  rw [← h,Complex.re_sum,gaussK,Int.cast_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [tri, if_pos (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel,
    (show Even (2*i) from even_two_mul _).neg_one_pow, mul_one,
    rel_even_mode,rel_even_mode,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    real_inner_comm (mode a a j),real_pair]
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_natCast, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  push_cast
  ring

lemma form_pad {a b : ℕ} (hab : a ≤ b) (M : ℕ → ℕ → ℝ) (v : ℕ → Data)
    (hz : ∀ i j, a ≤ max i j → M i j = 0) : form a M v = form b M v := by
  unfold form
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono hab)
  · intro i hi
    simp only [Finset.mem_sdiff,Finset.mem_range] at hi
    exact Finset.sum_eq_zero fun j _ => by rw [hz i j (by omega),zero_mul]
  · intro i _
    apply Finset.sum_subset (Finset.range_mono hab)
    intro j _ hj
    simp only [Finset.mem_range] at hj
    rw [hz i j (by omega),zero_mul]

lemma correction_nonneg (p : ℕ → ℕ → ℤ) (a : Cloud) :
    0 ≤ form 44 (vEntry p) (mode a a) := by
  have hv (i j : ℕ) (h : 25 ≤ max i j) : vEntry p i j = 0 := by
    simp [vEntry,gaussK,show 49-2*max i j = 0 by omega]
  rw [← form_pad (by norm_num : 25 ≤ 44) _ _ hv]
  have h := div_nonneg (wigner_nonneg p a) (by norm_num : (0:ℝ) ≤ 10^44)
  refine h.trans_eq ?_
  rw [wigner_tri,Complex.re_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [tri_sum,vEntry]
  ring

/-! ## Exact multiplication of bivariate coefficient arrays -/

def iSum (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  Nat.rec 0 (fun i t => t + f i) n

lemma iSum_eq (n : ℕ) (f : ℕ → ℤ) : iSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [iSum]
  | succ n h =>
    rw [Finset.sum_range_succ, ← h]
    rfl

def encode (B n : ℕ) (a : ℕ → ℕ) := ∑ i ∈ Finset.range n, B^i*a i
def digit (B x i : ℕ) := x / B^i % B

lemma encode_succ (B n : ℕ) (a : ℕ → ℕ) :
    encode B (n+1) a = a 0 + B*encode B n (fun j => a (j+1)) := by
  rw [encode,encode,Finset.sum_range_succ',pow_zero,one_mul,add_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ',mul_assoc]

lemma encode_lt {B : ℕ} (_hb : 0 < B) (n : ℕ) (a : ℕ → ℕ) (h : ∀ i < n, a i < B) :
    encode B n a < B^n := by
  induction n generalizing a with
  | zero => simp [encode]
  | succ n ih =>
    have g := ih (fun i => a (i+1)) (fun i hi => h (i+1) (by omega))
    rw [encode_succ, pow_succ']
    have k := Nat.mul_le_mul_left B g
    rw [Nat.mul_succ] at k
    have := h 0 (by omega)
    omega

lemma encode_digit {B : ℕ} (hb : 0 < B) (n : ℕ) (a : ℕ → ℕ)
    (h : ∀ i < n, a i < B) (k : ℕ) (hk : k < n) : digit B (encode B n a) k = a k := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    rw [encode_succ]
    have h0 := h 0 (by omega)
    cases k with
    | zero => rw [digit,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h0]
    | succ k =>
      rw [digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt h0,
        Nat.zero_add]
      exact ih (fun i => a (i+1)) (fun i hi => h _ (by omega)) k (by omega)

def radix : ℕ := 2^180
def padding : ℕ := 2^179

def packP (p : ℕ → ℕ → ℤ) : ℤ := iSum 25 fun i => iSum 25 fun j =>
  p i j * Int.ofNat (radix^(49*i+j))

def packAdd : ℤ := iSum 49 fun i => iSum 49 fun j =>
  Int.ofNat padding * Int.ofNat (radix^(49*i+j))

def packQ (p : ℕ → ℕ → ℤ) : ℕ := (packP p * packP (fun i j => p j i) + packAdd).toNat
def getQ (p : ℕ → ℕ → ℤ) (m n : ℕ) : ℤ :=
  Int.ofNat (digit radix (digit (radix^49) (packQ p) m) n) - Int.ofNat padding

lemma packP_mul (p : ℕ → ℕ → ℤ) :
    packP p * packP (fun i j => p j i) =
      ∑ m ∈ Finset.range 49, ∑ n ∈ Finset.range 49,
        convolution p m n * (radix:ℤ)^(49*m+n) := by
  have h := conv_identity (R := ℤ) p (fun i j => (radix:ℤ)^(49*i+j))
  simp only [Int.cast_id] at h
  rw [h,packP,packP]
  simp only [box,Finset.sum_product,iSum_eq,Int.ofNat_eq_natCast,Nat.cast_pow]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_mul_mul_comm, ← pow_add, show 49*i+j+(49*k+l) = 49*(i+k)+(j+l) by omega]

lemma getQ_eq (p : ℕ → ℕ → ℤ) (hp : ∀ i j, (p i j).natAbs ≤ 10^23)
    (m n : ℕ) (hm : m < 49) (hn : n < 49) : getQ p m n = convolution p m n := by
  let c := fun i j => (convolution p i j + padding).toNat
  have hu (i j : ℕ) : (c i j:ℤ) = convolution p i j + padding := by
    apply Int.toNat_of_nonneg
    have h := conv_bound p hp i j
    unfold padding
    norm_num at h ⊢
    omega
  have hlt (i j : ℕ) : c i j < radix := by
    have h := conv_bound p hp i j
    have g := hu i j
    unfold padding at g
    unfold radix
    norm_num at h g ⊢
    omega
  have hb : 0 < radix := by unfold radix; positivity
  let e := fun i => encode radix 49 (c i)
  have hl (i : ℕ) : e i < radix^49 := encode_lt hb _ _ (fun j _ => hlt i j)
  have he : packQ p = encode (radix^49) 49 e := by
    have hc : packP p * packP (fun i j => p j i) + packAdd =
        (encode (radix^49) 49 e : ℤ) := by
      rw [packP_mul, packAdd]
      simp only [iSum_eq,← Finset.sum_add_distrib, e,encode, Nat.cast_sum,
        Nat.cast_mul,Nat.cast_pow,Int.ofNat_eq_natCast,hu,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add,pow_mul]
      ring
    rw [packQ,hc,Int.toNat_natCast]
  rw [getQ,he,encode_digit (pow_pos hb _) _ _ (fun i _ => hl i) m hm]
  unfold e
  rw [encode_digit hb _ _ (fun j _ => hlt m j) n hn, Int.ofNat_eq_natCast, hu,
    Int.ofNat_eq_natCast,add_sub_cancel_right]

/- Coefficients of a polynomial in z and its conjugate. A digit is stored
with offset 10^22. The normalization 10^(-22) enters squared in vEntry. -/
def rowP : ℕ → ℕ
  | 0 => 10000000000000000544380100000000000000005681200999999999999999129447110000000000000246627582099999999999834764341921000000000005894170701610000000000091608872206100000000053142116148291000000013716381588238309999999876601098004190099999971109127952566781000000555152083104092009999886038515184172400100000284607186639166361000078896056383025984009998771485519398200832100058515449391753359361000100095741370121792009927795965672055226368099631600142546626068481014086091478342565888009896075850708941733888097634777020188317777920995730685306702014054409992340193643812419584
  | 1 => 100000000000000003498290999999999999999585785110000000000000650708990099999999999976561545710999999999998581313474409999999999650596627498099999999862810617715211000000001544317556083310000000422190052359053099999990432009163514741000002526304091759607609999991184585689429456099996574144234918848001000049847604897696768009997848182481255287296099986631146694820300801005846288849860626841610042838718563928580096097912341631317137162241020172814918705148723210702840781290055794688102570502440666377748481007905204248572890316810070832220809988882432
  | 2 => 999999999999999394562510000000000000022517089100000000000004404359071000000000000734505265010000000000477347689873099999999993838327771060999999997647264232025910000000064338839979568099999979705886416975841000000078779575175731410000050091785906910416099999295634949470655601000017188132135749043210000521892349719119424099834251575223977758720998305836755769510092810109615946984766865408098754255457729464238080932553259575197682892809609416564670406524928099247972836125345054720964121320052650115072009795990008586299899904
  | 3 => 9999999999999996283945099999999999999506337760999999999999305213147010000000000009853556638100000000006119334060750999999999803177692250610000000077897167941115099999999739183072449450999999661159890867913810000004711240303296110100000024208913509214260999992422699797093996810002159917421844535808100030792509600881367040997355993417794052096010032395298922750902272102861917399571469434881023309450195350224896009967465824324306812928104796425998645002895361061520888391858454528010137612640348256632832
  | 4 => 100000000000000359497070999999999999994527691609999999999992556932045100000000000272863256250999999999845638531979610000000000315635164927100000001191704270318540999999983704461713821509999999179754861351911100000050628838031736720999985036495562838915209999702973972985163648100032313664653038643200999608517666271129753609939260884028096741376099345830882708559708161005029616178764444467209748177100204073615360093991128623578876477440973730616515788806553610203249754444341215232
  | 5 => 1000000000000003403167709999999999999861360306100000000000151899887880999999999999966351627909999999997753756767256100000000029641298396541000000003818772189543209999999827492748063821100000059226427004859561000001615911940332116809999781892811596251136100002394431935536526081000690544328997823692810009554268511070304256099829175928579953704961006019851308283472281610260670797927211073536101663277981964710707200970596905265620228505610050662594634001948672
  | 6 => 9999999999999941460481099999999999999888597601000000000002144852862009999999999973230225727099999999992063988512741000000000307848530489409999999862363183628071099999994953700648972611000000854957688758711809999992415461060904291099995494927285262469760999921080714899770240010002546808395084308480099929757746768541491200994312803819250237440009953299921321187672064101519241424529725194240995613473179089248256009944013191093353201664
  | 7 => 99999999999999188231531000000000000009418553110000000000007844710625099999999999727434396761000000000184888318948210000000008872168982606099999998018580748544831000000011242144324149810000017552031718535478100000384891350776510640999979693401568637984010000429667108706064832100067015993752075059201000664041771305407283209963777856253686550528100109171952699215298561004356121801202519244810006284964323403601920
  | 8 => 999999999999997010953410000000000000093984376099999999999867666947260999999999991896956472410000000002663943113945099999999996834752731020999999958744621752177509999998878710927668848100000093231124705075600999998591350844948950209999544567360992034880099994649094606782574081000440458507997826406409999214582835192405504099878827858114850488320999706131848801965875210013215424571129217024
  | 9 => 10000000000000038909694100000000000002972830670999999999998086068129009999999999990868832732100000000057047107236831000000001901092465813209999999748161350326256100000002300981508019241000001849341467337314010000025913966546173296099997003699203875806080999997976874069472890410001595770913190464768100004549483842754606080999405099309224230502409998798980792558121728
  | 10 => 100000000000000566789711000000000000006983123109999999999957462341861099999999998284548849691000000000392549729266509999999998787530760213099999995482756837290160999999923609846597849110000011963844114823974100000051959301222439110999988592708825239596809999962931089314828712100008697331230613527041000056043622915567116810000690463440158137344
  | 11 => 1000000000000013141287410000000000000631654548099999999999675246785250999999999999009958740510000000006462197265107100000000132749404908600999999971602904081028909999999733870303276820100000046727514098946211000000195193751930164609999939795440214411928099999115625176563760320999974055828124725315210000034911319282885296
  | 12 => 10000000000000109799524100000000000001010943630999999999995039454183509999999999876504188448100000000039145015794831000000000626709518834709999999888985399318893099999999311389106390421000000219253148634123810000006729313039871991100000338668623206578760999999071687550019285609999881058731295377280
  | 13 => 100000000000001569994121000000000000046916712109999999999971221553599099999999999295035417361000000000149127645350210000000001493686402592099999999583900674561450999999972857767280774709999997843556409838294100000010500163947717451000002667787659323717209999999467414275439312
  | 14 => 1000000000000008684593610000000000000304131331099999999999896351290680999999999998284151728910000000000350587792691100000000058739098424151000000007507887893975209999999945742269403077099999977404170004631881000000010309830923440209999997147135422826612
  | 15 => 10000000000000028518520100000000000000779482040999999999999969858062209999999999936142772035099999999985482422017161000000000137387409753110000000093751223282992099999999958517070114351000000042763142803083410000000137977698861369
  | 16 => 99999999999999919846211000000000000027174960610000000000014511836728099999999999833989791560999999999797537325737710000000000043812734961099999999765167623557490999999998538218138515110000000044413353995145
  | 17 => 999999999999994200751110000000000000076192550100000000000216813983841000000000000023012582010000000000599746053751100000000005580345359280999999999574938558376110000000004578060953183
  | 18 => 9999999999999909606593099999999999999958586880999999999999279218449409999999999990883107797100000000001457960309790999999999969712258159510000000001311637941190
  | 19 => 100000000000000327868751000000000000005322996909999999999997864206055100000000000062752504710999999999991067466481010000000000010526931204
  | 20 => 1000000000000001121816509999999999999958601363100000000000019049928870999999999999956732193610000000000004762210856
  | 21 => 9999999999999987161421100000000000000040132630999999999999978189193509999999999999703345456
  | 22 => 100000000000000022966781000000000000000574182210000000000000031032525
  | 23 => 999999999999999958352210000000000000000428998
  | 24 => 10000000000000000542419
  | _ => 0

def rawP (i j : ℕ) : ℤ :=
  if i+j ≤ 24 then Int.ofNat (rowP i / ((10^23)^j) % (10^23)) - 10^22 else 0

lemma rawP_small (i j : ℕ) : (rawP i j).natAbs ≤ 10^23 := by
  rw [rawP]
  split
  · have h := Nat.mod_lt (rowP i / ((10^23)^j)) (by norm_num : 0 < 10^23)
    norm_num at h ⊢
    omega
  · simp

def ff (n : ℕ) : ℕ := Nat.rec 1 (fun k t => (k+1)*t) n

lemma ff_eq (n : ℕ) : ff n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n h => rw [Nat.factorial_succ, ← h]; rfl

def fnmc (m n k : ℕ) : ℕ := ff n / (ff k * ff (n-k)) * (ff m / ff (m-k))

lemma fnmc_eq (m n k : ℕ) (h : k ≤ m) (g : k ≤ n) : fnmc m n k = mcoef m n k := by
  simp only [fnmc, mcoef, ff_eq, Nat.choose_eq_factorial_div_factorial g, Nat.descFactorial_eq_div h]

def fastK (i j : ℕ) : ℤ :=
  iSum (49-2*max i j) fun k =>
    getQ rawP (2*i+k) (2*j+k) * Int.ofNat (fnmc (2*i+k) (2*j+k) k)

lemma fastK_eq (i j : ℕ) : fastK i j = gaussK rawP i j := by
  rw [fastK, iSum_eq, gaussK]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [getQ_eq rawP rawP_small _ _ (by omega) (by omega), fnmc_eq _ _ _ (by omega) (by omega)]
  rfl

def divInt (i : ℕ) : ℤ := (-2:ℤ)^i * Int.ofNat (ff i)
def vInt (i j : ℕ) : ℤ := fastK i j * divInt i * divInt j

lemma divInt_eq (i : ℕ) : (divInt i:ℝ) = divisor i := by
  simp [divInt, divisor, ff_eq]

lemma vInt_eq (i j : ℕ) : (vInt i j:ℝ) / 10^44 = vEntry rawP i j := by
  simp only [vInt,Int.cast_mul,divInt_eq,fastK_eq,vEntry]

/-! ## The two weighted moment matrices on a full period -/

def whole := Set.Icc (-(Real.pi/2)) (Real.pi/2)
def arcFactor := Real.pi / (2*area)
def omegaW := arc.indicator (fun x => arcFactor*secA x)
def avg (p : ℕ) (f : ℝ → ℝ) :=
  (∫ x in whole, omegaW x ^ p * f x) / Real.pi

lemma arc_subset : arc ⊆ whole := Set.Icc_subset_Icc (neg_le_neg angle_lt.le) angle_lt.le

lemma omegaW_neg (x : ℝ) : omegaW (-x) = omegaW x := by
  have e : -x ∈ arc ↔ x ∈ arc := by
    simp only [arc,Set.mem_Icc]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  by_cases h : x ∈ arc
  · simp [omegaW,Set.indicator_of_mem,h,e.mpr h,secA]
  · rw [omegaW,Set.indicator_of_notMem h,Set.indicator_of_notMem (not_iff_not.mpr e |>.mpr h)]

lemma omegaW_restrict (p : ℕ) (f : ℝ → ℝ) :
    (fun x => omegaW x ^ (p+1) * f x) =
    arc.indicator (fun x => (arcFactor*secA x)^(p+1) * f x) := by
  funext x
  by_cases h : x ∈ arc
  · simp [omegaW,h]
  · simp [omegaW,h]

lemma weight_int (p : ℕ) {f : ℝ → ℝ} (h : Continuous f) :
    IntegrableOn (fun x => omegaW x ^ p * f x) whole := by
  cases p with
  | zero =>
    simp only [pow_zero,one_mul]
    exact h.integrableOn_Icc
  | succ p =>
    rw [omegaW_restrict]
    apply Integrable.integrableOn
    rw [integrable_indicator_iff (show MeasurableSet arc from measurableSet_Icc)]
    exact (((continuousOn_const.mul secA_cont).pow _).mul h.continuousOn).integrableOn_compact
      isCompact_Icc

lemma avg_pospow (p : ℕ) (f : ℝ → ℝ) :
    avg (p+1) f = (arcFactor^(p+1)/Real.pi) *
      ∫ x in arc, secA x^(p+1)*f x := by
  unfold avg
  rw [omegaW_restrict, setIntegral_indicator (show MeasurableSet arc from measurableSet_Icc),
    Set.inter_eq_self_of_subset_right arc_subset,div_mul_eq_mul_div,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by dsimp; rw [mul_pow,mul_assoc]

lemma avg_one (f : ℝ → ℝ) :
    avg 1 f = (∫ x in arc, secA x * f x)/(2*area) := by
  rw [avg_pospow 0]
  simp only [zero_add,pow_one,arcFactor]
  have := Real.pi_pos
  field_simp

lemma whole_symm (f : ℝ → ℝ) : (∫ x in whole, f (-x)) = ∫ x in whole, f x := by
  have h := intervalIntegral.integral_comp_neg (a := -(Real.pi/2)) (b := Real.pi/2) f
  have ht : -(Real.pi/2) ≤ Real.pi/2 := neg_le_self (by positivity)
  rwa [neg_neg, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc] at h

lemma avg_symm (p : ℕ) (f : ℝ → ℝ) : avg p (fun x => f (-x)) = avg p f := by
  rw [avg,avg,← whole_symm (fun x => omegaW x^p*f x)]
  simp only [omegaW_neg]

lemma avg_add (p : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg p (fun x => f x + g x) = avg p f + avg p g := by
  simp only [avg, mul_add]
  rw [integral_add (weight_int p hf) (weight_int p hg),add_div]

lemma avg_mul (p : ℕ) (r : ℝ) (f : ℝ → ℝ) : avg p (fun x => r * f x) = r * avg p f := by
  simp only [avg,mul_left_comm _ r, integral_const_mul, mul_div_assoc]

lemma avg_sum (p : ℕ) (s : Finset ℕ) {f : ℕ → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) :
    avg p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, avg p (f i) := by
  simp only [avg,Finset.mul_sum]
  rw [integral_finsetSum s (fun i _ => weight_int p (hf i)), Finset.sum_div]

def trigM (p n : ℕ) : ℝ := avg p (fun x => Real.cos (2*n*x))

lemma int_cos_symm (a r : ℝ) (ha : 0 ≤ a) (hr : r ≠ 0) :
    (∫ x in Set.Icc (-a) a, Real.cos (r*x)) = 2*Real.sin (r*a)/r := by
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (neg_le_self ha),
    intervalIntegral.integral_comp_mul_left Real.cos hr, integral_cos, smul_eq_mul, mul_neg,
    Real.sin_neg]
  ring

lemma trigM_zero (n : ℕ) : trigM 0 n = if n = 0 then 1 else 0 := by
  simp only [trigM,avg,whole,pow_zero,one_mul]
  split
  · rename_i h
    rw [h]
    simp [Real.volume_real_Icc_of_le (neg_le_self (show 0 ≤ Real.pi/2 by positivity))]
  · rename_i h
    rw [int_cos_symm _ _ (by positivity) (by positivity),
      show 2*(n:ℝ)*(Real.pi/2) = n*Real.pi by ring, Real.sin_nat_mul_pi]
    ring

lemma phase_pow (x : ℝ) (n : ℕ) : phase x ^ n = phase (n*x) := by
  induction n with
  | zero => simp [phase_zero]
  | succ n h => rw [pow_succ,h,← phase_add,Nat.cast_succ,add_mul,one_mul]

lemma phase_sum (x : ℝ) : phase x + phase (-x) = ((2 * Real.cos x:ℝ):ℂ) := by
  rw [← conj_phase,phase,Complex.exp_mul_I]
  simp [← Complex.ofReal_cos,← Complex.ofReal_sin]
  ring

def wave (n : ℕ) (v : Data) (x : ℝ) := phase (-2*x)^n • v
lemma wave_cont (n : ℕ) (v : Data) : Continuous (wave n v) := by unfold wave phase; fun_prop

lemma wave_pair (i j : ℕ) (u v : Data) (x : ℝ) :
    ⟪wave i u x,wave j v x⟫_ℝ =
    (phase (2*((i:ℝ)-j)*x)*⟪u,v⟫_ℂ).re := by
  rw [real_pair,wave,wave,phase_pow,phase_pow,inner_smul_left,inner_smul_right,
    conj_phase, ← mul_assoc,← phase_add, show -(i*(-2*x)) + j*(-2*x) = 2*((i:ℝ)-j)*x by ring]

lemma cos_dist (i j : ℕ) (x : ℝ) :
    Real.cos (2*((i:ℝ)-j)*x) = Real.cos (2*(Nat.dist i j)*x) := by
  rcases le_total i j with h|h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h, ← Real.cos_neg (2*((i:ℝ)-j)*x)]
    congr 1
    ring
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h,Nat.cast_sub h]

lemma avg_wave (p i j : ℕ) (u v : Data) :
    avg p (fun x => ⟪wave i u x,wave j v x⟫_ℝ) =
    trigM p (Nat.dist i j) * ⟪u,v⟫_ℝ := by
  let f := fun x => ⟪wave i u x,wave j v x⟫_ℝ
  have hf : Continuous f := (wave_cont _ _).inner (wave_cont _ _)
  have e (x : ℝ) : f x + f (-x) =
      (2*⟪u,v⟫_ℝ)*Real.cos (2*(Nat.dist i j)*x) := by
    rw [show f x = _ from wave_pair i j u v x,show f (-x) = _ from wave_pair i j u v (-x),
      mul_neg _ x, ← Complex.add_re, ← add_mul, phase_sum, Complex.re_ofReal_mul, cos_dist,real_pair u v]
    ring
  have h := avg_add p hf (hf.comp continuous_neg)
  change avg p (fun x => f x + f (-x)) = avg p f + avg p (fun x => f (-x)) at h
  simp_rw [e] at h
  rw [avg_mul,avg_symm] at h
  change avg p f = avg p (fun x => Real.cos (2*(Nat.dist i j)*x)) * _
  linarith

def seriesV (s : Finset ℕ) (d : ℕ) (v : ℕ → Data) (x : ℝ) :=
  ∑ i ∈ s, wave (i+d) (v i) x

lemma series_cont (s : Finset ℕ) (d : ℕ) (v : ℕ → Data) : Continuous (seriesV s d v) :=
  continuous_finsetSum _ (fun _ _ => wave_cont _ _)

lemma avg_series (p : ℕ) (s t : Finset ℕ) (c d : ℕ) (u v : ℕ → Data) :
    avg p (fun x => ⟪seriesV s c u x,seriesV t d v x⟫_ℝ) =
    ∑ i ∈ s, ∑ j ∈ t, trigM p (Nat.dist (i+c) (j+d)) * ⟪u i,v j⟫_ℝ := by
  simp only [seriesV,sum_inner]
  simp only [inner_sum]
  change avg p (fun x => ∑ i ∈ s, ∑ j ∈ t, ⟪wave (i+c) (u i) x,wave (j+d) (v j) x⟫_ℝ) = _
  let f := fun i j x => ⟪wave (i+c) (u i) x,wave (j+d) (v j) x⟫_ℝ
  have hf (i j : ℕ) : Continuous (f i j) := (wave_cont _ _).inner (wave_cont _ _)
  change avg p (fun x => ∑ i ∈ s, ∑ j ∈ t, f i j x) = _
  rw [avg_sum p s (f := fun i x => ∑ j ∈ t, f i j x)
    (fun i => continuous_finsetSum _ fun j _ => hf i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [avg_sum p t (hf i)]
  exact Finset.sum_congr rfl fun j _ => avg_wave _ _ _ _ _

lemma avg_sq (p L d : ℕ) (v : ℕ → Data) :
    avg p (fun x => ‖seriesV (Finset.range L) d v x‖^2) =
    form L (fun i j => trigM p (Nat.dist i j)) v := by
  simp only [← real_inner_self_eq_norm_sq,avg_series,Nat.dist_add_add_right,form]

lemma avg_parseval (s : Finset ℕ) (d : ℕ) (v : ℕ → Data) :
    avg 0 (fun x => ‖seriesV s d v x‖^2) = ∑ i ∈ s, ‖v i‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,avg_series,Nat.dist_add_add_right,trigM_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [Nat.dist_self]
  · intro j _ hj
    rw [if_neg (fun h => hj (Nat.eq_of_dist_eq_zero h).symm), zero_mul]

def hiSet (N : ℕ) := Finset.range N \ Finset.range 44

lemma avg_disjoint (N : ℕ) (w v : ℕ → Data) :
    avg 0 (fun x => ⟪seriesV (Finset.range 128) 0 w x,seriesV (hiSet N) 84 v x⟫_ℝ) = 0 := by
  rw [avg_series]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  simp only [Finset.mem_range,hiSet, Finset.mem_sdiff] at hi hj
  rw [trigM_zero,if_neg (fun h => by have := Nat.eq_of_dist_eq_zero h; omega),zero_mul]

lemma series_split {N : ℕ} (h : 44 ≤ N) (v : ℕ → Data) (x : ℝ) :
    ‖seriesV (Finset.range 44) 84 v x + seriesV (hiSet N) 84 v x‖^2 =
    ‖polyV N v x‖^2 := by
  unfold seriesV hiSet
  rw [add_comm, Finset.sum_sdiff (Finset.range_mono h)]
  have k : (∑ i ∈ Finset.range N, wave (i+84) (v i) x) = phase (-2*x)^84 • polyV N v x := by
    rw [polyV, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [wave,add_comm,pow_add,mul_smul]
  rw [k,norm_smul,norm_pow,phase_norm,one_pow,one_mul]

/-! ## Projection onto frequencies from -84 to 43 -/

def rowVec (L : ℕ) (M : ℕ → ℕ → ℝ) (v : ℕ → Data) (k : ℕ) : Data :=
  ∑ i ∈ Finset.range L, M k i • v i

def gram (K : ℕ) (M : ℕ → ℕ → ℝ) (i j : ℕ) :=
  ∑ k ∈ Finset.range K, M k i*M k j

lemma form_gram (L K : ℕ) (M : ℕ → ℕ → ℝ) (v : ℕ → Data) :
    form L (gram K M) v = ∑ k ∈ Finset.range K, ‖rowVec L M v k‖^2 := by
  simp only [form,gram,Finset.sum_mul]
  have row (k : ℕ) : ‖rowVec L M v k‖^2 = ∑ i ∈ Finset.range L,
      ∑ j ∈ Finset.range L, M k i * M k j * ⟪v i,v j⟫_ℝ := by
    simp only [rowVec,← real_inner_self_eq_norm_sq,sum_inner]
    simp only [inner_sum,real_inner_smul_left,real_inner_smul_right,mul_assoc,mul_left_comm]
  simp_rw [row]
  rw [Finset.sum_comm (s := Finset.range K) (t := Finset.range L)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]


def rowM (k i : ℕ) := trigM 1 (Nat.dist k (i+84))
def projRow (v : ℕ → Data) := rowVec 44 rowM v

lemma avg_proj (v : ℕ → Data) :
    avg 1 (fun x => ⟪seriesV (Finset.range 128) 0 (projRow v) x,
      seriesV (Finset.range 44) 84 v x⟫_ℝ) = ∑ k ∈ Finset.range 128, ‖projRow v k‖^2 := by
  rw [avg_series]
  apply Finset.sum_congr rfl
  intro k _
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => rhs; unfold projRow rowVec
  simp only [inner_sum, real_inner_smul_right, rowM, add_zero]

/-! ## Control of every frequency above the finite block -/

lemma square_point (u v s : Data) (w : ℝ) (hw : w ≤ 29/10) :
    w^1 * ‖u+v‖^2 ≤ w^1 * ‖u‖^2 +
      (w^2 * ‖u‖^2 - 2*(w^1 * ⟪s,u⟫_ℝ) + w^0 * ‖s‖^2)/(63/10) +
      2*(w^0 * ⟪s,v⟫_ℝ) + 46/5*(w^0 * ‖v‖^2) := by
  have h := sq_nonneg ‖(w • u - s) - ((63/10:ℝ) • v)‖
  rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,real_inner_smul_left,
    real_inner_comm s u,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at h
  rw [norm_add_sq_real,pow_one,pow_zero]
  linarith only [h,mul_le_mul_of_nonneg_right hw (sq_nonneg ‖v‖)]

lemma avg_square (u v s : ℝ → Data) (hu : Continuous u) (hv : Continuous v)
    (hs : Continuous s) (hw : ∀ x, omegaW x ≤ 29/10) :
    avg 1 (fun x => ‖u x + v x‖^2) ≤ avg 1 (fun x => ‖u x‖^2) +
      (avg 2 (fun x => ‖u x‖^2) - 2*avg 1 (fun x => ⟪s x,u x⟫_ℝ) +
        avg 0 (fun x => ‖s x‖^2))/(63/10) +
      2*avg 0 (fun x => ⟪s x,v x⟫_ℝ) + 46/5*avg 0 (fun x => ‖v x‖^2) := by
  let μ := (volume : Measure ℝ).restrict whole
  have hi (p : ℕ) {f : ℝ → ℝ} (h : Continuous f) :
      Integrable (fun x => omegaW x^p * f x) μ := weight_int p h
  have a := hi 1 (hu.norm.pow 2)
  have b := hi 2 (hu.norm.pow 2)
  have c := (hi 1 (hs.inner (𝕜 := ℝ) hu)).const_mul 2
  have d := hi 0 (hs.norm.pow 2)
  have e := (hi 0 (hs.inner (𝕜 := ℝ) hv)).const_mul 2
  have f := (hi 0 (hv.norm.pow 2)).const_mul (46/5)
  have g := ((b.sub c).add d).div_const (63/10)
  have h := integral_mono (hi 1 ((hu.add hv).norm.pow 2)) (((a.add g).add e).add f)
    (fun x => square_point _ _ _ _ (hw x))
  rw [integral_add' ((a.add g).add e) f,integral_add' (a.add g) e,integral_add' a g,
    integral_div, integral_add' (b.sub c) d,integral_sub' b c,integral_const_mul,
    integral_const_mul, integral_const_mul] at h
  unfold avg
  have hpi := div_le_div_of_nonneg_right h Real.pi_pos.le
  unfold μ at hpi
  simp only [Pi.pow_apply,Pi.add_apply] at hpi
  refine hpi.trans_eq ?_
  dsimp only
  ring

def cosineMat (p i j : ℕ) := trigM p (Nat.dist i j)
def lowCap (v : ℕ → Data) :=
  form 44 (cosineMat 1) v + (form 44 (cosineMat 2) v - form 44 (gram 128 rowM) v)/(63/10)

lemma schur_cap (hw : ∀ x, omegaW x ≤ 29/10) {N : ℕ} (hn : 44 ≤ N) (v : ℕ → Data) :
    arcEnergy N v ≤ lowCap v + 46/5 * ∑ i ∈ hiSet N, ‖v i‖^2 := by
  have h := avg_square _ _ _ (series_cont (Finset.range 44) 84 v) (series_cont (hiSet N) 84 v)
    (series_cont (Finset.range 128) 0 (projRow v)) hw
  simp_rw [series_split hn v] at h
  rw [avg_one,avg_sq,avg_sq,avg_proj,avg_parseval,avg_disjoint,avg_parseval] at h
  rw [lowCap,form_gram]
  unfold cosineMat arcEnergy
  unfold projRow at h
  linarith only [h]

lemma tail_budget {N : ℕ} (hn : 44 ≤ N) (v : ℕ → Data) :
    targetRHS 44 v + 46/5 * ∑ i ∈ hiSet N, ‖v i‖^2 ≤ targetRHS N v := by
  have h44 : (46:ℝ)/5 ≤ (391/500)*weight 44 := by
    norm_num [weight,divisor,Nat.factorial]
  have h1 : 46/5 * ∑ i ∈ hiSet N, ‖v i‖^2 ≤
      391/500 * ∑ i ∈ hiSet N, weight i * ‖v i‖^2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simp only [hiSet,Finset.mem_sdiff,Finset.mem_range] at hi
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h44.trans
      (mul_le_mul_of_nonneg_left (weight_mono (by omega : 44 ≤ i)) (by norm_num))) (sq_nonneg _)
  unfold hiSet at h1
  rw [Finset.sum_sdiff_eq_sub (f := fun i => weight i * ‖v i‖^2) (Finset.range_mono hn)] at h1
  unfold targetRHS hiSet
  linarith only [h1]

def residual (i j : ℕ) :=
  (if i = j then 391/500*weight i + (if i = 0 then 6/25 else 0) else 0) -
    cosineMat 1 i j - (cosineMat 2 i j - gram 128 rowM i j)/(63/10) - vEntry rawP i j

lemma residual_form (v : ℕ → Data) :
    form 44 residual v = targetRHS 44 v - lowCap v - form 44 (vEntry rawP) v := by
  have hd (i : ℕ) (hi : i ∈ Finset.range 44) :
      (∑ j ∈ Finset.range 44, (if i = j then 391/500*weight i +
        (if i = 0 then 6/25 else 0) else 0)*⟪v i,v j⟫_ℝ) =
        391/500*(weight i*‖v i‖^2) + (if i = 0 then 6/25*‖v i‖^2 else 0) := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,if_pos hi,real_inner_self_eq_norm_sq,add_mul]
    rw [mul_assoc]
  have e := Finset.sum_congr rfl hd
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr
    (by norm_num : 0 < 44))] at e
  simp only [div_mul_eq_mul_div] at e
  simp only [form,residual,sub_mul,Finset.sum_sub_distrib,div_mul_eq_mul_div,
    ← Finset.sum_div, e,lowCap,targetRHS]
  ring

lemma reduce_to_residual (hw : ∀ x, omegaW x ≤ 29/10)
    (hp : ∀ v : ℕ → Data, 0 ≤ form 44 residual v) (u : Data) (hu : ‖u‖ = 1)
    (h : ∀ v : Data, ‖v‖ = 1 → objective v ≤ objective u) :
    EvenUpToTranslationAndModulation u := by
  refine reduce_to_forms (L := 44) (form 44 (vEntry rawP)) (correction_nonneg _) ?_ u hu h
  intro N hn v
  linarith only [schur_cap hw hn v,tail_budget hn v,hp v,residual_form v]

/-! ## Explicit bounds for the logarithm and angle -/

def aRef : ℝ := 1916922612182 / 10^12
def tRef : ℝ := 1278771811372 / 10^12
def bRef : ℝ := 2339318114267 / 10^12
def factorB : ℝ := 2*area^2/Real.pi

set_option maxHeartbeats 2200000 in
lemma area_error : |area - aRef| ≤ 2/10^9 := by
  have h := Real.abs_log_sub_add_sum_range_le (by norm_num : |(3:ℝ)/20| < 1) 12
  norm_num [Finset.sum_range_succ] at h
  have h₁ : area = 3*Real.log 2 + Real.log (17/20) := by
    rw [area,show (34:ℝ)/5 = 2^3*(17/20) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [h₁,aRef,abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,Real.log_two_lt_d9,Real.log_two_gt_d9]

lemma area_lower : 19/10 ≤ area := by
  have h := (abs_le.mp area_error).1
  unfold aRef at h
  linarith

lemma factorB_error : |factorB - bRef| ≤ 1/10^8 := by
  have h := abs_le.mp area_error
  unfold aRef at h
  have hl : (1916922612182/10^12 - 2/10^9:ℝ) ≤ area := by linarith [h.1]
  have hu : area ≤ (1916922612182/10^12 + 2/10^9:ℝ) := by linarith [h.2]
  have e := pow_le_pow_left₀ (by norm_num) hl 2
  have g := pow_le_pow_left₀ area_pos.le hu 2
  rw [factorB,bRef,abs_le,le_sub_iff_add_le,le_div_iff₀ Real.pi_pos,sub_le_iff_le_add,
    div_le_iff₀ Real.pi_pos]
  constructor <;> linarith [Real.pi_lt_d20,Real.pi_gt_d20]

lemma omegaW_le (x : ℝ) : omegaW x ≤ 29/10 := by
  by_cases h : x ∈ arc
  · rw [omegaW,Set.indicator_of_mem h,arcFactor,div_mul_eq_mul_div,div_le_iff₀
      (by have := area_pos; positivity)]
    have ht := mul_le_mul Real.pi_lt_d2.le (secA_bound h) (secA_pos h).le (by norm_num)
    linarith [area_lower]
  · rw [omegaW, Set.indicator_of_notMem h]; norm_num

lemma atan_error {x : ℝ} (hx : 0 ≤ x) (hu : x < 1) (k : ℕ) :
    |Real.arctan x - ∑ i ∈ Finset.range k, (-1:ℝ)^i*x^(2*i+1)/(2*i+1:ℕ)| ≤
    x^(2*k+1)*(1-x^2)⁻¹ := by
  let f := fun i : ℕ => (-1:ℝ)^i*x^(2*i+1)/(2*i+1:ℕ)
  have h : HasSum f (Real.arctan x) :=
    Real.hasSum_arctan (by rw [Real.norm_eq_abs,abs_of_nonneg hx];exact hu)
  have he := h.summable.sum_add_tsum_nat_add k
  rw [h.tsum_eq] at he
  rw [← show (∑' i : ℕ, f (i+k)) = Real.arctan x - ∑ i ∈ Finset.range k, f i by linarith,
    ← Real.norm_eq_abs]
  have hs : Summable (fun i => f (i+k)) := (summable_nat_add_iff k).mpr h.summable
  have hq := (hasSum_geometric_of_lt_one (sq_nonneg _) (show x^2 < 1 by nlinarith)).mul_left (x^(2*k+1))
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hasSum_le (fun i => ?_) hs.norm.hasSum hq)
  dsimp only [f]
  rw [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [← pow_mul,← pow_add,show 2*k+1+2*i = 2*(i+k)+1 by omega]
  apply div_le_self (by positivity)
  push_cast
  linarith

set_option maxHeartbeats 2200000 in
lemma angle_error : |angle - tRef| ≤ 1/10^9 := by
  have h := atan_error (by norm_num : (0:ℝ) ≤ 340/1131) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h
  have e : Real.arctan (340/1131) = Real.pi/2-angle := by
    rw [angle, ← Real.arctan_inv_of_pos width_pos]
    norm_num [width]
  rw [e] at h
  rw [tRef,abs_le]
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,Real.pi_gt_d20,Real.pi_lt_d20]

/-! ## Moment recurrences and their verified rational enclosures -/

def secCos (r : ℝ) := ∫ x in arc, secA x * Real.cos (r*x)
def sec2Cos (r : ℝ) := ∫ x in arc, secA x^2 * Real.cos (r*x)

lemma secCos_int (r : ℝ) :
    IntegrableOn (fun x => secA x * Real.cos (r*x)) arc :=
  (secA_cont.mul (by fun_prop : Continuous (fun x => Real.cos (r*x))).continuousOn).integrableOn_compact
    isCompact_Icc

lemma sec2Cos_int (r : ℝ) :
    IntegrableOn (fun x => secA x^2 * Real.cos (r*x)) arc :=
  ((secA_cont.pow 2).mul (by fun_prop : Continuous (fun x => Real.cos (r*x))).continuousOn).integrableOn_compact
    isCompact_Icc

lemma cos_pair (r x : ℝ) : Real.cos ((r+1)*x)+Real.cos ((r-1)*x) = 2*Real.cos x*Real.cos (r*x) := by
  rw [add_mul,sub_mul,one_mul,Real.cos_add, Real.cos_sub]
  ring

lemma secCos_step (r : ℝ) (hr : r ≠ 0) :
    secCos (r+1) + secCos (r-1) = 4*Real.sin (r*angle)/r := by
  rw [secCos,secCos,← integral_add (secCos_int _) (secCos_int _)]
  calc
    _ = 2 * ∫ x in arc, Real.cos (r*x) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      dsimp only
      rw [← mul_add,cos_pair,secA]
      have hc := (cos_pos hx).ne'
      field_simp
    _ = _ := by rw [arc,int_cos_symm _ _ angle_pos.le hr]; ring

lemma sec2Cos_step (r : ℝ) : sec2Cos (r+1) + sec2Cos (r-1) = 2*secCos r := by
  rw [sec2Cos,sec2Cos,← integral_add (sec2Cos_int _) (sec2Cos_int _),secCos,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [← mul_add,cos_pair,secA]
  have hc := (cos_pos hx).ne'
  field_simp

lemma secCos_one : secCos 1 = 2*angle := by
  have e : (∫ x in arc, secA x * Real.cos (1*x)) = ∫ _x in arc, (1:ℝ) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only
    rw [one_mul,secA,one_div,inv_mul_cancel₀ (cos_pos hx).ne']
  rw [secCos,e,arc,setIntegral_const,Real.volume_real_Icc_of_le (neg_le_self angle_pos.le),
    smul_eq_mul]
  ring

lemma sec2Cos_zero : sec2Cos 0 = 2*width := by
  have hc : ContinuousOn (fun x => 1/Real.cos x^2) arc :=
    continuousOn_const.div (Real.continuous_cos.pow _).continuousOn (fun _ h => pow_ne_zero _ (cos_pos h).ne')
  simp only [sec2Cos,zero_mul,Real.cos_zero,mul_one,secA,div_pow,one_pow]
  rw [arc_FTC (f := Real.tan) (fun _ h => Real.hasDerivAt_tan (cos_pos h).ne') hc, Real.tan_neg,
    angle,Real.tan_arctan]
  ring

lemma momentA (n : ℕ) : 2*area*trigM 1 n = secCos (2*n) := by
  rw [trigM,avg_one,secCos,mul_div_cancel₀ _ (by have := area_pos; positivity : 2*area ≠ 0)]

lemma momentB (n : ℕ) : 2*factorB*trigM 2 n = sec2Cos (2*n) := by
  rw [trigM,avg_pospow 1]
  change 2*factorB*(arcFactor^2/Real.pi * sec2Cos (2*n)) = _
  have := Real.pi_pos
  have := area_pos
  unfold factorB arcFactor
  field_simp


def rhsSin (k : ℕ) : ℝ := 2*Real.sin (k*angle)/k

lemma momentA_zero : trigM 1 0 = 1 := by
  rw [trigM,avg_one]
  simp only [Nat.cast_zero,mul_zero,zero_mul,Real.cos_zero,mul_one,sec_total]
  exact div_self (by have := area_pos; positivity)

lemma momentA_rec (n : ℕ) :
    area*(trigM 1 (n+1) + trigM 1 n) = rhsSin (2*n+1) := by
  have h := secCos_step (2*n+1) (by positivity)
  rw [show 2*(n:ℝ)+1+1 = 2*((n+1:ℕ):ℝ) by push_cast; ring,
    add_sub_cancel_right,← momentA,← momentA] at h
  rw [rhsSin]
  push_cast
  rw [div_eq_mul_inv] at h ⊢
  linarith only [h]

lemma momentB_zero : factorB*trigM 2 0 = width := by
  have h := momentB 0
  rw [Nat.cast_zero,mul_zero,sec2Cos_zero] at h
  linarith

lemma momentB_step (n : ℕ) :
    factorB*(trigM 2 (n+1) + trigM 2 n) = secCos (2*n+1) := by
  have h := sec2Cos_step (2*n+1)
  rw [show 2*(n:ℝ)+1+1 = 2*((n+1:ℕ):ℝ) by push_cast; ring,
    add_sub_cancel_right,← momentB,← momentB] at h
  linarith

lemma momentB_one : factorB*(trigM 2 1 + trigM 2 0) = 2*angle := by
  rw [momentB_step 0,Nat.cast_zero,mul_zero,zero_add,secCos_one]

lemma momentB_rec (n : ℕ) :
    factorB*(trigM 2 (n+2)+trigM 2 (n+1)+(trigM 2 (n+1)+trigM 2 n)) = 2*rhsSin (2*n+2) := by
  rw [mul_add,momentB_step (n+1),momentB_step n,rhsSin]
  push_cast
  rw [show 2*((n:ℝ)+1)+1 = 2*n+2+1 by ring,
    show 2*(n:ℝ)+1 = 2*n+2-1 by ring, secCos_step _ (by positivity)]
  ring

def trigNum (n : ℕ) : ℤ × ℤ :=
  Nat.rec (1,0) (fun _ d =>
    (d.1*340-d.2*1131,d.1*1131+d.2*340)) n

lemma trigNum_eq (n : ℕ) :
    Real.cos (n*angle) = (trigNum n).1 / (1181:ℝ)^n ∧
    Real.sin (n*angle) = (trigNum n).2 / (1181:ℝ)^n := by
  induction n with
  | zero => simp [trigNum]
  | succ n h =>
    have e : trigNum (n+1) =
      ((trigNum n).1*340-(trigNum n).2*1131,(trigNum n).1*1131+(trigNum n).2*340) := rfl
    rw [Nat.cast_succ,add_mul,one_mul,Real.cos_add,Real.sin_add,cos_angle,sin_angle,h.1,h.2,
      e,pow_succ]
    push_cast
    constructor <;> ring

def arithOK (k : ℕ) (c : ℤ) (q : ℕ) : Bool :=
  decide ((c * Int.ofNat (k*1181^k) - Int.ofNat (q*2*10^24) * (trigNum k).2).natAbs ≤
    10*10^12*(k*1181^k))

lemma intAbs_bound {x : ℤ} {n : ℕ} (h : x.natAbs ≤ n) : |(x:ℝ)| ≤ n := by
  have g := Int.ofNat_le.mpr h
  simp only [Int.natCast_natAbs] at g
  exact_mod_cast g

lemma arithOK_sound {k : ℕ} (hk : 0 < k) {c : ℤ} {q : ℕ} (h : arithOK k c q = true) :
    |(c:ℝ)/(10^12)^2 - q * rhsSin k| ≤ 10/10^12 := by
  rw [arithOK,decide_eq_true_eq] at h
  have hc := intAbs_bound h
  simp only [Int.ofNat_eq_natCast] at hc
  push_cast at hc
  rw [rhsSin,(trigNum_eq k).2]
  have hpos : 0 < (10:ℝ)^24 * ((k:ℝ)*1181^k) := by positivity
  rw [← mul_le_mul_iff_left₀ hpos, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
  convert hc using 1 <;> try rfl
  · congr 1
    field_simp
    ring
  · ring

def readInt (code i : ℕ) : ℤ :=
  Int.ofNat (code / ((10^14)^i) % (10^14)) - 10^13

def mInt (n : ℕ) : ℤ := readInt 999326140652710006964365653099951343950001000110635275510003083899096099936883317861000748221347409993829896967100027724254931000161009336509994471068889100076657777310999272477820210004443726944099999247332460999560365040710007477218268099918884650661000604240054809998087723225099970648015781000689134093609991384743856100074872295830999617026498309998817802547100058972983420999126907358510008696399369099942529566151000081088488310004499828662099915861360891000959032450209992423546396100029781401631000271998358909992367729013100100944126950999077444995510005240888653100005953209800999363109716310010141628176099894001646431000750942337209998179566303099953777844741000967470964709988394742170100096850077460999554177985409997593073587100086478878310998784951382110011661960218099927651055091000024606452410007027930488099878513090481001332959976509989945224474100032904312171000479430872609988481482137100145737387720998718870111710006665889688100019382091070998981619049010015277266890099846115012811001030042461909998459974058099919286084111001531911567209982338115535100141133727750999436425970109994894232391100145704089170998050199229010018019600861099896515770200999880141074710012885615570099792485161641002193536372309984303497042100037713745461001008436851609978742880871100257873220000997825551244910009997107878100059145443830997918772873910029528663025099713430236801001782349052909999974099884099808616376331003317387401209963181104579100279292868180999153101781709984206338971100368910826560995285439090210041801625294099790506459200999004105441910041312819188099379377808941006324758620809958685743596100001453654531004897456764709910279268096101050251757010991764689603710018692191305100759200047670982309714298710244852987179097781939428900999916709352111000000000000 n
def hInt (n : ℕ) : ℤ := readInt 999433837326810038408368477099403837413621006149083020009957582365376100078222377331003130279853209938171561386100728263747750994059725743110024710325389100206421817120993826150092310084156562787099210884179611004588639531410005505733845099411603851181009575807986509897904784176100730655710820998429762971209947498511184101086220133990986835094788610109909660862099539003339560995800000498010125829812363098254677219721016531914230909907426216954099725612965841015840106063609747260606665102657987501230982792517228209979235200751102641606541580952998339530410521745285953097068359123520967130294900811421982999212 n
def mRat (n : ℕ) := (mInt n:ℝ) / 10^12
def hRat (n : ℕ) := (hInt n:ℝ) / 10^12

def errOne (n : ℕ) := arithOK (2*n+1) (1916922612182 * (mInt (n+1)+mInt n)) 1
def errTwo (n : ℕ) := arithOK (2*n+2) (2339318114267 *
  (hInt (n+2)+hInt (n+1)+(hInt (n+1)+hInt n))) 2

def every (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec true (fun i h => h && f i) n

lemma every_ok {n : ℕ} {f : ℕ → Bool} (h : every n f = true)
    (i : ℕ) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (every n f && f n) = true at h
    rw [Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.2
    · exact ih h.1 (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
lemma certA : every 127 errOne = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
lemma certB : every 42 errTwo = true := by decide +kernel

lemma certM : every 128 (fun i => decide ((mInt i).natAbs ≤ 2*10^12)) = true := by decide +kernel
lemma certH : every 44 (fun i => decide ((hInt i).natAbs ≤ 2*10^12)) = true := by decide +kernel

lemma mRat_bound (i : ℕ) (hi : i < 128) : |mRat i| ≤ 2 := by
  have h := intAbs_bound (of_decide_eq_true (every_ok certM i hi))
  rw [mRat,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^12),div_le_iff₀ (by positivity)]
  exact_mod_cast h

lemma hRat_bound (i : ℕ) (hi : i < 44) : |hRat i| ≤ 2 := by
  have h := intAbs_bound (of_decide_eq_true (every_ok certH i hi))
  rw [hRat,abs_div,abs_of_pos (by norm_num : (0:ℝ)<10^12),div_le_iff₀ (by positivity)]
  exact_mod_cast h

lemma certA_error (n : ℕ) (hn : n < 127) :
    |aRef * (mRat (n+1)+mRat n) - rhsSin (2*n+1)| ≤ 10/10^12 := by
  have h := arithOK_sound (by omega : 0 < 2*n+1) (every_ok certA n hn)
  push_cast at h
  rw [aRef,mRat,mRat]
  convert h using 1
  congr 1
  ring

lemma certB_error (n : ℕ) (hn : n < 42) :
    |bRef * (hRat (n+2)+hRat (n+1)+(hRat (n+1)+hRat n)) - 2*rhsSin (2*n+2)| ≤ 10/10^12 := by
  have h := arithOK_sound (by omega : 0 < 2*n+2) (every_ok certB n hn)
  push_cast at h
  unfold bRef hRat
  convert h using 1
  congr 1
  ring

lemma mRat_zero : mRat 0 = 1 := by
  have h : mInt 0 = 1000000000000 := by decide +kernel
  norm_num [mRat,h]

lemma m_error_scaled (n : ℕ) (hn : n < 128) :
    |area * trigM 1 n - aRef * mRat n| ≤ 2/10^9 + n*(10/10^12) := by
  induction n with
  | zero => simpa [momentA_zero,mRat_zero] using area_error
  | succ n ih =>
    have h := abs_le.mp (ih (by omega))
    have hc := abs_le.mp (certA_error n (by omega))
    have he := momentA_rec n
    rw [abs_le, Nat.cast_succ]
    constructor <;> linarith only [h.1,h.2,hc.1,hc.2,he]

lemma m_error (n : ℕ) (hn : n < 128) :
    |trigM 1 n - mRat n| ≤ 1/10^8 := by
  have h := abs_le.mp (m_error_scaled _ hn)
  have hm := mRat_bound _ hn
  have ha := abs_le.mp (show |(area-aRef)*mRat n| ≤ 2/10^9*2 by
    rw [abs_mul]; exact mul_le_mul area_error hm (abs_nonneg _) (by norm_num))
  have hn' : (n:ℝ) < 128 := by exact_mod_cast hn
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_right₀ area_pos).mp
    linarith only [h.1,ha.2,area_lower,hn']
  · apply (mul_le_mul_iff_right₀ area_pos).mp
    linarith only [h.2,ha.1,area_lower,hn']

lemma hRat_zero : |width - bRef * hRat 0| ≤ 2/10^12 := by
  have h : hInt 0 = 1421982999212 := by decide +kernel
  norm_num [width,bRef,hRat,h]

lemma hRat_pair0 : |2*angle - bRef*(hRat 1+hRat 0)| ≤ 3/10^9 := by
  have h₀ : hInt 0 = 1421982999212 := by decide +kernel
  have h₁ : hInt 1 = -328697050992 := by decide +kernel
  have h := abs_le.mp angle_error
  unfold tRef at h
  simp only [bRef,hRat,h₀,h₁]
  push_cast
  rw [abs_le]
  constructor <;> linarith [h.1,h.2]

def deltaB (n : ℕ) := factorB * trigM 2 n - bRef * hRat n

lemma deltaB_pair (n : ℕ) (hn : n < 43) :
    |deltaB (n+1)+deltaB n| ≤ 3/10^9 + n*(10/10^12) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero,deltaB,deltaB,sub_add_sub_comm,← mul_add,← mul_add,
      momentB_one]
    exact hRat_pair0
  | succ n ih =>
    have h := abs_le.mp (ih (by omega))
    have hc := abs_le.mp (certB_error n (by omega))
    have he := momentB_rec n
    rw [abs_le, Nat.cast_succ]
    unfold deltaB at h ⊢
    constructor <;> linarith only [h.1,h.2,hc.1,hc.2,he]

lemma deltaB_bound (n : ℕ) (hn : n < 44) : |deltaB n| ≤ 2/10^12 + n*(4/10^9) := by
  induction n with
  | zero => simpa only [deltaB,momentB_zero,Nat.cast_zero,zero_mul,add_zero] using hRat_zero
  | succ n ih =>
    have ht : n < 43 := by omega
    have hn' : (n:ℝ) < 43 := by exact_mod_cast ht
    have h := abs_le.mp (ih (by omega))
    have g := abs_le.mp (deltaB_pair _ ht)
    rw [abs_le,Nat.cast_succ]
    constructor <;> linarith only [h.1,h.2,g.1,g.2,hn']

lemma h_error (n : ℕ) (hn : n < 44) :
    |trigM 2 n - hRat n| ≤ 1/10^6 := by
  have h := abs_le.mp (deltaB_bound _ hn)
  unfold deltaB at h
  have ha := abs_le.mp (show |(factorB-bRef)*hRat n| ≤ 1/10^8*2 by
    rw [abs_mul]; exact mul_le_mul factorB_error (hRat_bound _ hn) (abs_nonneg _) (by norm_num))
  have hn' : (n:ℝ) < 44 := by exact_mod_cast hn
  have hb : 2 ≤ factorB := by
    have k := (abs_le.mp factorB_error).1
    unfold bRef at k
    linarith
  have hp : 0 < factorB := by linarith only [hb]
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h.1,ha.2,hb,hn']
  · apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h.2,ha.1,hb,hn']

/-! ## Integer certificate for the remaining real quadratic form -/

/- A rational square factor. Entries in row i, columns 0 through i,
are base-10^14 digits offset by 10^13 and divided by 10^12. -/
def cCode : ℕ → ℕ
  | 0 => 10104650520233
  | 1 => 1024335773345910374634095732
  | 2 => 103722736729641041909176856710574080328706
  | 3 => 10635339754943106017148523931010333439506209771089976226
  | 4 => 1081499464079710561820098152104736401900080982696697844109618731155808
  | 5 => 109836243077241061910781095410319556210795096391585690131010770003433210579873282273
  | 6 => 11341626016236102274570330391020945443124609407488547064102112454485200993082851123409633049918837
  | 7 => 1126917008022410295648566426105815599489640929837249380210418034240924099119685122130996254413236609934296492474
  | 8 => 112915844954691062023143070710228657766020093730904225581054736201257609830389915918099909793200901015528893992710319432374596
  | 9 => 11633671992612103151509007751001803548394609643436441485104416848908570995803434676909934805260121099942750398440984379457310609799231583454
  | 10 => 1175001106538010038749867642103334597112660961373293031210208004344971098630068367000982415646539410216217816958100278186266251002766923112109982209287128
  | 11 => 115861004870081028125390746510347969837951093272608600871049502979669809895413535308097700907632321018514882653809741295776761100513539711621008028474384910230465696046
  | 12 => 11658669336716105647900945330991134502251609679769211073105672270188720964709769974810098140975843102714785878520984553364376210229000640411098205203855091003050267274909840977291570
  | 13 => 1186137676024010390880510012097751869674061001573963754110188048422531096416259182881023837684878809932792068322098694462087581019532139294709798778175890101930573270720990515953934610084512021144
  | 14 => 120371931137540999134907986010137968794277098718657604571008712111425309936254421626100429724312620998112965617809938540179756100291920714170988571895295410020437978617099766050902681008254886212810065308656321
  | 15 => 11877469393810100653865617201041961160146009479050069258104146249753670981627510701809950406104769102576639025650977288720365710141459036704100336339567730993796065790010164538062497098539869957991002320326297809818498634740
  | 16 => 1191484017232910417222682761100686458011860958583152535210449829328369096626026265721014337973327810066079251350097372717369441024452814077309871961146677099821586921731013213274544409829975134452100794306155280985070585444010075032391823
  | 17 => 120873936912631027400019870309866917377038098951449902231027802021013109730634731473101838867960350994953630484709912213927366101955876919230984505473154910051317126986100252819659430990241741131210098126158223099459735251071010207513791009976290596238
  | 18 => 12130432448504101703709577920985541260198210109861050696100796918380610976356208145110247117655589098104839598641004900066182810114990032339097569254889321017718451424609971057177193099014065715661016628753240709896626309058099903300358490994744115319109990319197124
  | 19 => 1212906662282110042458865470101038503328940986554903811910091534190332099468280268291003383622842609936209832317100635495338561008072807602809767147060393102284688849750998112304771409763922705066103198333616940988510029383809746239318765103313971893160982776401577110073125573286
  | 20 => 121033941829571021028979277510228720496307097241626003291034111086113009746187019907100200745780491016673093119309826304457179101307464883650985708476704310140582297782099824680426500986680419301910251461301308097863473414020998347831833310294663010173097191807451311020579797043409929511154362
  | 21 => 12198749861758102622079727661001882444261909740394254505102420289709730972016135801710204036720327100140373688740980782405028210209267018575098371937250821010510841146809969767515577099113201623171014743145789509836857406404100904969906541006314453433209819166221395101214442009910997982630250009980205105072
  | 22 => 1219907408717710264047140854098249582918310996828793307310256066438507097780481308131027837764854009782626152221099737804492601022912818549109754829453065101915901964420988810244266110008413970740101382418995210980913034224410182909391291099239454853300989432417117410244841494410098341828644790999816271280510035822408863
  | 23 => 122893108410391018808496593609945549561811099942707021521014195938659409803161245542101434215989610981335322375610156536802297100287790075890980745667632410231567580564098070901965881005050804563710112444368603097767781876081015234315031009985480883082098952236783461012672867232209936468634587099734204165321010714960119309971170436238
  | 24 => 12348197343662101080625211491006625139588509913519125827101331807254180983017118910310083820335764099692851521141004592268320509949573510774099786924453521009356911069309868641440146101205988826641000600288552109852615634072101981903161710992059890309209912809402585101774207645110989227243897909941456604951101471198820570980662765723510055773801800
  | 25 => 1224253068069310156012097961100518175066350980440114732210166225595150097524703728981018886088824110029702832528099118495658161010802610389309936009890189099966881229081003589549429510003281123681099482943173020998803985827810110812504099098647570922071005094525287710058822008126098639122154821013648011624210068859521072096977780464481065879436807909669640469595
  | 26 => 122765923427321034296388213709993821723776098401550614891027897866984009787520314244102693512738720985406557455709883623327234101499796392970980502446867810140843868002100113396758000987770037409510100468723599099554587946211006164732851409908649974295100411869898361005166147535409864320904761101426279220050995188610626309827476850531102975364954630953786795965010207955611006
  | 27 => 12360306088777102681893422780992736621362909915594203290102045421716250972221561715510199324552332097866258640451006524801800210157976931694098397261149001021517691419509831307558141099863028614051016206403992609836246461052101191627655100991150384129610045424390874100577198393260987030557150510163984851322098959379198070995145842688110213635051207098012391614351013318431879309971544726291
  | 28 => 1241605112947210167787583911100274682763620985266650951610136166366271098089441866661020200679163609865942129087101001777181651002839305815409852070920645101215411508640983152344919810142913109503100107481168850985236523599610171036309090098488338848191008600970814210010863510475098692878283451016102466414609861200368076100359136276571012273422660409815741408932100440593951551021500714341809852392077479
  | 29 => 124054992067521018062266167510074598876296097609649279601029860266808709850633263070101304984397350992138909050410037541729068100337798528340989285776779110094705791359099499677734661007446065491309924677378293099954971243951008850676768109875081851054101340472484470994292582862609940475801239101573850254630986040529869810071992906682100384262252840984701283418610098894732575101138247220680952843815121710265109112871
  | 30 => 12376175523861102873921554300999766999141109775060800890103543815460650964679442573610125254959142099572436451130994540042422610061440598460098523366367371014864642860309981765337247099700229859211003472350814009989534034333099976754509720999315253659810043882895119099233124762021001243767234710086215430813098669560361221007601202166110012642244641099045827455851013298885654910011682138277097750342588791056193241833609708987798627
  | 31 => 1239650132325510353662462903098960640550900988526251467610289110604960096408975152431030363196257209928088701711099530158703741015947378993909865350706273102087912979960985734434637509943325195905100938231109650987518857434810086955158471100072988016540992974417833610044496071012099995724277111003308586116709915696322635100689406700741000693872255809912465195875101185696380290992756551938909888900806484102575229179150953150348526910223089837336
  | 32 => 124803848247561028898878133009895122269069099505707624911018287675922409732622749550102621888423040982964758153110004339127125101145298912380979172809343010162653550123097978575419601009366494457910107842458674098763220685961016981178630109868652956004099910074221151011937117510109887452216731100722228115750993460291771110056335792856100123109933940991785303670810130052052956098970098593790999292031989610169002215385097936364842101023219951863509911442414996
  | 33 => 12553279880135101596869842601000514012523709891085214242101718385152450980193797729710175004699834099015337467190999680802367110058940315705098568810895571019112781263009859775949397101340062756250998108610375209878055654428101132696094800984076380535510132157093608100072864207090987248814347910140860804942098830417986811007536637383109987352341015099155758805311012678086354609870895300490100560821974051007951782365009829992545721100928576679831006398123067209933715836739
  | 34 => 1254816711843210136623096778100930525325350977197216623010269827593660097586788618781016175193032409956863570627099194458806601016376363038809899029826593101277685056020988203308235710077249664622099710663955280994256041258310097724833580099311288725081010019528957509908027268917099967864960071009525102286709876449316239101226143951740993869536444809967711326787101257024580860987101506158610087774486538100055535953590987728042455810117435697090100434961599850967652889011210191627549683
  | 35 => 124977103247581025414275318910033250488936097476195995111036149500817509654370362983102424244748650991364801848509911385225139102218258826010973548472261310111201422935099238510696191001448383964510004941614955099212674119271011199980217509954553843897100065041161160998594744429610025756364028099984626002350996449681513810069070671907099100933756791002900823600910064534634905098746572571721009076521393109978573598586099381753256141012497122384609968963197902098415007915941046691092720609750176677477
  | 36 => 12484288482081103743427783110989586158778409865200588390103192140957130961613246133410320693831526098231817676090999378410803310183116571299097137024035251027876165308109911555031956100057641043941008635890298409919457809656101558615486640987078539647009982981331055100535655630050992898888570010044515245564100052599190410996865912983210003371935294100312303358761001048618566409925104050138100859985223270997355985860709952177219429100955486107010991206247110009939802524242102172696644490954429678952510226303424037
  | 37 => 1255773746689510354159467328098432385645690997940402052610183384184924097079678332501029723664758909793706881622100648075565371009010965705509783935330604102597606126490979293307174510040983041956100616156240330984545911386110127234228285098194383505121010570845573810070072262147099067799505921012901228701209902986877604099932087276931008418921365009929590403154100338790666290995539005697010061427271966099779227569390995742749836810098349618546099024481965591002529433828110127598890372097955110696321030149208598009867308149149
  | 38 => 126608625762011019538476380009945838017945099529756422011012624383559709819362106009101870976997450986797628261610038715203474100602906079260985717637431710182330934868098442179609051007572443879710016157303652098934943779001017173751719909867309222820101482068027030994932611902809901625840324101017933992000985607964499810116717177830100058296237450989226065005610111911604662099148371562251006320682986209970423461773099545747339771009479110655609884352664887100689875475451004223590536709848338263792101279538574900994045896147410001637432094
  | 39 => 12680452060087100980813761311009764191205609802972988890102205245401490980435293354310133281403377099612447031730993921827448910131555535944098377946561721015152432375609903580617834100101485635101007249916791709934141243615101172393384740986395391740010097696916948099281658687610998240679793110095116967029099212417139851011386669216609900437950266099970637173231009672376555109883126979565101078450540870993851459469909990073115414100957414209500988475755147010096324809737099796609918900990632075557910127467018203099852384136710980908094419810124506321424
  | 40 => 1260840374578210205584681203100929498558530970131441860110371723678507096727369368921021308682618109943405280966098909256131941022461726788009744861190247102125702344140988362508051209987080984524101310771473440980789141890610094000941388099071422463531006146150367709964894581980099771058773281007773878145509936584822103100331475527030994926451666610052940014362099992582208230994323895521310086085032576099032735189791004112418933910044652387015098854086164361009956468017109951595978168099676228785531011420916107109934781484429099017762711081037243613825009792756882890
  | 41 => 125345663378901040780971890509916583987914097998392280471039606149004509564426485188103416998519430982549768930009971956943170102151759602990968609099288010298237699050098010540345381004979932480810112055771042097740981844381024861409627009906615448281100425851626371002747645619809965146282750101063122648030988803782089410014553786486100199184582980997552591913710007393855734100039095826521000176279098609969049554771100570103256480999071544439509935677456987100979689085400994549791699209988032154913100728610810220990083467125509986002635679101762968571120956727351371010223339894844
  | 42 => 12559701236278104998569776620976565905195509989357096116102374137774400962070948066710377290558017097383520719691009023100453410098770789141097474642350051030662632597109748473501627101273672553831002812183597009827122598608102486049814860977207581636410065269054380100178779723430989593406380010091349535442098458689024501011108840760610036244517463099355869835161008891282458509937081478091099944347903521005114880691309968961193819099982872128390997591077200610063722730611099476464076410999476692161910066227170598099104730956661005450399744910085712088662098026466187901035834439374609829480328561
  | 43 => 1269876338401810351094647219098106305753791004369852129010094491636095097885231618321026038922231409784844557064101083819579391001920978219509859858801779102154121622540979133447763510130236313608099819236464110990277356394010181358938913098038598340221013834496707609982144908534099275503451051014866858386309879992161833101548851226950992349969916909924526910173100889103324930987417369529710098965594107100053081376730991213244344310083038590134099462076624141004999915785909956238016472099910831147321006301965869109900010416983100787666364971000666086640409869191167153101576621480150982601445548510065403575253
  | _ => 0

def cInt (k i : ℕ) : ℤ := if k ≤ i then readInt (cCode i) k else 0
def cRat (k i : ℕ) := (cInt k i:ℝ)/10^12
def rInt (k i : ℕ) := mInt (Nat.dist k (i+84))
def rRat (k i : ℕ) := mRat (Nat.dist k (i+84))
def igram (K : ℕ) (a : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  iSum K fun k => a k i * a k j

def denI (i : ℕ) : ℕ := 500*ff (2*i)
def diaI (i j : ℕ) : ℤ :=
  if i = j then 391*divInt i^2 + (if i = 0 then 120*Int.ofNat (ff (2*i)) else 0) else 0
def padI (i j : ℕ) : ℤ := if i=j then 5*10^40 else 0
def matErr (i j : ℕ) : ℤ :=
  diaI i j*63*10^44 - Int.ofNat (denI i) *
    (63*(mInt (Nat.dist i j)*10^32 + vInt i j + igram 44 cInt i j*10^20 + padI i j) +
      10*(hInt (Nat.dist i j)*10^12-igram 128 rInt i j)*10^20)
def fits (i j : ℕ) : Bool := decide ((matErr i j).natAbs ≤ 63*denI i*10^36)
def rowOK (i : ℕ) : Bool := every 44 (fits i)

def diagR (i j : ℕ) : ℝ := if i = j then 391/500 * weight i +
    (if i = 0 then 6/25 else 0) else 0

def rationalRes (i j : ℕ) : ℝ :=
  diagR i j - mRat (Nat.dist i j) -
    (hRat (Nat.dist i j) - gram 128 rRat i j)/(63/10) - vEntry rawP i j

def refGram (i j : ℕ) : ℝ := gram 44 cRat i j + if i = j then 1/2000 else 0

lemma gram_approx (K i j : ℕ) (M : ℕ → ℕ → ℤ) (c : ℕ → ℕ → ℝ)
    (h : ∀ k l, c k l = (M k l:ℝ)/10^12) :
    gram K c i j = (igram K M i j:ℝ)/10^24 := by
  rw [gram,igram,iSum_eq,Int.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [h,h,Int.cast_mul]
  ring

lemma denI_pos (i : ℕ) : 0 < (denI i:ℝ) := by
  rw [denI,ff_eq]
  positivity

lemma diagR_eq (i j : ℕ) : diagR i j = (diaI i j:ℝ)/(denI i:ℝ) := by
  rw [diagR,diaI,denI,ff_eq]
  split
  · rw [Int.cast_add,Int.cast_mul,Int.cast_pow,divInt_eq,weight]
    split
    · simp only [Int.ofNat_eq_natCast]
      push_cast
      field_simp
      ring
    · push_cast
      ring
  · simp

lemma padI_eq (i j : ℕ) : (if i = j then (1:ℝ)/2000 else 0) = (padI i j:ℝ)/10^44 := by
  rw [padI]
  split <;> norm_num

lemma matErr_eq (i j : ℕ) :
    (matErr i j:ℝ) =
      (rationalRes i j - refGram i j) * (63*(denI i:ℝ)*10^44) := by
  rw [matErr,rationalRes,refGram,diagR_eq,← vInt_eq,mRat,hRat,padI_eq,
    gram_approx 128 i j rInt rRat (fun _ _ => rfl),
    gram_approx 44 i j cInt cRat (fun _ _ => rfl)]
  simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_pow, Int.cast_natCast, Int.cast_add]
  have ht := denI_pos i
  field_simp
  ring

lemma fits_sound (i j : ℕ) (h : fits i j = true) :
    |rationalRes i j - refGram i j| ≤ 1/10^8 := by
  rw [fits,decide_eq_true_eq] at h
  have ht := intAbs_bound h
  rw [matErr_eq, abs_mul, abs_of_pos (by have := denI_pos i; positivity :
    (0:ℝ) < 63*denI i*10^44)] at ht
  push_cast at ht
  apply (mul_le_mul_iff_left₀ (by have := denI_pos i; positivity : 0 < 63*(denI i:ℝ)*10^44)).mp
  exact ht.trans_eq (by ring)

lemma dist_small {n i j : ℕ} (h : i < n) (k : j < n) : Nat.dist i j < n := by
  rcases le_total i j with e|e
  · rw [Nat.dist_eq_sub_of_le e]; omega
  · rw [Nat.dist_comm,Nat.dist_eq_sub_of_le e]; omega

lemma gram_error (i j : ℕ) (hi : i < 44) (hj : j < 44) :
    |gram 128 rowM i j - gram 128 rRat i j| ≤ 128*(5/10^8) := by
  rw [gram,gram,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  suffices h : ∀ k ∈ Finset.range 128, |rowM k i*rowM k j-rRat k i*rRat k j| ≤ 5/10^8 by
    refine (Finset.sum_le_sum h).trans ?_
    simp
  intro k hk
  rw [Finset.mem_range] at hk
  have h₁ : |rowM k i - rRat k i| ≤ 1/10^8 :=
    m_error _ (dist_small hk (by omega : i+84<128))
  have h₂ : |rowM k j - rRat k j| ≤ 1/10^8 :=
    m_error _ (dist_small hk (by omega : j+84<128))
  have h₃ : |rRat k i| ≤ 2 := mRat_bound _ (dist_small hk (by omega : i+84<128))
  have h₄ : |rRat k j| ≤ 2 := mRat_bound _ (dist_small hk (by omega : j+84<128))
  have h₅ : |rowM k j| ≤ 3 := by
    have := abs_le.mp h₂
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp h₄).1,(abs_le.mp h₄).2]
  rw [show rowM k i*rowM k j-rRat k i*rRat k j =
    (rowM k i-rRat k i)*rowM k j + rRat k i*(rowM k j-rRat k j) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₁ h₅ (abs_nonneg _) (by norm_num))
    (mul_le_mul h₃ h₂ (abs_nonneg _) (by norm_num))).trans (by norm_num)

lemma residual_err (i j : ℕ) (hi : i < 44) (hj : j < 44) (h : fits i j = true) :
    |residual i j - refGram i j| ≤ 2/10^6 := by
  have ha := abs_le.mp (m_error _ (dist_small hi hj |>.trans (show 44 < 128 by decide)))
  have hb := abs_le.mp (h_error _ (dist_small hi hj))
  have hc := abs_le.mp (gram_error i j hi hj)
  have hd := abs_le.mp (fits_sound _ _ h)
  unfold rationalRes diagR at hd
  rw [abs_le,residual,cosineMat,cosineMat]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2]

/-! ## Positive definiteness with an explicit allowance for entrywise errors -/

lemma gram_floor (v : ℕ → Data) :
    (1/2000) * (∑ i ∈ Finset.range 44, ‖v i‖^2) ≤ form 44 refGram v := by
  have e : form 44 refGram v = form 44 (gram 44 cRat) v +
      (1/2000) * (∑ i ∈ Finset.range 44, ‖v i‖^2) := by
    simp only [form,refGram,add_mul,Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,if_pos hi,real_inner_self_eq_norm_sq]
  rw [e,form_gram]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma residual_nonneg (h : ∀ i < 44, ∀ j < 44, fits i j = true) (v : ℕ → Data) :
    0 ≤ form 44 residual v := by
  have e (i : ℕ) (hi : i ∈ Finset.range 44) (j : ℕ) (hj : j ∈ Finset.range 44) :
      refGram i j * ⟪v i,v j⟫_ℝ - residual i j * ⟪v i,v j⟫_ℝ ≤
        1/10^6 * (‖v i‖^2 + ‖v j‖^2) := by
    rw [Finset.mem_range] at hi hj
    rw [← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_sub_comm]
    have ha := residual_err i j hi hj (h _ hi _ hj)
    refine (mul_le_mul ha (abs_real_inner_le_norm (v i) (v j)) (abs_nonneg _) (by norm_num)).trans ?_
    linarith only [sq_nonneg (‖v i‖ - ‖v j‖)]
  have s := Finset.sum_le_sum fun i hi => Finset.sum_le_sum (e i hi)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat] at s
  have hb := gram_floor v
  unfold form at hb ⊢
  have h₀ : 0 ≤ ∑ i ∈ Finset.range 44, ‖v i‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith only [s,hb,h₀]

/-! ## Kernel checks for all 1936 entries -/

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma block0 : every 4 (fun j => rowOK (4*0+j)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma block1 : every 4 (fun j => rowOK (4*1+j)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma block2 : every 4 (fun j => rowOK (4*2+j)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma block3 : every 4 (fun j => rowOK (4*3+j)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma block4 : every 4 (fun j => rowOK (4*4+j)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma block5 : every 4 (fun j => rowOK (4*5+j)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma block6 : every 4 (fun j => rowOK (4*6+j)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma block7 : every 4 (fun j => rowOK (4*7+j)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma block8 : every 4 (fun j => rowOK (4*8+j)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma block9 : every 4 (fun j => rowOK (4*9+j)) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma block10 : every 4 (fun j => rowOK (4*10+j)) = true := by decide +kernel

lemma all_entries (i : ℕ) (hi : i < 44) (j : ℕ) (hj : j < 44) : fits i j = true := by
  have hk : i / 4 < 11 := by omega
  have e : every 4 (fun r => rowOK (4*(i/4)+r)) = true := by
    generalize i/4 = k at hk ⊢
    interval_cases k
    · exact block0
    · exact block1
    · exact block2
    · exact block3
    · exact block4
    · exact block5
    · exact block6
    · exact block7
    · exact block8
    · exact block9
    · exact block10
  have h : rowOK (4*(i/4)+i%4) = true := every_ok e (i%4) (by omega)
  rw [Nat.div_add_mod] at h
  exact every_ok h j hj

lemma result (u : Data) (hu : ‖u‖ = 1)
    (h : ∀ v : Data, ‖v‖ = 1 → objective v ≤ objective u) :
    EvenUpToTranslationAndModulation u :=
  reduce_to_residual omegaW_le (residual_nonneg all_entries) u hu h

end DMS
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_07535.main := by
  exact DMS.result
