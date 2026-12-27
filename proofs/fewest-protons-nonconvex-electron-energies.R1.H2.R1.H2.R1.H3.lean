import OMAReductions.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1_H2_R1

-- Step fewest-protons-nonconvex-electron-energies.R1.H2.R1.H2.R1.H3: hypothesis H3 of reduction fewest-protons-nonconvex-electron-energies.R1.H2.R1.H2.R1
-- Credit: @derek1403
-- Every cell is parametrized by the unit cube with its product probability measure, and the lattice function
-- is the mean over the cell. Poincare on the cube: compare two independent points and exchange their
-- coordinates one at a time. The quadrilateral inequality |a-d|^2 + |b-c|^2 <= |a-b|^2 + |c-d|^2 + |a-c|^2 + |b-d|^2
-- makes the mean square differences subadditive, so that only one-dimensional differences remain.

open OMA.S_fewest_protons_nonconvex_electron_energies MeasureTheory Filter Topology

namespace FewestProtonsLattice

/-! ### Poincare on the unit cube -/

/-- The uniform probability measure on the unit interval. -/
noncomputable def ν : Measure ℝ := volume.restrict (Set.Ico 0 1)

instance : IsProbabilityMeasure ν := ⟨by simp [ν]⟩

lemma sq_mean_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℂ}
    (h1 : Integrable g μ) (h2 : Integrable (fun x => ‖g x‖ ^ 2) μ) :
    ‖∫ x, g x ∂μ‖ ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
  set m := ∫ x, ‖g x‖ ∂μ
  have a : ‖∫ x, g x ∂μ‖ ≤ m := norm_integral_le_integral_norm _
  have b : 0 ≤ ∫ x, (‖g x‖ ^ 2 - 2 * m * ‖g x‖ + m ^ 2) ∂μ :=
    integral_nonneg fun x => by
      have := sq_nonneg (‖g x‖ - m)
      change 0 ≤ ‖g x‖ ^ 2 - 2 * m * ‖g x‖ + m ^ 2
      linarith
  have i1 : Integrable (fun x => ‖g x‖ ^ 2 - 2 * m * ‖g x‖) μ := h2.sub (h1.norm.const_mul _)
  rw [integral_add i1 (integrable_const _), integral_sub h2 (h1.norm.const_mul _),
    integral_const_mul] at b
  simp only [integral_const, probReal_univ, one_smul] at b
  have c : ‖∫ x, g x ∂μ‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg _) a 2
  change 0 ≤ (∫ x, ‖g x‖ ^ 2 ∂μ) - 2 * m * m + m ^ 2 at b
  linarith

lemma bdd_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {E : Type*}
    [NormedAddCommGroup E] {g : α → E} (hg : AEStronglyMeasurable g μ) {C : ℝ} (h : ∀ x, ‖g x‖ ≤ C) :
    Integrable g μ := Integrable.of_bound hg C (Eventually.of_forall h)

section cube
variable {ι : Type*} [Fintype ι]

/-- The uniform probability measure on the unit cube. -/
noncomputable def Q (ι : Type*) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => ν

instance : IsProbabilityMeasure (Q ι) := by unfold Q; infer_instance

/-- Two independent points of the cube, coordinate by coordinate. -/
noncomputable def QQ (ι : Type*) [Fintype ι] : Measure (ι → ℝ × ℝ) := Measure.pi fun _ => ν.prod ν

instance : IsProbabilityMeasure (QQ ι) := by unfold QQ; infer_instance

/-- Coordinates of the second point where `p` holds, of the first point elsewhere. -/
def mix (p : ι → Bool) (z : ι → ℝ × ℝ) : ι → ℝ := fun i => if p i then (z i).2 else (z i).1

lemma mix_mp (p : ι → Bool) : MeasurePreserving (mix p) (QQ ι) (Q ι) := by
  refine measurePreserving_pi (f := fun i (y : ℝ × ℝ) => if p i then y.2 else y.1) _ _ fun i => ?_
  by_cases h : p i
  · simpa [h] using measurePreserving_snd (μ := ν) (ν := ν)
  · simpa [h] using measurePreserving_fst (μ := ν) (ν := ν)

/-- Exchange the coordinates where `r` holds. -/
def flip (r : ι → Bool) (z : ι → ℝ × ℝ) : ι → ℝ × ℝ := fun i => if r i then (z i).swap else z i

lemma flip_mp (r : ι → Bool) : MeasurePreserving (flip r) (QQ ι) (QQ ι) := by
  refine measurePreserving_pi (f := fun i (y : ℝ × ℝ) => if r i then y.swap else y) _ _ fun i => ?_
  by_cases h : r i
  · simpa [h] using Measure.measurePreserving_swap (μ := ν) (ν := ν)
  · simp only [h]; exact MeasurePreserving.id (ν.prod ν)

omit [Fintype ι] in
lemma mix_flip (p r : ι → Bool) (z : ι → ℝ × ℝ) :
    mix p (flip r z) = mix (fun i => xor (p i) (r i)) z := by
  funext i
  cases hp : p i <;> cases hr : r i <;> simp [mix, flip, hp, hr]

variable {g : (ι → ℝ) → ℂ}

/-- Mean square difference of two mixtures. -/
noncomputable def dif (g : (ι → ℝ) → ℂ) (p q : ι → Bool) : ℝ :=
  ∫ z, ‖g (mix p z) - g (mix q z)‖ ^ 2 ∂QQ ι

lemma dif_int (hg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (p q : ι → Bool) :
    Integrable (fun z => ‖g (mix p z) - g (mix q z)‖ ^ 2) (QQ ι) := by
  have m : AEStronglyMeasurable (fun z => ‖g (mix p z) - g (mix q z)‖ ^ 2) (QQ ι) :=
    (((hg.measurable.comp (mix_mp p).measurable).sub
      (hg.measurable.comp (mix_mp q).measurable)).norm.pow_const 2).aestronglyMeasurable
  refine bdd_int m (C := (C + C) ^ 2) fun z => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hC _) (hC _))) 2

lemma dif_flip (hg : Continuous g) (p q r : ι → Bool) :
    dif g (fun i => xor (p i) (r i)) (fun i => xor (q i) (r i)) = dif g p q := by
  unfold dif
  have m : AEStronglyMeasurable (fun z => ‖g (mix p z) - g (mix q z)‖ ^ 2)
      (Measure.map (flip r) (QQ ι)) :=
    (((hg.measurable.comp (mix_mp p).measurable).sub
      (hg.measurable.comp (mix_mp q).measurable)).norm.pow_const 2).aestronglyMeasurable
  conv_rhs => rw [← (flip_mp r).map_eq]
  rw [integral_map (flip_mp r).measurable.aemeasurable m]
  simp only [mix_flip]

lemma quad (a b c d : ℂ) : ‖a - d‖ ^ 2 + ‖b - c‖ ^ 2 ≤
    (‖a - b‖ ^ 2 + ‖c - d‖ ^ 2) + (‖a - c‖ ^ 2 + ‖b - d‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith [sq_nonneg (a.re - b.re - c.re + d.re), sq_nonneg (a.im - b.im - c.im + d.im)]

variable [DecidableEq ι]

lemma dif_insert (hg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (A : Finset ι) {j : ι} (hj : j ∉ A) :
    dif g (fun _ => false) (fun i => decide (i ∈ insert j A)) ≤
      dif g (fun _ => false) (fun i => decide (i ∈ A)) + dif g (fun _ => false) (fun i => decide (i = j)) := by
  set o : ι → Bool := fun _ => false
  set a : ι → Bool := fun i => decide (i ∈ A)
  set b : ι → Bool := fun i => decide (i = j)
  set d : ι → Bool := fun i => decide (i ∈ insert j A)
  have e1 : dif g b d = dif g o a := by
    rw [← dif_flip hg o a b]
    congr 1 <;> funext i <;> by_cases h1 : i = j <;> by_cases h2 : i ∈ A <;> simp_all [o, a, b, d]
  have e2 : dif g a b = dif g o d := by
    rw [← dif_flip hg o d a]
    congr 1 <;> funext i <;> by_cases h1 : i = j <;> by_cases h2 : i ∈ A <;> simp_all [o, a, b, d]
  have e3 : dif g a d = dif g o b := by
    rw [← dif_flip hg o b a]
    congr 1 <;> funext i <;> by_cases h1 : i = j <;> by_cases h2 : i ∈ A <;> simp_all [o, a, b, d]
  have I := dif_int hg hC
  have key : dif g o d + dif g a b ≤ (dif g o a + dif g b d) + (dif g o b + dif g a d) := by
    have II p q p' q' : Integrable (fun z => ‖g (mix p z) - g (mix q z)‖ ^ 2 +
        ‖g (mix p' z) - g (mix q' z)‖ ^ 2) (QQ ι) := (I p q).add (I p' q')
    unfold dif
    rw [← integral_add (I _ _) (I _ _), ← integral_add (I _ _) (I _ _), ← integral_add (I _ _) (I _ _),
      ← integral_add (II _ _ _ _) (II _ _ _ _)]
    exact integral_mono (II _ _ _ _) ((II _ _ _ _).add (II _ _ _ _)) fun z => quad _ _ _ _
  linarith

lemma dif_all (hg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    dif g (fun _ => false) (fun _ => true) ≤ ∑ j, dif g (fun _ => false) (fun i => decide (i = j)) := by
  have h (A : Finset ι) : dif g (fun _ => false) (fun i => decide (i ∈ A)) ≤
      ∑ j ∈ A, dif g (fun _ => false) (fun i => decide (i = j)) := by
    induction A using Finset.induction_on with
    | empty => simp [dif]
    | insert j A hj ih =>
      rw [Finset.sum_insert hj]
      linarith [dif_insert hg hC A hj]
  simpa using h Finset.univ

omit [DecidableEq ι] in
lemma var_le (hg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    2 * ((∫ x, ‖g x‖ ^ 2 ∂Q ι) - ‖∫ x, g x ∂Q ι‖ ^ 2) = dif g (fun _ => false) (fun _ => true) := by
  have mp : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι) (QQ ι)
      ((Q ι).prod (Q ι)) := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => ν) (fun _ => ν)
  have e : dif g (fun _ => false) (fun _ => true) =
      ∫ p : (ι → ℝ) × (ι → ℝ), ‖g p.1 - g p.2‖ ^ 2 ∂(Q ι).prod (Q ι) := by
    rw [← mp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    rfl
  have cg : Continuous fun x => ‖g x‖ ^ 2 := hg.norm.pow 2
  have I2 : Integrable (fun x => ‖g x‖ ^ 2) (Q ι) :=
    bdd_int cg.aestronglyMeasurable (C := C ^ 2) fun x => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  have Ir : Integrable (fun x => (g x).re) (Q ι) :=
    bdd_int (Complex.continuous_re.comp hg).aestronglyMeasurable (C := C) fun x =>
      (Complex.abs_re_le_norm _).trans (hC x)
  have Ii : Integrable (fun x => (g x).im) (Q ι) :=
    bdd_int (Complex.continuous_im.comp hg).aestronglyMeasurable (C := C) fun x =>
      (Complex.abs_im_le_norm _).trans (hC x)
  have Ig : Integrable g (Q ι) := bdd_int hg.aestronglyMeasurable hC
  have pt (p : (ι → ℝ) × (ι → ℝ)) : ‖g p.1 - g p.2‖ ^ 2 =
      (‖g p.1‖ ^ 2 * 1 + 1 * ‖g p.2‖ ^ 2) - 2 * ((g p.1).re * (g p.2).re + (g p.1).im * (g p.2).im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have J1 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => ‖g p.1‖ ^ 2 * 1) ((Q ι).prod (Q ι)) :=
    I2.mul_prod (integrable_const 1)
  have J2 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => 1 * ‖g p.2‖ ^ 2) ((Q ι).prod (Q ι)) :=
    (integrable_const (1 : ℝ)).mul_prod I2
  have J3 := Ir.mul_prod Ir
  have J4 := Ii.mul_prod Ii
  have nr : ‖∫ x, g x ∂Q ι‖ ^ 2 = (∫ x, (g x).re ∂Q ι) * (∫ x, (g x).re ∂Q ι) +
      (∫ x, (g x).im ∂Q ι) * ∫ x, (g x).im ∂Q ι := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (∫ x, g x ∂Q ι).re = ∫ x, (g x).re ∂Q ι := (Complex.reCLM.integral_comp_comm Ig).symm
    have h2 : (∫ x, g x ∂Q ι).im = ∫ x, (g x).im ∂Q ι := (Complex.imCLM.integral_comp_comm Ig).symm
    rw [h1, h2]
  rw [e]
  simp only [pt]
  have J12 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) => ‖g p.1‖ ^ 2 * 1 + 1 * ‖g p.2‖ ^ 2)
      ((Q ι).prod (Q ι)) := J1.add J2
  have J34 : Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
      2 * ((g p.1).re * (g p.2).re + (g p.1).im * (g p.2).im)) ((Q ι).prod (Q ι)) :=
    (J3.add J4).const_mul 2
  rw [integral_sub J12 J34, integral_add J1 J2,
    integral_const_mul 2 (fun p : (ι → ℝ) × (ι → ℝ) =>
      (g p.1).re * (g p.2).re + (g p.1).im * (g p.2).im), integral_add J3 J4, integral_prod_mul (fun x => ‖g x‖ ^ 2) (fun _ => (1 : ℝ)),
    integral_prod_mul (fun _ => (1 : ℝ)) (fun x => ‖g x‖ ^ 2),
    integral_prod_mul (fun x => (g x).re) (fun x => (g x).re),
    integral_prod_mul (fun x => (g x).im) (fun x => (g x).im), nr]
  simp
  ring

/-- Resampling one coordinate preserves the measure of the cube. -/
lemma update_mp (j : ι) : MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 j p.2)
    ((Q ι).prod ν) (Q ι) := by
  have m : Measurable fun p : (ι → ℝ) × ℝ => Function.update p.1 j p.2 := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases h : i = j
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨m, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  have : (fun p : (ι → ℝ) × ℝ => Function.update p.1 j p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s j Set.univ)) ×ˢ s j := by
    ext ⟨x, t⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h j⟩
      by_cases e : i = j
      · subst e; simp
      · simpa [e] using h i
    · rintro ⟨h1, h2⟩ i
      by_cases e : i = j
      · subst e; simpa using h2
      · simpa [e] using h1 i
  rw [this, Measure.prod_prod, Q, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => ν (s i)) (Finset.mem_univ j)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

omit [Fintype ι] [DecidableEq ι] in
lemma one_dim {φ φ' : ℝ → ℂ} (h : ∀ t, HasDerivAt φ (φ' t) t) (hc : Continuous φ') {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ‖φ a - φ b‖ ^ 2 ≤ ∫ t, ‖φ' t‖ ^ 2 ∂ν := by
  have I1 : Integrable (fun t => ‖φ' t‖) ν :=
    (hc.norm.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ico_subset_Icc_self
  have I0 : Integrable φ' ν :=
    (hc.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ico_subset_Icc_self
  have I2 : Integrable (fun t => ‖φ' t‖ ^ 2) ν :=
    ((hc.norm.pow 2).integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ico_subset_Icc_self
  have h1 : ‖φ a - φ b‖ ≤ ∫ t, ‖φ' t‖ ∂ν := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t) (hc.intervalIntegrable b a)]
    refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    refine setIntegral_mono_set I1 (Eventually.of_forall fun t => norm_nonneg _) ?_
    refine (LE.le.eventuallyLE ?_ : Set.uIoc b a ≤ᵐ[volume] Set.Ioc 0 1).trans
      Ico_ae_eq_Ioc.symm.le
    intro t ht
    rcases Set.mem_uIoc.mp ht with h | h
    · exact ⟨hb.1.trans_lt h.1, h.2.trans ha.2⟩
    · exact ⟨ha.1.trans_lt h.1, h.2.trans hb.2⟩
  have h2 := sq_mean_le (μ := ν) (g := fun t => ((‖φ' t‖ : ℝ) : ℂ)) I1.ofReal
    (by simpa using I2)
  have h3 : ∫ t, ((‖φ' t‖ : ℝ) : ℂ) ∂ν = ((∫ t, ‖φ' t‖ ∂ν : ℝ) : ℂ) := integral_ofReal
  rw [h3] at h2
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Poincare on the unit cube. -/
lemma poincare (hg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (g' : ι → (ι → ℝ) → ℂ)
    (hd : ∀ j x t, HasDerivAt (fun t => g (Function.update x j t)) (g' j (Function.update x j t)) t)
    (hc : ∀ j, Continuous (g' j)) {C' : ℝ} (hC' : ∀ j x, ‖g' j x‖ ≤ C') :
    (∫ x, ‖g x‖ ^ 2 ∂Q ι) - ‖∫ x, g x ∂Q ι‖ ^ 2 ≤ 1 / 2 * ∑ j, ∫ x, ‖g' j x‖ ^ 2 ∂Q ι := by
  have each (j : ι) : dif g (fun _ => false) (fun i => decide (i = j)) ≤ ∫ x, ‖g' j x‖ ^ 2 ∂Q ι := by
    have sqc : Continuous fun x => ‖g' j x‖ ^ 2 := (hc j).norm.pow 2
    have J : Integrable (fun p : (ι → ℝ) × ℝ => ‖g' j (Function.update p.1 j p.2)‖ ^ 2)
        ((Q ι).prod ν) := by
      refine bdd_int (sqc.measurable.comp (update_mp j).measurable).aestronglyMeasurable
        (C := C' ^ 2) fun x => ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC' j _) 2
    have e1 : ∫ x, ‖g' j x‖ ^ 2 ∂Q ι = ∫ x, ∫ t, ‖g' j (Function.update x j t)‖ ^ 2 ∂ν ∂Q ι := by
      conv_lhs => rw [← (update_mp j).map_eq]
      rw [integral_map (update_mp j).measurable.aemeasurable sqc.aestronglyMeasurable]
      exact integral_prod _ J
    have mG := J.integral_prod_left
    have e2 : ∫ x, ∫ t, ‖g' j (Function.update x j t)‖ ^ 2 ∂ν ∂Q ι =
        ∫ z, (∫ t, ‖g' j (Function.update (mix (fun _ => false) z) j t)‖ ^ 2 ∂ν) ∂QQ ι := by
      conv_lhs => rw [← (mix_mp (ι := ι) fun _ => false).map_eq]
      refine integral_map (mix_mp fun _ => false).measurable.aemeasurable ?_
      rw [(mix_mp fun _ => false).map_eq]
      exact mG.aestronglyMeasurable
    rw [e1, e2]
    refine integral_mono_ae (dif_int hg hC _ _) ?_ ?_
    · exact (mix_mp fun _ => false).integrable_comp_of_integrable mG
    · have cube (p : ι → Bool) : ∀ᵐ z ∂QQ ι, mix p z j ∈ Set.Ico (0 : ℝ) 1 := by
        have h1 : ∀ᵐ x ∂Q ι, x j ∈ Set.Ico (0 : ℝ) 1 :=
          (measurePreserving_eval (fun _ : ι => ν) j).quasiMeasurePreserving.ae
            (ae_restrict_mem measurableSet_Ico)
        exact (mix_mp p).quasiMeasurePreserving.ae h1
      filter_upwards [cube fun _ => false, cube fun _ => true] with z h1 h2
      set x := mix (fun _ => false) z
      have e3 : mix (fun i => decide (i = j)) z = Function.update x j (mix (fun _ => true) z j) := by
        funext i
        by_cases h : i = j
        · subst h; simp [mix]
        · simp [mix, x, h]
      have e4 : g x = g (Function.update x j (x j)) := by rw [Function.update_eq_self]
      rw [e3, e4]
      refine one_dim (φ := fun t => g (Function.update x j t))
        (φ' := fun t => g' j (Function.update x j t)) (hd j x) ?_
        (Set.Ico_subset_Icc_self h1) (Set.Ico_subset_Icc_self h2)
      exact (hc j).comp (continuous_const.update j continuous_id)
  have h1 := var_le (ι := ι) hg hC
  have h2 := dif_all hg hC
  have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => each j
  linarith

end cube

/-! ### Cells -/

section cells
variable {N : ℕ}

/-- Moving electron `i` in direction `a`. -/
noncomputable def dir (i : Fin N) (a : Fin 3) : Fin N → E3 :=
  Pi.single i (EuclideanSpace.single a (1 : ℝ))

noncomputable def eq3 (N : ℕ) : (Fin N × Fin 3 → ℝ) ≃L[ℝ] (Fin N → E3) :=
  ((LinearEquiv.curry ℝ ℝ (Fin N) (Fin 3)).trans
    (LinearEquiv.piCongrRight fun _ => (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm)).toContinuousLinearEquiv

lemma eq3_apply (z : Fin N × Fin 3 → ℝ) (i : Fin N) (a : Fin 3) : eq3 N z i a = z (i, a) := rfl

/-- The point of the cell `k` with cube coordinates `z`. -/
noncomputable def pt (h : ℝ) (k : Fin N → Fin 3 → ℤ) (z : Fin N × Fin 3 → ℝ) : Fin N → E3 :=
  eq3 N (h • ((fun j => (k j.1 j.2 : ℝ)) + z))

lemma pt_apply (h : ℝ) (k : Fin N → Fin 3 → ℤ) (z : Fin N × Fin 3 → ℝ) (i : Fin N) (a : Fin 3) :
    pt h k z i a = h * (k i a + z (i, a)) := rfl

lemma pt_cont (h : ℝ) (k : Fin N → Fin 3 → ℤ) : Continuous (pt h k) := by
  have : Continuous fun z : Fin N × Fin 3 → ℝ => h • ((fun j => (k j.1 j.2 : ℝ)) + z) := by fun_prop
  exact (eq3 N).continuous.comp this

lemma ext3 {x y : Fin N → E3} (h : ∀ i a, x i a = y i a) : x = y := by
  funext i; ext a; exact h i a

lemma dir_apply (i i' : Fin N) (a a' : Fin 3) :
    dir i a i' a' = if (i', a') = (i, a) then (1 : ℝ) else 0 := by
  by_cases h : i' = i
  · subst h; simp [dir, Prod.ext_iff]
  · simp [dir, h, Prod.ext_iff]

lemma pt_update (h : ℝ) (k : Fin N → Fin 3 → ℤ) (z : Fin N × Fin 3 → ℝ) (i : Fin N) (a : Fin 3) (t : ℝ) :
    pt h k (Function.update z (i, a) t) =
      pt h k (Function.update z (i, a) 0) + (t * h) • dir i a := by
  refine ext3 fun i' a' => ?_
  change _ = pt h k (Function.update z (i, a) 0) i' a' + (t * h) * dir i a i' a'
  rw [pt_apply, pt_apply, dir_apply]
  by_cases e : (i', a') = (i, a)
  · simp only [e, Function.update_self, if_true]; ring
  · simp only [Function.update_of_ne e, e, if_false]; ring

lemma pt_shift (h : ℝ) (k : Fin N → Fin 3 → ℤ) (z : Fin N × Fin 3 → ℝ) (i : Fin N) (a : Fin 3) :
    pt h (k + Pi.single i (Pi.single a 1)) z = pt h k z + h • dir i a := by
  refine ext3 fun i' a' => ?_
  change _ = pt h k z i' a' + h * dir i a i' a'
  rw [pt_apply, pt_apply, dir_apply]
  have : (k + Pi.single i (Pi.single a 1) : Fin N → Fin 3 → ℤ) i' a' = k i' a' + if (i', a') = (i, a) then 1 else 0 := by
    by_cases e : i' = i
    · subst e
      by_cases e2 : a' = a
      · subst e2; simp
      · simp [e2]
    · simp [e]
  rw [this]
  push_cast
  ring

noncomputable def cell (h : ℝ) (x : Fin N → E3) : Fin N → Fin 3 → ℤ := fun i a => ⌊x i a / h⌋

lemma cell_meas (h : ℝ) : Measurable (cell (N := N) h) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun a => ?_
  refine Int.measurable_floor.comp (Continuous.measurable ?_)
  fun_prop

lemma cube_ae : ∀ᵐ z ∂Q (Fin N × Fin 3), ∀ j, z j ∈ Set.Ico (0 : ℝ) 1 := by
  rw [ae_all_iff]
  exact fun j => (measurePreserving_eval (fun _ : Fin N × Fin 3 => ν) j).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Ico)

lemma cell_pt {h : ℝ} (hh : 0 < h) (k : Fin N → Fin 3 → ℤ) {z : Fin N × Fin 3 → ℝ}
    (hz : ∀ j, z j ∈ Set.Ico (0 : ℝ) 1) : cell h (pt h k z) = k := by
  funext i a
  have := hz (i, a)
  rw [cell, pt_apply, mul_div_cancel_left₀ _ hh.ne', Int.floor_eq_iff]
  constructor <;> linarith [this.1, this.2]

/-- Integrals over space are sums over cells, up to a fixed constant. -/
lemma tile {h : ℝ} (hh : 0 < h) : ∃ C : ℝ, 0 < C ∧ ∀ (F : (Fin N → E3) → ℝ)
    (box : Finset (Fin N → Fin 3 → ℤ)), Integrable F → (∀ x, F x ≠ 0 → cell h x ∈ box) →
    ∑ k ∈ box, ∫ z, F (pt h k z) ∂Q (Fin N × Fin 3) = C * ∫ x, F x := by
  have := (eq3 N).isAddHaarMeasure_map volume
  have hc := Measure.isAddLeftInvariant_eq_smul
    (Measure.map (eq3 N) volume) (volume : Measure (Fin N → E3))
  have c0 := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
    (Measure.map (eq3 N) volume) (volume : Measure (Fin N → E3))
  set c := Measure.addHaarScalarFactor (Measure.map (eq3 N) volume) (volume : Measure (Fin N → E3))
  set n := Module.finrank ℝ (Fin N × Fin 3 → ℝ)
  refine ⟨|(h ^ n)⁻¹| * (c : ℝ), mul_pos (abs_pos.mpr (by positivity)) (NNReal.coe_pos.mpr c0),
    fun F box hF hbox => ?_⟩
  have emb : MeasurableEmbedding (eq3 N) := (eq3 N).toHomeomorph.measurableEmbedding
  have I1 : Integrable fun y => F (eq3 N y) := by
    refine (emb.integrable_map_iff (g := F)).mp ?_
    rw [hc]
    exact hF.smul_measure_nnreal
  have I2 : Integrable fun y => F (eq3 N (h • y)) := I1.comp_smul hh.ne'
  let idx (y : Fin N × Fin 3 → ℝ) : Fin N → Fin 3 → ℤ := cell h (eq3 N (h • y))
  have idxm (k) : MeasurableSet {y | idx y = k} :=
    ((cell_meas h).comp ((eq3 N).continuous.comp (continuous_const_smul h)).measurable)
      (measurableSet_singleton k)
  let Φ (k : Fin N → Fin 3 → ℤ) : (Fin N × Fin 3 → ℝ) → ℝ := fun y =>
    if idx y = k then F (eq3 N (h • y)) else 0
  have IΦ k : Integrable (Φ k) := by
    refine (I2.indicator (idxm k)).congr (Eventually.of_forall fun y => ?_)
    by_cases e : idx y = k <;> simp [Φ, Set.indicator, e]
  have each (k) : ∫ z, F (pt h k z) ∂Q (Fin N × Fin 3) = ∫ y, Φ k y := by
    have hQ : Q (Fin N × Fin 3) = volume.restrict (Set.univ.pi fun _ => Set.Ico (0 : ℝ) 1) := by
      rw [volume_pi, Measure.restrict_pi_pi]; rfl
    rw [hQ, ← integral_indicator (MeasurableSet.univ_pi fun _ => measurableSet_Ico),
      ← integral_add_left_eq_self (Φ k) fun j => (k j.1 j.2 : ℝ)]
    congr 1
    funext z
    have iff : z ∈ (Set.univ.pi fun _ : Fin N × Fin 3 => Set.Ico (0 : ℝ) 1) ↔
        idx ((fun j => (k j.1 j.2 : ℝ)) + z) = k := by
      constructor
      · intro hz
        exact cell_pt hh k fun j => hz j (Set.mem_univ _)
      · rintro e ⟨i, a⟩ -
        have e2 : ⌊h * (k i a + z (i, a)) / h⌋ = k i a := congrFun (congrFun e i) a
        rw [mul_div_cancel_left₀ _ hh.ne', Int.floor_eq_iff] at e2
        constructor <;> linarith [e2.1, e2.2]
    by_cases hz : z ∈ (Set.univ.pi fun _ : Fin N × Fin 3 => Set.Ico (0 : ℝ) 1)
    · rw [Set.indicator_of_mem hz]; exact (if_pos (iff.mp hz)).symm
    · rw [Set.indicator_of_notMem hz]; exact (if_neg fun e => hz (iff.mpr e)).symm
  rw [Finset.sum_congr rfl fun k _ => each k,
    ← integral_finsetSum _ fun k _ => IΦ k]
  have tot (y) : ∑ k ∈ box, Φ k y = F (eq3 N (h • y)) := by
    by_cases h0 : F (eq3 N (h • y)) = 0
    · rw [h0]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases e : idx y = k
      · exact (if_pos e).trans h0
      · exact if_neg e
    · rw [Finset.sum_eq_single_of_mem (idx y) (hbox _ h0)]
      · exact if_pos rfl
      · intro k _ hk
        exact if_neg fun e => hk e.symm
  simp only [tot]
  rw [Measure.integral_comp_smul volume (fun y => F (eq3 N y)) h, ← emb.integral_map, hc,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_assoc]

variable {f : (Fin N → E3) → ℂ}

lemma grad_cont (hf : ContDiff ℝ 1 f) (v : Fin N → E3) : Continuous fun x => fderiv ℝ f x v :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma int_sq (hf : Continuous f) (hc : HasCompactSupport f) : Integrable fun x => ‖f x‖ ^ 2 := by
  have h1 : Continuous fun x => ‖f x‖ ^ 2 := hf.norm.pow 2
  have h2 : HasCompactSupport fun x => ‖f x‖ ^ 2 :=
    hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  exact h1.integrable_of_hasCompactSupport h2

lemma line_deriv (hf : ContDiff ℝ 1 f) (x d : Fin N → E3) (h t : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + (t * h) • d)) (h • fderiv ℝ f (x + (t * h) • d) d) t := by
  have h1 : HasDerivAt (fun t : ℝ => x + (t * h) • d) ((1 * h) • d) t :=
    (((hasDerivAt_id t).mul_const h).smul_const d).const_add x
  have h2 := ((hf.differentiable (by norm_num) (x + (t * h) • d)).hasFDerivAt).comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  simp

lemma shift_avg {g : (Fin N → E3) → ℝ} (gc : Continuous g) (g0 : ∀ x, 0 ≤ g x) (gi : Integrable g)
    (d : Fin N → E3) (h : ℝ) :
    Integrable (fun p : (Fin N → E3) × ℝ => g (p.1 + (p.2 * h) • d)) (volume.prod ν) ∧
      ∀ t : ℝ, ∫ x, g (x + (t * h) • d) = ∫ x, g x := by
  have tr (t : ℝ) : ∫ x, g (x + (t * h) • d) = ∫ x, g x := integral_add_right_eq_self g _
  have c : Continuous fun p : (Fin N → E3) × ℝ => p.1 + (p.2 * h) • d := by fun_prop
  have jc : Continuous fun p : (Fin N → E3) × ℝ => g (p.1 + (p.2 * h) • d) := gc.comp c
  refine ⟨?_, tr⟩
  rw [integrable_prod_iff' jc.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
  · exact gi.comp_add_right ((t * h) • d)
  · have : (fun t : ℝ => ∫ x, ‖g (x + (t * h) • d)‖) = fun _ => ∫ x, g x := by
      funext t
      rw [← tr t]
      exact integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (g0 _))
    simp only [this]
    exact integrable_const _

/-- Translation by `h` in one direction. -/
lemma shift_le (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (d : Fin N → E3) (h : ℝ) :
    ∫ x, ‖f (x + h • d) - f x‖ ^ 2 ≤ h ^ 2 * ∫ x, ‖fderiv ℝ f x d‖ ^ 2 := by
  let g (x : Fin N → E3) : ℝ := ‖h • fderiv ℝ f x d‖ ^ 2
  have gc : Continuous g := ((grad_cont hf d).const_smul h).norm.pow 2
  have dc : HasCompactSupport fun x => fderiv ℝ f x d := hc.fderiv_apply (𝕜 := ℝ) d
  have gi : Integrable g := by
    refine ((int_sq (grad_cont hf d) dc).const_mul (h ^ 2)).congr (Eventually.of_forall fun x => ?_)
    simp only [g, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  obtain ⟨J, tr⟩ := shift_avg gc (fun x => by positivity) gi d h
  have pt1 (x) : ‖f (x + h • d) - f x‖ ^ 2 ≤ ∫ t, g (x + (t * h) • d) ∂ν := by
    have := one_dim (φ := fun t => f (x + (t * h) • d)) (φ' := fun t => h • fderiv ℝ f (x + (t * h) • d) d)
      (line_deriv hf x d h) (by
        have := (grad_cont hf d).comp (by fun_prop : Continuous fun t : ℝ => x + (t * h) • d)
        exact this.const_smul h) (a := 1) (b := 0) (by simp) (by simp)
    simp only [one_mul, zero_mul, zero_smul, add_zero] at this
    exact this
  have sc : Continuous fun x => ‖f (x + h • d) - f x‖ ^ 2 := by
    have := hf.continuous
    fun_prop
  calc ∫ x, ‖f (x + h • d) - f x‖ ^ 2 ≤ ∫ x, ∫ t, g (x + (t * h) • d) ∂ν := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
          J.integral_prod_left (Eventually.of_forall pt1)
    _ = ∫ t, (∫ x, g (x + (t * h) • d)) ∂ν := integral_integral_swap J
    _ = ∫ x, g x := by simp only [tr]; simp
    _ = _ := by
        simp only [g, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        exact integral_const_mul _ _

/-- The cells used in the finite sums. -/
noncomputable def box (N K : ℕ) : Finset (Fin N → Fin 3 → ℤ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ) - 1) (K + 1)

lemma mem_box {h : ℝ} (hh : 0 < h) {K : ℕ} {x : Fin N → E3} (hx : ∀ i a, |x i a| ≤ K * h + h) :
    cell h x ∈ box N K := by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, cell]
  intro i a
  have h1 := abs_le.mp (hx i a)
  constructor
  · rw [Int.le_floor, le_div_iff₀ hh]; push_cast; linarith
  · have h2 : x i a / h ≤ ((K + 1 : ℤ) : ℝ) := by
      rw [div_le_iff₀ hh]; push_cast; linarith
    exact Int.cast_le.mp ((Int.floor_le (x i a / h)).trans h2)

/-- The mean over a cell. -/
noncomputable def mean (h : ℝ) (f : (Fin N → E3) → ℂ) (k : Fin N → Fin 3 → ℤ) : ℂ :=
  ∫ z, f (pt h k z) ∂Q (Fin N × Fin 3)

lemma bdd (hf : Continuous f) (hc : HasCompactSupport f) : ∃ C, ∀ x, ‖f x‖ ≤ C :=
  hf.bounded_above_of_compact_support hc

lemma pull_int {g : (Fin N → E3) → ℂ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) (h : ℝ)
    (k : Fin N → Fin 3 → ℤ) : Integrable (fun z => g (pt h k z)) (Q (Fin N × Fin 3)) ∧
      Integrable (fun z => ‖g (pt h k z)‖ ^ 2) (Q (Fin N × Fin 3)) := by
  have c := hg.comp (pt_cont h k)
  refine ⟨bdd_int c.aestronglyMeasurable fun z => hC _,
    bdd_int (c.norm.pow 2).aestronglyMeasurable (C := C ^ 2) fun z => ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC _) 2

/-- All estimates for one spin component. -/
lemma component {h : ℝ} (hh : 0 < h) {K : ℕ} {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ (F : (Fin N → E3) → ℝ) (box : Finset (Fin N → Fin 3 → ℤ)), Integrable F →
      (∀ x, F x ≠ 0 → cell h x ∈ box) →
      ∑ k ∈ box, ∫ z, F (pt h k z) ∂Q (Fin N × Fin 3) = C * ∫ x, F x)
    {t δ B κ : ℝ} (ht : 0 ≤ t) (hδ : 0 ≤ δ) (v : (Fin N → Fin 3 → ℤ) → ℝ) (hB : ∀ k, -B ≤ v k)
    (hκ : κ + B ≤ δ / (2 * h ^ 2)) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hs : ∀ x, (∃ i, K * h < ‖x i‖) → f x = 0) :
    C * (κ * ∫ x, ‖f x‖ ^ 2) + (∑ k ∈ box N K, (t / (2 * h ^ 2) *
        ∑ i, ∑ a, ‖mean h f (k + Pi.single i (Pi.single a 1)) - mean h f k‖ ^ 2 +
          v k * ‖mean h f k‖ ^ 2)) ≤
      κ * ∑ k ∈ box N K, ‖mean h f k‖ ^ 2 +
      C * ((t + δ) * (∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) +
        ∫ x, v (cell h x) * ‖f x‖ ^ 2) := by
  obtain ⟨c, hcb⟩ := bdd hf.continuous hc
  have near (x) (hx : f x ≠ 0) (i a) : |x i a| ≤ K * h := by
    by_contra hlt
    exact hx (hs x ⟨i, (not_le.mp hlt).trans_le (PiLp.norm_apply_le (x i) a)⟩)
  have inb (x) (hx : f x ≠ 0) : cell h x ∈ box N K :=
    mem_box hh fun i a => (near x hx i a).trans (by linarith)
  let I (i : Fin N) (a : Fin 3) : ℝ := ∫ x, ‖fderiv ℝ f x (dir i a)‖ ^ 2
  let b (k : Fin N → Fin 3 → ℤ) : ℝ := ∫ z, ‖f (pt h k z)‖ ^ 2 ∂Q (Fin N × Fin 3)
  let g (i : Fin N) (a : Fin 3) (k : Fin N → Fin 3 → ℤ) : ℝ :=
    ∫ z, ‖fderiv ℝ f (pt h k z) (dir i a)‖ ^ 2 ∂Q (Fin N × Fin 3)
  have dcs i a : HasCompactSupport fun x => fderiv ℝ f x (dir i a) := hc.fderiv_apply (𝕜 := ℝ) _
  have I0 i a : 0 ≤ I i a := integral_nonneg fun x => by positivity
  -- the norm
  have T1 : ∑ k ∈ box N K, b k = C * ∫ x, ‖f x‖ ^ 2 :=
    hC (fun x => ‖f x‖ ^ 2) _ (int_sq hf.continuous hc) fun x hx => inb x fun e => hx (by simp [e])
  -- the potential
  have vint : Integrable fun x => v (cell h x) * ‖f x‖ ^ 2 := by
    refine ((int_sq hf.continuous hc).const_mul (∑ k ∈ box N K, |v k|)).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · exact ((Measurable.of_discrete (f := v)).comp (cell_meas h)).aestronglyMeasurable.mul
        (hf.continuous.norm.pow 2).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ ‖f x‖ ^ 2)]
      by_cases hx : f x = 0
      · simp [hx]
      · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Finset.single_le_sum (f := fun k => |v k|) (fun _ _ => abs_nonneg _) (inb x hx)
  have T2 : ∑ k ∈ box N K, v k * b k = C * ∫ x, v (cell h x) * ‖f x‖ ^ 2 := by
    rw [← hC (fun x => v (cell h x) * ‖f x‖ ^ 2) (box N K) vint
      fun x hx => inb x fun e => hx (by simp [e])]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [b]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [cube_ae] with z hz
    rw [cell_pt hh k hz]
  -- the gradient
  have closed : IsClosed {x : Fin N → E3 | ∀ i a, |x i a| ≤ K * h} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun a =>
      isClosed_le (by fun_prop) continuous_const
  have T3 i a : ∑ k ∈ box N K, g i a k = C * I i a := by
    refine hC (fun x => ‖fderiv ℝ f x (dir i a)‖ ^ 2) _ (int_sq (grad_cont hf _) (dcs i a)) fun x hx => ?_
    have h1 : fderiv ℝ f x ≠ 0 := fun e => hx (by simp [e])
    have h2 : x ∈ tsupport f := support_fderiv_subset ℝ h1
    have h3 := closure_minimal (fun y (hy : f y ≠ 0) => near y hy) closed h2
    exact mem_box hh fun i a => (h3 i a).trans (by linarith)
  -- lattice differences
  have T4 i a : ∑ k ∈ box N K, ‖mean h f (k + Pi.single i (Pi.single a 1)) - mean h f k‖ ^ 2 ≤
      h ^ 2 * (C * I i a) := by
    have dc : Continuous fun x => f (x + h • dir i a) - f x := by
      have := hf.continuous
      fun_prop
    have db x : ‖f (x + h • dir i a) - f x‖ ≤ c + c :=
      (norm_sub_le _ _).trans (add_le_add (hcb _) (hcb _))
    have ds : HasCompactSupport fun x => f (x + h • dir i a) - f x :=
      (hc.comp_homeomorph (Homeomorph.addRight (h • dir i a))).sub hc
    have h1 : ∑ k ∈ box N K, ‖mean h f (k + Pi.single i (Pi.single a 1)) - mean h f k‖ ^ 2 ≤
        ∑ k ∈ box N K, ∫ z, ‖f (pt h k z + h • dir i a) - f (pt h k z)‖ ^ 2 ∂Q (Fin N × Fin 3) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have e : mean h f (k + Pi.single i (Pi.single a 1)) - mean h f k =
          ∫ z, (f (pt h k z + h • dir i a) - f (pt h k z)) ∂Q (Fin N × Fin 3) := by
        unfold mean
        rw [← integral_sub (pull_int hf.continuous hcb h _).1 (pull_int hf.continuous hcb h _).1]
        simp only [pt_shift]
      rw [e]
      have p := pull_int dc db h k
      exact sq_mean_le p.1 p.2
    refine h1.trans ?_
    rw [hC (fun x => ‖f (x + h • dir i a) - f x‖ ^ 2) (box N K) (int_sq dc ds) fun x hx => ?_]
    · have := mul_le_mul_of_nonneg_left (shift_le hf hc (dir i a) h) hC0.le
      calc _ ≤ _ := this
        _ = _ := by simp only [I]; ring
    · refine mem_box hh fun i' a' => ?_
      by_cases h0 : f x = 0
      · have h1 : f (x + h • dir i a) ≠ 0 := fun e => hx (by simp [e, h0])
        have h2 := near _ h1 i' a'
        have h3 : (x + h • dir i a) i' a' = x i' a' + h * dir i a i' a' := rfl
        have h4 : |h * dir i a i' a'| ≤ h := by
          rw [dir_apply]; split_ifs <;> simp [abs_of_pos hh, hh.le]
        rw [h3] at h2
        have h5 := abs_le.mp h2
        have h6 := abs_le.mp h4
        rw [abs_le]
        constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
      · exact (near x h0 i' a').trans (by linarith)
  -- Poincare in each cell
  have P1 k : ‖mean h f k‖ ^ 2 ≤ b k :=
    sq_mean_le (pull_int hf.continuous hcb h k).1 (pull_int hf.continuous hcb h k).2
  have P2 k : b k - ‖mean h f k‖ ^ 2 ≤ h ^ 2 / 2 * ∑ i, ∑ a, g i a k := by
    have db j : ∃ c', ∀ x, ‖fderiv ℝ f x (dir (N := N) (Prod.fst j) (Prod.snd j))‖ ≤ c' :=
      bdd (grad_cont hf _) (dcs _ _)
    choose c' hc' using db
    have := poincare (ι := Fin N × Fin 3) (g := fun z => f (pt h k z))
      (hf.continuous.comp (pt_cont h k)) (fun z => hcb _)
      (fun j z => h • fderiv ℝ f (pt h k z) (dir j.1 j.2)) (fun j x s => ?_)
      (fun j => ((grad_cont hf _).comp (pt_cont h k)).const_smul h) (C' := |h| * ∑ j, |c' j|) fun j x => ?_
    · refine this.trans_eq ?_
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      simp only [integral_const_mul, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      simp only [g]
      ring
    · have := line_deriv hf (pt h k (Function.update x j 0)) (dir j.1 j.2) h s
      simp only [← pt_update h k x j.1 j.2] at this
      exact this
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
      exact ((hc' j _).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun j => |c' j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  have P3 k : κ * b k + v k * ‖mean h f k‖ ^ 2 ≤
      κ * ‖mean h f k‖ ^ 2 + v k * b k + δ / 4 * ∑ i, ∑ a, g i a k := by
    have w0 : 0 ≤ b k - ‖mean h f k‖ ^ 2 := sub_nonneg.mpr (P1 k)
    have h1 : (κ - v k) * (b k - ‖mean h f k‖ ^ 2) ≤
        δ / (2 * h ^ 2) * (b k - ‖mean h f k‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [hB k]) w0
    have h2 := mul_le_mul_of_nonneg_left (P2 k) (show 0 ≤ δ / (2 * h ^ 2) by positivity)
    have h3 : δ / (2 * h ^ 2) * (h ^ 2 / 2 * ∑ i, ∑ a, g i a k) = δ / 4 * ∑ i, ∑ a, g i a k := by
      field_simp; ring
    linarith
  have S := Finset.sum_le_sum fun k (_ : k ∈ box N K) => P3 k
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at S
  have G : ∑ k ∈ box N K, ∑ i, ∑ a, g i a k = C * ∑ i, ∑ a, I i a := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => T3 i a
  have D : ∑ k ∈ box N K, ∑ i, ∑ a, ‖mean h f (k + Pi.single i (Pi.single a 1)) - mean h f k‖ ^ 2 ≤
      h ^ 2 * (C * ∑ i, ∑ a, I i a) := by
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => T4 i a
  have Kin : ∫ x, (1 / 2 : ℝ) * ∑ i, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 =
      1 / 2 * ∑ i, ∑ a, I i a := by
    have i1 i a := int_sq (grad_cont hf (dir i a)) (dcs i a)
    rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun a _ => i1 i a]
    congr 1
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun a _ => i1 i a
  rw [T1, T2, G] at S
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Kin]
  have D2 := mul_le_mul_of_nonneg_left D (show 0 ≤ t / (2 * h ^ 2) by positivity)
  have D3 : t / (2 * h ^ 2) * (h ^ 2 * (C * ∑ i, ∑ a, I i a)) = t / 2 * (C * ∑ i, ∑ a, I i a) := by
    field_simp
  have pos : 0 ≤ C * ∑ i, ∑ a, I i a :=
    mul_nonneg hC0.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => I0 i a)
  have pos2 := mul_nonneg hδ pos
  linarith

lemma perm_mp {ι : Type*} [Fintype ι] (τ : Equiv.Perm ι) :
    MeasurePreserving (fun w : ι → ℝ => w ∘ τ) (Q ι) (Q ι) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : ι => ℝ) (fun _ : ι => ν) τ.symm
  have e : ⇑(MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) τ.symm) = fun w : ι → ℝ => w ∘ τ := ?_
  · rw [e] at h; exact h
  funext w i
  obtain ⟨j, rfl⟩ := τ.symm.surjective i
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  simp

end cells

end FewestProtonsLattice

open FewestProtonsLattice in
theorem OMA.solution : OMA.R_fewest_protons_nonconvex_electron_energies_R1_H2_R1_H2_R1.H3 := by
  intro N K h t δ B κ v hh ht hδ hB hκ hu ψ hψ hs
  obtain ⟨C, C0, hC⟩ := tile (N := N) hh
  have low := hu (fun s k => mean h (ψ s) k) ?_ ?_
  · have key := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) =>
      component hh C0 hC ht hδ v hB hκ (hψ.1 s).1 (hψ.1 s).2 (hs s)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at key low
    have goal : C * (κ * normSq ψ) ≤ C * ((t + δ) * kinetic ψ +
        ∑ s, ∫ x, v (cell h x) * ‖ψ s x‖ ^ 2) := by
      unfold normSq kinetic
      simp only [box, dir] at key
      linarith
    exact le_of_mul_le_mul_left goal C0
  · intro σ s k
    let τ : Equiv.Perm (Fin N × Fin 3) := Equiv.prodCongr σ (Equiv.refl _)
    have cont : Continuous fun z => ψ (s ∘ σ) (pt h (k ∘ σ) z) :=
      (hψ.1 (s ∘ σ)).1.continuous.comp (pt_cont h _)
    change ∫ z, ψ (s ∘ σ) (pt h (k ∘ σ) z) ∂Q (Fin N × Fin 3) = _ * ∫ z, ψ s (pt h k z) ∂Q (Fin N × Fin 3)
    conv_lhs => rw [← (perm_mp τ).map_eq]
    rw [integral_map (perm_mp τ).measurable.aemeasurable cont.aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact hψ.2 σ s (pt h k z)
  · rintro s k ⟨i, a, hk⟩
    refine integral_eq_zero_of_ae ?_
    filter_upwards [cube_ae] with z hz
    refine hs s _ ⟨i, ?_⟩
    refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (pt h k z i) a)
    rw [pt_apply, norm_mul, Real.norm_of_nonneg hh.le, mul_comm]
    refine mul_lt_mul_of_pos_left ?_ hh
    have z1 := hz (i, a)
    rw [Real.norm_eq_abs, lt_abs]
    rcases lt_abs.mp hk with h1 | h1
    · left
      have : ((K : ℤ) : ℝ) < (k i a : ℝ) := Int.cast_lt.mpr h1
      push_cast at this
      linarith [z1.1]
    · right
      have : ((K : ℤ) + 1 : ℤ) ≤ -k i a := h1
      have : (((K : ℤ) + 1 : ℤ) : ℝ) ≤ ((-k i a : ℤ) : ℝ) := Int.cast_le.mpr this
      push_cast at this
      linarith [z1.2]
