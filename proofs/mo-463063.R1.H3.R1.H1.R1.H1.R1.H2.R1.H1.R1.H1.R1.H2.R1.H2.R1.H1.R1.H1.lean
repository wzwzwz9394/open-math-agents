import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Interval

-- Credit: @bigdegenenergy

namespace OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

private def packing {X : Type*} (U : Set X) (C : X → X → Prop) (m : ℕ) :
    Set (Fin m → X) :=
  {x | (∀ i, x i ∈ U) ∧ ∀ i j, i ≠ j → ¬ C (x i) (x j)}

private lemma packing_measurable {X : Type*} [MeasurableSpace X] {U : Set X}
    {C : X → X → Prop} (hU : MeasurableSet U)
    (hC : MeasurableSet {p : X × X | C p.1 p.2}) (m : ℕ) :
    MeasurableSet (packing U C m) := by
  classical
  rw [show packing U C m =
      (⋂ i : Fin m, {x : Fin m → X | x i ∈ U}) ∩
      (⋂ i : Fin m, ⋂ j : Fin m, {x : Fin m → X | i ≠ j → ¬ C (x i) (x j)}) by
    ext x
    simp [packing] ]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i => hU.preimage (measurable_pi_apply i)
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · have hm : Measurable (fun x : Fin m → X => (x i, x j)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      have hs := (hC.preimage hm).compl
      change MeasurableSet {x : Fin m → X | ¬ C (x i) (x j)} at hs
      simpa [hij] using hs

private lemma packing_finite {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {U : Set X} {C : X → X → Prop} (hU : volume U ≠ ∞) (m : ℕ) :
    volume (packing U C m) ≠ ∞ := by
  apply ne_of_lt
  calc
    volume (packing U C m) ≤ volume (Set.pi univ fun _ : Fin m => U) :=
      measure_mono fun x hx i _ => hx.1 i
    _ < ∞ := by
      change Measure.pi (fun _ : Fin m => (volume : Measure X)) _ < ∞
      rw [Measure.pi_pi]
      exact ENNReal.prod_lt_top fun i _ => hU.lt_top

private def split {X : Type*} [MeasurableSpace X] {m : ℕ} (i : Fin (m + 1)) :
    (Fin (m + 1) → X) ≃ᵐ X × (Fin m → X) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => X) i

private lemma split_pack {X : Type*} [MeasurableSpace X] {m : ℕ} (i : Fin (m + 1))
    {U : Set X} {C : X → X → Prop} (hsym : ∀ x y, C x y ↔ C y x)
    (p : X × (Fin m → X)) :
    (split i).symm p ∈ packing U C (m + 1) ↔
      p.1 ∈ U ∧ p.2 ∈ packing U C m ∧ ∀ j, ¬ C p.1 (p.2 j) := by
  have h₁ : (split i).symm p i = p.1 := by
    exact congrArg Prod.fst ((split i).apply_symm_apply p)
  have h₂ (j : Fin m) : (split i).symm p (i.succAbove j) = p.2 j := by
    exact congrFun (congrArg Prod.snd ((split i).apply_symm_apply p)) j
  constructor
  · intro hp
    refine ⟨h₁ ▸ hp.1 i, ⟨fun j => h₂ j ▸ hp.1 _, ?_⟩, ?_⟩
    · intro j k hjk
      rw [← h₂ j, ← h₂ k]
      exact hp.2 _ _ (fun h => hjk (i.succAbove_right_injective h))
    · intro j
      rw [← h₁, ← h₂ j]
      exact hp.2 _ _ (Fin.succAbove_ne _ _).symm
  · rintro ⟨hU, ⟨hUs, hCs⟩, hC⟩
    refine ⟨?_, ?_⟩
    · exact (i.forall_iff_succAbove).mpr ⟨h₁.symm ▸ hU, fun j => (h₂ j).symm ▸ hUs j⟩
    · simp only [i.forall_iff_succAbove]
      refine ⟨⟨fun h => (h rfl).elim, fun j _ => ?_⟩,
        fun j => ⟨fun _ => ?_, fun k hjk => ?_⟩⟩
      · rw [h₁, h₂]
        exact hC j
      · rw [h₂, h₁, hsym]
        exact hC j
      · rw [h₂, h₂]
        exact hCs j k (fun h => hjk (congrArg i.succAbove h))

private lemma integral_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} {g : X → ℝ} (hs : μ s ≠ ∞)
    (hg : Measurable g) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B) :
    IntegrableOn g s μ := by
  haveI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs.lt_top⟩
  exact (integrable_const B).mono' hg.aestronglyMeasurable (ae_of_all _ hb)

-- Separate one label and bound the removed volume in each section.
private lemma removal {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {U D : Set X} {C : X → X → Prop} {l b : ℝ≥0∞} {m : ℕ}
    (hU : MeasurableSet U) (hD : MeasurableSet D) (hUD : U ⊆ D)
    (hDf : volume D ≠ ∞) (hC : MeasurableSet {p : X × X | C p.1 p.2})
    (hsym : ∀ x y, C x y ↔ C y x)
    (hl : volume (D \ U) ≤ l) (hb : ∀ y, volume {x | C x y} ≤ b)
    (i : Fin (m + 1)) :
    let V := (split i).symm ⁻¹' packing U C (m + 1)
    let W := D ×ˢ packing U C m
    V ⊆ W ∧ MeasurableSet V ∧ MeasurableSet W ∧ volume W ≠ ∞ ∧
      volume (W \ V) ≤ (l + (m : ℝ≥0∞) * b) * volume (packing U C m) := by
  classical
  dsimp
  let P := packing U C m
  let W := D ×ˢ P
  let V := (split i).symm ⁻¹' packing U C (m + 1)
  have hPm : MeasurableSet P := packing_measurable hU hC m
  have hVm : MeasurableSet V := (packing_measurable hU hC _).preimage (split i).symm.measurable
  have hWm : MeasurableSet W := hD.prod hPm
  have hPf : volume P ≠ ∞ := packing_finite (ne_top_of_le_ne_top hDf (measure_mono hUD)) m
  refine ⟨?_, hVm, hWm, ?_, ?_⟩
  · intro p hp
    obtain ⟨h₁, h₂, _⟩ := (split_pack i hsym p).mp hp
    exact ⟨hUD h₁, h₂⟩
  · change ((volume : Measure X).prod volume) W ≠ ∞
    rw [show W = D ×ˢ P from rfl, Measure.prod_prod]
    exact ENNReal.mul_ne_top hDf hPf
  · change ((volume : Measure X).prod volume) (W \ V) ≤ _
    rw [Measure.prod_apply_symm (hWm.diff hVm)]
    calc
      _ ≤ ∫⁻ y, P.indicator (fun _ => l + (m : ℝ≥0∞) * b) y := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ P
        · rw [indicator_of_mem hy]
          have hs : (fun x => (x, y)) ⁻¹' (W \ V) ⊆
              (D \ U) ∪ ⋃ j : Fin m, {x | C x (y j)} := by
            intro x hx
            have hxD : x ∈ D := hx.1.1
            by_cases hxU : x ∈ U
            · right
              by_contra h
              apply hx.2
              exact (split_pack i hsym (x, y)).2
                ⟨hxU, hy, fun j hj => h (mem_iUnion.mpr ⟨j, hj⟩)⟩
            · exact Or.inl ⟨hxD, hxU⟩
          refine (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add hl ?_))
          refine (measure_iUnion_le _).trans ?_
          rw [tsum_fintype]
          calc
            _ ≤ ∑ _j : Fin m, b := Finset.sum_le_sum fun j _ => hb (y j)
            _ = _ := by simp [nsmul_eq_mul]
        · rw [indicator_of_notMem hy]
          have hs : (fun x : X => (x, y)) ⁻¹' (W \ V) = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun x hx => hy hx.1.2
          simp [hs]
      _ = _ := by rw [lintegral_indicator hPm, lintegral_const, Measure.restrict_apply_univ]



-- The removed volume controls both positivity and the centered integral.
private lemma insertion {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {U D : Set X} {C : X → X → Prop} {l b : ℝ≥0∞} {m : ℕ} {L : ℝ}
    (hU : MeasurableSet U) (hD : MeasurableSet D) (hUD : U ⊆ D)
    (hDf : volume D ≠ ∞) (hC : MeasurableSet {p : X × X | C p.1 p.2})
    (hsym : ∀ x y, C x y ↔ C y x)
    (hl : volume (D \ U) ≤ l) (hb : ∀ y, volume {x | C x y} ≤ b)
    (hL : 0 ≤ L) (hLoss : l + (m : ℝ≥0∞) * b ≤ ENNReal.ofReal L)
    (hgap : L < volume.real D) (hP0 : volume (packing U C m) ≠ 0)
    (i : Fin (m + 1)) :
    volume (packing U C (m + 1)) ≠ 0 ∧
      ∀ (g : X → ℝ), Measurable g → (∀ x, ‖g x‖ ≤ 2) → (∫ x in D, g x) = 0 →
        |∫ x, g (x i) ∂((volume (packing U C (m + 1)))⁻¹ •
          (volume.restrict (packing U C (m + 1))))| ≤ 2 * L / (volume.real D - L) := by
  let P := packing U C m
  let Q := packing U C (m + 1)
  let e := split (X := X) i
  let W := D ×ˢ P
  let V := e.symm ⁻¹' Q
  obtain ⟨hVW, hVm, hWm, hWf, hbad⟩ :=
    removal hU hD hUD hDf hC hsym hl hb i
  change V ⊆ W at hVW
  change MeasurableSet V at hVm
  change MeasurableSet W at hWm
  change volume W ≠ ∞ at hWf
  change volume (W \ V) ≤ (l + (m : ℝ≥0∞) * b) * volume P at hbad
  have hPf : volume P ≠ ∞ := packing_finite (ne_top_of_le_ne_top hDf (measure_mono hUD)) m
  have hp : 0 < volume.real P := ENNReal.toReal_pos hP0 hPf
  have hVf : volume V ≠ ∞ := ne_top_of_le_ne_top hWf (measure_mono hVW)
  have hbadReal : volume.real (W \ V) ≤ L * volume.real P := by
    have ht : ENNReal.ofReal L * volume P ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPf
    have h := ENNReal.toReal_mono ht
      (hbad.trans (by gcongr))
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL] using h
  have hWmass : volume.real W = volume.real D * volume.real P :=
    measureReal_prod_prod D P
  have hVmass : (volume.real D - L) * volume.real P ≤ volume.real V := by
    have he := measureReal_sdiff hVW hVm hWf
    rw [hWmass] at he
    nlinarith only [hbadReal, he]
  have hv : 0 < volume.real V := (mul_pos (sub_pos.mpr hgap) hp).trans_le hVmass
  have he : MeasurePreserving e :=
    volume_preserving_piFinSuccAbove (fun _ => X) i
  have hvq : volume V = volume Q := by
    rw [← (he.symm e).map_eq]
    exact (e.symm.map_apply Q).symm
  refine ⟨?_, ?_⟩
  · intro h
    change volume Q = 0 at h
    exact hv.ne' (by simp [measureReal_def, hvq, h])
  · intro g hg hgB hg0
    let f := fun p : X × (Fin m → X) => g p.1
    have hf : Measurable f := hg.comp measurable_fst
    have hfB (p : X × (Fin m → X)) : ‖f p‖ ≤ 2 := hgB _
    have hWF : (∫ p in W, f p) = 0 := by
      change (∫ p, g p.1 ∂(((volume : Measure X).prod volume).restrict (D ×ˢ P))) = 0
      rw [← Measure.prod_restrict, integral_fun_fst g, hg0, smul_zero]
    have hBf : volume (W \ V) ≠ ∞ :=
      ne_top_of_le_ne_top hWf (measure_mono sdiff_subset)
    have hsplit := setIntegral_union (μ := volume) (f := f)
      (show Disjoint V (W \ V) from disjoint_sdiff_right) (hWm.diff hVm)
        (integral_bounded hVf hf hfB) (integral_bounded hBf hf hfB)
    have hUnion : V ∪ (W \ V) = W :=
      union_sdiff_self.trans (union_eq_self_of_subset_left hVW)
    rw [hUnion, hWF] at hsplit
    have hnorm := norm_setIntegral_le_of_norm_le_const hBf.lt_top (fun p _ => hfB p)
    have hnum : |∫ p in V, f p| ≤ 2 * L * volume.real P := by
      rw [Real.norm_eq_abs] at hnorm
      rw [show (∫ p in V, f p) = -(∫ p in W \ V, f p) by linarith only [hsplit], abs_neg]
      exact hnorm.trans (by linarith only [hbadReal])
    have hpre : e ⁻¹' V = Q := by
      ext x
      simp [V]
    have hint := he.setIntegral_preimage_emb e.measurableEmbedding f V
    rw [hpre] at hint
    change (∫ x in Q, g (x i)) = _ at hint
    rw [integral_smul_measure, ← hvq, ENNReal.toReal_inv, smul_eq_mul, hint]
    change |(volume.real V)⁻¹ * (∫ p in V, f p)| ≤ _
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.le), ← div_eq_inv_mul]
    apply (div_le_div_iff₀ hv (sub_pos.mpr hgap)).mpr
    refine (mul_le_mul_of_nonneg_right hnum (sub_nonneg.mpr hgap.le)).trans ?_
    calc
      2 * L * volume.real P * (volume.real D - L) =
          (volume.real D - L) * volume.real P * (2 * L) := by ring
      _ ≤ 2 * L * volume.real V :=
        (mul_le_mul_of_nonneg_right hVmass (by positivity)).trans_eq (mul_comm _ _)

private lemma packing_nonzero {X : Type*} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    {U D : Set X} {C : X → X → Prop} {l b : ℝ≥0∞} {L : ℝ} {M : ℕ}
    (hU : MeasurableSet U) (hD : MeasurableSet D) (hUD : U ⊆ D)
    (hDf : volume D ≠ ∞) (hC : MeasurableSet {p : X × X | C p.1 p.2})
    (hsym : ∀ x y, C x y ↔ C y x)
    (hl : volume (D \ U) ≤ l) (hb : ∀ y, volume {x | C x y} ≤ b)
    (hL : 0 ≤ L) (hLoss : l + (M : ℝ≥0∞) * b ≤ ENNReal.ofReal L)
    (hgap : L < volume.real D) :
    ∀ m ≤ M, volume (packing U C m) ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro _
    have he : packing U C 0 = Set.pi univ (fun _ => U) := by
      ext x
      simp [packing]
    rw [he]
    change Measure.pi (fun _ : Fin 0 => (volume : Measure X)) _ ≠ 0
    rw [Measure.pi_pi]
    simp
  | succ m ih =>
    intro hm
    have hmM : m ≤ M := by omega
    have hc : (m : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by exact_mod_cast hmM
    have hstep : l + (m : ℝ≥0∞) * b ≤ l + (M : ℝ≥0∞) * b := by gcongr
    exact (insertion hU hD hUD hDf hC hsym hl hb hL (hstep.trans hLoss)
      hgap (ih hmM) (0 : Fin (m + 1))).1


private abbrev Point := ℝ × ℝ
private abbrev Conf (m : ℕ) := EuclideanSpace ℝ (Fin m × Fin 2)

private lemma curry_preserving (m : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin 2) ℝ) := by
  let e := MeasurableEquiv.curry (Fin m) (Fin 2) ℝ
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [e.symm.map_apply (Set.pi univ s)]
  have he : e.symm ⁻¹' Set.pi univ s =
      Set.pi univ (fun i => Set.pi univ (fun d => s (i, d))) := by
    ext x
    simp only [mem_preimage, mem_pi, mem_univ, true_implies]
    exact Prod.forall
  rw [he]
  change Measure.pi (fun _ : Fin m => (volume : Measure (Fin 2 → ℝ))) _ = _
  rw [Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun i _ => Measure.pi_pi _ _)

private noncomputable def points (m : ℕ) : Conf m ≃ᵐ (Fin m → Point) :=
  (MeasurableEquiv.toLp 2 (Fin m × Fin 2 → ℝ)).symm.trans
    ((MeasurableEquiv.curry (Fin m) (Fin 2) ℝ).trans
      (MeasurableEquiv.arrowCongr' (Equiv.refl (Fin m)) MeasurableEquiv.finTwoArrow))

private lemma points_preserving (m : ℕ) : MeasurePreserving (points m) :=
  ((volume_preserving_arrowCongr' (Equiv.refl (Fin m)) _ (volume_preserving_finTwoArrow ℝ)).comp
    (curry_preserving m)).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m × Fin 2))

private lemma points_apply (m : ℕ) (x : Conf m) (i : Fin m) :
    points m x i = (x (i, 0), x (i, 1)) := rfl

private def rectangle (l u b t : ℝ) : Set Point := Icc l u ×ˢ Icc b t
private def domain (r : ℝ) : Set Point := rectangle (-1) 0 (-r) r
private def innerBox (r ε : ℝ) : Set Point := rectangle (-1 + ε) (-ε) (-r + ε) (r - ε)

private def overlaps (ε : ℝ) (x y : Point) : Prop :=
  (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 < ε ^ 2

private lemma rectangle_measurable (l u b t : ℝ) : MeasurableSet (rectangle l u b t) :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma rectangle_mass (l u b t : ℝ) :
    volume (rectangle l u b t) = ENNReal.ofReal (u - l) * ENNReal.ofReal (t - b) := by
  unfold rectangle
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

private lemma domain_mass {r : ℝ} (hr : 0 < r) :
    volume (domain r) = ENNReal.ofReal (2 * r) := by
  unfold domain
  rw [rectangle_mass, show (0 : ℝ) - -1 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
  congr 1
  ring

private lemma inner_subset (r : ℝ) {ε : ℝ} (he : 0 ≤ ε) : innerBox r ε ⊆ domain r := by
  rintro ⟨x, y⟩ ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma boundary_bound {r ε : ℝ} (hr : 0 < r) (he : 0 ≤ ε) (hε₁ : ε ≤ 1/2)
    (hεr : ε ≤ r) :
    volume (domain r \ innerBox r ε) ≤ ENNReal.ofReal ((4 * r + 2) * ε) := by
  have hf : volume (domain r) ≠ ∞ := by rw [domain_mass hr]; exact ENNReal.ofReal_ne_top
  have hb : volume (innerBox r ε) ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono (inner_subset r he))
  have hd : volume (domain r \ innerBox r ε) ≠ ∞ :=
    ne_top_of_le_ne_top hf (measure_mono sdiff_subset)
  rw [← ENNReal.ofReal_toReal hd]
  apply ENNReal.ofReal_le_ofReal
  rw [← measureReal_def, measureReal_sdiff (inner_subset r he) (rectangle_measurable ..) hf]
  simp only [measureReal_def, domain_mass hr, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * r)]
  unfold innerBox
  rw [rectangle_mass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  nlinarith only [sq_nonneg ε]

private lemma overlap_bound {ε : ℝ} (he : 0 ≤ ε) (y : Point) :
    volume {x | overlaps ε x y} ≤ ENNReal.ofReal (4 * ε ^ 2) := by
  have hs : {x | overlaps ε x y} ⊆ rectangle (y.1 - ε) (y.1 + ε) (y.2 - ε) (y.2 + ε) := by
    intro x hx
    change (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 < ε ^ 2 at hx
    have h₀ : |x.1 - y.1| ≤ ε :=
      (sq_le_sq.mp (by nlinarith only [hx, sq_nonneg (x.2 - y.2)] :
        (x.1 - y.1) ^ 2 ≤ ε ^ 2)).trans_eq (abs_of_nonneg he)
    have h₁ : |x.2 - y.2| ≤ ε :=
      (sq_le_sq.mp (by nlinarith only [hx, sq_nonneg (x.1 - y.1)] :
        (x.2 - y.2) ^ 2 ≤ ε ^ 2)).trans_eq (abs_of_nonneg he)
    obtain ⟨h₀l, h₀r⟩ := abs_le.mp h₀
    obtain ⟨h₁l, h₁r⟩ := abs_le.mp h₁
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine (measure_mono hs).trans_eq ?_
  rw [rectangle_mass, ← ENNReal.ofReal_mul (by linarith)]
  congr 1
  ring

private lemma overlaps_measurable (ε : ℝ) :
    MeasurableSet {p : Point × Point | overlaps ε p.1 p.2} :=
  measurableSet_lt (by fun_prop) measurable_const

private lemma overlaps_symm (ε : ℝ) (x y : Point) : overlaps ε x y ↔ overlaps ε y x := by
  unfold overlaps
  rw [show (x.1 - y.1)^2 = (y.1 - x.1)^2 by ring,
    show (x.2 - y.2)^2 = (y.2 - x.2)^2 by ring]

private lemma spatial_result {r ε : ℝ} {m : ℕ} (hr : 0 < r) (he : 0 ≤ ε)
    (hε₁ : ε ≤ 1 / 2) (hεr : ε ≤ r) {L : ℝ}
    (hL : 0 ≤ L) (hLr : L < 2 * r)
    (hloss : (4 * r + 2) * ε + (m : ℝ) * (4 * ε ^ 2) ≤ L)
    (i : Fin (m + 1)) :
    let Q := packing (innerBox r ε) (overlaps ε) (m + 1)
    volume Q ≠ 0 ∧
      ∀ (g : Point → ℝ), Measurable g → (∀ x, ‖g x‖ ≤ 2) → (∫ x in domain r, g x) = 0 →
        |∫ x, g (x i) ∂((volume Q)⁻¹ • (volume.restrict Q))| ≤ 2 * L / (2 * r - L) := by
  have hDf : volume (domain r) ≠ ∞ := by rw [domain_mass hr]; exact ENNReal.ofReal_ne_top
  have hmD : volume.real (domain r) = 2 * r := by
    rw [measureReal_def, domain_mass hr, ENNReal.toReal_ofReal (by positivity)]
  have hLoss : ENNReal.ofReal ((4 * r + 2) * ε) + (m : ℝ≥0∞) * ENNReal.ofReal (4 * ε ^ 2)
      ≤ ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal hloss
  have pack := packing_nonzero (rectangle_measurable ..) (rectangle_measurable ..)
    (inner_subset r he) hDf (overlaps_measurable ε) (overlaps_symm ε)
    (boundary_bound hr he hε₁ hεr) (overlap_bound he) hL hLoss (hmD ▸ hLr) m le_rfl
  simpa only [hmD] using insertion (U := innerBox r ε) (D := domain r) (rectangle_measurable ..) (rectangle_measurable ..)
    (inner_subset r he) hDf (overlaps_measurable ε) (overlaps_symm ε)
    (boundary_bound hr he hε₁ hεr) (overlap_bound he) hL hLoss (hmD ▸ hLr) pack i


private lemma reference_zero {r a : ℝ} (ha : 0 < a) (hcos : Real.cos a = 0) :
    (∫ x in domain r, (Real.sin (a * x.1) + a⁻¹)) = 0 := by
  unfold domain rectangle
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_fun_fst (fun x => Real.sin (a * x) + a⁻¹)]
  have hs : (∫ x in Icc (-1 : ℝ) 0, Real.sin (a * x) + a⁻¹) = 0 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      intervalIntegrable_const, intervalIntegral.integral_comp_mul_left Real.sin ha.ne',
      integral_sin, intervalIntegral.integral_const]
    simp [hcos, Real.cos_neg, smul_eq_mul]
  rw [hs, smul_zero]

-- Canonical velocity coordinates have the standard real Gaussian law.
private lemma gaussian_coord {m : ℕ} (p : Fin m × Fin 2) :
    MeasurePreserving (fun v : Conf m => v p) (stdGaussian (Conf m)) (gaussianReal 0 1) := by
  have hp : Measurable (fun v : Conf m => v p) := (PiLp.continuous_apply 2 _ p).measurable
  refine ⟨hp, ?_⟩
  have hLp : Measurable (WithLp.toLp 2 : (Fin m × Fin 2 → ℝ) → Conf m) :=
    (MeasurableEquiv.toLp 2 (Fin m × Fin 2 → ℝ)).measurable
  rw [← map_pi_eq_stdGaussian, Measure.map_map hp hLp]
  exact (measurePreserving_eval (fun _ : Fin m × Fin 2 => gaussianReal 0 1) p).map_eq

private lemma gaussian_trig (s : ℝ) :
    (∫ u, Real.cos (s * u) ∂gaussianReal 0 1) = Real.exp (-s ^ 2 / 2) ∧
    (∫ u, Real.sin (s * u) ∂gaussianReal 0 1) = 0 := by
  let f := fun u : ℝ => Complex.exp (((u * s : ℝ) : ℂ) * Complex.I)
  have hf : Integrable f (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop)
      (ae_of_all _ fun u => by simp [f, Complex.norm_exp])
  have hchar : (∫ u, f u ∂gaussianReal 0 1) = Complex.exp (-(s : ℂ) ^ 2 / 2) := by
    simpa [charFun_apply_real, f, mul_comm, neg_div] using
      (charFun_gaussianReal (μ := 0) (v := 1) s)
  have hcos := Complex.reCLM.integral_comp_comm hf
  have hsin := Complex.imCLM.integral_comp_comm hf
  rw [hchar] at hcos hsin
  constructor
  · simpa [f, mul_comm, ← Complex.ofReal_pow, Complex.exp_re] using hcos
  · simpa [f, mul_comm, ← Complex.ofReal_pow, Complex.exp_im] using hsin

private lemma gaussian_average {m : ℕ} (p : Fin m × Fin 2) (a t x : ℝ) :
    (∫ v : Conf m, Real.sin (a * (x + t * v p)) ∂stdGaussian (Conf m)) =
      Real.exp (-(a * t) ^ 2 / 2) * Real.sin (a * x) := by
  let μ := stdGaussian (Conf m)
  have hp := gaussian_coord p
  have hg (f : ℝ → ℝ) (hf : Continuous f) :
      (∫ v : Conf m, f (v p) ∂μ) = ∫ u, f u ∂gaussianReal 0 1 := by
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.measurable.aestronglyMeasurable]
  rw [hg (fun u => Real.sin (a * (x + t * u))) (by fun_prop)]
  have hx (u : ℝ) : Real.sin (a * (x + t * u)) =
      Real.sin (a * x) * Real.cos ((a * t) * u) +
        Real.cos (a * x) * Real.sin ((a * t) * u) := by
    rw [show a * (x + t * u) = a * x + (a * t) * u by ring, Real.sin_add]
  simp_rw [hx]
  have hi (g : ℝ → ℝ) (hm : Measurable g) (hb : ∀ u, |g u| ≤ 1) :
      Integrable g (gaussianReal 0 1) :=
    (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun u => by simpa [Real.norm_eq_abs] using hb u)
  rw [integral_add
    ((hi _ (by fun_prop) (fun _ => Real.abs_cos_le_one _)).const_mul _)
    ((hi _ (by fun_prop) (fun _ => Real.abs_sin_le_one _)).const_mul _),
    integral_const_mul, integral_const_mul, (gaussian_trig (a * t)).1,
    (gaussian_trig (a * t)).2, mul_zero, add_zero, mul_comm]

private lemma free_integral {m : ℕ} (μ : Measure (Conf m)) [IsFiniteMeasure μ]
    (p : Fin m × Fin 2) (a t : ℝ) :
    (∫ z : Conf m × Conf m, Real.sin (a * (z.1 p + t * z.2 p))
      ∂μ.prod (stdGaussian (Conf m))) =
      Real.exp (-(a * t) ^ 2 / 2) * (∫ x, Real.sin (a * x p) ∂μ) := by
  let f := fun z : Conf m × Conf m => Real.sin (a * (z.1 p + t * z.2 p))
  have hi : Integrable f (μ.prod (stdGaussian (Conf m))) :=
    (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop)
      (ae_of_all _ fun z => by simpa [f, Real.norm_eq_abs] using Real.abs_sin_le_one _)
  rw [integral_prod _ hi]
  simp_rw [f, gaussian_average p a t, integral_const_mul]


open OMA.S_mo_463063
open private phase box canonical averageMode frequency normalize_isFiniteMeasure from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
open private particleFree gaussianMode from
  OMAReductions.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

private def leftPositions (r ε : ℝ) (m : ℕ) : Set (Config m) :=
  {x | Admissible (box r) ε x ∧ ∀ i, x (i, 0) ≤ -ε}

private lemma positions_eq (r ε : ℝ) (m : ℕ) :
    leftPositions r ε m = points m ⁻¹' packing (innerBox r ε) (overlaps ε) m := by
  ext x
  change (Admissible (box r) ε x ∧ ∀ i, x (i, 0) ≤ -ε) ↔
    ((∀ i, points m x i ∈ innerBox r ε) ∧
      ∀ i j, i ≠ j → ¬ overlaps ε (points m x i) (points m x j))
  have hw (i : Fin m) : points m x i ∈ innerBox r ε ↔
      (∀ d, |x (i, d)| ≤ box r d - ε) ∧ x (i, 0) ≤ -ε := by
    have h₀ : box r 0 = 1 := by simp [box]
    have h₁ : box r 1 = r := by simp [box]
    simp only [points_apply, innerBox, rectangle, mem_prod, mem_Icc, Fin.forall_fin_two,
      h₀, h₁, abs_le]
    constructor
    · rintro ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, hy'⟩⟩, hx'⟩
    · rintro ⟨⟨⟨hx, _⟩, ⟨hy, hy'⟩⟩, hx'⟩
      exact ⟨⟨by linarith, hx'⟩, ⟨by linarith, hy'⟩⟩
  have hc (i j : Fin m) :
      (¬ overlaps ε (points m x i) (points m x j)) ↔ ε ^ 2 ≤ separationSq x i j := by
    simp [overlaps, points_apply, separationSq, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨hwalls, hsep⟩, hleft⟩
    exact ⟨fun i => (hw i).2 ⟨hwalls i, hleft i⟩, fun i j hij => (hc i j).2 (hsep i j hij)⟩
  · rintro ⟨hwall, hsep⟩
    exact ⟨⟨fun i => ((hw i).1 (hwall i)).1, fun i j hij => (hc i j).1 (hsep i j hij)⟩,
      fun i => ((hw i).1 (hwall i)).2⟩

private lemma frequency_cos (k : ℕ) : Real.cos (frequency k) = 0 := by
  rw [show frequency k = Real.pi / 2 + (k : ℝ) * Real.pi by unfold frequency; ring,
    Real.cos_add, Real.cos_pi_div_two, Real.sin_nat_mul_pi]
  ring

private lemma frequency_lower (k : ℕ) : 1 ≤ frequency k := by
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  unfold frequency
  nlinarith only [Real.pi_gt_three, mul_nonneg hk Real.pi_pos.le]

private lemma position_mean {r ε : ℝ} {m : ℕ} (hr : 0 < r) (he : 0 ≤ ε)
    (hε₁ : ε ≤ 1 / 2) (hεr : ε ≤ r) {L : ℝ} (hL : 0 ≤ L) (hLr : L < 2 * r)
    (hloss : (4 * r + 2) * ε + (m : ℝ) * (4 * ε ^ 2) ≤ L)
    (i : Fin (m + 1)) (k : ℕ) :
    let μ := S_mo_463063.normalize (volume.restrict (leftPositions r ε (m + 1)))
    |(∫ x : Config (m + 1), Real.sin (frequency k * x (i, 0)) ∂μ) + (frequency k)⁻¹| ≤
      2 * L / (2 * r - L) := by
  let Q := packing (innerBox r ε) (overlaps ε) (m + 1)
  let S := leftPositions r ε (m + 1)
  let μ := S_mo_463063.normalize (volume.restrict S)
  let a := frequency k
  let g := fun x : Point => Real.sin (a * x.1) + a⁻¹
  have ha₁ : 1 ≤ a := frequency_lower k
  have ha : 0 < a := zero_lt_one.trans_le ha₁
  have hga (x : Point) : ‖g x‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    unfold g
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (inv_pos.mpr ha)]
    exact (add_le_add (Real.abs_sin_le_one _) (inv_le_one_of_one_le₀ ha₁)).trans_eq (by norm_num)
  obtain ⟨hQ0, hmean⟩ := spatial_result hr he hε₁ hεr hL hLr hloss i
  have hQf : volume Q ≠ ∞ := by
    apply packing_finite
    unfold innerBox
    rw [rectangle_mass]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have heq : S = points (m + 1) ⁻¹' Q := positions_eq r ε _
  have hQm : MeasurableSet Q :=
    packing_measurable (rectangle_measurable ..) (overlaps_measurable ε) _
  have hp := points_preserving (m + 1)
  have hvol : volume S = volume Q := by
    rw [heq, ← hp.map_eq, Measure.map_apply hp.measurable hQm]
  have hμ1 : μ univ = 1 := by
    unfold μ S_mo_463063.normalize
    rw [Measure.smul_apply, Measure.restrict_apply_univ, hvol]
    exact ENNReal.inv_mul_cancel hQ0 hQf
  haveI := normalize_isFiniteMeasure (volume.restrict S)
  have hsin : Integrable (fun x : Config (m + 1) => Real.sin (a * x (i, 0))) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one (a * x (i, 0)))
  have hpre := hp.setIntegral_preimage_emb (points (m + 1)).measurableEmbedding
    (fun x => g (x i)) Q
  rw [← heq] at hpre
  have hInt : (∫ x : Config (m + 1), (Real.sin (a * x (i, 0)) + a⁻¹) ∂μ) =
      ∫ x, g (x i) ∂((volume Q)⁻¹ • (volume.restrict Q)) := by
    unfold μ S_mo_463063.normalize
    rw [Measure.restrict_apply_univ, hvol, integral_smul_measure, integral_smul_measure]
    congr 1
  have hμreal : μ.real univ = 1 := by simp [measureReal_def, hμ1]
  rw [integral_add hsin (integrable_const _), integral_const, hμreal, one_smul] at hInt
  change |(∫ x : Config (m + 1), Real.sin (a * x (i, 0)) ∂μ) + a⁻¹| ≤ _
  rw [hInt]
  exact hmean g (by unfold g; fun_prop) hga (reference_zero ha (frequency_cos k))

private lemma free_mode : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro r cMin cMax hr hc hcc k η hη
  let L := min (r / 2) (η * r / 2)
  have hL : 0 < L := lt_min (by positivity) (by positivity)
  have hLr : L < 2 * r := (min_le_left _ _).trans_lt (by linarith)
  let A := 4 * r + 2 + 4 * cMax
  have hA : 0 < A := by dsimp [A]; linarith
  let δ := min (1 / 2) (min r (L / A))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min hr (div_pos hL hA))
  obtain ⟨N, hN⟩ := exists_nat_gt (cMax / δ)
  refine ⟨N, fun n ε t hn hlo hhi => ?_⟩
  have hn' : (N : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ n + 2)
  have hnpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have he : 0 ≤ ε := (pos_of_mul_pos_right (hc.trans_le hlo) hnpos.le).le
  have heδ : ε ≤ δ := by
    have ht := (div_lt_iff₀ hδ).mp (hN.trans_le hn')
    exact le_of_mul_le_mul_left (hhi.trans ht.le) hnpos
  have he₁ : ε ≤ 1 / 2 := heδ.trans (min_le_left _ _)
  have her : ε ≤ r := heδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hEA : ε * A ≤ L :=
    (le_div_iff₀ hA).mp (heδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hloss : (4 * r + 2) * ε + ((n + 1 : ℕ) : ℝ) * (4 * ε ^ 2) ≤ L := by
    have hn₁ : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ n + 2)
    have hb := (mul_le_mul_of_nonneg_right hn₁ he).trans hhi
    have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ 4 * ε by positivity)
    dsimp [A] at hEA
    nlinarith only [hh, hEA]
  have hLη : 2 * L / (2 * r - L) ≤ η := by
    apply (div_le_iff₀ (sub_pos.mpr hLr)).mpr
    have h₁ : 2 * L ≤ η * r := by linarith [min_le_right (r / 2) (η * r / 2)]
    have h₂ : r ≤ 2 * r - L := by linarith [min_le_left (r / 2) (η * r / 2)]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hη.le)
  let a := frequency k
  let G := Real.exp (-(a * t) ^ 2 / 2)
  let μ := S_mo_463063.normalize (volume.restrict (leftPositions r ε (n + 2)))
  haveI := normalize_isFiniteMeasure (volume.restrict (leftPositions r ε (n + 2)))
  let ν := μ.prod (stdGaussian (Config (n + 2)))
  haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  haveI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  let f (i : Fin (n + 2)) (z : phase (n + 2)) :=
    Real.sin (a * (z.1 (i, 0) + t * z.2 (i, 0)))
  let E (i : Fin (n + 2)) := ∫ z, f i z ∂ν
  have hf (i : Fin (n + 2)) : Integrable (f i) ν :=
    (integrable_const (1 : ℝ)).mono' (by unfold f; fun_prop)
      (ae_of_all _ fun z => by
        simpa [f, Real.norm_eq_abs] using
          Real.abs_sin_le_one (a * (z.1 (i, 0) + t * z.2 (i, 0))))
  have hG₀ : 0 ≤ G := Real.exp_nonneg _
  have hG₁ : G ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (a * t)])
  have hdiff (i : Fin (n + 2)) : |E i - gaussianMode k t| ≤ η := by
    have hpos := (position_mean hr he he₁ her hL.le hLr hloss i k).trans hLη
    change |(∫ x : Config (n + 2), Real.sin (a * x (i, 0)) ∂μ) + a⁻¹| ≤ η at hpos
    unfold E f ν
    rw [free_integral]
    change |G * (∫ x : Config (n + 2), Real.sin (a * x (i, 0)) ∂μ) - -G / a| ≤ η
    rw [show ∀ b : ℝ, G * b - -G / a = G * (b + a⁻¹) by intro b; ring,
      abs_mul, abs_of_nonneg hG₀]
    exact (mul_le_mul hG₁ hpos (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hfree : particleFree r ε n k t = (∑ i, E i) / ((n + 2 : ℕ) : ℝ) := by
    unfold particleFree averageMode
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change (∫ z, (∑ i, f i z) / ((n + 2 : ℕ) : ℝ) ∂ν) = _
    rw [integral_div, integral_finsetSum _ (fun i _ => hf i)]
  rw [hfree]
  rw [show (∑ i, E i) / ((n + 2 : ℕ) : ℝ) - gaussianMode k t =
      (∑ i, (E i - gaussianMode k t)) / ((n + 2 : ℕ) : ℝ) by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp]
  rw [abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => hdiff i).trans_eq (by
      simp [nsmul_eq_mul, mul_comm]))


end OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_mo_463063_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1.free_mode
