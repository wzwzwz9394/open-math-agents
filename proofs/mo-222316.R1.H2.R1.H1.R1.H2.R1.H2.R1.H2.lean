import OMAReductions.R_mo_222316_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Adapted under Apache License 2.0 from OpenAI, "The logarithmic Brunn-Minkowski conjecture" (2026),
repo https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/Geometry/LogVolume/BrunnMinkowski.lean, license Apache-2.0.
Statement mo-222316 and reductions R1, R1.H2.R1 credited to their Left to Solve authors.
This closed atomic R1 reduction tree packages `OAI.LogBrunnMinkowski.main` together with the
K_M(u) log-Brunn-Minkowski product-body bridge proving `OMA.R_mo_222316_R1_H2_R1.H1` (n = 2).
-/

noncomputable section
namespace OAI

section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace
namespace LogBrunnMinkowski
public def MainStatement : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (K L : Set (Space n)),
    IsConvexBody K → IsConvexBody L → OriginSymmetric K → OriginSymmetric L →
    ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
      (volume K) ^ (1 - t) * (volume L) ^ t ≤ volume (logCombination K L t)
lemma body_nonempty {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K) :
    K.Nonempty := hK.2.2.mono interior_subset
lemma support_attained {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K)
    (u : Space n) : ∃ x ∈ K, ⟪x, u⟫_ℝ = support K u := by
  have hc : Continuous (fun x : Space n => ⟪x, u⟫_ℝ) :=
    continuous_id.inner continuous_const
  exact (hK.1.image hc).sSup_mem ((body_nonempty hK).image _)
lemma inner_le_support {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K)
    {x : Space n} (hx : x ∈ K) (u : Space n) : ⟪x, u⟫_ℝ ≤ support K u := by
  apply le_csSup
  · exact hK.1.bddAbove_image (continuous_id.inner continuous_const).continuousOn
  · exact mem_image_of_mem _ hx
lemma support_le_iff {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K)
    (u : Space n) (a : ℝ) : support K u ≤ a ↔ ∀ x ∈ K, ⟪x, u⟫_ℝ ≤ a := by
  constructor
  · intro h x hx
    exact (inner_le_support hK hx u).trans h
  · intro h
    exact csSup_le ((body_nonempty hK).image _) (by
      rintro y ⟨x, hx, rfl⟩
      exact h x hx)
lemma support_zero {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K) :
    support K 0 = 0 := by
  obtain ⟨x, hx, h⟩ := support_attained hK 0
  simpa using h.symm
lemma support_smul {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K)
    (u : Space n) {a : ℝ} (ha : 0 ≤ a) : support K (a • u) = a * support K u := by
  apply le_antisymm
  · apply (support_le_iff hK _ _).2
    intro x hx
    simpa only [inner_smul_right] using mul_le_mul_of_nonneg_left
      (inner_le_support hK hx u) ha
  · obtain ⟨x, hx, h⟩ := support_attained hK u
    have h' := inner_le_support hK hx (a • u)
    simpa only [inner_smul_right, h] using h'
lemma interior_neg_mem {n : ℕ} {K : Set (Space n)} (hK : OriginSymmetric K)
    {x : Space n} (hx : x ∈ interior K) : -x ∈ interior K := by
  have hsub : (fun y : Space n => -y) ⁻¹' interior K ⊆ interior K := by
    apply interior_maximal
    · intro y hy
      exact (hK y).mpr (interior_subset hy)
    · exact isOpen_interior.preimage continuous_neg
  apply hsub
  simpa only [mem_preimage, neg_neg] using hx
lemma zero_mem_interior {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K)
    (hsK : OriginSymmetric K) : (0 : Space n) ∈ interior K := by
  obtain ⟨x, hx⟩ := hK.2.2
  have h := hK.2.1.interior hx (interior_neg_mem hsK hx)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simpa only [smul_neg, add_neg_cancel] using h
lemma positive_support {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K)
    (hsK : OriginSymmetric K) {u : Space n} (hu : ‖u‖ = 1) : 0 < support K u := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 (zero_mem_interior hK hsK)
  have hru : (r / 2) • u ∈ Metric.ball (0 : Space n) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, hu, mul_one,
      abs_of_pos (by positivity : 0 < r / 2)]
    linarith
  have h := inner_le_support hK (interior_subset (hball hru)) u
  have huu : ⟪u,u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [inner_smul_left, huu] at h
  norm_num at h
  exact lt_of_lt_of_le (by positivity : 0 < r / 2) h
lemma mem_wulff_support_iff {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K)
    (x : Space n) : x ∈ wulff (support K) ↔ x ∈ K := by
  constructor
  · intro hx
    by_contra hnot
    obtain ⟨f, a, hf, hfx⟩ := geometric_hahn_banach_closed_point hK.2.1 hK.1.isClosed hnot
    let u := (InnerProductSpace.toDual ℝ (Space n)).symm f
    have hu : ∀ y, ⟪y,u⟫_ℝ = f y := by
      intro y
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    have hsep : support K u < ⟪x,u⟫_ℝ := by
      obtain ⟨y, hy, heq⟩ := support_attained hK u
      rw [← heq, hu, hu]
      exact (hf y hy).trans hfx
    have hune : u ≠ 0 := by
      intro hz
      simp only [hz, support_zero hK, inner_zero_right, lt_self_iff_false] at hsep
    have hnorm : 0 < ‖u‖ := norm_pos_iff.mpr hune
    have hv : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm),
        inv_mul_cancel₀ hnorm.ne']
    have hbound := hx (‖u‖⁻¹ • u) hv
    rw [inner_smul_right, support_smul hK u (le_of_lt (inv_pos.mpr hnorm))] at hbound
    have hp : 0 < ‖u‖⁻¹ := inv_pos.mpr hnorm
    nlinarith
  · intro hx u _
    exact inner_le_support hK hx u
lemma wulff_support {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K) :
    wulff (support K) = K := by
  ext x
  exact mem_wulff_support_iff hK x
lemma logCombination_zero {n : ℕ} {K L : Set (Space n)} (hK : IsConvexBody K) :
    logCombination K L 0 = K := by
  simp only [logCombination, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one]
  exact wulff_support hK
lemma logCombination_one {n : ℕ} {K L : Set (Space n)} (hL : IsConvexBody L) :
    logCombination K L 1 = L := by
  simp only [logCombination, sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
  exact wulff_support hL
lemma main_at_zero {n : ℕ} {K L : Set (Space n)} (hK : IsConvexBody K) :
    (volume K) ^ (1 - (0 : ℝ)) * (volume L) ^ (0 : ℝ) ≤
      volume (logCombination K L 0) := by
  simp [logCombination_zero hK]
lemma main_at_one {n : ℕ} {K L : Set (Space n)} (hL : IsConvexBody L) :
    (volume K) ^ (1 - (1 : ℝ)) * (volume L) ^ (1 : ℝ) ≤
      volume (logCombination K L 1) := by
  simp [logCombination_one hL]
lemma body_volume_pos {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K) :
    0 < volume K := MeasureTheory.Measure.measure_pos_of_nonempty_interior _ hK.2.2
lemma body_volume_ne_top {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K) :
    volume K ≠ ⊤ := hK.1.measure_ne_top
lemma support_continuous {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K) :
    Continuous (support K) := by
  exact hK.1.continuous_sSup (continuous_snd.inner continuous_fst)
lemma support_neg {n : ℕ} {K : Set (Space n)} (hK : IsConvexBody K)
    (hsK : OriginSymmetric K) (u : Space n) : support K (-u) = support K u := by
  apply le_antisymm
  · apply (support_le_iff hK _ _).2
    intro x hx
    simpa only [inner_neg_left, inner_neg_right] using
      inner_le_support hK ((hsK x).mp hx) u
  · apply (support_le_iff hK _ _).2
    intro x hx
    simpa only [inner_neg_left, inner_neg_right, neg_neg] using
      inner_le_support hK ((hsK x).mp hx) (-u)
public abbrev UnitSphere (n : ℕ) := {u : Space n // ‖u‖ = 1}
lemma unitSphere_nonempty {n : ℕ} (hn : 1 ≤ n) : Nonempty (UnitSphere n) := by
  let i : Fin n := ⟨0, hn⟩
  exact ⟨⟨EuclideanSpace.basisFun (Fin n) ℝ i,
    (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i⟩⟩
public def finiteSlabs {n : ℕ} (D : Finset (Space n)) (f : Space n → ℝ) : Set (Space n) :=
  {x | ∀ u ∈ D, |⟪x, u⟫_ℝ| ≤ f u}
lemma finiteSlabs_closed {n : ℕ} (D : Finset (Space n)) (f : Space n → ℝ) :
    IsClosed (finiteSlabs D f) := by
  simp only [finiteSlabs, ofPred_forall]
  exact isClosed_iInter fun u => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const).abs continuous_const
lemma finiteSlabs_compact {n : ℕ} (D : Finset (Space n)) (f : Space n → ℝ)
    (hD : ∀ i : Fin n, EuclideanSpace.basisFun (Fin n) ℝ i ∈ D) :
    IsCompact (finiteSlabs D f) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let box : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Icc (-f (b i)) (f (b i))}
  have hc : IsCompact box := isCompact_pi_infinite fun _ => isCompact_Icc
  apply ((PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isCompact_preimage.mpr hc).of_isClosed_subset
    (finiteSlabs_closed D f)
  intro x hx i
  have hi := hx (b i) (hD i)
  rw [EuclideanSpace.inner_basisFun_real] at hi
  exact abs_le.mp hi
public noncomputable def directions {n : ℕ} (d : ℕ → UnitSphere n) (m : ℕ) : Finset (Space n) :=
  (Finset.univ.image (EuclideanSpace.basisFun (Fin n) ℝ)) ∪
    ((Finset.range m).image (fun i => (d i).val))
lemma basis_mem_directions {n : ℕ} (d : ℕ → UnitSphere n) (m : ℕ) (i : Fin n) :
    EuclideanSpace.basisFun (Fin n) ℝ i ∈ directions d m := by
  classical
  simp only [directions, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl ⟨i, rfl⟩
lemma dense_mem_directions {n : ℕ} (d : ℕ → UnitSphere n) (i : ℕ) :
    (d i).val ∈ directions d (i + 1) := by
  classical
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), rfl⟩
lemma directions_unit {n : ℕ} (d : ℕ → UnitSphere n) (m : ℕ)
    {u : Space n} (hu : u ∈ directions d m) : ‖u‖ = 1 := by
  classical
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one i
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact (d i).property
lemma directions_mono {n : ℕ} (d : ℕ → UnitSphere n) : Monotone (directions d) := by
  classical
  intro i j hij
  exact Finset.union_subset_union (Finset.Subset.refl _)
    (Finset.image_subset_image (Finset.range_mono hij))
lemma finiteSlabs_antitone {n : ℕ} (d : ℕ → UnitSphere n) (f : Space n → ℝ) :
    Antitone (fun m => finiteSlabs (directions d m) f) := by
  intro i j hij x hx u hu
  exact hx u (directions_mono d hij hu)
lemma iInter_finiteSlabs_eq_wulff {n : ℕ} {d : ℕ → UnitSphere n} (hd : DenseRange d)
    {f : Space n → ℝ} (hf : Continuous (fun u : UnitSphere n => f u.val))
    (heven : ∀ u, f (-u) = f u) :
    (⋂ m, finiteSlabs (directions d m) f) = wulff f := by
  ext x
  constructor
  · intro hx u hu
    have hclosed : IsClosed {u : UnitSphere n | |⟪x, u.val⟫_ℝ| ≤ f u.val} :=
      isClosed_le (continuous_const.inner continuous_subtype_val).abs hf
    have hall : ∀ u : UnitSphere n, |⟪x, u.val⟫_ℝ| ≤ f u.val := by
      intro u
      exact hd.induction_on u hclosed (fun i =>
        (mem_iInter.mp hx (i + 1)) (d i).val (dense_mem_directions d i))
    exact (le_abs_self _).trans (hall ⟨u, hu⟩)
  · intro hx
    apply mem_iInter.mpr
    intro m u hu
    have hunit := directions_unit d m hu
    apply abs_le.mpr
    constructor
    · have hneg := hx (-u) (by simpa using hunit)
      rw [inner_neg_right, heven] at hneg
      linarith
    · exact hx u hunit
lemma tendsto_volume_finiteSlabs {n : ℕ} {d : ℕ → UnitSphere n} (hd : DenseRange d)
    {f : Space n → ℝ} (hf : Continuous (fun u : UnitSphere n => f u.val))
    (heven : ∀ u, f (-u) = f u) :
    Filter.Tendsto (fun m => volume (finiteSlabs (directions d m) f)) Filter.atTop
      (nhds (volume (wulff f))) := by
  rw [← iInter_finiteSlabs_eq_wulff hd hf heven]
  exact tendsto_measure_iInter_atTop
    (fun m => (finiteSlabs_closed (directions d m) f).measurableSet.nullMeasurableSet)
    (finiteSlabs_antitone d f)
    ⟨0, (finiteSlabs_compact _ f (basis_mem_directions d 0)).measure_ne_top⟩
public noncomputable def interpolatedSupport {n : ℕ} (K L : Set (Space n)) (t : ℝ)
    (u : Space n) : ℝ := support K u ^ (1 - t) * support L u ^ t
lemma interpolatedSupport_sphere_continuous {n : ℕ} {K L : Set (Space n)}
    (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hsK : OriginSymmetric K) (hsL : OriginSymmetric L) (t : ℝ) :
    Continuous (fun u : UnitSphere n => interpolatedSupport K L t u.val) := by
  apply Continuous.mul
  · exact ((support_continuous hK).comp continuous_subtype_val).rpow_const
      (fun u => Or.inl (positive_support hK hsK u.property).ne')
  · exact ((support_continuous hL).comp continuous_subtype_val).rpow_const
      (fun u => Or.inl (positive_support hL hsL u.property).ne')
lemma interpolatedSupport_even {n : ℕ} {K L : Set (Space n)}
    (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hsK : OriginSymmetric K) (hsL : OriginSymmetric L) (t : ℝ) (u : Space n) :
    interpolatedSupport K L t (-u) = interpolatedSupport K L t u := by
  simp only [interpolatedSupport, support_neg hK hsK, support_neg hL hsL]
lemma main_of_finite_slabs {n : ℕ} (hn : 1 ≤ n)
    {K L : Set (Space n)} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hsK : OriginSymmetric K) (hsL : OriginSymmetric L)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hslabs : ∀ D : Finset (Space n),
      (∀ i : Fin n, EuclideanSpace.basisFun (Fin n) ℝ i ∈ D) →
      (∀ u ∈ D, ‖u‖ = 1) →
      volume (finiteSlabs D (support K)) ^ (1 - t) *
        volume (finiteSlabs D (support L)) ^ t ≤
          volume (finiteSlabs D (interpolatedSupport K L t))) :
    volume K ^ (1 - t) * volume L ^ t ≤ volume (logCombination K L t) := by
  let : Nonempty (UnitSphere n) := unitSphere_nonempty hn
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (UnitSphere n)
  have hKlim := tendsto_volume_finiteSlabs hd
    ((support_continuous hK).comp continuous_subtype_val) (support_neg hK hsK)
  have hLlim := tendsto_volume_finiteSlabs hd
    ((support_continuous hL).comp continuous_subtype_val) (support_neg hL hsL)
  rw [wulff_support hK] at hKlim
  rw [wulff_support hL] at hLlim
  have hTlim := tendsto_volume_finiteSlabs hd
    (interpolatedSupport_sphere_continuous hK hL hsK hsL t)
    (interpolatedSupport_even hK hL hsK hsL t)
  have hprod := ENNReal.Tendsto.mul (hKlim.ennrpow_const (1 - t))
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg ht0 (body_volume_ne_top hL)))
    (hLlim.ennrpow_const t)
    (Or.inr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ht1) (body_volume_ne_top hK)))
  exact le_of_tendsto_of_tendsto hprod hTlim
    (Filter.Eventually.of_forall (fun m => hslabs _ (basis_mem_directions d m)
      (fun _ hu => directions_unit d m hu)))
public noncomputable def oneEquiv : Space 1 ≃ₗᵢ[ℝ] ℝ :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
public noncomputable def oneDirection : Space 1 := oneEquiv.symm 1
lemma oneDirection_norm : ‖oneDirection‖ = 1 := by
  simp [oneDirection]
lemma inner_oneDirection (x : Space 1) : ⟪x, oneDirection⟫_ℝ = oneEquiv x := by
  rw [← oneEquiv.inner_map_map]
  simp [oneDirection]
lemma sphere_one_cases {u : Space 1} (hu : ‖u‖ = 1) :
    u = oneDirection ∨ u = -oneDirection := by
  have habs : |oneEquiv u| = 1 := by rw [← Real.norm_eq_abs, oneEquiv.norm_map, hu]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with h | h
  · left
    apply oneEquiv.injective
    simpa [oneDirection] using h
  · right
    apply oneEquiv.injective
    simpa [oneDirection] using h
lemma wulff_one_eq {f : Space 1 → ℝ} (heven : ∀ u, f (-u) = f u) :
    wulff f = oneEquiv ⁻¹' Icc (-f oneDirection) (f oneDirection) := by
  ext x
  constructor
  · intro hx
    have hp := hx oneDirection oneDirection_norm
    have hn := hx (-oneDirection) (by simpa using oneDirection_norm)
    rw [inner_oneDirection] at hp
    rw [inner_neg_right, inner_oneDirection, heven] at hn
    exact ⟨by linarith, hp⟩
  · intro hx u hu
    rcases sphere_one_cases hu with rfl | rfl
    · simpa only [inner_oneDirection] using hx.2
    · rw [inner_neg_right, inner_oneDirection, heven]
      linarith [hx.1]
lemma volume_wulff_one {f : Space 1 → ℝ} (heven : ∀ u, f (-u) = f u) :
    volume (wulff f) = ENNReal.ofReal (2 * f oneDirection) := by
  rw [wulff_one_eq heven,
    oneEquiv.measurePreserving.measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc]
  congr 1
  ring
lemma main_dimension_one {K L : Set (Space 1)}
    (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hsK : OriginSymmetric K) (hsL : OriginSymmetric L)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume (logCombination K L t) = volume K ^ (1 - t) * volume L ^ t := by
  have ha := positive_support hK hsK oneDirection_norm
  have hb := positive_support hL hsL oneDirection_norm
  have hvK : volume K = ENNReal.ofReal (2 * support K oneDirection) := by
    conv_lhs => rw [← wulff_support hK]
    exact volume_wulff_one (support_neg hK hsK)
  have hvL : volume L = ENNReal.ofReal (2 * support L oneDirection) := by
    conv_lhs => rw [← wulff_support hL]
    exact volume_wulff_one (support_neg hL hsL)
  have hreal :
      (2 * support K oneDirection) ^ (1 - t) * (2 * support L oneDirection) ^ t =
        2 * (support K oneDirection ^ (1 - t) * support L oneDirection ^ t) := by
    rw [Real.mul_rpow (by norm_num) ha.le, Real.mul_rpow (by norm_num) hb.le]
    calc
      _ = ((2 : ℝ) ^ (1 - t) * 2 ^ t) *
          (support K oneDirection ^ (1 - t) * support L oneDirection ^ t) := by ring
      _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel,
        Real.rpow_one]
  change volume (wulff (interpolatedSupport K L t)) = _
  rw [volume_wulff_one (interpolatedSupport_even hK hL hsK hsL t), hvK, hvL,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr ht1),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) ht0,
    ← ENNReal.ofReal_mul (by positivity), hreal]
  rfl
end LogBrunnMinkowski
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace SlabPartition
open Set MeasureTheory
open scoped BigOperators
variable {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ]
public def derivativePoly (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (k : ℕ) (t : ℝ) :
    MvPolynomial ι ℝ := ∑ i, MvPolynomial.C (b i ^ k * Real.exp (b i * t)) * ψ i
public def variation (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (k : ℕ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  MvPolynomial.eval x (derivativePoly ψ b k t)
omit [Fintype ι] in
lemma variation_eq (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (k : ℕ) (t : ℝ) (x : ι → ℝ) :
    variation ψ b k t x = ∑ i, b i ^ k * Real.exp (b i * t) * MvPolynomial.eval x (ψ i) := by
  simp [variation, derivativePoly]
omit [Fintype ι] in
lemma variation_continuous (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (k : ℕ) (t : ℝ) :
    Continuous (variation ψ b k t) := MvPolynomial.continuous_eval _
omit [Fintype ι] in
lemma variation_hasDerivAt (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (k : ℕ)
    (t : ℝ) (x : ι → ℝ) :
    HasDerivAt (fun s => variation ψ b k s x) (variation ψ b (k+1) t x) t := by
  have hi (i : κ) : HasDerivAt
      (fun s => b i ^ k * Real.exp (b i * s) * MvPolynomial.eval x (ψ i))
      (b i ^ (k+1) * Real.exp (b i * t) * MvPolynomial.eval x (ψ i)) t := by
    convert! (((hasDerivAt_id t).const_mul (b i)).exp.const_mul (b i ^ k)).mul_const
      (MvPolynomial.eval x (ψ i)) using 1
    simp only [id_eq, mul_one, pow_succ]
    ring
  convert! HasDerivAt.sum (fun i (_ : i ∈ Finset.univ) => hi i) using 1
  · funext s
    simp only [variation_eq, Finset.sum_apply]
  · exact variation_eq ψ b (k+1) t x
public def potential (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  ε / 2 * (∑ j, x j ^ 2) + variation ψ b 0 t x
public def density (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (-potential ε ψ b t x)
public def densityFirst (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  -variation ψ b 1 t x * density ε ψ b t x
public def densitySecond (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ) (x : ι → ℝ) : ℝ :=
  (variation ψ b 1 t x ^ 2 - variation ψ b 2 t x) * density ε ψ b t x
lemma potential_continuous (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ) :
    Continuous (potential ε ψ b t) := by
  apply Continuous.add
  · exact continuous_const.mul (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2)
  · exact variation_continuous ψ b 0 t
lemma density_continuous (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ) :
    Continuous (density ε ψ b t) := Real.continuous_exp.comp (potential_continuous ε ψ b t).neg
lemma densityFirst_continuous (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ) :
    Continuous (densityFirst ε ψ b t) :=
  (variation_continuous ψ b 1 t).neg.mul (density_continuous ε ψ b t)
lemma densitySecond_continuous (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ) :
    Continuous (densitySecond ε ψ b t) :=
  ((variation_continuous ψ b 1 t).pow 2 |>.sub (variation_continuous ψ b 2 t)).mul
    (density_continuous ε ψ b t)
lemma density_hasDerivAt (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ)
    (t : ℝ) (x : ι → ℝ) :
    HasDerivAt (fun s => density ε ψ b s x) (densityFirst ε ψ b t x) t := by
  have h := ((variation_hasDerivAt ψ b 0 t x).const_add
    (ε / 2 * ∑ j, x j ^ 2)).neg.exp
  convert! h using 1
  simp [potential, density, densityFirst, mul_comm]
lemma densityFirst_hasDerivAt (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ)
    (t : ℝ) (x : ι → ℝ) :
    HasDerivAt (fun s => densityFirst ε ψ b s x) (densitySecond ε ψ b t x) t := by
  have h := (variation_hasDerivAt ψ b 1 t x).neg.mul (density_hasDerivAt ε ψ b t x)
  convert! h using 1
  simp only [densitySecond, densityFirst, Pi.neg_apply, Nat.reduceAdd]
  ring
lemma potential_lower (ε : ℝ) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t : ℝ) (x : ι → ℝ) :
    ε / 2 * (∑ j, x j ^ 2) ≤ potential ε ψ b t x := by
  apply le_add_of_nonneg_right
  rw [variation_eq]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hψ i x))
lemma polynomial_integrable {ε : ℝ} (hε : 0 < ε) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t : ℝ)
    (P : MvPolynomial ι ℝ) : Integrable (fun x => MvPolynomial.eval x P * density ε ψ b t x) := by
  exact GaussianPolynomial.dominated_polynomial (c := 0) (potential_continuous ε ψ b t)
    (half_pos hε) (fun x => by simpa using potential_lower ε hψ b t x) P
lemma density_integrable {ε : ℝ} (hε : 0 < ε) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t : ℝ) :
    Integrable (density ε ψ b t) := by
  simpa using polynomial_integrable hε hψ b t (1 : MvPolynomial ι ℝ)
lemma densityFirst_integrable {ε : ℝ} (hε : 0 < ε) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t : ℝ) :
    Integrable (densityFirst ε ψ b t) := by
  change Integrable (fun x => -variation ψ b 1 t x * density ε ψ b t x)
  simpa only [variation, map_neg] using polynomial_integrable hε hψ b t (-derivativePoly ψ b 1 t)
lemma densitySecond_integrable {ε : ℝ} (hε : 0 < ε) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t : ℝ) :
    Integrable (densitySecond ε ψ b t) := by
  change Integrable (fun x => (variation ψ b 1 t x ^ 2 - variation ψ b 2 t x) * density ε ψ b t x)
  convert! polynomial_integrable hε hψ b t
    ((derivativePoly ψ b 1 t)^2 - derivativePoly ψ b 2 t) using 1
  funext x
  rw [MvPolynomial.eval_sub, MvPolynomial.eval_pow]
  rfl
public def boundPoly (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (k : ℕ) (t₀ : ℝ) : MvPolynomial ι ℝ :=
  ∑ i, MvPolynomial.C (|b i| ^ k * Real.exp (|b i| * (|t₀| + 1))) * ψ i
omit [Fintype ι] in
lemma eval_boundPoly (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (k : ℕ) (t₀ : ℝ) (x : ι → ℝ) :
    MvPolynomial.eval x (boundPoly ψ b k t₀) =
      ∑ i, |b i| ^ k * Real.exp (|b i| * (|t₀| + 1)) * MvPolynomial.eval x (ψ i) := by
  simp [boundPoly]
omit [Fintype ι] in
lemma boundPoly_nonneg {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (k : ℕ) (t₀ : ℝ) (x : ι → ℝ) :
    0 ≤ MvPolynomial.eval x (boundPoly ψ b k t₀) := by
  rw [eval_boundPoly]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (by positivity) (hψ i x))
omit [Fintype ι] in
lemma norm_variation_le {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (k : ℕ) (t₀ : ℝ)
    {t : ℝ} (ht : t ∈ Metric.ball t₀ 1) (x : ι → ℝ) :
    ‖variation ψ b k t x‖ ≤ MvPolynomial.eval x (boundPoly ψ b k t₀) := by
  have ht' : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
  have habs : |t| ≤ |t₀| + 1 := by
    calc
      |t| = |t - t₀ + t₀| := by congr 1; ring
      _ ≤ |t - t₀| + |t₀| := abs_add_le _ _
      _ ≤ |t₀| + 1 := by linarith
  rw [variation_eq, eval_boundPoly]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  simp only [norm_mul, Real.norm_eq_abs, abs_pow, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (hψ i x)]
  apply mul_le_mul_of_nonneg_right _ (hψ i x)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  calc
    b i * t ≤ |b i * t| := le_abs_self _
    _ = |b i| * |t| := abs_mul _ _
    _ ≤ |b i| * (|t₀| + 1) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
lemma density_le_gaussian (ε : ℝ) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t : ℝ) (x : ι → ℝ) :
    density ε ψ b t x ≤ Real.exp (-(ε/2) * ∑ j, x j ^ 2) := by
  apply Real.exp_le_exp.mpr
  linarith [potential_lower ε hψ b t x]
lemma norm_densityFirst_le (ε : ℝ) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t₀ : ℝ)
    {t : ℝ} (ht : t ∈ Metric.ball t₀ 1) (x : ι → ℝ) :
    ‖densityFirst ε ψ b t x‖ ≤
      MvPolynomial.eval x (boundPoly ψ b 1 t₀) * Real.exp (-(ε/2) * ∑ j, x j ^ 2) := by
  rw [densityFirst, norm_mul, norm_neg,
    Real.norm_eq_abs (density ε ψ b t x),
    abs_of_pos (show 0 < density ε ψ b t x from Real.exp_pos _)]
  exact mul_le_mul (norm_variation_le hψ b 1 t₀ ht x) (density_le_gaussian ε hψ b t x)
    (Real.exp_pos _).le (boundPoly_nonneg hψ b 1 t₀ x)
lemma norm_densitySecond_le (ε : ℝ) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t₀ : ℝ)
    {t : ℝ} (ht : t ∈ Metric.ball t₀ 1) (x : ι → ℝ) :
    ‖densitySecond ε ψ b t x‖ ≤
      MvPolynomial.eval x ((boundPoly ψ b 1 t₀)^2 + boundPoly ψ b 2 t₀) *
        Real.exp (-(ε/2) * ∑ j, x j ^ 2) := by
  have h₁ := norm_variation_le hψ b 1 t₀ ht x
  have h₂ := norm_variation_le hψ b 2 t₀ ht x
  have h₀ := boundPoly_nonneg hψ b 1 t₀ x
  have h₂₀ := boundPoly_nonneg hψ b 2 t₀ x
  rw [densitySecond, norm_mul, Real.norm_eq_abs (density _ _ _ _ _),
    abs_of_pos (show 0 < density ε ψ b t x from Real.exp_pos _)]
  apply mul_le_mul _ (density_le_gaussian ε hψ b t x) (Real.exp_pos _).le
    (by simp only [MvPolynomial.eval_add, MvPolynomial.eval_pow]; positivity)
  simp only [MvPolynomial.eval_add, MvPolynomial.eval_pow]
  calc
    ‖variation ψ b 1 t x ^ 2 - variation ψ b 2 t x‖ ≤
      ‖variation ψ b 1 t x ^ 2‖ + ‖variation ψ b 2 t x‖ := norm_sub_le _ _
    _ ≤ MvPolynomial.eval x (boundPoly ψ b 1 t₀)^2 +
        MvPolynomial.eval x (boundPoly ψ b 2 t₀) := by
      rw [norm_pow]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) h₂
public def partition (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, density ε ψ b t x
public def partitionFirst (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, densityFirst ε ψ b t x
public def partitionSecond (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, densitySecond ε ψ b t x
lemma partition_pos {ε : ℝ} (hε : 0 < ε) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t : ℝ) :
    0 < partition ε ψ b t := integral_exp_pos (density_integrable hε hψ b t)
lemma partition_hasDerivAt {ε : ℝ} (hε : 0 < ε) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t₀ : ℝ) :
    HasDerivAt (partition ε ψ b) (partitionFirst ε ψ b t₀) t₀ := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ (by norm_num : (0:ℝ) < 1))
    (Filter.Eventually.of_forall fun t => (density_continuous ε ψ b t).aestronglyMeasurable)
    (density_integrable hε hψ b t₀)
    (densityFirst_continuous ε ψ b t₀).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x t ht => norm_densityFirst_le ε hψ b t₀ ht x)
    (GaussianPolynomial.polynomial_integrable (half_pos hε) (boundPoly ψ b 1 t₀))
    (Filter.Eventually.of_forall fun x t _ => density_hasDerivAt ε ψ b t x)).2
lemma partitionFirst_hasDerivAt {ε : ℝ} (hε : 0 < ε) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t₀ : ℝ) :
    HasDerivAt (partitionFirst ε ψ b) (partitionSecond ε ψ b t₀) t₀ := by
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ (by norm_num : (0:ℝ) < 1))
    (Filter.Eventually.of_forall fun t => (densityFirst_continuous ε ψ b t).aestronglyMeasurable)
    (densityFirst_integrable hε hψ b t₀)
    (densitySecond_continuous ε ψ b t₀).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x t ht => norm_densitySecond_le ε hψ b t₀ ht x)
    (GaussianPolynomial.polynomial_integrable (half_pos hε)
      ((boundPoly ψ b 1 t₀)^2 + boundPoly ψ b 2 t₀))
    (Filter.Eventually.of_forall fun x t _ => densityFirst_hasDerivAt ε ψ b t x)).2
lemma log_partition_hasDerivAt {ε : ℝ} (hε : 0 < ε) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t => Real.log (partition ε ψ b t))
      (partitionFirst ε ψ b t₀ / partition ε ψ b t₀) t₀ :=
  (partition_hasDerivAt hε hψ b t₀).log (partition_pos hε hψ b t₀).ne'
lemma log_partition_derivative_hasDerivAt {ε : ℝ} (hε : 0 < ε)
    {ψ : κ → MvPolynomial ι ℝ} (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i))
    (b : κ → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t => partitionFirst ε ψ b t / partition ε ψ b t)
      ((partitionSecond ε ψ b t₀ * partition ε ψ b t₀ - partitionFirst ε ψ b t₀ ^ 2) /
        partition ε ψ b t₀ ^ 2) t₀ := by
  simpa only [Pi.div_apply, pow_two] using! (partitionFirst_hasDerivAt hε hψ b t₀).div
    (partition_hasDerivAt hε hψ b t₀) (partition_pos hε hψ b t₀).ne'
public def mean (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ)
    (F : (ι → ℝ) → ℝ) : ℝ := (∫ x, F x * density ε ψ b t x) / partition ε ψ b t
public def variance (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ)
    (F : (ι → ℝ) → ℝ) : ℝ :=
  mean ε ψ b t (fun x => (F x - mean ε ψ b t F)^2)
lemma variance_eq {ε : ℝ} (hε : 0 < ε) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t : ℝ)
    (P : MvPolynomial ι ℝ) :
    variance ε ψ b t (fun x => MvPolynomial.eval x P) =
      mean ε ψ b t (fun x => MvPolynomial.eval x P ^ 2) -
        mean ε ψ b t (fun x => MvPolynomial.eval x P) ^ 2 := by
  have hP := polynomial_integrable hε hψ b t P
  have hP₂ : Integrable (fun x => MvPolynomial.eval x P ^ 2 * density ε ψ b t x) := by
    convert! polynomial_integrable hε hψ b t (P^2) using 1
    funext x
    rw [map_pow]
  have hd := density_integrable hε hψ b t
  let m := mean ε ψ b t (fun x => MvPolynomial.eval x P)
  have he : (fun x => (MvPolynomial.eval x P-m)^2 * density ε ψ b t x) =
      (fun x => MvPolynomial.eval x P ^ 2 * density ε ψ b t x -
        2*m*(MvPolynomial.eval x P * density ε ψ b t x) + m^2*density ε ψ b t x) := by
    funext x
    ring
  change (∫ x, (MvPolynomial.eval x P-m)^2 * density ε ψ b t x) / partition ε ψ b t = _
  have hsub : Integrable (fun x => MvPolynomial.eval x P ^ 2 * density ε ψ b t x -
      2*m*(MvPolynomial.eval x P * density ε ψ b t x)) := by
    simpa only [Pi.sub_apply] using! hP₂.sub (hP.const_mul (2*m))
  rw [he, integral_add hsub (hd.const_mul (m^2)),
    integral_sub hP₂ (hP.const_mul (2*m)), integral_const_mul, integral_const_mul]
  have hZ := (partition_pos hε hψ b t).ne'
  dsimp [m, mean, partition] at *
  field_simp
  ring
lemma partitionFirst_eq (ε : ℝ) (ψ : κ → MvPolynomial ι ℝ) (b : κ → ℝ) (t : ℝ) :
    partitionFirst ε ψ b t = -(∫ x, variation ψ b 1 t x * density ε ψ b t x) := by
  simp only [partitionFirst, densityFirst, neg_mul, integral_neg]
lemma partitionSecond_eq {ε : ℝ} (hε : 0 < ε) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t : ℝ) :
    partitionSecond ε ψ b t =
      (∫ x, variation ψ b 1 t x ^ 2 * density ε ψ b t x) -
      (∫ x, variation ψ b 2 t x * density ε ψ b t x) := by
  have hP₂ : Integrable (fun x => variation ψ b 1 t x ^ 2 * density ε ψ b t x) := by
    convert! polynomial_integrable hε hψ b t ((derivativePoly ψ b 1 t)^2) using 1
    funext x
    rw [map_pow]
    rfl
  simp only [partitionSecond, densitySecond, sub_mul]
  exact integral_sub hP₂ (polynomial_integrable hε hψ b t (derivativePoly ψ b 2 t))
lemma log_partition_second {ε : ℝ} (hε : 0 < ε) {ψ : κ → MvPolynomial ι ℝ}
    (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i)) (b : κ → ℝ) (t : ℝ) :
    ((partitionSecond ε ψ b t * partition ε ψ b t - partitionFirst ε ψ b t ^ 2) /
        partition ε ψ b t ^ 2) =
      variance ε ψ b t (variation ψ b 1 t) - mean ε ψ b t (variation ψ b 2 t) := by
  rw [partitionFirst_eq, partitionSecond_eq hε hψ]
  rw [show variation ψ b 1 t = (fun x => MvPolynomial.eval x (derivativePoly ψ b 1 t)) from rfl,
    variance_eq hε hψ]
  have hZ := (partition_pos hε hψ b t).ne'
  dsimp only [mean, variation]
  field_simp
  ring
lemma log_partition_concave_of_variance {ε : ℝ} (hε : 0 < ε)
    {ψ : κ → MvPolynomial ι ℝ} (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i))
    (b : κ → ℝ)
    (hvar : ∀ t, variance ε ψ b t (variation ψ b 1 t) ≤ mean ε ψ b t (variation ψ b 2 t)) :
    ConcaveOn ℝ Set.univ (fun t => Real.log (partition ε ψ b t)) := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos convex_univ
    (f' := fun t => partitionFirst ε ψ b t / partition ε ψ b t)
    (f'' := fun t => (partitionSecond ε ψ b t * partition ε ψ b t - partitionFirst ε ψ b t ^ 2) /
      partition ε ψ b t ^ 2)
  · exact (continuous_iff_continuousAt.mpr fun t =>
      (log_partition_hasDerivAt hε hψ b t).continuousAt).continuousOn
  · exact fun t _ => (log_partition_hasDerivAt hε hψ b t).hasDerivWithinAt
  · exact fun t _ => (log_partition_derivative_hasDerivAt hε hψ b t).hasDerivWithinAt
  · intro t _
    rw [log_partition_second hε hψ]
    exact sub_nonpos.mpr (hvar t)
lemma partition_rpow_le_of_variance {ε : ℝ} (hε : 0 < ε)
    {ψ : κ → MvPolynomial ι ℝ} (hψ : ∀ i x, 0 ≤ MvPolynomial.eval x (ψ i))
    (b : κ → ℝ)
    (hvar : ∀ t, variance ε ψ b t (variation ψ b 1 t) ≤ mean ε ψ b t (variation ψ b 2 t))
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    partition ε ψ b 0 ^ (1-t) * partition ε ψ b 1 ^ t ≤ partition ε ψ b t := by
  have hc := log_partition_concave_of_variance hε hψ b hvar
  have hh := hc.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (sub_nonneg.mpr ht.2) ht.1 (by ring : (1-t)+t=1)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at hh
  have h₀ := partition_pos hε hψ b 0
  have h₁ := partition_pos hε hψ b 1
  have ht₀ := partition_pos hε hψ b t
  rw [Real.rpow_def_of_pos h₀, Real.rpow_def_of_pos h₁, ← Real.exp_add,
    ← Real.exp_log ht₀]
  apply Real.exp_le_exp.mpr
  nlinarith [hh]
end SlabPartition
namespace SoftSlabLimits
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped Topology BigOperators
variable {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ]
lemma level_null (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) {t : ℝ} (ht : t ≠ 0) :
    volume {x | ℓ x = t} = 0 := by
  let s := (affineSpan ℝ ({t} : Set ℝ)).comap ℓ.toAffineMap
  have hs : s ≠ ⊤ := by
    intro h
    have hz : (0 : ι → ℝ) ∈ s := by rw [h]; trivial
    have : (0 : ℝ) = t := by
      simpa [s, AffineSubspace.mem_affineSpan_singleton] using hz
    exact ht this.symm
  have hset : {x | ℓ x = t} = (s : Set (ι → ℝ)) := by
    ext x
    simp [s]
  rw [hset]
  exact addHaar_affineSubspace volume s hs
lemma abs_level_ne_ae (ℓ : (ι → ℝ) →ₗ[ℝ] ℝ) :
    ∀ᵐ x, |ℓ x| ≠ 1 := by
  have hp : ∀ᵐ x, ℓ x ≠ 1 := by
    rw [ae_iff]; simpa only [not_not] using level_null ℓ one_ne_zero
  have hm : ∀ᵐ x, ℓ x ≠ -1 := by
    rw [ae_iff]; simpa only [not_not] using level_null ℓ (t := -1) (by norm_num)
  filter_upwards [hp, hm] with x hp hm
  intro he
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with h | h
  · exact hp h
  · exact hm h
public def body (ℓ : κ → (ι → ℝ) →ₗ[ℝ] ℝ) : Set (ι → ℝ) :=
  {x | ∀ i, |ℓ i x| ≤ 1}
public def gaussian (ε : ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (-(ε / 2) * ∑ j, x j ^ 2)
public def density (ℓ : κ → (ι → ℝ) →ₗ[ℝ] ℝ) (ε : ℝ) (k : ℕ) (x : ι → ℝ) : ℝ :=
  Real.exp (-(ε / 2) * ∑ j, x j ^ 2 - ∑ i, (ℓ i x) ^ (2*k+2))
lemma body_measurable (ℓ : κ → (ι → ℝ) →ₗ[ℝ] ℝ) : MeasurableSet (body ℓ) := by
  have hb : body ℓ = ⋂ i, {x | |ℓ i x| ≤ 1} := by ext x; simp [body]
  rw [hb]
  apply MeasurableSet.iInter
  intro i
  exact (isClosed_le ((ℓ i).continuous_of_finiteDimensional.abs) continuous_const).measurableSet
lemma continuous_density (ℓ : κ → (ι → ℝ) →ₗ[ℝ] ℝ) (ε : ℝ) (k : ℕ) :
    Continuous (density ℓ ε k) := by
  unfold density
  fun_prop
lemma density_le_gaussian (ℓ : κ → (ι → ℝ) →ₗ[ℝ] ℝ) (ε : ℝ) (k : ℕ) (x : ι → ℝ) :
    ‖density ℓ ε k x‖ ≤ gaussian ε x := by
  rw [density, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact sub_le_self _ (Finset.sum_nonneg fun i _ => Even.pow_nonneg ⟨k+1, by omega⟩ _)
lemma gaussian_integrable {ε : ℝ} (hε : 0 < ε) : Integrable (gaussian (ι:=ι) ε) := by
  unfold gaussian
  simpa only [map_one, one_mul] using GaussianPolynomial.polynomial_integrable
    (show 0 < ε/2 by positivity) (1 : MvPolynomial ι ℝ)
lemma evenIndex_tendsto : Tendsto (fun k : ℕ => 2*k+2) atTop atTop :=
  tendsto_atTop_mono (fun k : ℕ => by dsimp; omega) tendsto_id
lemma density_tendsto (ℓ : κ → (ι → ℝ) →ₗ[ℝ] ℝ) (ε : ℝ) (x : ι → ℝ)
    (hx : ∀ i, |ℓ i x| ≠ 1) :
    Tendsto (fun k => density ℓ ε k x) atTop (𝓝 ((body ℓ).indicator (gaussian ε) x)) := by
  classical
  by_cases hi : x ∈ body ℓ
  · have hlt : ∀ i, |ℓ i x| < 1 := fun i => lt_of_le_of_ne (hi i) (hx i)
    have ht : Tendsto (fun k => ∑ i, (ℓ i x) ^ (2*k+2)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ =>
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (hlt i)).comp evenIndex_tendsto)
    rw [indicator_of_mem hi]
    simpa only [density, gaussian, sub_zero, Function.comp_def] using!
      Real.continuous_exp.continuousAt.tendsto.comp
        ((tendsto_const_nhds.sub ht) : Tendsto
          (fun k => -(ε/2) * ∑ j, x j^2 - ∑ i, (ℓ i x) ^ (2*k+2)) atTop
          (𝓝 (-(ε/2) * ∑ j, x j^2 - 0)))
  · have hout : ∃ i, 1 < |ℓ i x| := by
      simpa only [body, mem_ofPred_eq, not_forall, not_le] using hi
    obtain ⟨i, hix⟩ := hout
    have ht : Tendsto (fun k => ∑ j, (ℓ j x) ^ (2*k+2)) atTop atTop := by
      apply tendsto_atTop_mono (fun k => ?_)
        ((tendsto_pow_atTop_atTop_of_one_lt hix).comp evenIndex_tendsto)
      change |ℓ i x| ^ (2*k+2) ≤ _
      rw [Even.pow_abs ⟨k+1, by omega⟩]
      have hn (j : κ) : 0 ≤ (ℓ j x) ^ (2*k+2) := Even.pow_nonneg ⟨k+1, by omega⟩ _
      exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
    rw [indicator_of_notMem hi]
    have ht' : Tendsto (fun k => (∑ j, (ℓ j x) ^ (2*k+2)) + (ε/2) * ∑ j, x j^2)
        atTop atTop := ht.atTop_add tendsto_const_nhds
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht')
    convert! he using 1
    funext k
    dsimp [density]
    congr 1
    ring
lemma partition_tendsto (ℓ : κ → (ι → ℝ) →ₗ[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => ∫ x, density ℓ ε k x) atTop
      (𝓝 (∫ x in body ℓ, gaussian ε x)) := by
  rw [← integral_indicator (body_measurable ℓ)]
  apply tendsto_integral_of_dominated_convergence (gaussian ε)
    (fun k => (continuous_density ℓ ε k).aestronglyMeasurable)
    (gaussian_integrable hε) (fun k => Eventually.of_forall (density_le_gaussian ℓ ε k))
  have h : ∀ᵐ x, ∀ i, |ℓ i x| ≠ 1 := ae_all_iff.mpr (fun i => abs_level_ne_ae (ℓ i))
  filter_upwards [h] with x hx
  exact density_tendsto ℓ ε x hx
lemma gaussian_tendsto_volume {s : Set (ι → ℝ)} (hs : volume s ≠ ⊤)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 ≤ ε k) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x in s, gaussian (ε k) x) atTop (𝓝 (volume.real s)) := by
  have hi : Integrable (fun _ : ι → ℝ => (1 : ℝ)) (volume.restrict s) := integrableOn_const hs
  have hc (k : ℕ) : Continuous (gaussian (ι:=ι) (ε k)) := by unfold gaussian; fun_prop
  have hl := tendsto_integral_of_dominated_convergence (μ := volume.restrict s) (f := fun _ => (1 : ℝ))
    (fun _ : ι → ℝ => (1 : ℝ)) (fun k => (hc k).aestronglyMeasurable) hi
    (fun k => Eventually.of_forall (fun x => ?_))
    (Eventually.of_forall (fun x => ?_))
  · simpa only [setIntegral_const, smul_eq_mul, mul_one] using hl
  · rw [gaussian, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (hε k) (by norm_num)))
      (Finset.sum_nonneg fun j _ => sq_nonneg (x j))
  · have hh : Tendsto (fun k => -(ε k/2) * ∑ j, x j^2) atTop (𝓝 0) := by
      simpa only [zero_div, neg_zero, zero_mul] using (ht.div_const 2).neg.mul_const (∑ j, x j^2)
    simpa only [gaussian, Real.exp_zero, Function.comp_def] using!
      Real.continuous_exp.continuousAt.tendsto.comp hh
lemma volume_rpow_le_of_partition (ℓ₀ ℓ₁ ℓt : κ → (ι → ℝ) →ₗ[ℝ] ℝ)
    (h₀ : volume (body ℓ₀) ≠ ⊤) (h₁ : volume (body ℓ₁) ≠ ⊤)
    (htb : volume (body ℓt) ≠ ⊤) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hpart : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ,
      (∫ x, density ℓ₀ ε k x) ^ (1-t) * (∫ x, density ℓ₁ ε k x) ^ t ≤
        ∫ x, density ℓt ε k x) :
    volume.real (body ℓ₀) ^ (1-t) * volume.real (body ℓ₁) ^ t ≤ volume.real (body ℓt) := by
  have hgauss (ε : ℝ) (hε : 0 < ε) :
      (∫ x in body ℓ₀, gaussian ε x) ^ (1-t) * (∫ x in body ℓ₁, gaussian ε x) ^ t ≤
        ∫ x in body ℓt, gaussian ε x := by
    exact le_of_tendsto_of_tendsto
      (((partition_tendsto ℓ₀ hε).rpow_const (Or.inr (sub_nonneg.mpr ht.2))).mul
        ((partition_tendsto ℓ₁ hε).rpow_const (Or.inr ht.1)))
      (partition_tendsto ℓt hε) (Eventually.of_forall (hpart ε hε))
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hepos (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have het : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, Nat.cast_add, Nat.cast_one, Function.comp_def] using!
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto
    (((gaussian_tendsto_volume h₀ (fun k => (hepos k).le) het).rpow_const
      (Or.inr (sub_nonneg.mpr ht.2))).mul
      ((gaussian_tendsto_volume h₁ (fun k => (hepos k).le) het).rpow_const (Or.inr ht.1)))
    (gaussian_tendsto_volume htb (fun k => (hepos k).le) het)
    (Eventually.of_forall (fun k => hgauss (ε k) (hepos k)))
end SoftSlabLimits
namespace SlabReduction
open MeasureTheory Set Filter
open scoped BigOperators Topology
variable {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ]
public def linearPoly (p : ι → ℝ) : MvPolynomial ι ℝ :=
  ∑ j, MvPolynomial.C (p j) * MvPolynomial.X j
public def feature (p : ι → ℝ) (h : ℝ) (q : ℕ) : MvPolynomial ι ℝ :=
  (MvPolynomial.C h⁻¹ * linearPoly p) ^ q
lemma eval_feature (p x : ι → ℝ) (h : ℝ) (q : ℕ) :
    MvPolynomial.eval x (feature p h q) = (p ⬝ᵥ x / h)^q := by
  simp [feature, linearPoly, dotProduct, div_eq_mul_inv, mul_comm]
public def width (h₀ h₁ t : ℝ) : ℝ := h₀ ^ (1-t) * h₁ ^ t
public def normal (p : ι → ℝ) (h : ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  h⁻¹ • (dotProductBilin ℝ ℝ p)
lemma normal_apply (p x : ι → ℝ) (h : ℝ) : normal p h x = p ⬝ᵥ x / h := by
  simp [normal, div_eq_mul_inv, mul_comm]
public def rate (q : ℕ) (h₀ h₁ : ℝ) : ℝ := -(q:ℝ) * Real.log (h₁/h₀)
lemma width_pos {h₀ h₁ : ℝ} (ha : 0 < h₀) (hb : 0 < h₁) (t : ℝ) :
    0 < width h₀ h₁ t := mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)
lemma width_exponential {h₀ h₁ : ℝ} (ha : 0 < h₀) (hb : 0 < h₁) (t : ℝ) :
    width h₀ h₁ t = h₀ * Real.exp (t * Real.log (h₁/h₀)) := by
  dsimp [width]
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hb, ← Real.exp_add,
    Real.log_div hb.ne' ha.ne']
  calc
    _ = Real.exp (Real.log h₀ + t * (Real.log h₁ - Real.log h₀)) := by congr 1; ring
    _ = _ := by rw [Real.exp_add, Real.exp_log ha]
lemma feature_exponential {h₀ h₁ : ℝ} (ha : 0 < h₀) (hb : 0 < h₁)
    (p x : ι → ℝ) (q : ℕ) (t : ℝ) :
    Real.exp (rate q h₀ h₁ * t) * MvPolynomial.eval x (feature p h₀ q) =
      (normal p (width h₀ h₁ t) x)^q := by
  rw [eval_feature, normal_apply, width_exponential ha hb]
  rw [show rate q h₀ h₁ * t = (q:ℝ) * (-(t * Real.log (h₁/h₀))) by dsimp [rate]; ring,
    Real.exp_nat_mul, ← mul_pow, Real.exp_neg]
  congr 1
  field_simp
public def features (p : κ → ι → ℝ) (h : κ → ℝ) (q : ℕ) : κ → MvPolynomial ι ℝ :=
  fun i => feature (p i) (h i) q
public def rates (h₀ h₁ : κ → ℝ) (q : ℕ) : κ → ℝ := fun i => rate q (h₀ i) (h₁ i)
public def normals (p : κ → ι → ℝ) (h : κ → ℝ) : κ → (ι → ℝ) →ₗ[ℝ] ℝ :=
  fun i => normal (p i) (h i)
public def widths (h₀ h₁ : κ → ℝ) (t : ℝ) : κ → ℝ := fun i => width (h₀ i) (h₁ i) t
omit [Fintype κ] in
lemma features_nonneg (p : κ → ι → ℝ) (h : κ → ℝ) {q : ℕ} (hq : Even q) :
    ∀ i x, 0 ≤ MvPolynomial.eval x (features p h q i) := by
  intro i x
  rw [features, eval_feature]
  exact hq.pow_nonneg _
lemma variation_identification (p : κ → ι → ℝ) {h₀ h₁ : κ → ℝ}
    (ha : ∀ i, 0 < h₀ i) (hb : ∀ i, 0 < h₁ i) (q k : ℕ) (t : ℝ) (x : ι → ℝ) :
    SlabPartition.variation (features p h₀ q) (rates h₀ h₁ q) k t x =
      ∑ i, (rates h₀ h₁ q i)^k * (normal (p i) (width (h₀ i) (h₁ i) t) x)^q := by
  rw [SlabPartition.variation_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc]
  congr 1
  exact feature_exponential (ha i) (hb i) (p i) x q t
lemma density_identification (p : κ → ι → ℝ) {h₀ h₁ : κ → ℝ}
    (ha : ∀ i, 0 < h₀ i) (hb : ∀ i, 0 < h₁ i) (ε : ℝ) (k : ℕ) (t : ℝ) :
    SlabPartition.density ε (features p h₀ (2*k+2)) (rates h₀ h₁ (2*k+2)) t =
      SoftSlabLimits.density (normals p (widths h₀ h₁ t)) ε k := by
  funext x
  dsimp [SlabPartition.density, SlabPartition.potential, SoftSlabLimits.density]
  rw [variation_identification p ha hb]
  simp only [pow_zero, one_mul]
  congr 1
  dsimp [normals, widths]
  ring
omit [Fintype κ] in
lemma widths_zero {h₀ h₁ : κ → ℝ} :
    widths h₀ h₁ 0 = h₀ := by
  funext i
  simp [widths, width]
omit [Fintype κ] in
lemma widths_one {h₀ h₁ : κ → ℝ} :
    widths h₀ h₁ 1 = h₁ := by
  funext i
  simp [widths, width]
theorem finite_slabs_of_variance (p : κ → ι → ℝ) {h₀ h₁ : κ → ℝ}
    (ha : ∀ i, 0 < h₀ i) (hb : ∀ i, 0 < h₁ i) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hfin₀ : volume (SoftSlabLimits.body (normals p h₀)) ≠ ⊤)
    (hfin₁ : volume (SoftSlabLimits.body (normals p h₁)) ≠ ⊤)
    (hfint : volume (SoftSlabLimits.body (normals p (widths h₀ h₁ t))) ≠ ⊤)
    (hvar : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∀ s : ℝ,
      SlabPartition.variance ε (features p h₀ (2*k+2)) (rates h₀ h₁ (2*k+2)) s
        (SlabPartition.variation (features p h₀ (2*k+2)) (rates h₀ h₁ (2*k+2)) 1 s) ≤
      SlabPartition.mean ε (features p h₀ (2*k+2)) (rates h₀ h₁ (2*k+2)) s
        (SlabPartition.variation (features p h₀ (2*k+2)) (rates h₀ h₁ (2*k+2)) 2 s)) :
    volume.real (SoftSlabLimits.body (normals p h₀)) ^ (1-t) *
      volume.real (SoftSlabLimits.body (normals p h₁)) ^ t ≤
        volume.real (SoftSlabLimits.body (normals p (widths h₀ h₁ t))) := by
  apply SoftSlabLimits.volume_rpow_le_of_partition _ _ _ hfin₀ hfin₁ hfint ht
  intro ε hε k
  have h := SlabPartition.partition_rpow_le_of_variance hε
    (features_nonneg p h₀ (show Even (2*k+2) from ⟨k+1, by omega⟩))
    (rates h₀ h₁ (2*k+2)) (hvar ε hε k) ht
  simpa only [SlabPartition.partition, density_identification p ha hb,
    widths_zero, widths_one] using h
end SlabReduction
namespace LogBrunnMinkowski
lemma finiteSlabs_preimage_eq_body {n : ℕ} (D : Finset (Space n))
    (f : Space n → ℝ) (hf : ∀ u ∈ D, 0 < f u) :
    WithLp.toLp 2 ⁻¹' (finiteSlabs D f) =
      SoftSlabLimits.body (SlabReduction.normals (fun u : D => u.val.ofLp)
        (fun u : D => f u.val)) := by
  ext x
  simp only [Set.mem_preimage, finiteSlabs, SoftSlabLimits.body, Set.mem_ofPred_eq]
  constructor
  · intro hx u
    rw [SlabReduction.normals, SlabReduction.normal_apply, abs_div,
      abs_of_pos (hf u.val u.property), div_le_one (hf u.val u.property)]
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using hx u.val u.property
  · intro hx u hu
    have h := hx ⟨u, hu⟩
    rw [SlabReduction.normals, SlabReduction.normal_apply, abs_div,
      abs_of_pos (hf u hu), div_le_one (hf u hu)] at h
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using h
lemma volume_finiteSlabs_eq_body {n : ℕ} (D : Finset (Space n))
    (f : Space n → ℝ) (hf : ∀ u ∈ D, 0 < f u) :
    volume (finiteSlabs D f) =
      volume (SoftSlabLimits.body (SlabReduction.normals (fun u : D => u.val.ofLp)
        (fun u : D => f u.val))) := by
  rw [← finiteSlabs_preimage_eq_body D f hf]
  exact ((PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    (finiteSlabs_closed D f).measurableSet.nullMeasurableSet).symm
lemma ennreal_rpow_le_of_toReal {a b c : ℝ≥0∞} (ha : a ≠ ⊤)
    (hb : b ≠ ⊤) (hc : c ≠ ⊤) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : a.toReal^(1-t)*b.toReal^t ≤ c.toReal) : a^(1-t)*b^t ≤ c := by
  apply (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr ht.2) ha)
      (ENNReal.rpow_ne_top_of_nonneg ht.1 hb)) hc).mp
  simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using h
lemma finiteSlabs_volume_of_body_inequality {n : ℕ} (D : Finset (Space n))
    (hD : ∀ i : Fin n, EuclideanSpace.basisFun (Fin n) ℝ i ∈ D)
    (f₀ f₁ : Space n → ℝ) (h₀ : ∀ u ∈ D, 0 < f₀ u)
    (h₁ : ∀ u ∈ D, 0 < f₁ u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (h : volume.real (SoftSlabLimits.body (SlabReduction.normals
        (fun u : D => u.val.ofLp) (fun u : D => f₀ u.val)))^(1-t) *
      volume.real (SoftSlabLimits.body (SlabReduction.normals
        (fun u : D => u.val.ofLp) (fun u : D => f₁ u.val)))^t ≤
      volume.real (SoftSlabLimits.body (SlabReduction.normals
        (fun u : D => u.val.ofLp) (fun u : D => f₀ u.val^(1-t)*f₁ u.val^t)))) :
    volume (finiteSlabs D f₀) ^ (1-t) * volume (finiteSlabs D f₁) ^ t ≤
      volume (finiteSlabs D (fun u => f₀ u ^ (1-t) * f₁ u ^ t)) := by
  let f := fun u => f₀ u ^ (1-t) * f₁ u ^ t
  have hf : ∀ u ∈ D, 0 < f u := fun u hu =>
    SlabReduction.width_pos (h₀ u hu) (h₁ u hu) t
  apply ennreal_rpow_le_of_toReal
    ((finiteSlabs_compact D f₀ hD).measure_ne_top (μ := volume))
    ((finiteSlabs_compact D f₁ hD).measure_ne_top (μ := volume))
    ((finiteSlabs_compact D f hD).measure_ne_top (μ := volume)) ht
  simpa only [volume_finiteSlabs_eq_body D f₀ h₀, volume_finiteSlabs_eq_body D f₁ h₁,
    volume_finiteSlabs_eq_body D f hf, Measure.real] using h
lemma volume_body_finiteSlabs_ne_top {n : ℕ} (D : Finset (Space n))
    (hD : ∀ i : Fin n, EuclideanSpace.basisFun (Fin n) ℝ i ∈ D)
    (f : Space n → ℝ) (hf : ∀ u ∈ D, 0 < f u) :
    volume (SoftSlabLimits.body (SlabReduction.normals
        (fun u : D => u.val.ofLp) (fun u : D => f u.val))) ≠ ⊤ := by
  rw [← volume_finiteSlabs_eq_body D f hf]
  exact (finiteSlabs_compact D f hD).measure_ne_top (μ := volume)
lemma finiteSlabs_volume_of_variance {n : ℕ} (D : Finset (Space n))
    (hD : ∀ i : Fin n, EuclideanSpace.basisFun (Fin n) ℝ i ∈ D)
    (f₀ f₁ : Space n → ℝ) (h₀ : ∀ u ∈ D, 0 < f₀ u)
    (h₁ : ∀ u ∈ D, 0 < f₁ u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hvar : ∀ ε : ℝ, 0 < ε → ∀ k : ℕ, ∀ s : ℝ,
      SlabPartition.variance ε
        (SlabReduction.features (fun u : D => u.val.ofLp) (fun u : D => f₀ u.val) (2*k+2))
        (SlabReduction.rates (fun u : D => f₀ u.val) (fun u : D => f₁ u.val) (2*k+2)) s
        (SlabPartition.variation
          (SlabReduction.features (fun u : D => u.val.ofLp) (fun u : D => f₀ u.val) (2*k+2))
          (SlabReduction.rates (fun u : D => f₀ u.val) (fun u : D => f₁ u.val) (2*k+2)) 1 s) ≤
      SlabPartition.mean ε
        (SlabReduction.features (fun u : D => u.val.ofLp) (fun u : D => f₀ u.val) (2*k+2))
        (SlabReduction.rates (fun u : D => f₀ u.val) (fun u : D => f₁ u.val) (2*k+2)) s
        (SlabPartition.variation
          (SlabReduction.features (fun u : D => u.val.ofLp) (fun u : D => f₀ u.val) (2*k+2))
          (SlabReduction.rates (fun u : D => f₀ u.val) (fun u : D => f₁ u.val) (2*k+2)) 2 s)) :
    volume (finiteSlabs D f₀) ^ (1-t) * volume (finiteSlabs D f₁) ^ t ≤
      volume (finiteSlabs D (fun u => f₀ u ^ (1-t) * f₁ u ^ t)) := by
  apply finiteSlabs_volume_of_body_inequality D hD f₀ f₁ h₀ h₁ ht
  exact SlabReduction.finite_slabs_of_variance (fun u : D => u.val.ofLp)
    (fun u => h₀ u.val u.property) (fun u => h₁ u.val u.property) ht
    (volume_body_finiteSlabs_ne_top D hD f₀ h₀)
    (volume_body_finiteSlabs_ne_top D hD f₁ h₁)
    (volume_body_finiteSlabs_ne_top D hD (fun u => f₀ u^(1-t)*f₁ u^t)
      (fun u hu => SlabReduction.width_pos (h₀ u hu) (h₁ u hu) t)) hvar
public def SoftVarianceStatement : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (κ : Type) (_ : Fintype κ) (_ : Nonempty κ),
  ∀ (q : ℕ), Even q → 2 ≤ q → ∀ (ε : ℝ), 0 < ε →
  ∀ (p : κ → Fin n → ℝ), (∀ i, p i ≠ 0) → ∀ (h : κ → ℝ), (∀ i, 0 < h i) →
  ∀ (b : κ → ℝ),
    SlabPartition.variance ε (SlabReduction.features p h q) (fun _ => 0) 0
      (fun x => ∑ i, b i * MvPolynomial.eval x (SlabReduction.features p h q i)) ≤
    SlabPartition.mean ε (SlabReduction.features p h q) (fun _ => 0) 0
      (fun x => ∑ i, b i^2 * MvPolynomial.eval x (SlabReduction.features p h q i))
lemma varying_density_eq {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → ι → ℝ) {h₀ h₁ : κ → ℝ}
    (ha : ∀ i, 0 < h₀ i) (hb : ∀ i, 0 < h₁ i) (ε : ℝ) (q : ℕ) (s : ℝ) :
    SlabPartition.density ε (SlabReduction.features p h₀ q)
      (SlabReduction.rates h₀ h₁ q) s =
    SlabPartition.density ε (SlabReduction.features p (SlabReduction.widths h₀ h₁ s) q)
      (fun _ => 0) 0 := by
  classical
  funext x
  dsimp [SlabPartition.density, SlabPartition.potential]
  congr 2
  rw [SlabReduction.variation_identification p ha hb, SlabPartition.variation_eq]
  simp only [pow_zero, zero_mul, Real.exp_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [SlabReduction.features, SlabReduction.eval_feature, SlabReduction.normal_apply]
  rfl
lemma varying_variation_eq {ι : Type*} {κ : Type*} [Fintype ι] [Fintype κ]
    (p : κ → ι → ℝ) {h₀ h₁ : κ → ℝ}
    (ha : ∀ i, 0 < h₀ i) (hb : ∀ i, 0 < h₁ i) (q k : ℕ) (s : ℝ) :
    SlabPartition.variation (SlabReduction.features p h₀ q)
      (SlabReduction.rates h₀ h₁ q) k s =
      fun x => ∑ i, (SlabReduction.rates h₀ h₁ q i)^k *
        MvPolynomial.eval x (SlabReduction.features p (SlabReduction.widths h₀ h₁ s) q i) := by
  funext x
  rw [SlabReduction.variation_identification p ha hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [SlabReduction.features, SlabReduction.eval_feature, SlabReduction.normal_apply]
  rfl
lemma source_variance_at_parameter (hv : SoftVarianceStatement)
    {n : ℕ} (hn : 2 ≤ n) {κ : Type} [Fintype κ] [Nonempty κ]
    (p : κ → Fin n → ℝ) (hp : ∀ i, p i ≠ 0) {h₀ h₁ : κ → ℝ}
    (ha : ∀ i, 0 < h₀ i) (hb : ∀ i, 0 < h₁ i) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) (s : ℝ) :
    SlabPartition.variance ε (SlabReduction.features p h₀ (2*k+2))
      (SlabReduction.rates h₀ h₁ (2*k+2)) s
      (SlabPartition.variation (SlabReduction.features p h₀ (2*k+2))
        (SlabReduction.rates h₀ h₁ (2*k+2)) 1 s) ≤
    SlabPartition.mean ε (SlabReduction.features p h₀ (2*k+2))
      (SlabReduction.rates h₀ h₁ (2*k+2)) s
      (SlabPartition.variation (SlabReduction.features p h₀ (2*k+2))
        (SlabReduction.rates h₀ h₁ (2*k+2)) 2 s) := by
  have h := hv n hn κ inferInstance inferInstance (2*k+2) ⟨k+1, by omega⟩ (by omega)
    ε hε p hp (SlabReduction.widths h₀ h₁ s)
    (fun i => SlabReduction.width_pos (ha i) (hb i) s) (SlabReduction.rates h₀ h₁ (2*k+2))
  rw [varying_variation_eq p ha hb, varying_variation_eq p ha hb]
  simp only [pow_one]
  simpa only [SlabPartition.variance, SlabPartition.mean, SlabPartition.partition,
    varying_density_eq p ha hb] using h
lemma main_of_softVariance (hv : SoftVarianceStatement) : MainStatement := by
  intro n hn K L hK hL hsK hsL t ht₀ ht₁
  by_cases hn₁ : n = 1
  · subst n
    exact (main_dimension_one hK hL hsK hsL ht₀ ht₁).ge
  have hn₂ : 2 ≤ n := by omega
  apply main_of_finite_slabs hn hK hL hsK hsL ht₀ ht₁
  intro D hD hunit
  have ha : ∀ u ∈ D, 0 < support K u := fun u hu => positive_support hK hsK (hunit u hu)
  have hb : ∀ u ∈ D, 0 < support L u := fun u hu => positive_support hL hsL (hunit u hu)
  apply finiteSlabs_volume_of_variance D hD (support K) (support L) ha hb ⟨ht₀, ht₁⟩
  intro ε hε k s
  let : Nonempty D := ⟨⟨EuclideanSpace.basisFun (Fin n) ℝ ⟨0, by omega⟩, hD _⟩⟩
  apply source_variance_at_parameter hv hn₂ (fun u : D => u.val.ofLp) _
    (fun u => ha u.val u.property) (fun u => hb u.val u.property) hε k s
  intro u hu
  have hzero : u.val = 0 := by
    apply WithLp.ofLp_injective
    exact hu
  have hnorm := hunit u.val u.property
  rw [hzero, norm_zero] at hnorm
  norm_num at hnorm
end LogBrunnMinkowski
end
end
noncomputable section
namespace SchwartzKernel
open Set MeasureTheory Filter Metric FourierTransform
open scoped SchwartzMap Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma integral_eq_fourier_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (K : 𝓢(E,F)) : (∫ t,K t)=(𝓕 K) 0 := by
  rw [SchwartzMap.fourier_coe,Real.fourier_eq]
  simp
lemma integral_fourierInv (K : 𝓢(E,ℂ)) : (∫ t,(𝓕⁻ K) t)=K 0 := by
  rw [integral_eq_fourier_zero,FourierTransform.fourier_fourierInv_eq]
lemma integral_derivative (K : 𝓢(E,ℂ)) : ∫ t,fderiv ℝ K t=0 := by
  change (∫ t,(SchwartzMap.fderivCLM ℝ E ℂ K) t)=0
  rw [integral_eq_fourier_zero,SchwartzMap.fourier_fderivCLM_eq]
  ext v
  simp [SchwartzMap.smulRightCLM_apply_apply]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma derivative_bound (K : 𝓢(E,ℂ)) : ∃ D,0≤D ∧ ∀ x,‖fderiv ℝ K x‖≤D := by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.fderivCLM ℝ E ℂ K),by positivity,?_⟩
  exact fun x => (SchwartzMap.fderivCLM ℝ E ℂ K).norm_le_seminorm ℝ x
theorem hasFDerivAt_convolution (K : 𝓢(E,ℂ)) {f : E → ℂ}
    (hf : Integrable f volume) (x : E) :
    HasFDerivAt (fun x => ∫ t,f t*K (x-t))
      (∫ t,f t • fderiv ℝ K (x-t)) x := by
  obtain ⟨D,_hD,hDb⟩ := derivative_bound K
  have hi (y : E) : Integrable (fun t => f t*K (y-t)) volume := by
    refine (hf.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 K)).mono' ?_ ?_
    · exact hf.aestronglyMeasurable.mul ((K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    · filter_upwards with t
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (K.norm_le_seminorm ℝ _) (norm_nonneg _)
  have hder (t y : E) : HasFDerivAt (fun y => f t*K (y-t)) (f t • fderiv ℝ K (y-t)) y := by
    simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq,Pi.smul_apply,smul_eq_mul] using
      (((K.differentiable (y-t)).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const t)).const_mul (f t))
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun y t => f t • fderiv ℝ K (y-t)) (bound := fun t => ‖f t‖*D) (s:=univ) (by simp) ?_ (hi x) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall (fun y => (hi y).aestronglyMeasurable)
  · exact hf.aestronglyMeasurable.smul (((K.smooth 1).continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards with t
    intro y _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hDb _) (norm_nonneg _)
  · exact hf.norm.mul_const D
  · filter_upwards with t
    intro y _
    exact hder t y
end SchwartzKernel
namespace ScaledKernel
open MeasureTheory Set Filter Metric
open scoped SchwartzMap Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma change_variables (f : E → F) {r : ℝ} (hr : 0<r) (x : E) :
    (∫ t,f t)=(r^Module.finrank ℝ E) • ∫ t,f (x-r • t) := by
  have he := Measure.integral_comp_smul_of_nonneg (volume:Measure E) (fun t => f (x-t)) r (hR:=hr.le)
  rw [integral_sub_left_eq_self] at he
  rw [he,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_smul]
omit [MeasurableSpace E] [BorelSpace E] in
public def dilate (K : 𝓢(E,ℂ)) (r : ℝ) (hr : r≠0) : 𝓢(E,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearEquiv.smulOfNeZero ℝ E r hr).toContinuousLinearEquiv K
omit [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma dilate_apply (K : 𝓢(E,ℂ)) (r : ℝ) (hr : r≠0) (x : E) :
    dilate K r hr x=K (r • x) := rfl
omit [MeasurableSpace E] [BorelSpace E] in
lemma dilate_fderiv (K : 𝓢(E,ℂ)) (r : ℝ) (hr : r≠0) (x : E) :
    fderiv ℝ (dilate K r hr) x=r • fderiv ℝ K (r • x) := by
  have hh := (K.differentiable (r • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  change HasFDerivAt (fun y : E => K (r • y)) _ x at hh
  change fderiv ℝ (fun y : E => K (r • y)) x = _
  rw [hh.fderiv]
  ext v
  simp
public def applyKernel (K : 𝓢(E,ℂ)) (r : ℝ) (f : E → ℂ) (x : E) : ℂ :=
  ∫ t,K t*f (x-r • t)
lemma apply_eq (K : 𝓢(E,ℂ)) {r : ℝ} (hr : 0<r) (f : E → ℂ) (x : E) :
    applyKernel K r f x=(r^Module.finrank ℝ E)⁻¹ • ∫ t,f t*K (r⁻¹ • (x-t)) := by
  rw [change_variables (fun t => f t*K (r⁻¹ • (x-t))) hr x,smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [show x-(x-r • t)=r • t by abel,inv_smul_smul₀ hr.ne']
  exact mul_comm _ _
lemma derivative (K : 𝓢(E,ℂ)) {r : ℝ} (hr : 0<r) {f : E → ℂ}
    (hf : Integrable f volume) (x : E) :
    HasFDerivAt (applyKernel K r f)
      (r⁻¹ • ∫ t,f (x-r • t) • fderiv ℝ K t) x := by
  let K' := dilate K r⁻¹ (inv_ne_zero hr.ne')
  have hh := (SchwartzKernel.hasFDerivAt_convolution K' hf x).const_smul (r^Module.finrank ℝ E)⁻¹
  have hfun : (applyKernel K r f)=(fun x => (r^Module.finrank ℝ E)⁻¹ • ∫ t,f t*K' (x-t)) :=
    funext (apply_eq K hr f)
  change HasFDerivAt (fun z => (r^Module.finrank ℝ E)⁻¹ • ∫ t,f t*K' (z-t))
    ((r^Module.finrank ℝ E)⁻¹ • ∫ t,f t • fderiv ℝ K' (x-t)) x at hh
  rw [← hfun] at hh
  have he : (r^Module.finrank ℝ E)⁻¹ • (∫ t,f t • fderiv ℝ K' (x-t)) =
      r⁻¹ • ∫ t,f (x-r • t) • fderiv ℝ K t := by
    simp_rw [K',dilate_fderiv,smul_comm (f _) r⁻¹]
    rw [integral_smul,change_variables (fun t => f t • fderiv ℝ K (r⁻¹ • (x-t))) hr x]
    simp_rw [show ∀ t:E,x-(x-r • t)=r • t by intro t; abel,inv_smul_smul₀ hr.ne']
    rw [smul_smul,smul_smul]
    congr 1
    field_simp
  rw [he] at hh
  exact hh
end ScaledKernel
namespace AnnularSymbol
open Set Filter Metric FourierTransform
open scoped SchwartzMap Topology InnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private def bump : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
public def cutoff (x : E) : ℝ := (bump (E:=E) : E → ℝ) ((1/2:ℝ) • x)-(bump (E:=E) : E → ℝ) x
lemma contDiff_cutoff : ContDiff ℝ ∞ (cutoff : E → ℝ) :=
  ((bump (E:=E)).contDiff.comp (contDiff_const.smul contDiff_id)).sub (bump (E:=E)).contDiff
lemma compact_cutoff : HasCompactSupport (cutoff : E → ℝ) :=
  ((bump (E:=E)).hasCompactSupport.comp_smul (by norm_num : (1/2:ℝ) ≠ 0)).sub (bump (E:=E)).hasCompactSupport
lemma cutoff_zero_near : (cutoff : E → ℝ)=ᶠ[𝓝 0] 0 := by
  filter_upwards [ball_mem_nhds (0:E) zero_lt_one] with x hx
  have hx1 : ‖x‖<1 := by simpa only [mem_ball,dist_zero_right] using hx
  have h1 : x∈closedBall (0:E) (bump (E:=E)).rIn := by
    change dist x 0≤1
    simpa only [dist_zero_right] using hx1.le
  have h2 : (1/2:ℝ) • x∈closedBall (0:E) (bump (E:=E)).rIn := by
    change dist ((1/2:ℝ) • x) 0≤1
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
    linarith [norm_nonneg x]
  simp only [cutoff,(bump (E:=E)).one_of_mem_closedBall h1,(bump (E:=E)).one_of_mem_closedBall h2,sub_self,Pi.zero_apply]
public def multiplier (A : E →L[ℝ] E) (v w x : E) : ℂ :=
  Complex.ofReal (cutoff x*(⟪x,v⟫_ℝ * ⟪x,w⟫_ℝ / ⟪x,A x⟫_ℝ))
lemma multiplier_compact (A : E →L[ℝ] E) (v w : E) : HasCompactSupport (multiplier A v w) :=
  (compact_cutoff.mul_right).comp_left (by simp : Complex.ofReal (0:ℝ)=0)
lemma multiplier_smooth (A : E →L[ℝ] E)
    (hA : ∀ x:E,x≠0 → 0<⟪x,A x⟫_ℝ) (v w : E) : ContDiff ℝ ∞ (multiplier A v w) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x=0
  · subst x
    apply (show ContDiffAt ℝ ∞ (fun _ : E => (0:ℂ)) 0 from contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [cutoff_zero_near (E:=E)] with y hy
    simp only [multiplier,hy,Pi.zero_apply,zero_mul,Complex.ofReal_zero]
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (contDiff_cutoff.contDiffAt.mul (((contDiffAt_id.inner ℝ contDiffAt_const).mul
        (contDiffAt_id.inner ℝ contDiffAt_const)).div (contDiffAt_id.inner ℝ A.contDiff.contDiffAt) (hA x hx).ne'))
public def symbol (A : E →L[ℝ] E) (hA : ∀ x:E,x≠0 → 0<⟪x,A x⟫_ℝ) (v w : E) : 𝓢(E,ℂ) :=
  (multiplier_compact A v w).toSchwartzMap (multiplier_smooth A hA v w)
variable [MeasurableSpace E] [BorelSpace E]
public def kernel (A : E →L[ℝ] E) (hA : ∀ x:E,x≠0 → 0<⟪x,A x⟫_ℝ) (v w : E) : 𝓢(E,ℂ) :=
  𝓕⁻ (symbol A hA v w)
omit [MeasurableSpace E] [BorelSpace E] in
lemma symbol_zero (A : E →L[ℝ] E) (hA : ∀ x:E,x≠0 → 0<⟪x,A x⟫_ℝ) (v w : E) :
    symbol A hA v w 0=0 := by
  simp [symbol,multiplier]
omit [MeasurableSpace E] [BorelSpace E] in
lemma inverse_identity (A : E →L[ℝ] E) (hA : ∀ x:E,x≠0 → 0<⟪x,A x⟫_ℝ) (v w x : E) :
    symbol A hA v w x*Complex.ofReal (⟪x,A x⟫_ℝ)=
      Complex.ofReal (cutoff x* ⟪x,v⟫_ℝ * ⟪x,w⟫_ℝ) := by
  by_cases hx : x=0
  · subst x; simp [symbol,multiplier]
  · change Complex.ofReal (cutoff x*(⟪x,v⟫_ℝ * ⟪x,w⟫_ℝ / ⟪x,A x⟫_ℝ))*_=_
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp [(hA x hx).ne']
end AnnularSymbol
namespace AnnularFourier
section
open Set MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def product (f g : 𝓢(E,ℂ)) : 𝓢(E,ℂ) := SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma product_apply (f g : 𝓢(E,ℂ)) (x : E) : product f g x=f x*g x := rfl
public def conv (f g : 𝓢(E,ℂ)) : 𝓢(E,ℂ) := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g
lemma fourier_conv (f g : 𝓢(E,ℂ)) : 𝓕 (conv f g)=product (𝓕 f) (𝓕 g) :=
  SchwartzMap.fourier_convolution _ _ _
lemma fourier_dilate (K : 𝓢(E,ℂ)) {r : ℝ} (hr : 0<r) (x : E) :
    𝓕 (ScaledKernel.dilate K r hr.ne') x=
      (r^Module.finrank ℝ E)⁻¹ • 𝓕 K (r⁻¹ • x) := by
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,Real.fourier_eq,Real.fourier_eq]
  have hh := Measure.integral_comp_smul_of_nonneg (volume:Measure E)
    (fun t => Real.fourierChar (-⟪t,r⁻¹ • x⟫_ℝ) • K t) r (hR:=hr.le)
  convert hh using 1
  apply integral_congr_ae
  filter_upwards with t
  rw [real_inner_smul_left,real_inner_smul_right,mul_inv_cancel_left₀ hr.ne']
  rfl
lemma fourier_second (u : 𝓢(E,ℂ)) (v w x : E) :
    𝓕 (∂_{v} (∂_{w} u)) x=
      (2*Real.pi*Complex.I)^2*(Complex.ofReal ⟪x,v⟫_ℝ *Complex.ofReal ⟪x,w⟫_ℝ)*𝓕 u x := by
  have hv : (fun x:E => inner ℝ x v).HasTemperateGrowth := by fun_prop
  have hw : (fun x:E => inner ℝ x w).HasTemperateGrowth := by fun_prop
  rw [SchwartzMap.fourier_lineDerivOp_eq,SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply,SchwartzMap.smulLeftCLM_apply_apply hv,
    SchwartzMap.smulLeftCLM_apply_apply hw,smul_eq_mul,Complex.real_smul]
  ring
variable {ι : Type*} [Fintype ι]
public def elliptic (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (u : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  ∑ i,∂_{b i} (∂_{A (b i)} u)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma quadratic_sum (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (x : E) :
    ∑ i,⟪x,b i⟫_ℝ *⟪x,A (b i)⟫_ℝ =⟪x,A x⟫_ℝ := by
  calc
    _ = ⟪x,A (∑ i,(b.repr x) i • b i)⟫_ℝ := by
      simp only [map_sum,map_smul,inner_sum,real_inner_smul_right,OrthonormalBasis.repr_apply_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (b i) x]
    _ = _ := by rw [b.sum_repr]
lemma fourier_elliptic (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (u : 𝓢(E,ℂ)) (x : E) :
    𝓕 (elliptic b A u) x=(2*Real.pi*Complex.I)^2*Complex.ofReal ⟪x,A x⟫_ℝ *𝓕 u x := by
  simp only [elliptic,FourierTransform.fourier_sum,sum_apply,fourier_second]
  rw [← Finset.sum_mul,← Finset.mul_sum]
  simp_rw [← Complex.ofReal_mul]
  rw [← Complex.ofReal_sum,quadratic_sum]
end
section
open Set MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def normalized (K : 𝓢(E,ℂ)) (r : ℝ) (hr : r≠0) : 𝓢(E,ℂ) :=
  (r^Module.finrank ℝ E)⁻¹ • ScaledKernel.dilate K r⁻¹ (inv_ne_zero hr)
lemma fourier_normalized (K : 𝓢(E,ℂ)) {r : ℝ} (hr : 0<r) (x : E) :
    𝓕 (normalized K r hr.ne') x=𝓕 K (r • x) := by
  rw [normalized,fourier_smul,smul_apply,fourier_dilate K (inv_pos.mpr hr),inv_inv,
    inv_pow,inv_inv,smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hr.ne'),one_smul]
lemma normalized_conv (K u : 𝓢(E,ℂ)) {r : ℝ} (hr : 0<r) (x : E) :
    conv (normalized K r hr.ne') u x=ScaledKernel.applyKernel K r u x := by
  rw [conv,SchwartzMap.convolution_apply,convolution_def]
  simp only [ContinuousLinearMap.mul_apply',normalized,smul_apply,ScaledKernel.dilate_apply,smul_mul_assoc]
  rw [integral_smul]
  have hh := Measure.integral_comp_smul_of_nonneg (volume:Measure E)
    (fun t => K (r⁻¹ • t)*u (x-t)) r (hR:=hr.le)
  rw [← hh]
  simp only [inv_smul_smul₀ hr.ne',ScaledKernel.applyKernel]
public def annulus : 𝓢(E,ℂ) :=
  (AnnularSymbol.compact_cutoff.comp_left (by simp : Complex.ofReal (0:ℝ)=0)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp AnnularSymbol.contDiff_cutoff)
omit [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma annulus_apply (x : E) : annulus x=Complex.ofReal (AnnularSymbol.cutoff x) := rfl
omit [MeasurableSpace E] [BorelSpace E] in
lemma inverse_scaled (A : E →L[ℝ] E) (hA : ∀ x:E,x≠0 → 0<⟪x,A x⟫_ℝ) (v w x : E)
    {r : ℝ} (hr : r≠0) :
    AnnularSymbol.symbol A hA v w (r • x)*Complex.ofReal ⟪x,A x⟫_ℝ =
      Complex.ofReal (AnnularSymbol.cutoff (r • x)*⟪x,v⟫_ℝ *⟪x,w⟫_ℝ) := by
  by_cases hx : x=0
  · subst x; simp [AnnularSymbol.symbol,AnnularSymbol.multiplier]
  · change Complex.ofReal (AnnularSymbol.cutoff (r • x)*
      (⟪r • x,v⟫_ℝ *⟪r • x,w⟫_ℝ /⟪r • x,A (r • x)⟫_ℝ))*_= _
    rw [← Complex.ofReal_mul]
    congr 1
    simp only [map_smul,real_inner_smul_left,real_inner_smul_right]
    field_simp [(hA x hx).ne',hr]
variable {ι : Type*} [Fintype ι]
theorem annular_identity (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (hA : ∀ x:E,x≠0 → 0<⟪x,A x⟫_ℝ) (v w : E) (u : 𝓢(E,ℂ))
    {r : ℝ} (hr : 0<r) :
    conv (normalized (AnnularSymbol.kernel A hA v w) r hr.ne') (elliptic b A u)=
      𝓕⁻ (product (ScaledKernel.dilate annulus r hr.ne') (𝓕 (∂_{v} (∂_{w} u)))) := by
  have he : 𝓕 (conv (normalized (AnnularSymbol.kernel A hA v w) r hr.ne') (elliptic b A u))=
      product (ScaledKernel.dilate annulus r hr.ne') (𝓕 (∂_{v} (∂_{w} u))) := by
    ext x
    rw [fourier_conv,product_apply,fourier_normalized _ hr,AnnularSymbol.kernel,
      FourierTransform.fourier_fourierInv_eq,fourier_elliptic,product_apply,ScaledKernel.dilate_apply,
      annulus_apply,fourier_second]
    have hi := inverse_scaled A hA v w x hr.ne'
    simp only [Complex.ofReal_mul] at hi
    calc
      _ = (2*Real.pi*Complex.I)^2*(AnnularSymbol.symbol A hA v w (r • x)*
          Complex.ofReal ⟪x,A x⟫_ℝ)*𝓕 u x := by ring
      _ = _ := by rw [hi]; ring
  rw [← he,FourierTransform.fourierInv_fourier_eq]
end
open Set MeasureTheory FourierTransform Filter LineDeriv
open scoped SchwartzMap InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def lowBump : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
public def lowSymbol : 𝓢(E,ℂ) :=
  ((lowBump (E:=E)).hasCompactSupport.comp_left (by simp : Complex.ofReal (0:ℝ)=0)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (lowBump (E:=E)).contDiff)
omit [MeasurableSpace E] [BorelSpace E] in
@[simp] lemma lowSymbol_apply (x : E) : lowSymbol x=Complex.ofReal (lowBump (E:=E) x) := rfl
omit [MeasurableSpace E] [BorelSpace E] in
lemma lowSymbol_zero : (lowSymbol : 𝓢(E,ℂ)) 0=1 := by
  rw [lowSymbol_apply,(lowBump (E:=E)).one_of_mem_closedBall (by simp [lowBump])]
  rfl
omit [MeasurableSpace E] [BorelSpace E] in
lemma lowSymbol_bound (x : E) : ‖(lowSymbol : 𝓢(E,ℂ)) x‖≤1 := by
  rw [lowSymbol_apply,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((lowBump (E:=E)).nonneg)]
  exact (lowBump (E:=E)).le_one
omit [MeasurableSpace E] [BorelSpace E] in
lemma annulus_low (x : E) : (annulus : 𝓢(E,ℂ)) x=lowSymbol ((1/2:ℝ) • x)-lowSymbol x := by
  change Complex.ofReal (_-_)=Complex.ofReal _-Complex.ofReal _
  rw [Complex.ofReal_sub]
  rfl
public def lowFilter (u : 𝓢(E,ℂ)) (r : ℝ) (hr : r≠0) : 𝓢(E,ℂ) :=
  𝓕⁻ (product (ScaledKernel.dilate lowSymbol r hr) (𝓕 u))
lemma lowFilter_tendsto (u : 𝓢(E,ℂ)) {r : ℕ → ℝ} (hr : ∀ n,r n≠0)
    (hlim : Tendsto r atTop (𝓝 0)) (x : E) :
    Tendsto (fun n => lowFilter u (r n) (hr n) x) atTop (𝓝 (u x)) := by
  have hh := tendsto_integral_of_dominated_convergence (μ := (volume : Measure E))
    (F := fun (n:ℕ) (t:E) => Real.fourierChar ⟪t,x⟫_ℝ • ((lowSymbol : 𝓢(E,ℂ)) (r n • t)*𝓕 u t))
    (f := fun t:E => Real.fourierChar ⟪t,x⟫_ℝ • 𝓕 u t)
    (fun t:E => ‖𝓕 u t‖)
    (fun n => ((Real.continuous_fourierChar.comp (by fun_prop : Continuous (fun t:E => ⟪t,x⟫_ℝ))).smul
      (((lowSymbol : 𝓢(E,ℂ)).continuous.comp (continuous_const.smul continuous_id : Continuous (fun t:E => r n • t))).mul (𝓕 u).continuous)).aestronglyMeasurable)
    (𝓕 u).integrable.norm
    (fun n => Filter.Eventually.of_forall (fun t => by
      rw [Circle.norm_smul,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (lowSymbol_bound _)))
    (Filter.Eventually.of_forall (fun t:E => by
      have hrt : Tendsto (fun n => r n • t) atTop (𝓝 (0:E)) := by simpa using hlim.smul_const t
      have hchi := ((lowSymbol : 𝓢(E,ℂ)).continuous.tendsto 0).comp hrt
      rw [lowSymbol_zero] at hchi
      simpa only [one_mul,Function.comp_def] using (tendsto_const_nhds.smul (hchi.mul_const (𝓕 u t)))))
  have hu : (∫ t:E,Real.fourierChar ⟪t,x⟫_ℝ • 𝓕 u t)=u x := by
    rw [← Real.fourierInv_eq,← SchwartzMap.fourierInv_coe,FourierTransform.fourierInv_fourier_eq]
  rw [hu] at hh
  simpa only [lowFilter,SchwartzMap.fourierInv_coe,Real.fourierInv_eq,product_apply,
    ScaledKernel.dilate_apply] using hh
lemma inverse_sub (f g : 𝓢(E,ℂ)) : 𝓕⁻ (f-g)=𝓕⁻ f-𝓕⁻ g :=
  map_sub (fourierInvCLM ℂ (𝓢(E,ℂ))) f g
lemma piece_telescope (u : 𝓢(E,ℂ)) (n : ℕ) :
    𝓕⁻ (product (ScaledKernel.dilate annulus ((1/2:ℝ)^n) (pow_ne_zero _ (by norm_num))) (𝓕 u))=
      lowFilter u ((1/2:ℝ)^(n+1)) (pow_ne_zero _ (by norm_num))-
      lowFilter u ((1/2:ℝ)^n) (pow_ne_zero _ (by norm_num)) := by
  rw [lowFilter,lowFilter,← inverse_sub]
  congr 1
  ext x
  simp only [product_apply,ScaledKernel.dilate_apply,sub_apply,annulus_low,pow_succ]
  simp only [smul_smul]
  rw [mul_comm ((1/2:ℝ)^n) (1/2)]
  ring
end AnnularFourier
namespace VectorKernelHolder
open MeasureTheory Set Filter Metric
open scoped SchwartzMap NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma rpow_bound {a : ℝ} (ha : 0≤a) (ha1 : a≤1) (t : ℝ) (ht : 0≤t) :
    t^a≤1+t := by
  by_cases ht1 : t≤1
  · exact (Real.rpow_le_one ht ht1 ha).trans (le_add_of_nonneg_right ht)
  · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge ht1)) ha1
    rw [Real.rpow_one] at hh
    linarith
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
omit [CompleteSpace F] in
lemma integrable_moment (K : 𝓢(E,F)) {a : ℝ} (ha : 0<a) (ha1 : a≤1) :
    Integrable (fun t => ‖K t‖*‖t‖^a) volume := by
  have hi := K.integrable.norm.add (K.integrable_pow_mul volume 1)
  apply hi.mono' ((K.continuous.norm.mul (continuous_norm.rpow_const (fun _ => Or.inr ha.le))).aestronglyMeasurable)
  filter_upwards with t
  change ‖‖K t‖*‖t‖^a‖ ≤ ‖K t‖+‖t‖^1*‖K t‖
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  simpa only [pow_one,mul_add,mul_one,mul_comm,add_mul,one_mul] using
    mul_le_mul_of_nonneg_left (rpow_bound ha.le ha1 ‖t‖ (norm_nonneg _)) (norm_nonneg (K t))
omit [CompleteSpace F] in
theorem cancellation_bound (K : 𝓢(E,F)) (hK : ∫ t,K t=0)
    {a C r : ℝ} (ha : 0<a) (ha1 : a≤1) (_hC : 0≤C) (hr : 0<r)
    {f : E → ℂ} (hf : Continuous f)
    (hB : ∃ B,∀ x,‖f x‖≤B)
    (hhold : ∀ x y,dist (f x) (f y)≤C*dist x y^a) (x : E) :
    ‖∫ t,f (x-r • t) • K t‖≤C*r^a*(∫ t,‖K t‖*‖t‖^a) := by
  obtain ⟨B,hB⟩ := hB
  have hi : Integrable (fun t => f (x-r • t) • K t) volume := by
    apply (K.integrable.norm.mul_const B).mono' (((hf.comp (continuous_const.sub (continuous_const.smul continuous_id))).smul K.continuous).aestronglyMeasurable)
    filter_upwards with t
    change ‖f (x-r • t) • K t‖≤‖K t‖*B
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hic : Integrable (fun t => f x • K t) volume := K.integrable.smul _
  have he : (∫ t,f (x-r • t) • K t)=∫ t,(f (x-r • t)-f x) • K t := by
    simp_rw [sub_smul]
    rw [integral_sub hi hic,integral_smul,hK,smul_zero,sub_zero]
  rw [he]
  have hm := integrable_moment K ha ha1
  calc
    _ ≤ ∫ t,‖(f (x-r • t)-f x) • K t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t,C*r^a*(‖K t‖*‖t‖^a) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun t => norm_nonneg _)) (hm.const_mul _)
      filter_upwards with t
      rw [norm_smul]
      have hh := hhold (x-r • t) x
      simp only [dist_eq_norm] at hh
      rw [show x-r • t-x = -(r • t) by abel,norm_neg,norm_smul,
        Real.norm_eq_abs,abs_of_pos hr,Real.mul_rpow hr.le (norm_nonneg _)] at hh
      nlinarith [mul_le_mul_of_nonneg_left hh (norm_nonneg (K t))]
    _ = _ := integral_const_mul _ _
end VectorKernelHolder
namespace ScaleSeries
open Set Filter Metric
open scoped NNReal Topology
variable {E : Type*} {F : Type*} [PseudoMetricSpace E] [NormedAddCommGroup F] [CompleteSpace F]
lemma summable_bound {k C : ℝ} (hk0 : 0≤k) (hk : k<1) {f : ℕ → F}
    (hb : ∀ n,‖f n‖≤C*k^n) : Summable f := by
  have hs : Summable (fun n : ℕ => k^n) := summable_geometric_of_norm_lt_one
    (by simpa only [Real.norm_eq_abs,abs_of_nonneg hk0] using hk)
  exact Summable.of_norm_bounded (hs.mul_left C) hb
omit [CompleteSpace F] in
lemma tail_bound {k C : ℝ} (hk0 : 0≤k) (hk : k<1) {f : ℕ → F}
    (hb : ∀ n,‖f n‖≤C*k^n) (N : ℕ) : ‖∑' n,f (n+N)‖≤C*k^N/(1-k) := by
  have hgeo : Summable (fun n : ℕ => k^n) := summable_geometric_of_norm_lt_one
    (by simpa only [Real.norm_eq_abs,abs_of_nonneg hk0] using hk)
  have hg : Summable (fun n => C*k^(n+N)) := by
    simpa only [pow_add,mul_left_comm,mul_assoc,mul_comm] using hgeo.mul_left (C*k^N)
  have hnorm : Summable (fun n => ‖f (n+N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb (n+N)) hg
  calc
    _ ≤ ∑' n, ‖f (n+N)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, C*k^(n+N) := Summable.tsum_le_tsum (fun n => hb (n+N)) hnorm hg
    _ = C*k^N/(1-k) := by
      simp_rw [pow_add,mul_comm (k^_) (k^N),← mul_assoc]
      rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs,abs_of_nonneg hk0] using hk)]
      ring
omit [CompleteSpace F] in
lemma finite_bound {r k C : ℝ} (hr : 0<r) (hrk : r<k) (hC : 0≤C)
    {f : ℕ → E → F}
    (hl : ∀ n x y,dist (f n x) (f n y)≤C*(k/r)^n*dist x y)
    (N : ℕ) (x y : E) (hxy : dist x y≤r^N) :
    dist (∑ n∈Finset.range N,f n x) (∑ n∈Finset.range N,f n y)≤C/(k/r-1)*k^N := by
  have hq : 1<k/r := (one_lt_div hr).mpr hrk
  calc
    _ ≤ ∑ n∈Finset.range N,dist (f n x) (f n y) := dist_sum_sum_le_of_le _ (fun n _ => le_rfl)
    _ ≤ ∑ n∈Finset.range N,C*(k/r)^n*r^N := Finset.sum_le_sum (fun n _ =>
      (hl n x y).trans (mul_le_mul_of_nonneg_left hxy (by positivity)))
    _ = C*r^N*((k/r)^N-1)/(k/r-1) := by
      rw [← Finset.sum_mul,← Finset.mul_sum,geom_sum_eq hq.ne']
      ring
    _ ≤ C*r^N*(k/r)^N/(k/r-1) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)) (by linarith)
    _ = C/(k/r-1)*k^N := by rw [div_pow]; field_simp
theorem modulus_sum {r k C : ℝ} (hr : 0<r) (hrk : r<k) (hk : k<1) (hC : 0≤C)
    {f : ℕ → E → F}
    (hb : ∀ n x,‖f n x‖≤C*k^n)
    (hl : ∀ n x y,dist (f n x) (f n y)≤C*(k/r)^n*dist x y) :
    (∀ x,Summable (fun n => f n x)) ∧
    ∀ N x y,dist x y≤r^N →
      dist (∑' n,f n x) (∑' n,f n y)≤
        (C/(k/r-1)+2*C/(1-k))*k^N := by
  have hk0 : 0<k := hr.trans hrk
  have hsum (x : E) : Summable (fun n => f n x) := summable_bound hk0.le hk (hb · x)
  refine ⟨hsum,?_⟩
  intro N x y hxy
  have hfin := finite_bound hr hrk hC hl N x y hxy
  have htail (z : E) := tail_bound hk0.le hk (hb · z) N
  rw [← (hsum x).sum_add_tsum_nat_add N,← (hsum y).sum_add_tsum_nat_add N]
  calc
    _ ≤ dist (∑ n∈Finset.range N,f n x) (∑ n∈Finset.range N,f n y)+
        dist (∑' n,f (n+N) x) (∑' n,f (n+N) y) := dist_add_add_le _ _ _ _
    _ ≤ C/(k/r-1)*k^N+(C*k^N/(1-k)+C*k^N/(1-k)) :=
      add_le_add hfin ((dist_le_norm_add_norm _ _).trans (add_le_add (htail x) (htail y)))
    _ = _ := by ring
end ScaleSeries
namespace KernelSeries
open Set MeasureTheory Metric Filter
open scoped SchwartzMap Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma apply_bound (K : 𝓢(E,ℂ)) (hK : ∫ t,K t=0)
    {a C r : ℝ} (ha : 0<a) (ha1 : a≤1) (hC : 0≤C) (hr : 0<r)
    {f : E → ℂ} (hf : Continuous f) (hB : ∃ B,∀ x,‖f x‖≤B)
    (hhold : ∀ x y,dist (f x) (f y)≤C*dist x y^a) (x : E) :
    ‖ScaledKernel.applyKernel K r f x‖≤C*r^a*(∫ t,‖K t‖*‖t‖^a) := by
  have hh := VectorKernelHolder.cancellation_bound K hK ha ha1 hC hr hf hB hhold x
  simpa only [ScaledKernel.applyKernel,smul_eq_mul,mul_comm] using hh
lemma derivative_bound (K : 𝓢(E,ℂ))
    {a C r : ℝ} (ha : 0<a) (ha1 : a≤1) (hC : 0≤C) (hr : 0<r)
    {f : E → ℂ} (hf : Continuous f) (hfi : Integrable f volume)
    (hB : ∃ B,∀ x,‖f x‖≤B)
    (hhold : ∀ x y,dist (f x) (f y)≤C*dist x y^a) (x : E) :
    ‖fderiv ℝ (ScaledKernel.applyKernel K r f) x‖≤
      (C*r^a/r)*(∫ t,‖fderiv ℝ K t‖*‖t‖^a) := by
  rw [(ScaledKernel.derivative K hr hfi x).fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  have hh := VectorKernelHolder.cancellation_bound (SchwartzMap.fderivCLM ℝ E ℂ K)
    (SchwartzKernel.integral_derivative K) ha ha1 hC hr hf hB hhold x
  calc
    _ ≤ r⁻¹*(C*r^a*(∫ t,‖fderiv ℝ K t‖*‖t‖^a)) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hr.le)
    _ = _ := by ring
lemma lipschitz_bound (K : 𝓢(E,ℂ))
    {a C r : ℝ} (ha : 0<a) (ha1 : a≤1) (hC : 0≤C) (hr : 0<r)
    {f : E → ℂ} (hf : Continuous f) (hfi : Integrable f volume)
    (hB : ∃ B,∀ x,‖f x‖≤B)
    (hhold : ∀ x y,dist (f x) (f y)≤C*dist x y^a) (x y : E) :
    dist (ScaledKernel.applyKernel K r f x) (ScaledKernel.applyKernel K r f y)≤
      ((C*r^a/r)*(∫ t,‖fderiv ℝ K t‖*‖t‖^a))*dist x y := by
  simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z∈(univ : Set E)) => (ScaledKernel.derivative K hr hfi z).differentiableAt)
    (fun z _ => derivative_bound K ha ha1 hC hr hf hfi hB hhold z)
    convex_univ (mem_univ y) (mem_univ x)
theorem holder_sum (K : 𝓢(E,ℂ)) (hK : ∫ t,K t=0)
    {a q : ℝ} (ha : 0<a) (ha1 : a<1) (hq : 0<q) (hq1 : q<1) :
    ∃ T : ℝ,0≤T ∧ ∀ C : ℝ,0≤C → ∀ f : E → ℂ,Continuous f → Integrable f volume →
      (∃ B,∀ x,‖f x‖≤B) → (∀ x y,dist (f x) (f y)≤C*dist x y^a) →
      (∀ x,Summable (fun n : ℕ => ScaledKernel.applyKernel K (q^n) f x)) ∧
      ∀ x y,dist x y≤1 →
        dist (∑' n : ℕ,ScaledKernel.applyKernel K (q^n) f x)
          (∑' n : ℕ,ScaledKernel.applyKernel K (q^n) f y)≤(T*C)*dist x y^a := by
  let k := q^a
  have hk0 : 0<k := Real.rpow_pos_of_pos hq a
  have hqk : q<k := by
    rw [← Real.rpow_one q]
    exact Real.rpow_lt_rpow_of_exponent_gt hq hq1 ha1
  have hk1 : k<1 := Real.rpow_lt_one hq.le hq1 ha
  let J0 := ∫ t,‖K t‖*‖t‖^a
  let J1 := ∫ t,‖fderiv ℝ K t‖*‖t‖^a
  have hJ0 : 0≤J0 := integral_nonneg (fun _ => by positivity)
  have hJ1 : 0≤J1 := integral_nonneg (fun _ => by positivity)
  let J := max J0 J1
  have hJ : 0≤J := hJ0.trans (le_max_left _ _)
  let T := (J/(k/q-1)+2*J/(1-k))/k
  have hkq : 1<k/q := (one_lt_div hq).mpr hqk
  have hT : 0≤T := by dsimp only [T]; positivity
  refine ⟨T,hT,?_⟩
  intro C hC f hf hfi hB hhold
  have hb (n : ℕ) (x : E) : ‖ScaledKernel.applyKernel K (q^n) f x‖≤(C*J)*k^n := by
    have hh := apply_bound K hK ha ha1.le hC (pow_pos hq n) hf hB hhold x
    rw [ GridHolder.pow_rpow hq.le (show q^a=k from rfl)] at hh
    change _≤C*k^n*J0 at hh
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left (le_max_left J0 J1) (mul_nonneg hC (pow_nonneg hk0.le n))])
  have hl (n : ℕ) (x y : E) : dist (ScaledKernel.applyKernel K (q^n) f x) (ScaledKernel.applyKernel K (q^n) f y)≤
      (C*J)*(k/q)^n*dist x y := by
    have hh := lipschitz_bound K ha ha1.le hC (pow_pos hq n) hf hfi hB hhold x y
    rw [GridHolder.pow_rpow hq.le (show q^a=k from rfl)] at hh
    apply hh.trans
    change (C*k^n/q^n*J1)*_≤_
    rw [div_pow]
    have hj := mul_le_mul_of_nonneg_left (le_max_right J0 J1) (show 0≤C*k^n/q^n by positivity)
    calc
      _ ≤ (C*k^n/q^n*J)*dist x y := mul_le_mul_of_nonneg_right hj dist_nonneg
      _ = _ := by ring
  obtain ⟨hSum,hMod⟩ := ScaleSeries.modulus_sum hq hqk hk1 (mul_nonneg hC hJ) hb hl
  refine ⟨hSum,?_⟩
  have hh := GridHolder.of_grid hq (hqk.trans hk1) hk0 ha (show q^a=k from rfl)
    (show 0≤C*J/(k/q-1)+2*(C*J)/(1-k) by positivity) zero_lt_one (by simpa only [one_mul] using hMod)
  intro x y hxy
  convert hh x y hxy using 1
  dsimp only [T]
  simp only [div_one]
  ring
end KernelSeries
namespace AnnularFourier
open Set MeasureTheory FourierTransform Filter LineDeriv Metric
open scoped SchwartzMap InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def lowKernel : 𝓢(E,ℂ) := 𝓕⁻ (lowSymbol : 𝓢(E,ℂ))
variable {ι : Type*} [Fintype ι]
lemma decompose (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (hA : ∀ x:E,x≠0 → 0<⟪x,A x⟫_ℝ) (v w : E) (u : 𝓢(E,ℂ)) (x : E)
    (hSum : Summable (fun n : ℕ => ScaledKernel.applyKernel (AnnularSymbol.kernel A hA v w)
      ((1/2:ℝ)^n) (elliptic b A u) x)) :
    (∂_{v} (∂_{w} u)) x=lowFilter (∂_{v} (∂_{w} u)) 1 one_ne_zero x+
      ∑' n : ℕ,ScaledKernel.applyKernel (AnnularSymbol.kernel A hA v w) ((1/2:ℝ)^n) (elliptic b A u) x := by
  let H := ∂_{v} (∂_{w} u)
  let K := AnnularSymbol.kernel A hA v w
  let F := fun n : ℕ => lowFilter H ((1/2:ℝ)^n) (pow_ne_zero _ (by norm_num)) x
  have hn (n : ℕ) : ScaledKernel.applyKernel K ((1/2:ℝ)^n) (elliptic b A u) x=F (n+1)-F n := by
    rw [← normalized_conv _ _ (pow_pos (by norm_num : (0:ℝ)<1/2) _),annular_identity (hr := pow_pos (by norm_num : (0:ℝ)<1/2) n), piece_telescope]
    rfl
  have htel (N : ℕ) : (∑ n∈Finset.range N,ScaledKernel.applyKernel K ((1/2:ℝ)^n) (elliptic b A u) x)=F N-F 0 := by
    simp_rw [hn]
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ,ih]; abel
  have hlim : Tendsto F atTop (𝓝 (H x)) := lowFilter_tendsto H _
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)) x
  change Summable (fun n:ℕ => ScaledKernel.applyKernel K ((1/2:ℝ)^n) (elliptic b A u) x) at hSum
  have he := tendsto_nhds_unique hSum.hasSum.tendsto_sum_nat
    (by simpa only [htel] using hlim.sub_const (F 0))
  change _=H x-F 0 at he
  change H x=F 0+_
  rw [he]
  abel
omit [Fintype ι] in
lemma lowFilter_eq_kernel (u : 𝓢(E,ℂ)) (x : E) :
    lowFilter u 1 one_ne_zero x=ScaledKernel.applyKernel (lowKernel : 𝓢(E,ℂ)) 1 u x := by
  rw [← normalized_conv _ _ zero_lt_one]
  have he : 𝓕 (conv (normalized (lowKernel : 𝓢(E,ℂ)) 1 one_ne_zero) u)=
      product (ScaledKernel.dilate lowSymbol 1 one_ne_zero) (𝓕 u) := by
    ext y
    rw [fourier_conv,product_apply,fourier_normalized _ zero_lt_one,
      lowKernel,fourier_fourierInv_eq,product_apply,ScaledKernel.dilate_apply]
  have hh := congrArg (fun f : 𝓢(E,ℂ) => 𝓕⁻ f) he
  rw [fourierInv_fourier_eq] at hh
  exact congrArg (fun f : 𝓢(E,ℂ) => f x) hh.symm
omit [Fintype ι] in
lemma lowFilter_lipschitz (u : 𝓢(E,ℂ)) {B : ℝ} (hB : ∀ x,‖u x‖≤B) (x y : E) :
    dist (lowFilter u 1 one_ne_zero x) (lowFilter u 1 one_ne_zero y)≤
      (B*∫ t,‖fderiv ℝ (lowKernel : 𝓢(E,ℂ)) t‖)*dist x y := by
  let K : 𝓢(E,ℂ) := lowKernel
  have hfun : (fun x => lowFilter u 1 one_ne_zero x)=ScaledKernel.applyKernel K 1 u :=
    funext (lowFilter_eq_kernel u)
  have hd (z : E) := ScaledKernel.derivative K zero_lt_one u.integrable z
  have hb (z : E) : ‖fderiv ℝ (ScaledKernel.applyKernel K 1 u) z‖≤B*∫ t,‖fderiv ℝ K t‖ := by
    rw [(hd z).fderiv]
    simp only [inv_one,one_smul]
    calc
      _ ≤ ∫ t,‖u (z-t) • fderiv ℝ K t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t,B*‖fderiv ℝ K t‖ := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
          ((SchwartzMap.fderivCLM ℝ E ℂ K).integrable.norm.const_mul B)
        filter_upwards with t
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  rw [show lowFilter u 1 one_ne_zero x=ScaledKernel.applyKernel K 1 u x from congrFun hfun x,
    show lowFilter u 1 one_ne_zero y=ScaledKernel.applyKernel K 1 u y from congrFun hfun y]
  simpa only [dist_eq_norm] using Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z∈(univ : Set E)) => (hd z).differentiableAt) (fun z _ => hb z)
    convex_univ (mem_univ y) (mem_univ x)
theorem schwartz_schauder (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (hA : ∀ x:E,x≠0 → 0<⟪x,A x⟫_ℝ) (v w : E) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    ∃ T : ℝ,0≤T ∧ ∀ (u : 𝓢(E,ℂ)) (C B : ℝ),0≤C → 0≤B →
      (∀ x,‖(∂_{v} (∂_{w} u)) x‖≤B) →
      (∀ x y,dist (elliptic b A u x) (elliptic b A u y)≤C*dist x y^a) →
      ∀ x y,dist x y≤1 → dist ((∂_{v} (∂_{w} u)) x) ((∂_{v} (∂_{w} u)) y)≤
        T*(B+C)*dist x y^a := by
  let K := AnnularSymbol.kernel A hA v w
  have hK : ∫ t,K t=0 := by
    dsimp only [K,AnnularSymbol.kernel]
    rw [SchwartzKernel.integral_fourierInv,AnnularSymbol.symbol_zero]
  obtain ⟨T,hT,hSeries⟩ := KernelSeries.holder_sum K hK ha ha1
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  let J := ∫ t,‖fderiv ℝ (lowKernel : 𝓢(E,ℂ)) t‖
  have hJ : 0≤J := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨max J T,le_max_of_le_left hJ,?_⟩
  intro u C B hC hB hUb hHold x y hxy
  obtain ⟨hSum,hHolder⟩ := hSeries C hC (elliptic b A u) (elliptic b A u).continuous
    (elliptic b A u).integrable ⟨SchwartzMap.seminorm ℝ 0 0 (elliptic b A u),
      (elliptic b A u).norm_le_seminorm ℝ⟩ hHold
  rw [decompose b A hA v w u x (hSum x),decompose b A hA v w u y (hSum y)]
  apply (dist_add_add_le _ _ _ _).trans
  have hLow := lowFilter_lipschitz (∂_{v} (∂_{w} u)) hUb x y
  have hHigh := hHolder x y hxy
  have hd : dist x y≤dist x y^a := by
    by_cases h0 : dist x y=0
    · rw [h0,Real.zero_rpow (ne_of_gt ha)]
    · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne dist_nonneg (Ne.symm h0)) hxy ha1.le
  have hb := mul_le_mul_of_nonneg_left hd (mul_nonneg hB hJ)
  have hj := mul_le_mul_of_nonneg_left (le_max_left J T) hB
  have ht := mul_le_mul_of_nonneg_left (le_max_right J T) hC
  change _≤B*J*dist x y at hLow
  apply (add_le_add (hLow.trans hb) hHigh).trans
  nlinarith [mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg (dist_nonneg : 0≤dist x y) a),
    mul_le_mul_of_nonneg_right ht (Real.rpow_nonneg (dist_nonneg : 0≤dist x y) a)]
end AnnularFourier
namespace KernelCommutator
open Set MeasureTheory Metric Filter
open scoped SchwartzMap Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma integrable_mul (K : 𝓢(E,ℂ)) {f : E → ℂ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ x,‖f x‖≤B) (r : ℝ) (x : E) :
    Integrable (fun t => K t*f (x-r • t)) volume := by
  apply (K.integrable.norm.mul_const B).mono'
    ((K.continuous.mul (hf.comp (continuous_const.sub (continuous_const.smul continuous_id)))).aestronglyMeasurable)
  filter_upwards with t
  change ‖K t*f (x-r • t)‖≤‖K t‖*B
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
lemma apply_bound (K : 𝓢(E,ℂ)) {f : E → ℂ} {B : ℝ}
    (hB : ∀ x,‖f x‖≤B) (r : ℝ) (x : E) :
    ‖ScaledKernel.applyKernel K r f x‖≤B*∫ t,‖K t‖ := by
  apply (norm_integral_le_integral_norm _).trans
  calc
    (∫ t,‖K t*f (x-r • t)‖)≤∫ t,B*‖K t‖ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        (K.integrable.norm.const_mul B)
      filter_upwards with t
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := integral_const_mul _ _
public def anchored (K : 𝓢(E,ℂ)) (r : ℝ) (a f : E → ℂ) (x z : E) : ℂ :=
  ScaledKernel.applyKernel K r (fun t => (a t-a x)*f t) z
public def commutator (K : 𝓢(E,ℂ)) (r : ℝ) (a f : E → ℂ) (x : E) : ℂ :=
  anchored K r a f x x
lemma commutator_bound (K : 𝓢(E,ℂ)) {a f : E → ℂ}
    {s C B r : ℝ} (hs : 0<s) (hs1 : s≤1) (hC : 0≤C) (_hB0 : 0≤B) (hr : 0<r)
    (hB : ∀ x,‖f x‖≤B)
    (hhold : ∀ x y,dist (a x) (a y)≤C*dist x y^s) (x : E) :
    ‖commutator K r a f x‖≤(C*B)*r^s*(∫ t,‖K t‖*‖t‖^s) := by
  apply (norm_integral_le_integral_norm _).trans
  calc
    (∫ t,‖K t*((a (x-r • t)-a x)*f (x-r • t))‖)≤
        ∫ t,(C*B)*r^s*(‖K t‖*‖t‖^s) := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        ((VectorKernelHolder.integrable_moment K hs hs1).const_mul _)
      filter_upwards with t
      simp only [norm_mul]
      have hh := hhold (x-r • t) x
      simp only [dist_eq_norm] at hh
      rw [show x-r • t-x= -(r • t) by abel,norm_neg,norm_smul,
        Real.norm_eq_abs,abs_of_pos hr,Real.mul_rpow hr.le (norm_nonneg _)] at hh
      calc
        _ ≤ ‖K t‖*((C*(r^s*‖t‖^s))*B) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hh (hB _) (norm_nonneg _)
            (mul_nonneg hC (by positivity))) (norm_nonneg _)
        _ = _ := by ring
    _ = _ := integral_const_mul _ _
lemma integrable_weighted_derivative (K : 𝓢(E,ℂ)) :
    Integrable (fun t => (1+‖t‖)*‖fderiv ℝ K t‖) volume := by
  have hi : Integrable (fun t:E => ‖fderiv ℝ K t‖) volume :=
    (SchwartzMap.fderivCLM ℝ E ℂ K).integrable.norm
  have hi2 : Integrable (fun t:E => ‖t‖*‖fderiv ℝ K t‖) volume := by
    simpa only [pow_one,SchwartzMap.fderivCLM_apply] using (SchwartzMap.fderivCLM ℝ E ℂ K).integrable_pow_mul volume 1
  apply (hi.add hi2).congr
  filter_upwards with t
  change ‖fderiv ℝ K t‖+‖t‖*‖fderiv ℝ K t‖=(1+‖t‖)*‖fderiv ℝ K t‖
  ring
lemma anchored_derivative_bound (K : 𝓢(E,ℂ)) {a f : E → ℂ}
    (hfi : Integrable f volume) (hafi : Integrable (fun t => a t*f t) volume)
    {s C B r : ℝ} (hs : 0<s) (hs1 : s≤1) (hC : 0≤C) (_hB0 : 0≤B) (hr : 0<r)
    (hB : ∀ x,‖f x‖≤B)
    (hhold : ∀ x y,dist (a x) (a y)≤C*dist x y^s) (x z : E) (hz : dist z x≤r) :
    ‖fderiv ℝ (anchored K r a f x) z‖≤
      (C*B)*r^s/r*(∫ t,(1+‖t‖)*‖fderiv ℝ K t‖) := by
  have hi : Integrable (fun t => (a t-a x)*f t) volume := by
    apply (hafi.sub (hfi.const_mul (a x))).congr
    filter_upwards with t
    change a t*f t-a x*f t=(a t-a x)*f t
    ring
  unfold anchored
  rw [(ScaledKernel.derivative K hr hi z).fderiv,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  have hanchor (t : E) : ‖a (z-r • t)-a x‖≤C*r^s*(1+‖t‖) := by
    have hh := hhold (z-r • t) x
    rw [dist_eq_norm (a (z-r • t)) (a x)] at hh
    have hd : dist (z-r • t) x≤r*(1+‖t‖) := by
      have ht := dist_triangle (z-r • t) z x
      rw [dist_eq_norm (z-r • t) z,show z-r • t-z= -(r • t) by abel,
        norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at ht
      nlinarith
    have hp := Real.rpow_le_rpow dist_nonneg hd hs.le
    rw [Real.mul_rpow hr.le (by positivity : 0≤1+‖t‖)] at hp
    have hp1 : (1+‖t‖)^s≤1+‖t‖ := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (by linarith [norm_nonneg t] : 1≤1+‖t‖) hs1
    calc
      _ ≤ C*dist (z-r • t) x^s := hh
      _ ≤ C*(r^s*(1+‖t‖)^s) := mul_le_mul_of_nonneg_left hp hC
      _ ≤ C*(r^s*(1+‖t‖)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hp1 (Real.rpow_nonneg hr.le s)) hC
      _ = _ := by ring
  have hb : ‖∫ t,((a (z-r • t)-a x)*f (z-r • t)) • fderiv ℝ K t‖≤
      (C*B)*r^s*(∫ t,(1+‖t‖)*‖fderiv ℝ K t‖) := by
    apply (norm_integral_le_integral_norm _).trans
    calc
      (∫ t,‖((a (z-r • t)-a x)*f (z-r • t)) • fderiv ℝ K t‖)≤
          ∫ t,(C*B)*r^s*((1+‖t‖)*‖fderiv ℝ K t‖) := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
          ((integrable_weighted_derivative K).const_mul _)
        filter_upwards with t
        rw [norm_smul,norm_mul]
        calc
          _ ≤ (C*r^s*(1+‖t‖)*B)*‖fderiv ℝ K t‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul (hanchor t) (hB _) (norm_nonneg _)
              (by positivity)) (norm_nonneg _)
          _ = _ := by ring
      _ = _ := integral_const_mul _ _
  calc
    _ ≤ r⁻¹*((C*B)*r^s*(∫ t,(1+‖t‖)*‖fderiv ℝ K t‖)) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hr.le)
    _ = _ := by ring
end KernelCommutator
namespace ScaledKernel
open Set MeasureTheory Metric Filter
open scoped SchwartzMap Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma holder_apply (K : 𝓢(E,ℂ)) {f : E → ℂ} (hf : Continuous f)
    {a C B r : ℝ} (hB : ∀ x,‖f x‖≤B)
    (hhold : ∀ x y,dist (f x) (f y)≤C*dist x y^a) (x y : E) :
    dist (applyKernel K r f x) (applyKernel K r f y)≤
      (C*∫ t,‖K t‖)*dist x y^a := by
  rw [dist_eq_norm,applyKernel,applyKernel,← integral_sub
    (KernelCommutator.integrable_mul K hf hB r x) (KernelCommutator.integrable_mul K hf hB r y)]
  apply (norm_integral_le_integral_norm _).trans
  calc
    (∫ t,‖K t*f (x-r • t)-K t*f (y-r • t)‖)≤∫ t,(C*dist x y^a)*‖K t‖ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        (K.integrable.norm.const_mul _)
      filter_upwards with t
      rw [← mul_sub,norm_mul]
      have hh := hhold (x-r • t) (y-r • t)
      rw [dist_sub_right,dist_eq_norm (f _) (f _)] at hh
      exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = _ := by rw [integral_const_mul]; ring
lemma apply_tendsto (K : 𝓢(E,ℂ)) (hK : ∫ t,K t=1) {f : E → ℂ} (hf : Continuous f)
    {B : ℝ} (hB : ∀ x,‖f x‖≤B) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (x : E) :
    Tendsto (fun n => applyKernel K (r n) f x) atTop (𝓝 (f x)) := by
  have hh := tendsto_integral_of_dominated_convergence (μ := (volume : Measure E))
    (F := fun (n:ℕ) (t:E) => K t*f (x-r n • t)) (f := fun t:E => K t*f x)
    (fun t:E => ‖K t‖*B)
    (fun n => (KernelCommutator.integrable_mul K hf hB (r n) x).aestronglyMeasurable)
    (K.integrable.norm.mul_const B)
    (fun n => Filter.Eventually.of_forall (fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)))
    (Filter.Eventually.of_forall (fun t:E => by
      have ht : Tendsto (fun n => x-r n • t) atTop (𝓝 x) := by
        simpa only [zero_smul,sub_zero] using tendsto_const_nhds.sub (hr.smul_const t)
      exact tendsto_const_nhds.mul ((hf.tendsto x).comp ht)))
  rw [integral_mul_const,hK,one_mul] at hh
  exact hh
end ScaledKernel
namespace CompactMollification
section
open Set MeasureTheory Metric Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace Convolution ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
public def dd (u : E → ℂ) (v w x : E) : ℂ := fderiv ℝ (fun z => fderiv ℝ u z w) x v
lemma conv_eq (K : 𝓢(E,ℂ)) {r : ℝ} (hr : 0<r) (u : E → ℂ) :
    (AnnularFourier.normalized K r hr.ne' ⋆[ContinuousLinearMap.mul ℝ ℂ] u)=
      ScaledKernel.applyKernel K r u := by
  ext x
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply',AnnularFourier.normalized,smul_apply,
    ScaledKernel.dilate_apply,smul_mul_assoc]
  rw [integral_smul]
  have hh := Measure.integral_comp_smul_of_nonneg (volume:Measure E)
    (fun t => K (r⁻¹ • t)*u (x-t)) r (hR:=hr.le)
  rw [← hh]
  simp only [inv_smul_smul₀ hr.ne',ScaledKernel.applyKernel]
omit [MeasurableSpace E] [BorelSpace E] in
lemma normalized_compact (K : 𝓢(E,ℂ)) (hK : HasCompactSupport (K : E → ℂ))
    {r : ℝ} (hr : r≠0) : HasCompactSupport (AnnularFourier.normalized K r hr : E → ℂ) :=
  (hK.comp_smul (inv_ne_zero hr)).smul_left
lemma apply_compact (K : 𝓢(E,ℂ)) (hK : HasCompactSupport (K : E → ℂ))
    {r : ℝ} (hr : 0<r) {u : E → ℂ} (hu : HasCompactSupport u) :
    HasCompactSupport (ScaledKernel.applyKernel K r u) := by
  rw [← conv_eq K hr u]
  exact (normalized_compact K hK hr.ne').convolution _ hu
lemma apply_smooth (K : 𝓢(E,ℂ)) (hK : HasCompactSupport (K : E → ℂ))
    {r : ℝ} (hr : 0<r) {u : E → ℂ} (hu : Continuous u) :
    ContDiff ℝ ∞ (ScaledKernel.applyKernel K r u) := by
  rw [← conv_eq K hr u]
  exact (normalized_compact K hK hr.ne').contDiff_convolution_left _
    ((AnnularFourier.normalized K r hr.ne').smooth ⊤) hu.locallyIntegrable
lemma apply_derivative (K : 𝓢(E,ℂ)) {r : ℝ} (hr : 0<r)
    {u : E → ℂ} (hc : HasCompactSupport u) (hu : ContDiff ℝ 1 u) (v x : E) :
    fderiv ℝ (ScaledKernel.applyKernel K r u) x v=
      ScaledKernel.applyKernel K r (fun z => fderiv ℝ u z v) x := by
  rw [← conv_eq K hr u]
  rw [(hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    (AnnularFourier.normalized K r hr.ne').integrable.locallyIntegrable hu x).fderiv]
  rw [convolution_precompR_apply _ (AnnularFourier.normalized K r hr.ne').integrable.locallyIntegrable
    (hc.fderiv ℝ) (hu.continuous_fderiv one_ne_zero),conv_eq K hr]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma derivative_compact {u : E → ℂ} (hc : HasCompactSupport u) (v : E) :
    HasCompactSupport (fun z => fderiv ℝ u z v) :=
  (hc.fderiv ℝ).comp_left (g := fun T : E →L[ℝ] ℂ => T v) (by simp)
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma derivative_C1 {u : E → ℂ} (hu : ContDiff ℝ 2 u) (v : E) :
    ContDiff ℝ 1 (fun z => fderiv ℝ u z v) :=
  (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
lemma apply_second (K : 𝓢(E,ℂ)) {r : ℝ} (hr : 0<r)
    {u : E → ℂ} (hc : HasCompactSupport u) (hu : ContDiff ℝ 2 u) (v w x : E) :
    dd (ScaledKernel.applyKernel K r u) v w x=ScaledKernel.applyKernel K r (dd u v w) x := by
  unfold dd
  rw [show (fun z => fderiv ℝ (ScaledKernel.applyKernel K r u) z w)=
    ScaledKernel.applyKernel K r (fun z => fderiv ℝ u z w) from
      funext (apply_derivative K hr hc (hu.of_le (by norm_num)) w)]
  exact apply_derivative K hr (derivative_compact hc w) (derivative_C1 hu w) v x
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma dd_continuous {u : E → ℂ} (hu : ContDiff ℝ 2 u) (v w : E) :
    Continuous (dd u v w) :=
  ((derivative_C1 hu w).continuous_fderiv one_ne_zero).clm_apply continuous_const
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma dd_compact {u : E → ℂ} (hc : HasCompactSupport u) (v w : E) :
    HasCompactSupport (dd u v w) := derivative_compact (derivative_compact hc w) v
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma dd_schwartz (u : 𝓢(E,ℂ)) (v w x : E) :
    (∂_{v} (∂_{w} u)) x=dd u v w x := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [show ((∂_{w} u : 𝓢(E,ℂ)) : E → ℂ)=(fun z => fderiv ℝ u z w) from
    funext (fun z => SchwartzMap.lineDerivOp_apply_eq_fderiv w u z)]
  rfl
public def mollifier : 𝓢(E,ℂ) :=
  (((AnnularFourier.lowBump (E:=E)).hasCompactSupport_normed (μ:=volume)).comp_left
    (by simp : Complex.ofReal (0:ℝ)=0)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (AnnularFourier.lowBump (E:=E)).contDiff_normed)
lemma mollifier_compact : HasCompactSupport (mollifier : E → ℂ) :=
  ((AnnularFourier.lowBump (E:=E)).hasCompactSupport_normed (μ:=volume)).comp_left
    (by simp : Complex.ofReal (0:ℝ)=0)
lemma mollifier_integral : ∫ t:E,mollifier t=1 := by
  have hh := Complex.ofRealCLM.integral_comp_comm ((AnnularFourier.lowBump (E:=E)).integrable_normed (μ:=volume))
  rw [(AnnularFourier.lowBump (E:=E)).integral_normed] at hh
  exact hh
lemma mollifier_norm : ∫ t:E,‖mollifier t‖=1 := by
  change (∫ t:E,‖Complex.ofReal ((AnnularFourier.lowBump (E:=E)).normed volume t)‖)=1
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    ((AnnularFourier.lowBump (E:=E)).nonneg_normed (μ:=volume) _)]
  exact (AnnularFourier.lowBump (E:=E)).integral_normed
end
open Set MeasureTheory Metric Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace Convolution ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]
public def elliptic (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (u : E → ℂ) (x : E) : ℂ :=
  ∑ i,dd u (b i) (A (b i)) x
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma bounded_compact {f : E → ℂ} (hc : HasCompactSupport f) (hf : Continuous f) :
    ∃ B : ℝ,∀ x,‖f x‖≤B := by
  obtain ⟨B,hB⟩ := hf.norm.bddAbove_range_of_hasCompactSupport
    (hc.comp_left (g := fun z : ℂ => ‖z‖) (norm_zero))
  exact ⟨B,fun x => hB (mem_range_self x)⟩
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma elliptic_continuous (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    {u : E → ℂ} (hu : ContDiff ℝ 2 u) : Continuous (elliptic b A u) :=
  continuous_finsetSum _ (fun i _ => dd_continuous hu (b i) (A (b i)))
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma elliptic_compact (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    {u : E → ℂ} (hc : HasCompactSupport u) : HasCompactSupport (elliptic b A u) :=
  by
    change HasCompactSupport (fun x => ∑ i,dd u (b i) (A (b i)) x)
    have ht := HasCompactSupport.finset_sum
      (s := Finset.univ) (f := fun i => dd u (b i) (A (b i)))
      (fun i _ => dd_compact hc (b i) (A (b i)))
    have heq : (∑ i, dd u (b i) (A (b i))) = (fun x => ∑ i, dd u (b i) (A (b i)) x) := by
      ext x
      simp only [Finset.sum_apply]
    rw [heq] at ht
    exact ht
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma elliptic_schwartz (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (u : 𝓢(E,ℂ)) (x : E) :
    AnnularFourier.elliptic b A u x=elliptic b A u x := by
  simp only [AnnularFourier.elliptic,elliptic,sum_apply,dd_schwartz]
lemma apply_elliptic (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (K : 𝓢(E,ℂ)) {r : ℝ} (hr : 0<r) {u : E → ℂ}
    (hc : HasCompactSupport u) (hu : ContDiff ℝ 2 u) (x : E) :
    elliptic b A (ScaledKernel.applyKernel K r u) x=ScaledKernel.applyKernel K r (elliptic b A u) x := by
  simp only [elliptic,apply_second K hr hc hu,ScaledKernel.applyKernel,Finset.mul_sum]
  rw [integral_finsetSum]
  intro i _
  obtain ⟨B,hB⟩ := bounded_compact (dd_compact hc (b i) (A (b i))) (dd_continuous hu (b i) (A (b i)))
  exact KernelCommutator.integrable_mul K (dd_continuous hu (b i) (A (b i))) hB r x
theorem compact_schauder (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (hA : ∀ x:E,x≠0 → 0<⟪x,A x⟫_ℝ) (v w : E) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    ∃ T : ℝ,0≤T ∧ ∀ (u : E → ℂ),HasCompactSupport u → ContDiff ℝ 2 u →
      ∀ (C B : ℝ),0≤C → 0≤B → (∀ x,‖dd u v w x‖≤B) →
      (∀ x y,dist (elliptic b A u x) (elliptic b A u y)≤C*dist x y^a) →
      ∀ x y,dist x y≤1 → dist (dd u v w x) (dd u v w y)≤T*(B+C)*dist x y^a := by
  obtain ⟨T,hT,hSmooth⟩ := AnnularFourier.schwartz_schauder b A hA v w ha ha1
  refine ⟨T,hT,?_⟩
  intro u hc hu C B hC hB hBound hHolder x y hxy
  let K : 𝓢(E,ℂ) := mollifier
  let r : ℕ → ℝ := fun n => (1/2:ℝ)^n
  have hr (n : ℕ) : 0<r n := pow_pos (by norm_num) n
  let un (n : ℕ) : 𝓢(E,ℂ) :=
    (apply_compact K mollifier_compact (hr n) hc).toSchwartzMap
      (apply_smooth K mollifier_compact (hr n) hu.continuous)
  have hdd (n : ℕ) (z : E) : (∂_{v} (∂_{w} (un n))) z=ScaledKernel.applyKernel K (r n) (dd u v w) z := by
    rw [dd_schwartz]
    exact apply_second K (hr n) hc hu v w z
  have hel (n : ℕ) (z : E) : AnnularFourier.elliptic b A (un n) z=
      ScaledKernel.applyKernel K (r n) (elliptic b A u) z := by
    rw [elliptic_schwartz]
    exact apply_elliptic b A K (hr n) hc hu z
  obtain ⟨BL,hBL⟩ := bounded_compact (elliptic_compact b A hc) (elliptic_continuous b A hu)
  have he (n : ℕ) : dist (ScaledKernel.applyKernel K (r n) (dd u v w) x)
      (ScaledKernel.applyKernel K (r n) (dd u v w) y)≤T*(B+C)*dist x y^a := by
    rw [← hdd n x,← hdd n y]
    apply hSmooth (un n) C B hC hB _ _ x y hxy
    · intro z
      rw [hdd]
      have hh := KernelCommutator.apply_bound K hBound (r n) z
      simpa only [K,mollifier_norm,mul_one] using hh
    · intro z t
      rw [hel,hel]
      have hh := ScaledKernel.holder_apply K (elliptic_continuous b A hu) hBL hHolder (r:=r n) z t
      simpa only [K,mollifier_norm,mul_one] using hh
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have hlx := ScaledKernel.apply_tendsto K mollifier_integral (dd_continuous hu v w) hBound hlim x
  have hly := ScaledKernel.apply_tendsto K mollifier_integral (dd_continuous hu v w) hBound hlim y
  exact le_of_tendsto (hlx.dist hly) (Filter.Eventually.of_forall he)
end CompactMollification
namespace ScalarInterpolation
open Set Metric
open scoped Topology
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma second_bound {f g H : ℝ → F} {r B M : ℝ} (hr : 0<r)
    (hf : ∀ t∈Icc (-r) r,HasDerivAt f (g t) t)
    (hg : ∀ t∈Icc (-r) r,HasDerivAt g (H t) t)
    (hH : ∀ t∈Icc (-r) r,‖H t-H 0‖≤M)
    (hB : ∀ t∈Icc (-r) r,‖f t‖≤B) :
    ‖H 0‖≤4*B/r^2+2*M := by
  have h0 : (0:ℝ)∈Icc (-r) r := ⟨by linarith,hr.le⟩
  let G := fun t => g t-g 0-t • H 0
  have hdG (t : ℝ) (ht : t∈Icc (-r) r) : HasDerivAt G (H t-H 0) t := by
    convert ((hg t ht).sub_const (g 0)).sub ((hasDerivAt_id t).smul_const (H 0)) using 1
    · rfl
    · simp only [one_smul]
  have hbG (t : ℝ) (ht : t∈Icc (-r) r) : ‖G t‖≤M*r := by
    have hh := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hdG z hz).hasDerivWithinAt) (fun z hz => hH z hz) h0 ht
    have htabs : |t|≤r := abs_le.mpr ht
    have hM : 0≤M := by simpa only [sub_self,norm_zero] using hH 0 h0
    have hzero : G 0=0 := by simp [G]
    rw [hzero,sub_zero,sub_zero,Real.norm_eq_abs] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left htabs hM)
  let R := fun t => f t-f 0-t • g 0-(t^2/2) • H 0
  have hdR (t : ℝ) (ht : t∈Icc (-r) r) : HasDerivAt R (G t) t := by
    have hquad : HasDerivAt (fun t:ℝ => t^2/2) t t := by
      have hh := ((hasDerivAt_id t).pow 2).div_const (2:ℝ)
      simpa using hh
    convert (((hf t ht).sub_const (f 0)).sub ((hasDerivAt_id t).smul_const (g 0))).sub
      (hquad.smul_const (H 0)) using 1
    · rfl
    · simp only [G, one_smul]
  have hbR (t : ℝ) (ht : t∈Icc (-r) r) : ‖R t‖≤M*r^2 := by
    have hh := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hdR z hz).hasDerivWithinAt) (fun z hz => hbG z hz) h0 ht
    have htabs : |t|≤r := abs_le.mpr ht
    have hM : 0≤M := by simpa only [sub_self,norm_zero] using hH 0 h0
    have hzero : R 0=0 := by simp [R]
    rw [hzero,sub_zero,sub_zero,Real.norm_eq_abs] at hh
    have hm := mul_le_mul_of_nonneg_left htabs (mul_nonneg hM hr.le)
    nlinarith
  have hp : r∈Icc (-r) r := ⟨by linarith,le_rfl⟩
  have hn : -r∈Icc (-r) r := ⟨le_rfl,by linarith⟩
  have he : r^2 • H 0=f r+f (-r)-(2:ℝ) • f 0-(R r+R (-r)) := by
    simp only [R,neg_smul,neg_sq,sub_eq_add_neg]
    module
  have hnrm := norm_add_le (R r) (R (-r))
  have hff := norm_add_le (f r) (f (-r))
  have h2 : ‖(2:ℝ) • f 0‖=2*‖f 0‖ := by rw [norm_smul]; norm_num
  have ht := norm_sub_le (f r+f (-r)-(2:ℝ) • f 0) (R r+R (-r))
  have ht2 := norm_sub_le (f r+f (-r)) ((2:ℝ) • f 0)
  have hnorm : ‖r^2 • H 0‖=r^2*‖H 0‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r)]
  rw [← he,hnorm] at ht
  rw [h2] at ht2
  have hpB := hB r hp
  have hnB := hB (-r) hn
  have h0B := hB 0 h0
  have hpR := hbR r hp
  have hnR := hbR (-r) hn
  have hh : r^2*‖H 0‖≤4*B+2*M*r^2 := by linarith
  calc
    _ ≤ (4*B+2*M*r^2)/r^2 := by apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr; nlinarith only [hh]
    _ = _ := by field_simp
end ScalarInterpolation
namespace HessianInterpolation
section
open Set Metric
open scoped ContDiff
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
public def hessian (u : E → F) (x : E) : E →L[ℝ] E →L[ℝ] F := fderiv ℝ (fderiv ℝ u) x
lemma ray_second {u : E → F} (hu : ContDiff ℝ 2 u) (x v : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (x+t • v) v)
      (hessian u (x+t • v) v v) t := by
  have hd : Differentiable ℝ (fderiv ℝ u) := (hu.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2)).differentiable one_ne_zero
  have hh := ((hd (x+t • v)).hasFDerivAt.clm_apply (hasFDerivAt_const v (x+t • v))).comp_hasDerivAt t
    (((hasDerivAt_id t).smul_const v).const_add x)
  simpa [Function.comp_def, hessian] using hh
lemma diagonal_bound {u : E → F} (hu : ContDiff ℝ 2 u) {B S a r : ℝ}
    (_hB : 0≤B) (hS : 0≤S) (ha : 0≤a) (hr : 0<r)
    (hb : ∀ x,‖u x‖≤B)
    (hh : ∀ x y,dist (hessian u x) (hessian u y)≤S*dist x y^a) (x v : E) (hv : ‖v‖≤2) :
    ‖hessian u x v v‖≤4*B/r^2+8*S*(2*r)^a := by
  have hd (t : ℝ) : HasDerivAt (fun t:ℝ => u (x+t • v)) (fderiv ℝ u (x+t • v) v) t := by
    have ht := ((hu.differentiable (by norm_num : (2:WithTop ℕ∞)≠0)) (x+t • v)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const v).const_add x)
    simpa only [one_smul, Function.comp_def, id_eq] using ht
  have hosc (t : ℝ) (ht : t∈Icc (-r) r) :
      ‖hessian u (x+t • v) v v-hessian u (x+(0:ℝ) • v) v v‖≤4*S*(2*r)^a := by
    simp only [zero_smul,add_zero]
    have hdxy : dist (x+t • v) x≤2*r := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      nlinarith [abs_le.mpr ht,abs_nonneg t,norm_nonneg v]
    have hh' := hh (x+t • v) x
    rw [dist_eq_norm (hessian u _) (hessian u _)] at hh'
    have hdp := Real.rpow_le_rpow dist_nonneg hdxy ha
    have hh'' : ‖hessian u (x+t • v)-hessian u x‖≤S*(2*r)^a :=
      hh'.trans (mul_le_mul_of_nonneg_left hdp hS)
    have he : hessian u (x+t • v) v v-hessian u x v v=(hessian u (x+t • v)-hessian u x) v v := rfl
    rw [he]
    have h1 := ((hessian u (x+t • v)-hessian u x) v).le_opNorm v
    have h2 := (hessian u (x+t • v)-hessian u x).le_opNorm v
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg v)
    have hn : ‖v‖^2≤4 := by nlinarith [norm_nonneg v]
    calc
      _ ≤ ‖hessian u (x+t • v)-hessian u x‖*‖v‖^2 := by nlinarith only [h1,h3]
      _ ≤ (S*(2*r)^a)*‖v‖^2 := mul_le_mul_of_nonneg_right hh'' (sq_nonneg _)
      _ ≤ (S*(2*r)^a)*4 := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by ring
  have hs := ScalarInterpolation.second_bound hr (fun t _ => hd t)
    (fun t _ => ray_second hu x v t) hosc (fun t _ => hb (x+t • v))
  simpa only [zero_smul,add_zero,show 2*(4*S*(2*r)^a)=8*S*(2*r)^a by ring] using hs
theorem norm_bound {u : E → F} (hu : ContDiff ℝ 2 u) {B S a r : ℝ}
    (hB : 0≤B) (hS : 0≤S) (ha : 0≤a) (hr : 0<r)
    (hb : ∀ x,‖u x‖≤B)
    (hh : ∀ x y,dist (hessian u x) (hessian u y)≤S*dist x y^a) (x : E) :
    ‖hessian u x‖≤2*B/r^2+4*S*(2*r)^a := by
  have hC : 0≤2*B/r^2+4*S*(2*r)^a := by positivity
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro w hw
  have hp := diagonal_bound hu hB hS ha hr hb hh x (v+w) (by simpa [hv,hw,show (1:ℝ)+1=2 by norm_num] using norm_add_le v w)
  have hm := diagonal_bound hu hB hS ha hr hb hh x (v-w) (by simpa [hv,hw,show (1:ℝ)+1=2 by norm_num] using norm_sub_le v w)
  have hsym : hessian u x v w=hessian u x w v :=
    hu.contDiffAt.isSymmSndFDerivAt (by norm_num) v w
  have he : (4:ℝ) • hessian u x v w=hessian u x (v+w) (v+w)-hessian u x (v-w) (v-w) := by
    simp only [map_add,map_sub,add_apply,sub_apply]
    rw [← hsym]
    module
  have hn := norm_sub_le (hessian u x (v+w) (v+w)) (hessian u x (v-w) (v-w))
  rw [← he,norm_smul] at hn
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<4)] at hn
  simp only [div_eq_mul_inv] at hp hm ⊢
  linarith
end
open Set Metric
open scoped InnerProductSpace
variable {E : Type*} {F : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
lemma bilinear_norm_bound (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E →L[ℝ] F)
    {B : ℝ} (hB : 0≤B) (hb : ∀ i j,‖T (b i) (b j)‖≤B) :
    ‖T‖≤(Fintype.card ι:ℝ)^2*B := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  have he : T v w=∑ i,∑ j,((b.repr v) i*(b.repr w) j) • T (b i) (b j) := by
    calc
      _ = T (∑ i,(b.repr v) i • b i) (∑ j,(b.repr w) j • b j) := by rw [b.sum_repr,b.sum_repr]
      _ = _ := by
        simp only [map_sum,map_smul,sum_apply,smul_apply,Finset.smul_sum,smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm]
  have hvc (i : ι) : ‖(b.repr v) i‖≤1 := by
    simpa only [OrthonormalBasis.repr_apply_apply,Real.norm_eq_abs,b.orthonormal.norm_eq_one,hv,mul_one] using
      abs_real_inner_le_norm (b i) v
  have hwc (i : ι) : ‖(b.repr w) i‖≤1 := by
    simpa only [OrthonormalBasis.repr_apply_apply,Real.norm_eq_abs,b.orthonormal.norm_eq_one,hw,mul_one] using
      abs_real_inner_le_norm (b i) w
  rw [he]
  calc
    _ ≤ ∑ i,∑ j,‖((b.repr v) i*(b.repr w) j) • T (b i) (b j)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => norm_sum_le _ _))
    _ ≤ ∑ _i:ι,∑ _j:ι,B := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,norm_mul]
      have hprod : ‖(b.repr v) i‖*‖(b.repr w) j‖≤1 := by nlinarith [norm_nonneg ((b.repr v) i),norm_nonneg ((b.repr w) j),hvc i,hwc j]
      exact (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans (by simpa only [one_mul] using hb i j)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
end HessianInterpolation
namespace CompactMollification
open Set MeasureTheory Metric Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma dd_hessian {u : E → ℂ} (hu : ContDiff ℝ 2 u) (v w x : E) :
    dd u v w x=HessianInterpolation.hessian u x v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2)).differentiable one_ne_zero) x
  have hh := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  change fderiv ℝ (fun z => fderiv ℝ u z w) x v=_
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply,HessianInterpolation.hessian]
theorem hessian_schauder (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    (hA : ∀ x:E,x≠0 → 0<⟪x,A x⟫_ℝ) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    ∃ T : ℝ,0<T ∧ ∀ (u : E → ℂ),HasCompactSupport u → ContDiff ℝ 2 u →
      ∀ (C B : ℝ),0≤C → 0≤B → (∀ x,‖HessianInterpolation.hessian u x‖≤B) →
      (∀ x y,dist (elliptic b A u x) (elliptic b A u y)≤C*dist x y^a) →
      ∀ x y,dist (HessianInterpolation.hessian u x) (HessianInterpolation.hessian u y)≤
        T*(B+C)*dist x y^a := by
  classical
  choose T hT hS using fun (i j:ι) => compact_schauder b A hA (b i) (b j) ha ha1
  let T0 : ℝ := ∑ i,∑ j,T i j
  have hT0 : 0≤T0 := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hT i j))
  have hTi (i j : ι) : T i j≤T0 :=
    (Finset.single_le_sum (fun k _ => hT i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => hT k l)) (Finset.mem_univ i))
  refine ⟨(Fintype.card ι:ℝ)^2*T0+2,by positivity,?_⟩
  intro u hc hu C B hC hB hBound hHolder x y
  have hpow := Real.rpow_nonneg (dist_nonneg : 0≤dist x y) a
  by_cases hxy : dist x y≤1
  · rw [dist_eq_norm (HessianInterpolation.hessian u x)]
    have hcomp (i j : ι) : ‖(HessianInterpolation.hessian u x-HessianInterpolation.hessian u y) (b i) (b j)‖≤
        (T0*(B+C)*dist x y^a) := by
      have hb (z : E) : ‖dd u (b i) (b j) z‖≤B := by
        rw [dd_hessian hu]
        apply (((HessianInterpolation.hessian u z) (b i)).le_opNorm (b j)).trans
        have hn := (HessianInterpolation.hessian u z).le_opNorm (b i)
        simp only [b.orthonormal.norm_eq_one,mul_one] at hn ⊢
        exact hn.trans (hBound z)
      have hh := hS i j u hc hu C B hC hB hb hHolder x y hxy
      rw [dist_eq_norm,dd_hessian hu,dd_hessian hu] at hh
      exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hTi i j) (add_nonneg hB hC)) hpow)
    have hh := HessianInterpolation.bilinear_norm_bound b
      (HessianInterpolation.hessian u x-HessianInterpolation.hessian u y) (by positivity) hcomp
    apply hh.trans
    have hp : 0≤(B+C)*dist x y^a := mul_nonneg (add_nonneg hB hC) hpow
    nlinarith
  · have hge : 1≤dist x y^a := Real.one_le_rpow (le_of_lt (lt_of_not_ge hxy)) ha.le
    have hd := dist_le_norm_add_norm (HessianInterpolation.hessian u x) (HessianInterpolation.hessian u y)
    have hm := mul_le_mul_of_nonneg_left hge (show 0≤B+C by positivity)
    have hn : 0≤(Fintype.card ι:ℝ)^2*T0 := by positivity
    have hn2 := mul_nonneg hn (show 0≤(B+C)*dist x y^a by positivity)
    nlinarith [hBound x,hBound y]
end CompactMollification
namespace CoefficientTrace
open Set Metric
open scoped InnerProductSpace
variable {E : Type*} {F : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
public def trace (b : OrthonormalBasis ι ℝ E) (H : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] E) : F :=
  ∑ i,H (b i) (A (b i))
lemma sub_left (b : OrthonormalBasis ι ℝ E) (H G : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] E) :
    trace b (H-G) A=trace b H A-trace b G A := by
  simp only [trace,sub_apply,Finset.sum_sub_distrib]
lemma sub_right (b : OrthonormalBasis ι ℝ E) (H : E →L[ℝ] E →L[ℝ] F) (A B : E →L[ℝ] E) :
    trace b H (A-B)=trace b H A-trace b H B := by
  simp only [trace,sub_apply,map_sub,Finset.sum_sub_distrib]
lemma norm_bound (b : OrthonormalBasis ι ℝ E) (H : E →L[ℝ] E →L[ℝ] F) (A : E →L[ℝ] E) :
    ‖trace b H A‖≤(Fintype.card ι:ℝ)*‖H‖*‖A‖ := by
  calc
    _ ≤ ∑ i,‖H (b i) (A (b i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i:ι,‖H‖*‖A‖ := by
      apply Finset.sum_le_sum
      intro i _
      have h1 := (H (b i)).le_opNorm (A (b i))
      have h2 := H.le_opNorm (b i)
      have h3 := A.le_opNorm (b i)
      simp only [b.orthonormal.norm_eq_one,mul_one] at h2 h3
      exact h1.trans (mul_le_mul h2 h3 (norm_nonneg (A (b i))) (norm_nonneg H))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
lemma variation (b : OrthonormalBasis ι ℝ E) (H G : E →L[ℝ] E →L[ℝ] F) (A B : E →L[ℝ] E) :
    dist (trace b H A) (trace b G B)≤(Fintype.card ι:ℝ)*(‖H-G‖*‖A‖+‖G‖*‖A-B‖) := by
  have he : trace b H A-trace b G B=trace b (H-G) A+trace b G (A-B) := by
    rw [sub_left,sub_right]; abel
  rw [dist_eq_norm,he]
  exact (norm_add_le _ _).trans ((add_le_add (norm_bound b (H-G) A) (norm_bound b G (A-B))).trans_eq (by ring))
lemma holder_error (b : OrthonormalBasis ι ℝ E) (H : E → E →L[ℝ] E →L[ℝ] F)
    (A : E → E →L[ℝ] E) (A0 : E →L[ℝ] E) {a S B M e : ℝ}
    (hS : 0≤S) (hB : 0≤B) (_hM : 0≤M) (_he : 0≤e)
    (hH : ∀ x y,dist (H x) (H y)≤S*dist x y^a) (hHb : ∀ x,‖H x‖≤B)
    (hA : ∀ x y,dist (A x) (A y)≤M*dist x y^a) (hAb : ∀ x,‖A0-A x‖≤e) :
    ∀ x y,dist (trace b (H x) (A0-A x)) (trace b (H y) (A0-A y))≤
      ((Fintype.card ι:ℝ)*(e*S+M*B))*dist x y^a := by
  intro x y
  have hp := Real.rpow_nonneg (dist_nonneg : 0≤dist x y) a
  have ht := variation b (H x) (H y) (A0-A x) (A0-A y)
  have heq : A0-A x-(A0-A y)= -(A x-A y) := by abel
  rw [heq,norm_neg] at ht
  have hHxy := hH x y
  rw [dist_eq_norm (H x) (H y)] at hHxy
  have hAxy := hA x y
  rw [dist_eq_norm (A x) (A y)] at hAxy
  have h1 := mul_le_mul hHxy (hAb x)
    (norm_nonneg _) (mul_nonneg hS hp)
  have h2 := mul_le_mul (hHb y) hAxy
    (norm_nonneg _) hB
  exact ht.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg _)).trans_eq (by ring))
end CoefficientTrace
end
namespace HolderAbsorption
open Filter Metric
open scoped Topology
variable {X : Type*} {Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
theorem improve {f : X → Y} {a K S : ℝ} (hK : 0≤K) (hS : 0≤S)
    (hinit : ∀ x y,dist (f x) (f y)≤S*dist x y^a)
    (hstep : ∀ s : ℝ, 0 ≤ s → (∀ x y,dist (f x) (f y)≤ s*dist x y^a) →
      ∀ x y,dist (f x) (f y)≤(K+s/2)*dist x y^a) :
    ∀ x y,dist (f x) (f y)≤(2*K)*dist x y^a := by
  have hb (n : ℕ) : ∀ x y,dist (f x) (f y)≤(2*K+S*(1/2:ℝ)^n)*dist x y^a := by
    induction n with
    | zero =>
      intro x y
      apply (hinit x y).trans
      have hp := Real.rpow_nonneg (dist_nonneg : 0≤dist x y) a
      norm_num only [pow_zero,mul_one]
      nlinarith
    | succ n ih =>
      have hh := hstep (2*K+S*(1/2:ℝ)^n) (by positivity) ih
      intro x y
      convert hh x y using 1; ring
  intro x y
  have ht : Tendsto (fun n : ℕ => (2*K+S*(1/2:ℝ)^n)*dist x y^a) atTop
      (𝓝 ((2*K)*dist x y^a)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)
    convert (tendsto_const_nhds.add (tendsto_const_nhds.mul hp)).mul_const (dist x y^a) using 1; simp
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht (Filter.Eventually.of_forall fun n => hb n x y)
end HolderAbsorption
noncomputable section
namespace CompactMollification
open Set MeasureTheory Metric Filter
open scoped SchwartzMap Topology InnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma elliptic_trace (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E)
    {u : E → ℂ} (hu : ContDiff ℝ 2 u) (x : E) :
    elliptic b A u x=CoefficientTrace.trace b (HessianInterpolation.hessian u x) A := by
  simp only [elliptic,CoefficientTrace.trace,dd_hessian hu]
theorem variable_schauder (b : OrthonormalBasis ι ℝ E) (A0 : E →L[ℝ] E)
    (hA0 : ∀ x:E,x≠0 → 0<⟪x,A0 x⟫_ℝ) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    ∃ e : ℝ,0<e ∧ ∀ M B0 C : ℝ,0≤M → 0≤B0 → 0≤C →
      ∃ U : ℝ,0≤U ∧ ∀ (u : E → ℂ) (A : E → E →L[ℝ] E),
        HasCompactSupport u → ContDiff ℝ 2 u →
        (∀ x,‖u x‖≤B0) → (∀ x,‖A0-A x‖≤e) →
        (∀ x y,dist (A x) (A y)≤M*dist x y^a) →
        (∀ x y,dist (CoefficientTrace.trace b (HessianInterpolation.hessian u x) (A x))
          (CoefficientTrace.trace b (HessianInterpolation.hessian u y) (A y))≤C*dist x y^a) →
        (∃ S : ℝ,0≤S ∧ ∀ x y,dist (HessianInterpolation.hessian u x)
          (HessianInterpolation.hessian u y)≤S*dist x y^a) →
        ∀ x y,dist (HessianInterpolation.hessian u x) (HessianInterpolation.hessian u y)≤U*dist x y^a := by
  obtain ⟨T,hT,hSchauder⟩ := hessian_schauder b A0 hA0 ha ha1
  let n : ℝ := Fintype.card ι
  have hn : 0≤n := Nat.cast_nonneg _
  let e : ℝ := 1/(4*T*n+1)
  have he : 0<e := by dsimp only [e]; positivity
  have hesmall : T*n*e≤1/4 := by
    dsimp only [e]
    have hd : 0<4*T*n+1 := by positivity
    rw [← mul_div_assoc,div_le_iff₀ hd]
    nlinarith
  refine ⟨e,he,?_⟩
  intro M B0 C hM hB0 hC
  let k : ℝ := T*(1+n*M)
  have hk : 0<k := by dsimp only [k]; positivity
  let d : ℝ := 1/(16*k+1)
  have hd : 0<d := by dsimp only [d]; positivity
  let r : ℝ := d^(1/a)/2
  have hr : 0<r := by dsimp only [r]; positivity
  have hrpow : (2*r)^a=d := by
    have heq : 2*r=d^(1/a) := by dsimp only [r]; ring
    rw [heq,← Real.rpow_mul hd.le]
    rw [one_div_mul_cancel ha.ne',Real.rpow_one]
  have hrsmall : 4*k*(2*r)^a≤1/4 := by
    rw [hrpow]
    dsimp only [d]
    have hden : 0<16*k+1 := by positivity
    rw [← mul_div_assoc,div_le_iff₀ hden]
    nlinarith
  let b0 : ℝ := 2*B0/r^2
  let K : ℝ := T*((1+n*M)*b0+C)
  have hb0 : 0≤b0 := by dsimp only [b0]; positivity
  have hK : 0≤K := by dsimp only [K]; positivity
  refine ⟨2*K,by positivity,?_⟩
  intro u A hc hu hBound hAb hA hP hFinite
  obtain ⟨S,hS,hHolder⟩ := hFinite
  apply HolderAbsorption.improve hK hS hHolder
  intro s hs hHs
  let B : ℝ := b0+4*s*(2*r)^a
  have hB : 0≤B := by dsimp only [B]; positivity
  have hHb (x : E) : ‖HessianInterpolation.hessian u x‖≤B :=
    HessianInterpolation.norm_bound hu hB0 hs ha.le hr hBound hHs x
  have hError := CoefficientTrace.holder_error b (HessianInterpolation.hessian u) A A0
    hs hB hM he.le hHs hHb hA hAb
  have hFrozen (x y : E) : dist (elliptic b A0 u x) (elliptic b A0 u y)≤
      (C+n*(e*s+M*B))*dist x y^a := by
    have heq (z : E) : elliptic b A0 u z=
        CoefficientTrace.trace b (HessianInterpolation.hessian u z) (A z)+
        CoefficientTrace.trace b (HessianInterpolation.hessian u z) (A0-A z) := by
      rw [elliptic_trace b A0 hu,CoefficientTrace.sub_right]
      abel
    rw [heq x,heq y]
    exact (dist_add_add_le _ _ _ _).trans ((add_le_add (hP x y) (hError x y)).trans_eq (by ring))
  have hHS := hSchauder u hc hu (C+n*(e*s+M*B)) B (by positivity) hB hHb hFrozen
  have hsmall : T*(B+(C+n*(e*s+M*B)))≤K+s/2 := by
    have heq : T*(B+(C+n*(e*s+M*B)))=K+(4*k*(2*r)^a+T*n*e)*s := by
      dsimp only [B,K,k]
      ring
    rw [heq]
    have hh : 4*k*(2*r)^a+T*n*e≤1/2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hh hs]
  intro x y
  exact (hHS x y).trans (mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg dist_nonneg _))
end CompactMollification
namespace HessianInterpolation
open Set Metric
open scoped ContDiff
variable {E : Type*} {F : Type*} {G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
lemma hessian_comp (L : F →L[ℝ] G) {u : E → F} (hu : ContDiff ℝ 2 u) (x : E) :
    hessian (fun z => L (u z)) x=(ContinuousLinearMap.compL ℝ E F G L).comp (hessian u x) := by
  have hd := hu.differentiable (by norm_num : (2:WithTop ℕ∞)≠0)
  have hd2 := (hu.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1≤2)).differentiable one_ne_zero
  have heq : fderiv ℝ (fun z => L (u z))=(fun z => L.comp (fderiv ℝ u z)) := by
    funext z
    exact (L.hasFDerivAt.comp z (hd z).hasFDerivAt).fderiv
  dsimp only [hessian]
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ E F G L).hasFDerivAt.comp x (hd2 x).hasFDerivAt).fderiv
public def complexLift (H : E →L[ℝ] E →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ E ℝ ℂ Complex.ofRealCLM).comp H
lemma complexLift_apply (H : E →L[ℝ] E →L[ℝ] ℝ) (v w : E) :
    complexLift H v w=(H v w:ℂ) := rfl
lemma complexLift_sub (H G : E →L[ℝ] E →L[ℝ] ℝ) :
    complexLift (H-G)=complexLift H-complexLift G := by
  ext v w
  simp only [complexLift_apply,sub_apply,Complex.ofReal_sub]
lemma complexLift_norm (H : E →L[ℝ] E →L[ℝ] ℝ) : ‖complexLift H‖=‖H‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound (f := complexLift H) (norm_nonneg H)
    intro v
    apply ContinuousLinearMap.opNorm_le_bound (f := (complexLift H) v) (by positivity)
    intro w
    rw [complexLift_apply,Complex.norm_real]
    have h1 := (H v).le_opNorm w
    have h2 := H.le_opNorm v
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg w))
  · apply ContinuousLinearMap.opNorm_le_bound (f := H) (norm_nonneg (complexLift H))
    intro v
    apply ContinuousLinearMap.opNorm_le_bound (f := H v) (by positivity)
    intro w
    have h1 := ((complexLift H) v).le_opNorm w
    have h2 := (complexLift H).le_opNorm v
    rw [complexLift_apply,Complex.norm_real] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg w))
lemma complexLift_dist (H G : E →L[ℝ] E →L[ℝ] ℝ) : dist (complexLift H) (complexLift G)=dist H G := by
  rw [dist_eq_norm (complexLift H) (complexLift G),← complexLift_sub,complexLift_norm,dist_eq_norm H G]
lemma hessian_complex {u : E → ℝ} (hu : ContDiff ℝ 2 u) (x : E) :
    hessian (fun z => (u z:ℂ)) x=complexLift (hessian u x) := hessian_comp Complex.ofRealCLM hu x
end HessianInterpolation
namespace CompactMollification
open Set MeasureTheory Metric Filter
open scoped SchwartzMap Topology InnerProductSpace ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma trace_complex (b : OrthonormalBasis ι ℝ E) (H : E →L[ℝ] E →L[ℝ] ℝ)
    (A : E →L[ℝ] E) :
    CoefficientTrace.trace b (HessianInterpolation.complexLift H) A=Complex.ofReal (CoefficientTrace.trace b H A) := by
  simp only [CoefficientTrace.trace,HessianInterpolation.complexLift_apply,Complex.ofReal_sum]
theorem real_variable_schauder (b : OrthonormalBasis ι ℝ E) (A0 : E →L[ℝ] E)
    (hA0 : ∀ x:E,x≠0 → 0<⟪x,A0 x⟫_ℝ) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    ∃ e : ℝ,0<e ∧ ∀ M B0 C : ℝ,0≤M → 0≤B0 → 0≤C →
      ∃ U : ℝ,0≤U ∧ ∀ (u : E → ℝ) (A : E → E →L[ℝ] E),
        HasCompactSupport u → ContDiff ℝ 2 u →
        (∀ x,‖u x‖≤B0) → (∀ x,‖A0-A x‖≤e) →
        (∀ x y,dist (A x) (A y)≤M*dist x y^a) →
        (∀ x y,dist (CoefficientTrace.trace b (HessianInterpolation.hessian u x) (A x))
          (CoefficientTrace.trace b (HessianInterpolation.hessian u y) (A y))≤C*dist x y^a) →
        (∃ S : ℝ,0≤S ∧ ∀ x y,dist (HessianInterpolation.hessian u x)
          (HessianInterpolation.hessian u y)≤S*dist x y^a) →
        ∀ x y,dist (HessianInterpolation.hessian u x) (HessianInterpolation.hessian u y)≤U*dist x y^a := by
  obtain ⟨e,he,hrest⟩ := variable_schauder b A0 hA0 ha ha1
  refine ⟨e,he,?_⟩
  intro M B0 C hM hB0 hC
  obtain ⟨U,hU,hbound⟩ := hrest M B0 C hM hB0 hC
  refine ⟨U,hU,?_⟩
  intro u A hc hu hb hAb hA hP hFinite
  let uc : E → ℂ := fun x => (u x:ℂ)
  have huc : ContDiff ℝ 2 uc := Complex.ofRealCLM.contDiff.comp hu
  have hcc : HasCompactSupport uc := hc.comp_left (g := fun r : ℝ => (r:ℂ)) (by simp)
  have hbc (x : E) : ‖uc x‖≤B0 := by simpa only [uc,Complex.norm_real] using hb x
  have hPc (x y : E) : dist (CoefficientTrace.trace b (HessianInterpolation.hessian uc x) (A x))
      (CoefficientTrace.trace b (HessianInterpolation.hessian uc y) (A y))≤C*dist x y^a := by
    rw [HessianInterpolation.hessian_complex hu,HessianInterpolation.hessian_complex hu,trace_complex,trace_complex]
    simpa only [Complex.isometry_ofReal.dist_eq] using hP x y
  obtain ⟨S,hS,hHs⟩ := hFinite
  have hFinitec : ∃ S : ℝ,0≤S ∧ ∀ x y,dist (HessianInterpolation.hessian uc x)
      (HessianInterpolation.hessian uc y)≤S*dist x y^a := by
    refine ⟨S,hS,?_⟩
    intro x y
    rw [HessianInterpolation.hessian_complex hu,HessianInterpolation.hessian_complex hu,HessianInterpolation.complexLift_dist]
    exact hHs x y
  intro x y
  have hh := hbound uc A hcc huc hbc hAb hA hPc hFinitec x y
  rwa [HessianInterpolation.hessian_complex hu,HessianInterpolation.hessian_complex hu,HessianInterpolation.complexLift_dist] at hh
end CompactMollification
namespace HolderLocalization
open Set Metric
variable {E : Type*} {F : Type*} {G : Type*} {H : Type*} [PseudoMetricSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
omit [NormedSpace ℝ F] in
lemma of_lipschitz_bounded {f : E → F} {L B a : ℝ} (hL : 0≤L) (hB : 0≤B)
    (ha : 0≤a) (ha1 : a≤1) (hf : ∀ x y,dist (f x) (f y)≤L*dist x y)
    (hb : ∀ x,‖f x‖≤B) : ∀ x y,dist (f x) (f y)≤(L+2*B)*dist x y^a := by
  intro x y
  by_cases hd : dist x y≤1
  · have hp : dist x y≤dist x y^a := by
      by_cases hz : dist x y=0
      · rw [hz]; positivity
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne dist_nonneg (Ne.symm hz)) hd ha1
    exact (hf x y).trans ((mul_le_mul_of_nonneg_left hp hL).trans
      (mul_le_mul_of_nonneg_right (by linarith : L≤L+2*B) (Real.rpow_nonneg dist_nonneg a)))
  · have hp : 1≤dist x y^a := Real.one_le_rpow (le_of_not_ge hd) ha
    have hm : dist (f x) (f y)≤2*B := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb x,hb y])
    calc
      _ ≤ 2*B := hm
      _ ≤ (L+2*B)*dist x y^a := by nlinarith
lemma bilinear_holder (T : F →L[ℝ] G →L[ℝ] H) {s : Set E} {f : E → F} {g : E → G}
    {B D C K a : ℝ} (hB : 0≤B) (_hD : 0≤D) (hC : 0≤C)
    (hfb : ∀ x∈s,‖f x‖≤B) (hgb : ∀ x∈s,‖g x‖≤D)
    (hfc : ∀ x∈s,∀ y∈s,dist (f x) (f y)≤C*dist x y^a)
    (hgc : ∀ x∈s,∀ y∈s,dist (g x) (g y)≤K*dist x y^a) :
    ∀ x∈s,∀ y∈s,dist (T (f x) (g x)) (T (f y) (g y))≤‖T‖*(B*K+D*C)*dist x y^a := by
  intro x hx y hy
  have he : T (f x) (g x)-T (f y) (g y)=T (f x) (g x-g y)+T (f x-f y) (g y) := by
    simp only [map_sub,sub_apply]
    abel
  rw [dist_eq_norm,he]
  calc
    _ ≤ ‖T (f x) (g x-g y)‖+‖T (f x-f y) (g y)‖ := norm_add_le _ _
    _ ≤ ‖T‖*B*(K*dist x y^a)+‖T‖*(C*dist x y^a)*D := by
      apply add_le_add
      · exact (T.le_opNorm₂ _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (hfb x hx) (norm_nonneg T))
          (by simpa only [dist_eq_norm] using hgc x hx y hy) (norm_nonneg _) (by positivity))
      · exact (T.le_opNorm₂ _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hfc x hx y hy) (norm_nonneg T))
          (hgb y hy) (norm_nonneg _) (by positivity))
    _ = _ := by ring
lemma cutoff_holder {s : Set E} {χ : E → ℝ} {f : E → F} {B C K a : ℝ}
    (hB : 0≤B) (hC : 0≤C) (hK : 0≤K) (hb : ∀ x∈s,‖f x‖≤B)
    (hf : ∀ x∈s,∀ y∈s,dist (f x) (f y)≤C*dist x y^a)
    (hχb : ∀ x,‖χ x‖≤1) (hχz : ∀ x,x∉s → χ x=0)
    (hχc : ∀ x y,dist (χ x) (χ y)≤K*dist x y^a) :
    ∀ x y,dist (χ x • f x) (χ y • f y)≤(C+B*K)*dist x y^a := by
  have hmain (x : E) (hx : x∈s) (y : E) :
      dist (χ x • f x) (χ y • f y)≤(C+B*K)*dist x y^a := by
    by_cases hy : y∈s
    · have he : χ x • f x-χ y • f y=χ y • (f x-f y)+(χ x-χ y) • f x := by module
      rw [dist_eq_norm,he]
      calc
        _ ≤ ‖χ y • (f x-f y)‖+‖(χ x-χ y) • f x‖ := norm_add_le _ _
        _ ≤ 1*(C*dist x y^a)+(K*dist x y^a)*B := by
          simp only [norm_smul]
          apply add_le_add
          · exact mul_le_mul (hχb y) (by simpa only [dist_eq_norm] using hf x hx y hy) (norm_nonneg _) zero_le_one
          · exact mul_le_mul (by simpa only [dist_eq_norm] using hχc x y) (hb x hx) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    · rw [hχz y hy,zero_smul,dist_zero_right,norm_smul]
      have hc : ‖χ x‖≤K*dist x y^a := by simpa only [hχz y hy,dist_zero_right] using hχc x y
      calc
        _ ≤ (K*dist x y^a)*B := mul_le_mul hc (hb x hx) (norm_nonneg _) (by positivity)
        _ ≤ (C+B*K)*dist x y^a := by nlinarith [Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) a]
  intro x y
  by_cases hx : x∈s
  · exact hmain x hx y
  by_cases hy : y∈s
  · simpa only [dist_comm] using hmain y hy x
  · simp only [hχz x hx,hχz y hy,zero_smul,dist_self]
    positivity
lemma localized_bilinear (T : F →L[ℝ] G →L[ℝ] H) {s : Set E} {f : E → F} {g : E → G}
    {B D C K a : ℝ} (hB : 0≤B) (hD : 0≤D) (hC : 0≤C) (hK : 0≤K)
    (hfb : ∀ x,‖f x‖≤B) (hfz : ∀ x,x∉s → f x=0)
    (hgb : ∀ x∈s,‖g x‖≤D)
    (hfc : ∀ x y,dist (f x) (f y)≤C*dist x y^a)
    (hgc : ∀ x∈s,∀ y∈s,dist (g x) (g y)≤K*dist x y^a) :
    (∀ x,‖T (f x) (g x)‖≤‖T‖*B*D) ∧
    ∀ x y,dist (T (f x) (g x)) (T (f y) (g y))≤‖T‖*(B*K+D*C)*dist x y^a := by
  have hb (x : E) : ‖T (f x) (g x)‖≤‖T‖*B*D := by
    by_cases hx : x∈s
    · exact (T.le_opNorm₂ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hfb x) (norm_nonneg T)) (hgb x hx) (norm_nonneg _) (by positivity))
    · simp only [hfz x hx,map_zero,zero_apply,norm_zero]
      positivity
  refine ⟨hb,?_⟩
  have hmain (x : E) (hx : x∈s) (y : E) :
      dist (T (f x) (g x)) (T (f y) (g y))≤‖T‖*(B*K+D*C)*dist x y^a := by
    by_cases hy : y∈s
    · exact bilinear_holder T hB hD hC (fun z _ => hfb z) hgb
        (fun z _ w _ => hfc z w) hgc x hx y hy
    · rw [hfz y hy,map_zero,zero_apply,dist_zero_right]
      have hf : ‖f x‖≤C*dist x y^a := by simpa only [hfz y hy,dist_zero_right] using hfc x y
      have hp := Real.rpow_nonneg (dist_nonneg : 0≤dist x y) a
      calc
        _ ≤ ‖T‖*(C*dist x y^a)*D := (T.le_opNorm₂ _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_left hf (norm_nonneg T)) (hgb x hx) (norm_nonneg _) (by positivity))
        _ ≤ ‖T‖*(B*K+D*C)*dist x y^a := by nlinarith [mul_nonneg (mul_nonneg (norm_nonneg T) (mul_nonneg hB hK)) hp]
  intro x y
  by_cases hx : x∈s
  · exact hmain x hx y
  by_cases hy : y∈s
  · simpa only [dist_comm] using hmain y hy x
  · simp only [hfz x hx,hfz y hy,map_zero,zero_apply,dist_self]
    positivity
end HolderLocalization
namespace HolderControl
section
open Set Metric
variable {E : Type*} {F : Type*} {G : Type*} {H : Type*} {J : Type*} [PseudoMetricSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
public def Controlled (a : ℝ) (s : Set E) (f : J → E → F) : Prop :=
  ∃ B C : ℝ,0≤B ∧ 0≤C ∧ (∀ j x,x∈s → ‖f j x‖≤B) ∧
    ∀ j x,x∈s → ∀ y,y∈s → dist (f j x) (f j y)≤C*dist x y^a
omit [NormedSpace ℝ F] in
lemma Controlled.add {a : ℝ} {s : Set E} {f g : J → E → F}
    (hf : Controlled a s f) (hg : Controlled a s g) :
    Controlled a s (fun j x => f j x+g j x) := by
  obtain ⟨B,C,hB,hC,hfb,hfc⟩ := hf
  obtain ⟨D,K,hD,hK,hgb,hgc⟩ := hg
  refine ⟨B+D,C+K,by positivity,by positivity,?_,?_⟩
  · intro j x hx
    exact (norm_add_le _ _).trans (add_le_add (hfb j x hx) (hgb j x hx))
  · intro j x hx y hy
    exact (dist_add_add_le _ _ _ _).trans ((add_le_add (hfc j x hx y hy) (hgc j x hx y hy)).trans_eq (by ring))
lemma Controlled.localized_bilinear (T : F →L[ℝ] G →L[ℝ] H) {a : ℝ} {s : Set E}
    {f : J → E → F} {g : J → E → G}
    (hf : Controlled a univ f) (hfz : ∀ j x,x∉s → f j x=0)
    (hg : Controlled a s g) : Controlled a univ (fun j x => T (f j x) (g j x)) := by
  obtain ⟨B,C,hB,hC,hfb,hfc⟩ := hf
  obtain ⟨D,K,hD,hK,hgb,hgc⟩ := hg
  refine ⟨‖T‖*B*D,‖T‖*(B*K+D*C),by positivity,by positivity,?_,?_⟩
  · intro j x _
    exact (HolderLocalization.localized_bilinear T hB hD hC hK (fun x => hfb j x (mem_univ x))
      (hfz j) (hgb j) (fun x y => hfc j x (mem_univ x) y (mem_univ y)) (hgc j)).1 x
  · intro j x _ y _
    exact (HolderLocalization.localized_bilinear T hB hD hC hK (fun x => hfb j x (mem_univ x))
      (hfz j) (hgb j) (fun x y => hfc j x (mem_univ x) y (mem_univ y)) (hgc j)).2 x y
omit [NormedSpace ℝ F] in
lemma Controlled.of_single {a : ℝ} {s : Set E} {f : E → F}
    (hf : Controlled a s (fun _ : Unit => f)) : Controlled a s (fun _ : J => f) := by
  obtain ⟨B,C,hB,hC,hfb,hfc⟩ := hf
  exact ⟨B,C,hB,hC,fun _ => hfb (),fun _ => hfc ()⟩
omit [NormedSpace ℝ F] in
lemma Controlled.congr {a : ℝ} {s : Set E} {f g : J → E → F}
    (hf : Controlled a s f) (he : ∀ j x,x∈s → f j x=g j x) : Controlled a s g := by
  obtain ⟨B,C,hB,hC,hfb,hfc⟩ := hf
  exact ⟨B,C,hB,hC,fun j x hx => he j x hx ▸ hfb j x hx,
    fun j x hx y hy => by rw [← he j x hx,← he j y hy]; exact hfc j x hx y hy⟩
end
open Set Metric
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma compact_C1 {a : ℝ} (ha : 0≤a) (ha1 : a≤1) {f : E → F}
    (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    Controlled a univ (fun _ : Unit => f) := by
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf.continuous
  obtain ⟨D,hD⟩ := hc.fderiv (𝕜:=ℝ) |>.exists_bound_of_continuous (contDiff_one_iff_fderiv.mp hf).2
  have hB0 : 0≤B := (norm_nonneg (f 0)).trans (hB 0)
  have hD0 : 0≤D := (norm_nonneg (fderiv ℝ f 0)).trans (hD 0)
  have hl : LipschitzWith ⟨D,hD0⟩ f := lipschitzWith_of_nnnorm_fderiv_le
    (hf.differentiable one_ne_zero) (fun x => hD x)
  refine ⟨B,D+2*B,hB0,by positivity,fun _ x _ => hB x,?_⟩
  intro _ x _ y _
  exact HolderLocalization.of_lipschitz_bounded hD0 hB0 ha ha1 hl.dist_le_mul hB x y
end HolderControl
namespace HessianInterpolation
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma hessian_mul {χ u : E → ℝ} (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ 2 u) (x : E) :
    hessian (fun z => χ z*u z) x=χ x • hessian u x+
      (u x • hessian χ x+(fderiv ℝ χ x).smulRight (fderiv ℝ u x)+
        (fderiv ℝ u x).smulRight (fderiv ℝ χ x)) := by
  have hdχ := (hχ.differentiable (by norm_num : (2:ℕ∞ω)≠0))
  have hdu := (hu.differentiable (by norm_num : (2:ℕ∞ω)≠0))
  have hDχ := ((hχ.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hDu := ((hu.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hh := ((hdχ x).hasFDerivAt.smul hDu).add ((hdu x).hasFDerivAt.smul hDχ)
  have heq : (fun z => χ z • fderiv ℝ u z+u z • fderiv ℝ χ z)=
      fderiv ℝ (fun z => χ z*u z) := funext fun z => (fderiv_fun_mul (hdχ z) (hdu z)).symm
  change HasFDerivAt (fun z => χ z • fderiv ℝ u z+u z • fderiv ℝ χ z) _ x at hh
  rw [heq] at hh
  unfold hessian
  rw [hh.fderiv]
  abel
end HessianInterpolation
namespace HolderControl
section
open Set Metric
open scoped InnerProductSpace
variable {E : Type*} {F : Type*} {J : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
lemma Controlled.trace (b : OrthonormalBasis ι ℝ E) {a : ℝ} {s : Set E}
    {H : J → E → E →L[ℝ] E →L[ℝ] F} {A : J → E → E →L[ℝ] E}
    (hH : Controlled a s H) (hA : Controlled a s A) :
    Controlled a s (fun j x => CoefficientTrace.trace b (H j x) (A j x)) := by
  obtain ⟨B,C,hB,hC,hHb,hHc⟩ := hH
  obtain ⟨D,K,hD,hK,hAb,hAc⟩ := hA
  refine ⟨(Fintype.card ι:ℝ)*B*D,(Fintype.card ι:ℝ)*(C*D+B*K),by positivity,by positivity,?_,?_⟩
  · intro j x hx
    exact (CoefficientTrace.norm_bound b _ _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hHb j x hx) (Nat.cast_nonneg _)) (hAb j x hx) (norm_nonneg _) (by positivity))
  · intro j x hx y hy
    have hHxy : ‖H j x-H j y‖≤C*dist x y^a := by simpa only [dist_eq_norm] using hHc j x hx y hy
    have hAxy : ‖A j x-A j y‖≤K*dist x y^a := by simpa only [dist_eq_norm] using hAc j x hx y hy
    refine (CoefficientTrace.variation b _ _ _ _).trans ?_
    have h1 := mul_le_mul hHxy (hAb j x hx) (norm_nonneg _) (by positivity : 0≤C*dist x y^a)
    have h2 := mul_le_mul (hHb j y hy) hAxy (norm_nonneg _) hB
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg _)).trans_eq (by ring)
end
section
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
variable {E : Type*} {J : Type*} {J' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Controlled.reindex {F : Type*} [NormedAddCommGroup F] {a : ℝ} {s : Set E}
    {f : J → E → F} (hf : Controlled a s f) (i : J' → J) :
    Controlled a s (fun j => f (i j)) := by
  obtain ⟨B,C,hB,hC,hfb,hfc⟩ := hf
  exact ⟨B,C,hB,hC,fun j => hfb (i j),fun j => hfc (i j)⟩
theorem localized_family (b : OrthonormalBasis ι ℝ E) (A0 : E →L[ℝ] E)
    (hA0 : ∀ x:E,x≠0 → 0<⟪x,A0 x⟫_ℝ) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    ∃ e : ℝ,0<e ∧ ∀ (u : J → E → ℝ) (A : J → E → E →L[ℝ] E)
      (χ : E → ℝ) (s t : Set E),
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ⊆s →
      IsOpen t → (∀ x∈t,χ x=1) → (∀ j,ContDiff ℝ 2 (u j)) →
      (∀ j x,‖A0-A j x‖≤e) → Controlled a univ A →
      Controlled a s u → Controlled a s (fun j => fderiv ℝ (u j)) →
      Controlled a s (fun j x => CoefficientTrace.trace b (HessianInterpolation.hessian (u j) x) (A j x)) →
      (∀ j,Controlled a s (fun _ : Unit => HessianInterpolation.hessian (u j))) →
      Controlled a t (fun j => HessianInterpolation.hessian (u j)) := by
  obtain ⟨e,he,hsch⟩ := CompactMollification.real_variable_schauder b A0 hA0 ha ha1
  refine ⟨e,he,?_⟩
  intro u A χ s t hχ hc hs ht htχ hu hclose hA hub hDu hP hFinite
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by decide)
  have hχc : Controlled a univ (fun _ : J => χ) :=
    (compact_C1 ha.le ha1.le (hχ.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | exact le_top | simp)) hc).of_single
  have hDχ : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hD2χ : ContDiff ℝ ∞ (HessianInterpolation.hessian χ) := hDχ.fderiv_right (by simp)
  have hDχc : Controlled a univ (fun _ : J => fderiv ℝ χ) :=
    (compact_C1 ha.le ha1.le (hDχ.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | exact le_top | simp)) (hc.fderiv ℝ)).of_single
  have hD2χc : Controlled a univ (fun _ : J => HessianInterpolation.hessian χ) :=
    (compact_C1 ha.le ha1.le (hD2χ.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | exact le_top | simp)) ((hc.fderiv ℝ).fderiv ℝ)).of_single
  have hz (x : E) (hx : x∉s) : χ x=0 := image_eq_zero_of_notMem_tsupport (fun hh => hx (hs hh))
  have hDz (x : E) (hx : x∉s) : fderiv ℝ χ x=0 :=
    fderiv_of_notMem_tsupport ℝ (fun hh => hx (hs hh))
  have hD2z (x : E) (hx : x∉s) : HessianInterpolation.hessian χ x=0 :=
    fderiv_of_notMem_tsupport ℝ (fun hh => hx (hs (tsupport_fderiv_subset ℝ hh)))
  let w : J → E → ℝ := fun j x => χ x*u j x
  let R : J → E → E →L[ℝ] E →L[ℝ] ℝ := fun j x =>
    u j x • HessianInterpolation.hessian χ x+(fderiv ℝ χ x).smulRight (fderiv ℝ (u j) x)+
      (fderiv ℝ (u j) x).smulRight (fderiv ℝ χ x)
  have hwc : Controlled a univ w :=
    hχc.localized_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ => hz) hub
  have hR : Controlled a univ R := by
    have h1 := hD2χc.localized_bilinear (ContinuousLinearMap.lsmul ℝ ℝ).flip (fun _ => hD2z) hub
    have h2 := hDχc.localized_bilinear (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)) (fun _ => hDz) hDu
    have h3 := hDχc.localized_bilinear (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).flip (fun _ => hDz) hDu
    exact (h1.add h2).add h3
  have hprod (j : J) (x : E) : HessianInterpolation.hessian (w j) x=
      χ x • HessianInterpolation.hessian (u j) x+R j x :=
    HessianInterpolation.hessian_mul hχ2 (hu j) x
  have hPw : Controlled a univ (fun j x => CoefficientTrace.trace b (HessianInterpolation.hessian (w j) x) (A j x)) := by
    have h1 := hχc.localized_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ => hz) hP
    have h2 := hR.trace b hA
    apply (h1.add h2).congr
    intro j x _
    change χ x*CoefficientTrace.trace b (HessianInterpolation.hessian (u j) x) (A j x)+
      CoefficientTrace.trace b (R j x) (A j x)=_
    rw [hprod]
    simp only [CoefficientTrace.trace,add_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_add_distrib]
  have hwFinite (j : J) : Controlled a univ (fun _ : Unit => HessianInterpolation.hessian (w j)) := by
    have h1 := (hχc.reindex (fun _ : Unit => j)).localized_bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
      (fun _ => hz) (hFinite j)
    exact (h1.add (hR.reindex (fun _ : Unit => j))).congr (fun _ x _ => (hprod j x).symm)
  obtain ⟨B,C,hB,hC,hwb,_⟩ := hwc
  obtain ⟨D,M,hD,hM,_,hAc⟩ := hA
  obtain ⟨P,N,hP0,hN,_,hPwc⟩ := hPw
  obtain ⟨U,hU,hUniform⟩ := hsch M B N hM hB hN
  have hw2 (j : J) : ContDiff ℝ 2 (w j) := hχ2.mul (hu j)
  have hwH (j : J) : ∀ x y,dist (HessianInterpolation.hessian (w j) x)
      (HessianInterpolation.hessian (w j) y)≤U*dist x y^a := by
    obtain ⟨Bj,S,hBj,hS,_,hSj⟩ := hwFinite j
    exact hUniform (w j) (A j) hc.mul_right (hw2 j)
      (fun x => hwb j x (mem_univ x)) (hclose j)
      (fun x y => hAc j x (mem_univ x) y (mem_univ y))
      (fun x y => hPwc j x (mem_univ x) y (mem_univ y))
      ⟨S,hS,fun x y => hSj () x (mem_univ x) y (mem_univ y)⟩
  have heq (j : J) (x : E) (hx : x∈t) :
      HessianInterpolation.hessian (w j) x=HessianInterpolation.hessian (u j) x := by
    have hev : w j =ᶠ[𝓝 x] u j := by
      filter_upwards [ht.eventually_mem hx] with y hy
      simp only [w,htχ y hy,one_mul]
    exact hev.fderiv.fderiv_eq
  refine ⟨2*B+4*U*2^a,U,by positivity,hU,?_,?_⟩
  · intro j x hx
    change ‖HessianInterpolation.hessian (u j) x‖≤_
    rw [← heq j x hx]
    have hh := HessianInterpolation.norm_bound (hw2 j) hB hU ha.le (by norm_num : (0:ℝ)<1)
      (fun x => hwb j x (mem_univ x)) (hwH j) x
    simpa using hh
  · intro j x hx y hy
    change dist (HessianInterpolation.hessian (u j) x) (HessianInterpolation.hessian (u j) y)≤_
    rw [← heq j x hx,← heq j y hy]
    exact hwH j x y
end
section
open Set Metric
variable {E : Type*} {F : Type*} {G : Type*} {H : Type*} {J : Type*} [PseudoMetricSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
omit [NormedSpace ℝ F] in
lemma Controlled.mono {a:ℝ} {s t:Set E} {f:J→E→F} (hf:Controlled a s f) (ht:t⊆s) :
    Controlled a t f := by
  obtain ⟨B,C,hB,hC,hb,hc⟩ := hf
  exact ⟨B,C,hB,hC,fun j x hx => hb j x (ht hx),fun j x hx y hy => hc j x (ht hx) y (ht hy)⟩
omit [NormedSpace ℝ F] in
lemma const (a:ℝ) (s:Set E) (v:F) : Controlled a s (fun _:J => fun _:E => v) := by
  exact ⟨‖v‖,0,norm_nonneg _,le_rfl,fun _ _ _ => le_rfl,by simp⟩
omit [NormedSpace ℝ F] in
lemma Controlled.sub {a:ℝ} {s:Set E} {f g:J→E→F} (hf:Controlled a s f)
    (hg:Controlled a s g) : Controlled a s (fun j x => f j x-g j x) := by
  obtain ⟨B,C,hB,hC,hb,hc⟩ := hf
  obtain ⟨D,K,hD,hK,hd,hk⟩ := hg
  refine ⟨B+D,C+K,by positivity,by positivity,?_,?_⟩
  · intro j x hx
    exact (norm_sub_le _ _).trans (add_le_add (hb j x hx) (hd j x hx))
  · intro j x hx y hy
    exact (dist_sub_sub_le _ _ _ _).trans ((add_le_add (hc j x hx y hy) (hk j x hx y hy)).trans_eq (by ring))
lemma Controlled.linear (T:F→L[ℝ]G) {a:ℝ} {s:Set E} {f:J→E→F}
    (hf:Controlled a s f) : Controlled a s (fun j x => T (f j x)) := by
  obtain ⟨B,C,hB,hC,hb,hc⟩ := hf
  refine ⟨‖T‖*B,‖T‖*C,by positivity,by positivity,?_,?_⟩
  · intro j x hx
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb j x hx) (norm_nonneg _))
  · intro j x hx y hy
    rw [dist_eq_norm,← map_sub]
    exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm] using hc j x hx y hy) (norm_nonneg T)).trans_eq (by ring))
lemma Controlled.bilinear (T:F→L[ℝ]G→L[ℝ]H) {a:ℝ} {s:Set E} {f:J→E→F} {g:J→E→G}
    (hf:Controlled a s f) (hg:Controlled a s g) : Controlled a s (fun j x => T (f j x) (g j x)) := by
  obtain ⟨B,C,hB,hC,hb,hc⟩ := hf
  obtain ⟨D,K,hD,hK,hd,hk⟩ := hg
  refine ⟨‖T‖*B*D,‖T‖*(B*K+D*C),by positivity,by positivity,?_,?_⟩
  · intro j x hx
    exact (T.le_opNorm₂ _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (hb j x hx) (norm_nonneg T)) (hd j x hx) (norm_nonneg _) (by positivity))
  · intro j x hx y hy
    exact HolderLocalization.bilinear_holder T hB hD hC (hb j) (hd j) (hc j) (hk j) x hx y hy
end
section
open Set Metric
variable {E : Type*} {F : Type*} {J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma extend_field {a e:ℝ} (ha:0≤a) (ha1:a≤1) (he:0≤e)
    (A0:F) (A:J→E→F) (ψ:E→ℝ) (s t:Set E)
    (hψ:ContDiff ℝ 1 ψ) (hc:HasCompactSupport ψ) (hz:∀x,x∉s → ψ x=0)
    (hb:∀x,‖ψ x‖≤1) (h1:∀x∈t,ψ x=1)
    (hA:Controlled a s A) (hclose:∀ j x,x∈s → ‖A0-A j x‖≤e) :
    ∃ B:J→E→F,Controlled a univ B ∧ (∀j x,‖A0-B j x‖≤e) ∧
      ∀j x,x∈t → B j x=A j x := by
  let B:J→E→F := fun j x => A0+ψ x • (A j x-A0)
  have hpc : Controlled a univ (fun _:J => ψ) := (compact_C1 ha ha1 hψ hc).of_single
  have hAc := hA.sub (const a s A0)
  have hBc : Controlled a univ B := (const a univ A0).add
    (hpc.localized_bilinear (ContinuousLinearMap.lsmul ℝ ℝ) (fun _ => hz) hAc)
  refine ⟨B,hBc,?_,?_⟩
  · intro j x
    by_cases hx:x∈s
    · have heq : A0-B j x= -(ψ x • (A j x-A0)) := by dsimp only [B]; abel
      rw [heq,norm_neg,norm_smul]
      have hdist : ‖A j x-A0‖≤e := by rw [norm_sub_rev]; exact hclose j x hx
      exact (mul_le_mul (hb x) hdist (norm_nonneg _) zero_le_one).trans_eq (one_mul e)
    · simpa only [B,hz x hx,zero_smul,add_zero,sub_self,norm_zero] using he
  · intro j x hx
    simp only [B,h1 x hx,one_smul,add_sub_cancel]
end
section
open Set Metric Filter
open scoped ContDiff InnerProductSpace Topology
variable {E : Type*} {J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι]
theorem interior_family (b : OrthonormalBasis ι ℝ E) (A0 : E →L[ℝ] E)
    (hA0 : ∀ x:E,x≠0 → 0<⟪x,A0 x⟫_ℝ) {a : ℝ} (ha : 0<a) (ha1 : a<1) :
    ∃ e : ℝ,0<e ∧ ∀ (u : J → E → ℝ) (A : J → E → E →L[ℝ] E)
      (ψ χ : E → ℝ) (s s₀ t : Set E),
      ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ⊆s₀ →
      ContDiff ℝ 1 ψ → HasCompactSupport ψ → (∀x,x∉s → ψ x=0) →
      (∀x,‖ψ x‖≤1) → (∀x∈s₀,ψ x=1) → s₀⊆s →
      IsOpen t → (∀ x∈t,χ x=1) → (∀ j,ContDiff ℝ 2 (u j)) →
      (∀ j x,x∈s → ‖A0-A j x‖≤e) → Controlled a s A →
      Controlled a s u → Controlled a s (fun j => fderiv ℝ (u j)) →
      Controlled a s (fun j x => CoefficientTrace.trace b (HessianInterpolation.hessian (u j) x) (A j x)) →
      (∀ j,Controlled a s (fun _ : Unit => HessianInterpolation.hessian (u j))) →
      Controlled a t (fun j => HessianInterpolation.hessian (u j)) := by
  obtain ⟨e,he,hsch⟩ := localized_family (J:=J) b A0 hA0 ha ha1
  refine ⟨e,he,?_⟩
  intro u A ψ χ s s₀ t hχ hc hcs hψ hpc hpz hpb hp1 hs ht h1 hu hclose hA hub hDu hP hF
  obtain ⟨B,hB,hBc,hBe⟩ := extend_field ha.le ha1.le he.le A0 A ψ s s₀ hψ hpc hpz hpb hp1 hA hclose
  apply hsch u B χ s₀ t hχ hc hcs ht h1 hu hBc hB (hub.mono hs) (hDu.mono hs)
  · exact (hP.mono hs).congr (fun j x hx => by rw [hBe j x hx])
  · exact fun j => (hF j).mono hs
end
open Set Metric
open scoped ContDiff InnerProductSpace
variable {E : Type*} {J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι:Type*} [Fintype ι]
theorem interior_ball (b:OrthonormalBasis ι ℝ E) (A0:E→L[ℝ]E)
    (hA0:∀x:E,x≠0 → 0<⟪x,A0 x⟫_ℝ) {a:ℝ} (ha:0<a) (ha1:a<1) :
    ∃e:ℝ,0<e ∧ ∀(c:E) (r:ℝ),0<r → ∀(u:J→E→ℝ) (A:J→E→E→L[ℝ]E),
      (∀j,ContDiff ℝ 2 (u j)) → (∀j x,x∈ball c r → ‖A0-A j x‖≤e) →
      Controlled a (ball c r) A → Controlled a (ball c r) u →
      Controlled a (ball c r) (fun j => fderiv ℝ (u j)) →
      Controlled a (ball c r) (fun j x => CoefficientTrace.trace b (HessianInterpolation.hessian (u j) x) (A j x)) →
      (∀j,Controlled a (ball c r) (fun _:Unit => HessianInterpolation.hessian (u j))) →
      Controlled a (ball c (r/4)) (fun j => HessianInterpolation.hessian (u j)) := by
  obtain ⟨e,he,hs⟩ := interior_family (J:=J) b A0 hA0 ha ha1
  refine ⟨e,he,?_⟩
  intro c r hr u A hu hc hA hU hDu hP hF
  let ψ:ContDiffBump c := ⟨r/2,3*r/4,by positivity,by linarith⟩
  let χ:ContDiffBump c := ⟨r/4,r/3,by positivity,by linarith⟩
  apply hs u A ψ χ (ball c r) (ball c (r/2)) (ball c (r/4)) χ.contDiff χ.hasCompactSupport
  · rw [χ.tsupport_eq]
    intro x hx
    exact mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by dsimp only [χ]; linarith))
  · exact ψ.contDiff
  · exact ψ.hasCompactSupport
  · intro x hx
    exact ψ.zero_of_le_dist (by dsimp only [ψ]; have hh:=not_lt.mp (mt mem_ball.mpr hx); linarith)
  · intro x
    rw [Real.norm_eq_abs,abs_of_nonneg ψ.nonneg]
    exact ψ.le_one
  · intro x hx
    exact ψ.one_of_mem_closedBall (mem_closedBall.mpr (mem_ball.mp hx).le)
  · exact ball_subset_ball (by linarith)
  · exact isOpen_ball
  · intro x hx
    exact χ.one_of_mem_closedBall (mem_closedBall.mpr (mem_ball.mp hx).le)
  · exact hu
  · exact hc
  · exact hA
  · exact hU
  · exact hDu
  · exact hP
  · exact hF
end HolderControl
end
noncomputable section
namespace HessianTrace
section
open Matrix InnerProductSpace
open scoped InnerProductSpace ContDiff Matrix.Norms.Elementwise
variable {E : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
lemma scalar_hessian {u : E → ℝ} (hu : ContDiff ℝ 2 u) (x v w : E) :
    HessianInterpolation.hessian u x v w=⟪fderiv ℝ (gradient u) x v,w⟫_ℝ := by
  have hg : ContDiff ℝ 1 (gradient u) :=
    (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp (hu.fderiv_right (by norm_num))
  have h := (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
    ((hg.differentiable one_ne_zero x).hasFDerivAt)
  change HasFDerivAt ((toDual ℝ E) ∘ gradient u)
    ((toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (gradient u) x)) x at h
  rw [toDual_comp_gradient] at h
  have he := congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T v w) h.fderiv
  exact he
lemma trace_eq_matrix {u : E → ℝ} (hu : ContDiff ℝ 2 u) (b : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] E) (x : E) :
    CoefficientTrace.trace b (HessianInterpolation.hessian u x) A=
      (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap *
        LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient u) x).toLinearMap).trace := by
  rw [← LinearMap.toMatrix_mul,← LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  rw [LinearMap.trace_mul_comm,LinearMap.trace_eq_sum_inner _ b]
  unfold CoefficientTrace.trace
  apply Finset.sum_congr rfl
  intro i _
  rw [show HessianInterpolation.hessian u x (b i) (A (b i))=
      HessianInterpolation.hessian u x (A (b i)) (b i) from
        hu.contDiffAt.isSymmSndFDerivAt (by norm_num) _ _]
  rw [scalar_hessian hu]
  exact real_inner_comm _ _
local instance : TopologicalSpace (Matrix ι ι ℝ) :=
  (inferInstance : PseudoMetricSpace (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
public def fromMatrix (b : OrthonormalBasis ι ℝ E) : Matrix ι ι ℝ ≃L[ℝ] E →L[ℝ] E :=
  ((LinearMap.toMatrix b.toBasis b.toBasis).symm.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
lemma fromMatrix_toMatrix (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) :
    fromMatrix b (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap)=A := by
  change LinearMap.toContinuousLinearMap ((LinearMap.toMatrix b.toBasis b.toBasis).symm
    ((LinearMap.toMatrix b.toBasis b.toBasis) A.toLinearMap))=A
  rw [LinearEquiv.symm_apply_apply]
  rfl
omit [Fintype ι] [DecidableEq ι] in
lemma hessian_clm {u : E → ℝ} (hu : ContDiff ℝ 2 u) (x : E) :
    HessianInterpolation.hessian u x=
      (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ (gradient u) x) := by
  ext v w
  exact scalar_hessian hu x v w
lemma holder_transfer {u : E → ℝ} (hu : ContDiff ℝ 2 u) (b : OrthonormalBasis ι ℝ E)
    (x y : E) :
    dist (HessianInterpolation.hessian u x) (HessianInterpolation.hessian u y)≤
      ‖(toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap‖*‖(fromMatrix b).toContinuousLinearMap‖*
      dist (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient u) x).toLinearMap)
        (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient u) y).toLinearMap) := by
  rw [dist_eq_norm (HessianInterpolation.hessian u x) (HessianInterpolation.hessian u y),
    hessian_clm hu,hessian_clm hu,← ContinuousLinearMap.comp_sub]
  have hnorm := ContinuousLinearMap.opNorm_comp_le
    (toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
    (fderiv ℝ (gradient u) x-fderiv ℝ (gradient u) y)
  have hm := (fromMatrix b).toContinuousLinearMap.le_opNorm
    (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient u) x).toLinearMap-
      LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient u) y).toLinearMap)
  simp only [ContinuousLinearEquiv.coe_coe,map_sub,fromMatrix_toMatrix] at hm
  exact hnorm.trans ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans_eq (by rw [dist_eq_norm]; ring))
end
open Matrix Set InnerProductSpace
open scoped InnerProductSpace Matrix.Norms.Elementwise
variable {E : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
local instance : TopologicalSpace (Matrix ι ι ℝ) :=
  (inferInstance : PseudoMetricSpace (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
lemma toMatrix_fromMatrix (b:OrthonormalBasis ι ℝ E) (M:Matrix ι ι ℝ) :
    LinearMap.toMatrix b.toBasis b.toBasis (fromMatrix b M).toLinearMap=M := by
  change (LinearMap.toMatrix b.toBasis b.toBasis) ((LinearMap.toMatrix b.toBasis b.toBasis).symm M)=M
  exact LinearEquiv.apply_symm_apply _ _
lemma inner_pos_fromMatrix (b:OrthonormalBasis ι ℝ E) {M:Matrix ι ι ℝ} (hM:M.PosDef)
    (v:E) (hv:v≠0) : 0<⟪v,fromMatrix b M v⟫_ℝ := by
  have hcoord:(b.toBasis.repr v:ι→ℝ)≠0 := by
    intro he
    have hz:b.toBasis.repr v=0 := DFunLike.coe_injective he
    exact hv (b.toBasis.repr.injective (by simpa using hz))
  have hh := hM.dotProduct_mulVec_pos hcoord
  rw [← toMatrix_fromMatrix b M,LinearMap.toMatrix_mulVec_repr] at hh
  have he (w:E) : (b.toBasis.repr w:ι→ℝ)=WithLp.ofLp (b.repr w) := by
    ext i
    exact b.coe_toBasis_repr_apply w i
  rw [he v] at hh
  change 0<star (b.repr v).ofLp ⬝ᵥ (b.toBasis.repr (fromMatrix b M v):ι→ℝ) at hh
  rw [he (fromMatrix b M v)] at hh
  have hi := b.repr.inner_map_map v (fromMatrix b M v)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
  simp only [star_trivial] at hh hi
  rw [dotProduct_comm] at hi
  rwa [hi] at hh
end HessianTrace
section
open Matrix
open scoped ContDiff Matrix.Norms.Elementwise
namespace LogDetSegment
section
open Matrix Set Filter MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : TopologicalSpace (Matrix ι ι ℝ) := (inferInstance : PseudoMetricSpace (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
public def segmentMatrix (A B : (Matrix ι ι ℝ)) (t : ℝ) : (Matrix ι ι ℝ) := A+t • (B-A)
omit [Fintype ι] [DecidableEq ι] in
lemma segment_pos {A B : (Matrix ι ι ℝ)} (hA : A.PosDef) (hB : B.PosDef) {t : ℝ}
    (ht : t∈Icc (0:ℝ) 1) : (segmentMatrix A B t).PosDef := by
  have heq : segmentMatrix A B t=(1-t) • A+t • B := by
    unfold segmentMatrix
    module
  rw [heq]
  by_cases ht1 : t=1
  · simpa only [ht1,sub_self,zero_smul,one_smul,zero_add] using hB
  · exact (hA.smul (sub_pos.mpr (lt_of_le_of_ne ht.2 ht1))).add_posSemidef
      (hB.posSemidef.smul ht.1)
omit [DecidableEq ι] in
lemma segment_continuous (A B : (Matrix ι ι ℝ)) : Continuous (segmentMatrix A B) := by
  unfold segmentMatrix
  fun_prop
lemma segment_inverse_continuous {A B : (Matrix ι ι ℝ)} (hA : A.PosDef) (hB : B.PosDef) :
    ContinuousOn (fun t => (segmentMatrix A B t)⁻¹) (Icc (0:ℝ) 1) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.comp (x:=t) _ (segment_continuous A B).continuousAt
  apply continuousAt_matrix_inv
  simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ (segment_pos hA hB ht).det_pos.ne'
lemma hasDerivAt_logdet_segment {A B : (Matrix ι ι ℝ)} {t : ℝ}
    (hd : (segmentMatrix A B t).det≠0) :
    HasDerivAt (fun s => Real.log (segmentMatrix A B s).det)
      (((segmentMatrix A B t)⁻¹*(B-A)).trace) t := by
  have hQ : HasDerivAt (segmentMatrix A B) (B-A) t := by
    change HasDerivAt (fun s:ℝ => A+s • (B-A)) (B-A) t
    simpa only [segmentMatrix,id_eq,one_smul] using
      (((hasDerivAt_id t).smul_const (B-A)).const_add A)
  have hD := (MomentDifferential.detMultilinear.hasFDerivAt (segmentMatrix A B t)).comp_hasDerivAt t hQ
  have hlog := hD.log hd
  rw [MomentDifferential.det_linearDeriv] at hlog
  change HasDerivAt (fun s => Real.log (segmentMatrix A B s).det)
    (((segmentMatrix A B t).adjugate*(B-A)).trace/(segmentMatrix A B t).det) t at hlog
  have heq : (((segmentMatrix A B t)⁻¹*(B-A)).trace)=
      ((segmentMatrix A B t).adjugate*(B-A)).trace/(segmentMatrix A B t).det := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,div_eq_mul_inv]
    ring
  rw [heq]
  exact hlog
public def meanInverse (A B : (Matrix ι ι ℝ)) : (Matrix ι ι ℝ) := ∫ t in (0:ℝ)..1,(segmentMatrix A B t)⁻¹
public def traceRight (D : (Matrix ι ι ℝ)) : (Matrix ι ι ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => (M*D).trace
      map_add' := by intro M N; simp only [Matrix.add_mul,Matrix.trace_add]
      map_smul' := by intro c M; simp only [Matrix.smul_mul,Matrix.trace_smul,RingHom.id_apply] }
lemma logdet_difference {A B : (Matrix ι ι ℝ)} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det-Real.log A.det=(meanInverse A B*(B-A)).trace := by
  have hc := segment_inverse_continuous hA hB
  have hi : IntervalIntegrable (fun t => (segmentMatrix A B t)⁻¹) volume (0:ℝ) 1 :=
    (show ContinuousOn (fun t => (segmentMatrix A B t)⁻¹) (uIcc (0:ℝ) 1) by simpa using hc).intervalIntegrable
  have htr : Continuous (fun M : (Matrix ι ι ℝ) => (M*(B-A)).trace) := (traceRight (B-A)).continuous
  have hitr : IntervalIntegrable (fun t => ((segmentMatrix A B t)⁻¹*(B-A)).trace) volume (0:ℝ) 1 := (show ContinuousOn (fun t => ((segmentMatrix A B t)⁻¹*(B-A)).trace) (uIcc (0:ℝ) 1) by
    simpa only [Function.comp_def,uIcc_of_le (by norm_num : (0:ℝ)≤1)] using htr.comp_continuousOn hc).intervalIntegrable
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=0) (b:=1) (fun t ht => hasDerivAt_logdet_segment (segment_pos hA hB (by simpa using ht)).det_pos.ne') hitr
  have hend0 : segmentMatrix A B 0=A := by simp [segmentMatrix]
  have hend1 : segmentMatrix A B 1=B := by simp [segmentMatrix]
  rw [hend0,hend1] at hft
  rw [← hft]
  exact (traceRight (B-A)).intervalIntegral_comp_comm hi
end
section
open Matrix Set Filter MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : TopologicalSpace (Matrix ι ι ℝ) := (inferInstance : PseudoMetricSpace (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
omit [DecidableEq ι] in
lemma matrix_norm_mul (A B : (Matrix ι ι ℝ)) : ‖A*B‖≤(Fintype.card ι:ℝ)*‖A‖*‖B‖ := by
  apply Matrix.norm_le_iff (by positivity) |>.mpr
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k,‖A i k*B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k:ι,‖A‖*‖B‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
lemma inverse_sub {A B : (Matrix ι ι ℝ)} (hA : A.det≠0) (hB : B.det≠0) :
    A⁻¹-B⁻¹=A⁻¹*(B-A)*B⁻¹ := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB),
    Matrix.mul_one,A.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hA),Matrix.one_mul]
lemma inverse_lipschitz {A B : (Matrix ι ι ℝ)} (hA : A.det≠0) (hB : B.det≠0) {C : ℝ}
    (hC : 0≤C) (hAC : ‖A⁻¹‖≤C) (hBC : ‖B⁻¹‖≤C) :
    dist A⁻¹ B⁻¹≤(Fintype.card ι:ℝ)^2*C^2*dist A B := by
  rw [dist_eq_norm,inverse_sub hA hB]
  have h1 := matrix_norm_mul (A⁻¹*(B-A)) B⁻¹
  have h2 := matrix_norm_mul A⁻¹ (B-A)
  calc
    _ ≤ (Fintype.card ι:ℝ)*((Fintype.card ι:ℝ)*C*‖B-A‖)*C :=
      h1.trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAC (Nat.cast_nonneg _)) (norm_nonneg _))) (Nat.cast_nonneg _))
        hBC (norm_nonneg _) (by positivity))
    _ = _ := by rw [← dist_eq_norm,dist_comm]; ring
lemma mean_inverse_dist {A B C D : (Matrix ι ι ℝ)} (hA : A.PosDef) (hB : B.PosDef)
    (hC : C.PosDef) (hD : D.PosDef) {S : ℝ}
    (hb : ∀ t∈Icc (0:ℝ) 1,dist (segmentMatrix A B t)⁻¹ (segmentMatrix C D t)⁻¹≤S) :
    dist (meanInverse A B) (meanInverse C D)≤S := by
  have hi1 : IntervalIntegrable (fun t => (segmentMatrix A B t)⁻¹) volume (0:ℝ) 1 :=
    (show ContinuousOn (fun t => (segmentMatrix A B t)⁻¹) (uIcc (0:ℝ) 1) by
      simpa using segment_inverse_continuous hA hB).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => (segmentMatrix C D t)⁻¹) volume (0:ℝ) 1 :=
    (show ContinuousOn (fun t => (segmentMatrix C D t)⁻¹) (uIcc (0:ℝ) 1) by
      simpa using segment_inverse_continuous hC hD).intervalIntegrable
  rw [dist_eq_norm,meanInverse,meanInverse,← intervalIntegral.integral_sub hi1 hi2]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (fun t ht => (show ‖(segmentMatrix A B t)⁻¹-(segmentMatrix C D t)⁻¹‖≤S from
      by simpa only [dist_eq_norm] using hb t ⟨(by simpa using ht.1.le),(by simpa using ht.2)⟩))
  simpa using hi
end
open Matrix Set Metric MeasureTheory
open scoped Matrix.Norms.Elementwise Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : TopologicalSpace (Matrix ι ι ℝ) := (inferInstance : PseudoMetricSpace (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
omit [DecidableEq ι] in
lemma segment_dist (A B C D : (Matrix ι ι ℝ)) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    dist (segmentMatrix A B t) (segmentMatrix C D t)≤(1-t)*dist A C+t*dist B D := by
  have he : segmentMatrix A B t-segmentMatrix C D t=(1-t) • (A-C)+t • (B-D) := by
    unfold segmentMatrix; module
  rw [dist_eq_norm,he]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1,
    ← dist_eq_norm,← dist_eq_norm]
lemma mean_inverse_holder {E : Type*} [PseudoMetricSpace E] {H : E → (Matrix ι ι ℝ)}
    {s : Set E} (hpos : ∀ x∈s,(H x).PosDef) {B C a : ℝ} (hB : 0≤B)
    (hH : ∀ x∈s,∀ y∈s,dist (H x) (H y)≤C*dist x y^a)
    (hb : ∀ x∈s,∀ y∈s,∀ t∈Icc (0:ℝ) 1,‖(segmentMatrix (H x) (H y) t)⁻¹‖≤B)
    {x x' y y' : E} (hx : x∈s) (hx' : x'∈s) (hy : y∈s) (hy' : y'∈s)
    (hd : dist x' y'=dist x y) :
    dist (meanInverse (H x) (H x')) (meanInverse (H y) (H y'))≤
      (Fintype.card ι:ℝ)^2*B^2*C*dist x y^a := by
  apply mean_inverse_dist (hpos x hx) (hpos x' hx') (hpos y hy) (hpos y' hy')
  intro t ht
  have hs : dist (segmentMatrix (H x) (H x') t) (segmentMatrix (H y) (H y') t)≤C*dist x y^a := by
    refine (segment_dist _ _ _ _ ht).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hH x hx y hy) (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left (hH x' hx' y' hy') ht.1
    rw [hd] at h2
    calc
      _ ≤ (1-t)*(C*dist x y^a)+t*(C*dist x y^a) := add_le_add h1 h2
      _ = _ := by ring
  have h1 := inverse_lipschitz (segment_pos (hpos x hx) (hpos x' hx') ht).det_pos.ne'
    (segment_pos (hpos y hy) (hpos y' hy') ht).det_pos.ne' hB (hb x hx x' hx' t ht) (hb y hy y' hy' t ht)
  exact h1.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))
lemma mean_inverse_self (A : (Matrix ι ι ℝ)) : meanInverse A A=A⁻¹ := by
  simp [meanInverse,segmentMatrix]
lemma mean_inverse_close {A B M : (Matrix ι ι ℝ)} (hA : A.PosDef) (hB : B.PosDef) (hM : M.PosDef)
    {D e : ℝ} (hD : 0≤D) (hbound : ∀ t∈Icc (0:ℝ) 1,‖(segmentMatrix A B t)⁻¹‖≤D)
    (hMbound : ‖M⁻¹‖≤D) (hAe : dist A M≤e) (hBe : dist B M≤e) :
    dist (meanInverse A B) M⁻¹≤(Fintype.card ι:ℝ)^2*D^2*e := by
  rw [← mean_inverse_self M]
  apply mean_inverse_dist hA hB hM hM
  intro t ht
  have hs : segmentMatrix M M t=M := by simp [segmentMatrix]
  rw [hs]
  have hb : dist (segmentMatrix A B t) M≤e := by
    have hh := segment_dist A B M M ht
    rw [hs] at hh
    have h1 := mul_le_mul_of_nonneg_left hAe (sub_nonneg.mpr ht.2)
    have h2 := mul_le_mul_of_nonneg_left hBe ht.1
    exact hh.trans ((add_le_add h1 h2).trans_eq (by ring))
  exact (inverse_lipschitz (segment_pos hA hB ht).det_pos.ne' hM.det_pos.ne' hD
    (hbound t ht) hMbound).trans (mul_le_mul_of_nonneg_left hb (by positivity))
end LogDetSegment
end
namespace LogDetSegment
open Matrix Set Metric MeasureTheory
open scoped Matrix.Norms.Elementwise Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : TopologicalSpace (Matrix ι ι ℝ) := (inferInstance : PseudoMetricSpace (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
lemma mean_inverse_norm {A B:(Matrix ι ι ℝ)} {D:ℝ}
    (hD:∀t∈Icc (0:ℝ) 1,‖(segmentMatrix A B t)⁻¹‖≤D) :
    ‖meanInverse A B‖≤D := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (fun t ht => hD t ⟨by simpa using ht.1.le,by simpa using ht.2⟩)
  simpa only [meanInverse,sub_zero,abs_one,mul_one] using hi
lemma compact_segment_inverse_bound {X:Type*} [TopologicalSpace X]
    {K:Set X} (hK:IsCompact K) {H:X→(Matrix ι ι ℝ)} (hH:Continuous H)
    (hp:∀x∈K,(H x).PosDef) :
    ∃ D:ℝ,0≤D ∧ ∀x∈K,∀y∈K,∀t∈Icc (0:ℝ) 1,
      ‖(segmentMatrix (H x) (H y) t)⁻¹‖≤D := by
  let S:Set (X×X×ℝ) := K ×ˢ (K ×ˢ Icc 0 1)
  let M:X×X×ℝ→(Matrix ι ι ℝ) := fun p => segmentMatrix (H p.1) (H p.2.1) p.2.2
  have hS:IsCompact S := hK.prod (hK.prod isCompact_Icc)
  have hM:Continuous M := by dsimp only [M,segmentMatrix]; fun_prop
  have hMi:ContinuousOn (fun p => (M p)⁻¹) S := by
    intro p hpS
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_matrix_inv (M p) ?_).comp hM.continuousAt
    have hd : (M p).det≠0 := (segment_pos (hp p.1 hpS.1) (hp p.2.1 hpS.2.1) hpS.2.2).det_pos.ne'
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd
  obtain ⟨D,hD⟩ := (hS.image_of_continuousOn hMi).isBounded.exists_norm_le
  refine ⟨max D 0,le_max_right _ _,?_⟩
  intro x hx y hy t ht
  exact (hD _ (mem_image_of_mem _ (show (x,y,t)∈S from ⟨hx,hy,ht⟩))).trans (le_max_left _ _)
end LogDetSegment
namespace HolderControl
open Set Metric
variable {E : Type*} {F : Type*} {J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma compact_convex_C1 {a:ℝ} (ha:0≤a) (ha1:a≤1) {K:Set E} (hK:IsCompact K)
    (hconv:Convex ℝ K) {f:E→F} (hf:ContDiff ℝ 1 f) :
    Controlled a K (fun _:J => f) := by
  obtain ⟨B,hB⟩ := (hK.image hf.continuous).isBounded.exists_norm_le
  obtain ⟨D,hD⟩ := (hK.image (contDiff_one_iff_fderiv.mp hf).2).isBounded.exists_norm_le
  let B₀ := max B 0
  let D₀ := max D 0
  have hB₀ : 0≤B₀ := le_max_right _ _
  have hD₀ : 0≤D₀ := le_max_right _ _
  have hb (x:E) (hx:x∈K) : ‖f x‖≤B₀ := (hB _ (mem_image_of_mem f hx)).trans (le_max_left _ _)
  have hd (x:E) (hx:x∈K) : ‖fderiv ℝ f x‖≤D₀ := (hD _ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  have hl : LipschitzOnWith ⟨D₀,hD₀⟩ f K :=
    hconv.lipschitzOnWith_of_nnnorm_fderiv_le (fun x _ => hf.differentiable one_ne_zero x)
      (fun x hx => hd x hx)
  have hls : ∀x y:K,dist (f x) (f y)≤D₀*dist x y := fun x y => hl.dist_le_mul x x.prop y y.prop
  refine ⟨B₀,D₀+2*B₀,hB₀,by positivity,fun _ => hb,?_⟩
  intro _ x hx y hy
  exact HolderLocalization.of_lipschitz_bounded hD₀ hB₀ ha ha1 hls (fun x:K => hb x x.prop) ⟨x,hx⟩ ⟨y,hy⟩
end HolderControl
namespace LogDetSegment
open Matrix Set Metric
open scoped Matrix.Norms.Elementwise Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : TopologicalSpace (Matrix ι ι ℝ) := (inferInstance : PseudoMetricSpace (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma local_mean_control (T:(Matrix ι ι ℝ)→L[ℝ]F) {H:E→(Matrix ι ι ℝ)} (hH:Continuous H)
    (hp:∀x,(H x).PosDef) {c:E} {R C a:ℝ} (hR:0<R) (hC:0≤C)
    (hhold:∀x∈ball c R,∀y∈ball c R,dist (H x) (H y)≤C*dist x y^a)
    {e:ℝ} (he:0<e) :
    ∃r:ℝ,0<r ∧ r≤R/4 ∧
      HolderControl.Controlled a (ball c r)
        (fun v:{v:E // ‖v‖<r} => fun x => T (meanInverse (H x) (H (x+v.val)))) ∧
      ∀v:{v:E // ‖v‖<r},∀x∈ball c r,
        ‖T ((H c)⁻¹)-T (meanInverse (H x) (H (x+v.val)))‖≤e := by
  obtain ⟨D,hD,hDb⟩ := compact_segment_inverse_bound (isCompact_closedBall c R) hH (fun x _ => hp x)
  let K:ℝ := ‖T‖*(Fintype.card ι:ℝ)^2*D^2
  have hK:0≤K := by dsimp only [K]; positivity
  let δ:ℝ := e/(1+K)
  have hδ:0<δ := div_pos he (by positivity)
  obtain ⟨d,hd,hnear⟩ := Metric.continuousAt_iff.mp (hH.continuousAt (x:=c)) δ hδ
  let r:ℝ := min R d/4
  have hr:0<r := div_pos (lt_min hR hd) (by norm_num)
  have hrR:r≤R/4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hrd:r≤d/4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hin {x:E} (hx:x∈ball c r) : x∈ball c R := mem_ball.mpr ((mem_ball.mp hx).trans_le (by linarith))
  have hxn {x:E} (hx:x∈ball c r) : dist (H x) (H c)≤δ := (hnear (by linarith [mem_ball.mp hx])).le
  have shift_dist (x v:E) : dist (x+v) c≤‖v‖+dist x c := by
    have hh := dist_triangle (x+v) x c
    simpa only [dist_eq_norm,add_sub_cancel_left] using hh
  have hshift {v x:E} (hv:‖v‖<r) (hx:x∈ball c r) : x+v∈ball c R := by
    exact mem_ball.mpr ((shift_dist x v).trans_lt (by linarith [mem_ball.mp hx]))
  have hshiftn {v x:E} (hv:‖v‖<r) (hx:x∈ball c r) : dist (H (x+v)) (H c)≤δ := by
    apply le_of_lt (hnear _)
    exact (shift_dist x v).trans_lt (by linarith [mem_ball.mp hx])
  have hTd (A B:(Matrix ι ι ℝ)) : dist (T A) (T B)≤‖T‖*dist A B := by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact T.le_opNorm _
  refine ⟨r,hr,hrR,?_,?_⟩
  · refine ⟨‖T‖*D,K*C,by positivity,by positivity,?_,?_⟩
    · intro v x hx
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (mean_inverse_norm (fun t ht => hDb x (mem_closedBall.mpr (mem_ball.mp (hin hx)).le)
          (x+v.val) (mem_closedBall.mpr (mem_ball.mp (hshift v.prop hx)).le) t ht)) (norm_nonneg T))
    · intro v x hx y hy
      have hh := mean_inverse_holder (s:=ball c R) (fun x _ => hp x) hD hhold
        (fun x hx y hy t ht => hDb x (mem_closedBall.mpr (mem_ball.mp hx).le)
          y (mem_closedBall.mpr (mem_ball.mp hy).le) t ht)
        (hin hx) (hshift v.prop hx) (hin hy) (hshift v.prop hy) (dist_add_right x y v.val)
      exact (hTd _ _).trans ((mul_le_mul_of_nonneg_left hh (norm_nonneg T)).trans_eq (by dsimp only [K]; ring))
  · intro v x hx
    have hh := mean_inverse_close (hp x) (hp (x+v.val)) (hp c) hD
      (fun t ht => hDb x (mem_closedBall.mpr (mem_ball.mp (hin hx)).le)
        (x+v.val) (mem_closedBall.mpr (mem_ball.mp (hshift v.prop hx)).le) t ht)
      (by
        have hc:c∈closedBall c R := mem_closedBall_self hR.le
        have ht := hDb c hc c hc 0 (by norm_num)
        simpa only [segmentMatrix,zero_smul,sub_zero,one_smul,add_zero] using ht)
      (hxn hx) (hshiftn v.prop hx)
    have hb : dist (T (meanInverse (H x) (H (x+v.val)))) (T ((H c)⁻¹))≤K*δ :=
      (hTd _ _).trans ((mul_le_mul_of_nonneg_left hh (norm_nonneg T)).trans_eq (by dsimp only [K]; ring))
    have hKe:K*δ≤e := by
      dsimp only [δ]
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0<1+K)]
      nlinarith
    exact (by simpa only [dist_eq_norm,norm_sub_rev] using hb :
      ‖T ((H c)⁻¹)-T (meanInverse (H x) (H (x+v.val)))‖≤K*δ).trans hKe
end LogDetSegment
namespace FiniteDifference
section
open Set Metric MeasureTheory
open scoped ContDiff
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
public def increment (g : E → F) (v x : E) : F := g (x+v)-g x
omit [CompleteSpace F] in
lemma hasDerivAt_ray {g : E → F} (hg : ContDiff ℝ 1 g) (x v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => g (x+s • v)) (fderiv ℝ g (x+t • v) v) t := by
  have hr : HasDerivAt (fun s : ℝ => x+s • v) v t := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const v).const_add x)
  exact ((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hr
omit [CompleteSpace F] in
lemma ray_integrable {g : E → F} (hg : ContDiff ℝ 1 g) (x v : E) :
    IntervalIntegrable (fun t : ℝ => fderiv ℝ g (x+t • v) v) volume (0:ℝ) 1 := by
  have hc : Continuous (fderiv ℝ g) := (contDiff_one_iff_fderiv.mp hg).2
  exact ((hc.comp (show Continuous (fun t : ℝ => x+t • v) by fun_prop)).clm_apply continuous_const).intervalIntegrable 0 1
lemma increment_integral {g : E → F} (hg : ContDiff ℝ 1 g) (x v : E) :
    increment g v x=∫ t in (0:ℝ)..1,fderiv ℝ g (x+t • v) v := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (b:=1) (fun t _ => hasDerivAt_ray hg x v t) (ray_integrable hg x v)
  simpa only [one_smul,zero_smul,add_zero,increment] using h.symm
omit [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] in
lemma ray_mem {Ω : Set E} (hΩ : Convex ℝ Ω) {x v : E} (hx : x∈Ω) (hxv : x+v∈Ω)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : x+t • v∈Ω := by
  have hh := hΩ hx hxv (sub_nonneg.mpr ht.2) ht.1 (by ring : (1-t)+t=1)
  convert hh using 1
  module
lemma increment_holder {g : E → F} (hg : ContDiff ℝ 1 g) {Ω : Set E}
    (hΩ : Convex ℝ Ω) {C a : ℝ} (_hC : 0≤C)
    (hH : ∀ x∈Ω,∀ y∈Ω,dist (fderiv ℝ g x) (fderiv ℝ g y)≤C*dist x y^a)
    {x y v : E} (hx : x∈Ω) (hy : y∈Ω) (hxv : x+v∈Ω) (hyv : y+v∈Ω) :
    dist (increment g v x) (increment g v y)≤C*‖v‖*dist x y^a := by
  rw [dist_eq_norm,increment_integral hg,increment_integral hg,← intervalIntegral.integral_sub
    (ray_integrable hg x v) (ray_integrable hg y v)]
  have hb (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      ‖fderiv ℝ g (x+t • v) v-fderiv ℝ g (y+t • v) v‖≤C*‖v‖*dist x y^a := by
    have hh := hH _ (ray_mem hΩ hx hxv ht) _ (ray_mem hΩ hy hyv ht)
    rw [dist_add_right,dist_eq_norm] at hh
    calc
      _ ≤ ‖fderiv ℝ g (x+t • v)-fderiv ℝ g (y+t • v)‖*‖v‖ :=
        (fderiv ℝ g (x+t • v)-fderiv ℝ g (y+t • v)).le_opNorm v
      _ ≤ (C*dist x y^a)*‖v‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)
      _ = _ := by ring
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (fun t ht => hb t ⟨(by simpa using ht.1.le),(by simpa using ht.2)⟩)
  simpa using hh
lemma increment_bound {g : E → F} (hg : ContDiff ℝ 1 g) {Ω : Set E}
    (hΩ : Convex ℝ Ω) {B : ℝ} (hH : ∀ x∈Ω,‖fderiv ℝ g x‖≤B)
    {x v : E} (hx : x∈Ω) (hxv : x+v∈Ω) : ‖increment g v x‖≤B*‖v‖ := by
  rw [increment_integral hg]
  have hb (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖fderiv ℝ g (x+t • v) v‖≤B*‖v‖ :=
    ((fderiv ℝ g (x+t • v)).le_opNorm v).trans (mul_le_mul_of_nonneg_right
      (hH _ (ray_mem hΩ hx hxv ht)) (norm_nonneg _))
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (fun t ht => hb t ⟨(by simpa using ht.1.le),(by simpa using ht.2)⟩)
  simpa using hh
end
open Set Metric
variable {E : Type*} {F : Type*} {J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
public def normalized (g : E → F) (v x : E) : F := ‖v‖⁻¹ • increment g v x
lemma normalized_controlled {a : ℝ} {Ω s : Set E} (hΩ : Convex ℝ Ω)
    {g : E → F} (hg : ContDiff ℝ 1 g)
    (hD : HolderControl.Controlled a Ω (fun _ : Unit => fderiv ℝ g))
    (v : J → E) (hs : s⊆Ω) (hshift : ∀ j x,x∈s → x+v j∈Ω) :
    HolderControl.Controlled a s (fun j => normalized g (v j)) := by
  obtain ⟨B,C,hB,hC,hDb,hDc⟩ := hD
  refine ⟨B,C,hB,hC,?_,?_⟩
  · intro j x hx
    change ‖normalized g (v j) x‖≤B
    by_cases hv : v j=0
    · simp only [normalized,hv,norm_zero,inv_zero,zero_smul]; exact hB
    have hn : 0<‖v j‖ := norm_pos_iff.mpr hv
    rw [normalized,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
    have hh := increment_bound hg hΩ (hDb ()) (hs hx) (hshift j x hx)
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hn.le)).trans_eq (by field_simp)
  · intro j x hx y hy
    change dist (normalized g (v j) x) (normalized g (v j) y)≤C*dist x y^a
    by_cases hv : v j=0
    · simp only [normalized,hv,norm_zero,inv_zero,zero_smul,dist_self]; positivity
    have hn : 0<‖v j‖ := norm_pos_iff.mpr hv
    rw [normalized,normalized,dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn)]
    have hh := increment_holder hg hΩ hC (hDc ()) (hs hx) (hs hy) (hshift j x hx) (hshift j y hy)
    exact (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hn.le)).trans_eq (by field_simp)
omit [CompleteSpace F] in
lemma fderiv_normalized {g : E → F} (hg : ContDiff ℝ 1 g) (v x : E) :
    fderiv ℝ (normalized g v) x=normalized (fderiv ℝ g) v x := by
  have hd := hg.differentiable one_ne_zero
  unfold normalized increment
  rw [fderiv_fun_const_smul (f := fun y => g (y+v)-g y)
    (((hd (x+v)).comp x (differentiableAt_id.add_const v)).sub (hd x)),
    fderiv_fun_sub (f := fun y => g (y+v)) (g :=g)
      ((hd (x+v)).comp x (differentiableAt_id.add_const v)) (hd x),fderiv_comp_add_right]
end FiniteDifference
namespace MomentQuotient
section
open Matrix Set InnerProductSpace
open scoped ContDiff Matrix.Norms.Elementwise InnerProductSpace
variable {E : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
local instance : TopologicalSpace (Matrix ι ι ℝ) :=
  (inferInstance : PseudoMetricSpace (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
public def quotient (u : E → ℝ) (v x : E) : ℝ := ‖v‖⁻¹*(u (x+v)-u x)
public def matrixHessian (b : OrthonormalBasis ι ℝ E) (u : E → ℝ) (x : E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient u) x).toLinearMap
public def coefficient (b : OrthonormalBasis ι ℝ E) (u : E → ℝ) (v x : E) : E →L[ℝ] E :=
  HessianTrace.fromMatrix b (LogDetSegment.meanInverse (matrixHessian b u x) (matrixHessian b u (x+v)))
omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
lemma quotient_contDiff {u : E → ℝ} (hu : ContDiff ℝ 2 u) (v : E) :
    ContDiff ℝ 2 (quotient u v) :=
  contDiff_const.mul ((hu.comp (contDiff_id.add contDiff_const)).sub hu)
omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
lemma hessian_quotient {u : E → ℝ} (hu : ContDiff ℝ 2 u) (v x : E) :
    HessianInterpolation.hessian (quotient u v) x=
      ‖v‖⁻¹ • (HessianInterpolation.hessian u (x+v)-HessianInterpolation.hessian u x) := by
  have hd := hu.differentiable (by norm_num : (2:ℕ∞ω)≠0)
  have hD := (hu.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable one_ne_zero
  have hq : fderiv ℝ (quotient u v)=fun y => ‖v‖⁻¹ • (fderiv ℝ u (y+v)-fderiv ℝ u y) := by
    funext y
    change fderiv ℝ (fun y => ‖v‖⁻¹ • (u (y+v)-u y)) y=_
    rw [fderiv_fun_const_smul (f := fun y => u (y+v)-u y) (((hd (y+v)).comp y (differentiableAt_id.add_const v)).sub (hd y)),
      fderiv_fun_sub (f := fun y => u (y+v)) (g := u) ((hd (y+v)).comp y (differentiableAt_id.add_const v)) (hd y),fderiv_comp_add_right]
  unfold HessianInterpolation.hessian
  rw [hq,fderiv_fun_const_smul (f := fun y => fderiv ℝ u (y+v)-fderiv ℝ u y) (((hD (x+v)).comp x (differentiableAt_id.add_const v)).sub (hD x)),
    fderiv_fun_sub (f := fun y => fderiv ℝ u (y+v)) (g := fderiv ℝ u) ((hD (x+v)).comp x (differentiableAt_id.add_const v)) (hD x),fderiv_comp_add_right]
lemma toMatrix_coefficient (b : OrthonormalBasis ι ℝ E) (u : E → ℝ) (v x : E) :
    LinearMap.toMatrix b.toBasis b.toBasis (coefficient b u v x).toLinearMap=
      LogDetSegment.meanInverse (matrixHessian b u x) (matrixHessian b u (x+v)) := by
  change (LinearMap.toMatrix b.toBasis b.toBasis)
    ((LinearMap.toMatrix b.toBasis b.toBasis).symm _) = _
  exact LinearEquiv.apply_symm_apply _ _
lemma equation (b : OrthonormalBasis ι ℝ E) {u V : E → ℝ} (hu : ContDiff ℝ 2 u)
    {c : ℝ} (heq : ∀ x,Real.log (matrixHessian b u x).det=V (gradient u x)+c-u x)
    (hpos : ∀ x,(matrixHessian b u x).PosDef) (v x : E) :
    CoefficientTrace.trace b (HessianInterpolation.hessian (quotient u v) x) (coefficient b u v x)=
      ‖v‖⁻¹*(V (gradient u (x+v))-V (gradient u x))-quotient u v x := by
  rw [hessian_quotient hu]
  have hsm (H : E →L[ℝ] E →L[ℝ] ℝ) (A : E →L[ℝ] E) (r : ℝ) :
      CoefficientTrace.trace b (r • H) A=r*CoefficientTrace.trace b H A := by
    simp only [CoefficientTrace.trace,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [hsm,CoefficientTrace.sub_left,HessianTrace.trace_eq_matrix hu,HessianTrace.trace_eq_matrix hu,
    toMatrix_coefficient,← Matrix.trace_sub,← Matrix.mul_sub]
  change ‖v‖⁻¹*(LogDetSegment.meanInverse (matrixHessian b u x) (matrixHessian b u (x+v))*
    (matrixHessian b u (x+v)-matrixHessian b u x)).trace=_
  rw [← LogDetSegment.logdet_difference (hpos x) (hpos (x+v)),heq,heq]
  unfold quotient
  ring
end
open Set Metric InnerProductSpace
open scoped ContDiff
variable {E : Type*} {J : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
lemma quotient_normalized (u:E→ℝ) (v:E) : quotient u v=FiniteDifference.normalized u v := rfl
omit [Fintype ι] [DecidableEq ι] in
lemma derivative_gradient {u:E→ℝ} (hu:ContDiff ℝ 2 u) (x:E) :
    fderiv ℝ (gradient u) x=(toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (HessianInterpolation.hessian u x) := by
  exact ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
    (((hu.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable one_ne_zero x).hasFDerivAt)).fderiv
omit [Fintype ι] [DecidableEq ι] in
lemma source_derivative_controlled {u V:E→ℝ} (hu:ContDiff ℝ 2 u) (hV:ContDiff ℝ 2 V)
    {a:ℝ} (ha:0≤a) (ha1:a≤1) {K:Set E} (hK:IsCompact K) (hconv:Convex ℝ K)
    (hH:HolderControl.Controlled a K (fun _:Unit => HessianInterpolation.hessian u)) :
    HolderControl.Controlled a K (fun _:Unit => fderiv ℝ (fun x => V (gradient u x)-u x)) := by
  have hDu:ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hgu:ContDiff ℝ 1 (gradient u) := (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp hDu
  have hDV:ContDiff ℝ 1 (fun x => fderiv ℝ V (gradient u x)) :=
    (hV.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).comp hgu
  have hDuc:HolderControl.Controlled a K (fun _:Unit => fderiv ℝ u) :=
    HolderControl.compact_convex_C1 ha ha1 hK hconv hDu
  have hDVc:HolderControl.Controlled a K (fun _:Unit => fun x => fderiv ℝ V (gradient u x)) :=
    HolderControl.compact_convex_C1 ha ha1 hK hconv hDV
  have hDgc:HolderControl.Controlled a K (fun _:Unit => fderiv ℝ (gradient u)) := by
    have hh := hH.linear ((ContinuousLinearMap.compL ℝ E (E→L[ℝ]ℝ) E)
      (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    exact hh.congr (fun _ x _ => (derivative_gradient hu x).symm)
  have hc := (hDVc.bilinear (ContinuousLinearMap.compL ℝ E E ℝ) hDgc).sub hDuc
  apply hc.congr
  intro _ x _
  exact (((hV.differentiable (by norm_num : (2:ℕ∞ω)≠0) (gradient u x)).hasFDerivAt.comp x
    ((hgu.differentiable one_ne_zero x).hasFDerivAt)).sub
      ((hu.differentiable (by norm_num : (2:ℕ∞ω)≠0) x).hasFDerivAt)).fderiv.symm
omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
lemma normalized_hessian_finite {u:E→ℝ} (hu:ContDiff ℝ 2 u) {a:ℝ} {K s:Set E}
    (hH:HolderControl.Controlled a K (fun _:Unit => HessianInterpolation.hessian u))
    (hs:s⊆K) (v:E) (hshift:∀x∈s,x+v∈K) :
    HolderControl.Controlled a s (fun _:Unit => HessianInterpolation.hessian (quotient u v)) := by
  obtain ⟨B,C,hB,hC,hb,hc⟩ := hH
  have hshiftC:HolderControl.Controlled a s (fun _:Unit => fun x => HessianInterpolation.hessian u (x+v)) := by
    refine ⟨B,C,hB,hC,fun _ x hx => hb () (x+v) (hshift x hx),?_⟩
    intro _ x hx y hy
    simpa only [dist_add_right] using hc () (x+v) (hshift x hx) (y+v) (hshift y hy)
  have hbase:HolderControl.Controlled a s (fun _:Unit => HessianInterpolation.hessian u) :=
    (show HolderControl.Controlled a K (fun _:Unit => HessianInterpolation.hessian u) from
      ⟨B,C,hB,hC,hb,hc⟩).mono hs
  have hdiff := (hshiftC.sub hbase).linear ((ContinuousLinearMap.lsmul ℝ ℝ) ‖v‖⁻¹)
  exact hdiff.congr (fun _ x _ => (hessian_quotient hu v x).symm)
lemma data (b:OrthonormalBasis ι ℝ E) {u V:E→ℝ} (hu:ContDiff ℝ 2 u) (hV:ContDiff ℝ 2 V)
    {c:ℝ} (heq:∀x,Real.log (matrixHessian b u x).det=V (gradient u x)+c-u x)
    (hpos:∀x,(matrixHessian b u x).PosDef) {a:ℝ} (ha:0<a) (ha1:a<1)
    {K s:Set E} (hK:IsCompact K) (hconv:Convex ℝ K) (hs:s⊆K)
    (hH:HolderControl.Controlled a K (fun _:Unit => HessianInterpolation.hessian u))
    (v:J→E) (hshift:∀j x,x∈s → x+v j∈K) :
    HolderControl.Controlled a s (fun j => quotient u (v j)) ∧
    HolderControl.Controlled a s (fun j => fderiv ℝ (quotient u (v j))) ∧
    HolderControl.Controlled a s (fun j x => CoefficientTrace.trace b
      (HessianInterpolation.hessian (quotient u (v j)) x) (coefficient b u (v j) x)) ∧
    ∀j,HolderControl.Controlled a s (fun _:Unit => HessianInterpolation.hessian (quotient u (v j))) := by
  have hu1:ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hDu:ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hDuc:HolderControl.Controlled a K (fun _:Unit => fderiv ℝ u) :=
    HolderControl.compact_convex_C1 ha.le ha1.le hK hconv hDu
  have hQ := FiniteDifference.normalized_controlled hconv hu1 hDuc v hs hshift
  have hDQ := FiniteDifference.normalized_controlled hconv hDu hH v hs hshift
  have hg:ContDiff ℝ 1 (fun x => V (gradient u x)-u x) :=
    ((hV.of_le (by norm_num : (1:ℕ∞ω)≤2)).comp
      ((toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp hDu)).sub hu1
  have hsource := FiniteDifference.normalized_controlled hconv hg
    (source_derivative_controlled hu hV ha.le ha1.le hK hconv hH) v hs hshift
  refine ⟨hQ,?_,?_,fun j => normalized_hessian_finite hu hH hs (v j) (hshift j)⟩
  · exact hDQ.congr (fun j x _ => (FiniteDifference.fderiv_normalized hu1 (v j) x).symm)
  · apply hsource.congr
    intro j x _
    rw [equation b hu heq hpos]
    unfold FiniteDifference.normalized FiniteDifference.increment quotient
    simp only [smul_eq_mul]
    ring
end MomentQuotient
namespace AEDerivativeLocal
open Filter Set Metric MeasureTheory
open scoped Topology NNReal
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
lemma increment_bound {g : E → F} {Ω : Set E} {L : ℝ≥0} (hg : LipschitzOnWith L g Ω)
    (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) (A : E →L[ℝ] F) {e : ℝ}
    (_he : 0≤e) (ha : ∀ᵐ z ∂μ,z∈Ω → DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z-A‖≤e)
    {x h : E} (hx : x∈Ω) (hxh : x+h∈Ω) :
    ‖g (x+h)-g x-A h‖≤e*‖h‖ := by
  obtain ⟨ω,hω,hωv⟩ := exists_dual_vector'' ℝ (g (x+h)-g x-A h)
  let f : E → ℝ := fun z => ω (g z-A z)
  have hf : LipschitzOnWith (‖ω‖₊*(L+‖A‖₊)) f Ω :=
    ω.lipschitz.comp_lipschitzOnWith (hg.sub A.lipschitz.lipschitzOnWith)
  obtain ⟨fbar,hfbar,heq⟩ := hf.extend_real
  have hevent {z : E} (hz : z∈Ω) : fbar=ᶠ[𝓝 z] f :=
    Filter.Eventually.mono (hΩ.mem_nhds hz) (fun y hy => (heq hy).symm)
  have ha' : ∀ᵐ z ∂μ,z∈Ω → DifferentiableAt ℝ fbar z ∧ fderiv ℝ fbar z h≤e*‖h‖ := by
    filter_upwards [ha] with z hz hzΩ
    have hdg := (hz hzΩ).1.hasFDerivAt.sub A.hasFDerivAt
    have hd := (ω.hasFDerivAt.comp z hdg).congr_of_eventuallyEq (hevent hzΩ)
    refine ⟨hd.differentiableAt,?_⟩
    rw [hd.fderiv]
    change ω ((fderiv ℝ g z-A) h)≤_
    have hh := (ContinuousLinearMap.le_opNorm (fderiv ℝ g z-A) h).trans
      (mul_le_mul_of_nonneg_right (hz hzΩ).2 (norm_nonneg h))
    calc
      _ ≤ ‖ω ((fderiv ℝ g z-A) h)‖ := le_abs_self _
      _ ≤ ‖ω‖*‖(fderiv ℝ g z-A) h‖ := ω.le_opNorm _
      _ ≤ 1*(e*‖h‖) := mul_le_mul hω hh (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hh := AESlice.difference_le_ae μ hfbar hΩ hc ha' (a:=1) (by norm_num) hx
    (by simpa only [one_smul] using hxh)
  simp only [one_smul,mul_one] at hh
  rw [← heq hx,← heq hxh] at hh
  have hid : f (x+h)-f x=ω (g (x+h)-g x-A h) := by
    dsimp only [f]
    rw [← map_sub,map_add]
    congr 1
    abel
  rwa [hid,hωv] at hh
theorem hasFDerivAt_of_ae {g : E → F} {Ω : Set E} {L : ℝ≥0}
    (hg : LipschitzOnWith L g Ω) (hΩ : IsOpen Ω)
    {A : E → E →L[ℝ] F} (hA : ContinuousOn A Ω)
    (ha : ∀ᵐ z ∂μ,z∈Ω → HasFDerivAt g (A z) z) {x : E} (hx : x∈Ω) :
    HasFDerivAt g (A x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro e he
  have hAc : ContinuousAt A x := (hA x hx).continuousAt (hΩ.mem_nhds hx)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp
    ((hAc.eventually (Metric.ball_mem_nhds (A x) he)).and (hΩ.mem_nhds hx))
  have hs : ball x r⊆Ω := fun z hz => (hball (mem_ball.mp hz)).2
  have ha' : ∀ᵐ z ∂μ,z∈ball x r → DifferentiableAt ℝ g z ∧ ‖fderiv ℝ g z-A x‖≤e := by
    filter_upwards [ha] with z hz hzB
    refine ⟨(hz (hs hzB)).differentiableAt,?_⟩
    rw [(hz (hs hzB)).fderiv]
    exact le_of_lt (by simpa only [mem_ball,dist_eq_norm] using (hball (mem_ball.mp hzB)).1)
  filter_upwards [Metric.ball_mem_nhds (0:E) hr] with h hhB
  exact increment_bound μ (hg.mono hs) isOpen_ball (convex_ball _ _) (A x) he.le ha'
    (mem_ball_self hr) (by simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hhB)
end AEDerivativeLocal
namespace QuotientBootstrap
open Set Filter Metric MeasureTheory
open scoped Topology NNReal
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] in
lemma derivative_holder {g : E → F} {Ω : Set E} (hΩ : IsOpen Ω) {a U : ℝ}
    (hU : 0≤U)
    (hQ : ∀ x∈Ω,∀ y∈Ω,∀ v:E,x+v∈Ω → y+v∈Ω →
      ‖g (x+v)-g x-(g (y+v)-g y)‖≤U*‖v‖*dist x y^a)
    {x y : E} (hx : x∈Ω) (hy : y∈Ω)
    (hdx : DifferentiableAt ℝ g x) (hdy : DifferentiableAt ℝ g y) :
    dist (fderiv ℝ g x) (fderiv ℝ g y)≤U*dist x y^a := by
  rw [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound (f:=fderiv ℝ g x-fderiv ℝ g y) (by positivity)
  intro v
  have hxlim := (hdx.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have hylim := (hdy.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  have hlim := (hxlim.sub hylim).norm
  have hxev : ∀ᶠ t:ℝ in 𝓝[>] 0,x+t • v∈Ω := by
    have ht : Tendsto (fun t:ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul,add_zero] using
        ((show Continuous (fun t:ℝ => x+t • v) from by fun_prop).tendsto (0:ℝ))
    exact (ht.eventually (hΩ.mem_nhds hx)).filter_mono nhdsWithin_le_nhds
  have hyev : ∀ᶠ t:ℝ in 𝓝[>] 0,y+t • v∈Ω := by
    have ht : Tendsto (fun t:ℝ => y+t • v) (𝓝 0) (𝓝 y) := by
      simpa only [zero_smul,add_zero] using
        ((show Continuous (fun t:ℝ => y+t • v) from by fun_prop).tendsto (0:ℝ))
    exact (ht.eventually (hΩ.mem_nhds hy)).filter_mono nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [hxev,hyev,self_mem_nhdsWithin] with t hxt hyt ht
  have ht0 : 0<t := ht
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos ht0]
  have hh := mul_le_mul_of_nonneg_left (hQ x hx y hy (t • v) hxt hyt) (inv_nonneg.mpr ht0.le)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht0] at hh
  convert hh using 1
  field_simp
theorem contDiffOn_one_of_quotients (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → F} {Ω : Set E} {L : ℝ≥0} (hg : LipschitzOnWith L g Ω)
    (hΩ : IsOpen Ω) {a U : ℝ} (ha : 0<a) (hU : 0≤U)
    (hQ : ∀ x∈Ω,∀ y∈Ω,∀ v:E,x+v∈Ω → y+v∈Ω →
      ‖g (x+v)-g x-(g (y+v)-g y)‖≤U*‖v‖*dist x y^a) :
    ContDiffOn ℝ 1 g Ω ∧ ∀ x∈Ω,∀ y∈Ω,
      dist (fderiv ℝ g x) (fderiv ℝ g y)≤U*dist x y^a := by
  classical
  have hae : ∀ᵐ z ∂μ,z∈Ω → DifferentiableAt ℝ g z := by
    filter_upwards [hg.ae_differentiableWithinAt_of_mem (μ:=μ)] with z hz hzΩ
    exact (hz hzΩ).differentiableAt (hΩ.mem_nhds hzΩ)
  let G : Set Ω := {z | DifferentiableAt ℝ g z}
  have hG : Dense G := by
    have hd : Dense ((Subtype.val : Ω → E) ⁻¹' {z | z∈Ω → DifferentiableAt ℝ g z}) :=
      (Measure.dense_of_ae hae).preimage hΩ.isOpenMap_subtype_val
    have he : ((Subtype.val : Ω → E) ⁻¹' {z | z∈Ω → DifferentiableAt ℝ g z})=G := by
      ext z
      exact ⟨fun hz => hz z.prop,fun hz _ => hz⟩
    rwa [he] at hd
  let H : Ω → E →L[ℝ] F := fun z => fderiv ℝ g z
  have hGH (x : Ω) (hx : x∈G) (y : Ω) (hy : y∈G) :
      dist (H x) (H y)≤U*dist x y^a :=
    derivative_holder hΩ hU hQ x.prop y.prop hx hy
  have hp : Continuous (fun p : Ω×Ω => U*dist p.1 p.2^a) :=
    continuous_const.mul ((continuous_fst.dist continuous_snd).rpow_const (fun _ => Or.inr ha.le))
  obtain ⟨A,hAc,hArep⟩ := ContinuousEnvelope.exists_continuous_extension hG H (by
    intro c e he
    have hz : U*dist c c^a<e := by simpa only [dist_self,Real.zero_rpow ha.ne',mul_zero] using he
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp
      ((hp.continuousAt (x := (c,c))).eventually (isOpen_Iio.mem_nhds hz))
    refine ⟨r,hr,?_⟩
    intro x hx hxc y hy hyc
    exact (hGH x hx y hy).trans_lt (hb (y := (x,y)) (by simpa only [Prod.dist_eq] using max_lt hxc hyc)))
  let Abar : E → E →L[ℝ] F := fun z => if hz:z∈Ω then A ⟨z,hz⟩ else 0
  have hAbar (z : Ω) : Abar z=A z := by simp only [Abar,dif_pos z.prop]
  have hAcbar : ContinuousOn Abar Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z:Ω => Abar z)
    simpa only [hAbar] using hAc
  have haA : ∀ᵐ z ∂μ,z∈Ω → HasFDerivAt g (Abar z) z := by
    filter_upwards [hae] with z hz hzΩ
    rw [show Abar z=A ⟨z,hzΩ⟩ from hAbar ⟨z,hzΩ⟩,hArep ⟨z,hzΩ⟩ (hz hzΩ)]
    exact (hz hzΩ).hasFDerivAt
  have hd (z : E) (hz : z∈Ω) := AEDerivativeLocal.hasFDerivAt_of_ae μ hg hΩ hAcbar haA hz
  have hc : ContDiffOn ℝ 1 g Ω := by
    change ContDiffOn ℝ (0+1) g Ω
    apply (contDiffOn_succ_iff_fderiv_of_isOpen hΩ).mpr
    refine ⟨fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,(by simp),?_⟩
    rw [contDiffOn_zero]
    exact hAcbar.congr (fun z hz => (hd z hz).fderiv)
  refine ⟨hc,?_⟩
  intro x hx y hy
  exact derivative_holder hΩ hU hQ hx hy (hd x hx).differentiableAt (hd y hy).differentiableAt
end QuotientBootstrap
namespace FiniteDifference
open Set Metric MeasureTheory
open scoped ContDiff NNReal
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
theorem C1_of_controlled_normalized (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → F} {c : E} {r a : ℝ} (_hr : 0<r) (ha : 0<a)
    (hQ : HolderControl.Controlled a (ball c r)
      (fun v : {v:E // ‖v‖<2*r} => normalized g v.val)) :
    ContDiffOn ℝ 1 g (ball c r) ∧ ∃ U:ℝ,0≤U ∧ ∀ x∈ball c r,∀ y∈ball c r,
      dist (fderiv ℝ g x) (fderiv ℝ g y)≤U*dist x y^a := by
  obtain ⟨B,U,hB,hU,hb,hc⟩ := hQ
  have hsmall {x y:E} (hx:x∈ball c r) (hy:y∈ball c r) : ‖y-x‖<2*r := by
    rw [← dist_eq_norm]
    exact (dist_triangle y c x).trans_lt (by rw [dist_comm c x]; linarith [mem_ball.mp hy,mem_ball.mp hx])
  have hnorm (v x:E) : g (x+v)-g x=‖v‖ • normalized g v x := by
    by_cases hv:v=0
    · simp [hv,normalized,increment]
    · simp only [normalized,increment,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv),one_smul]
  have hLip : LipschitzOnWith ⟨B,hB⟩ g (ball c r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hh := hb ⟨y-x,hsmall hx hy⟩ x hx
    have he : x+(y-x)=y := by abel
    change dist (g x) (g y)≤B*dist x y
    rw [dist_comm (g x)]
    conv_lhs => rw [dist_eq_norm]
    calc
      ‖g y-g x‖=‖y-x‖*‖normalized g (y-x) x‖ := by
        conv_lhs => rw [← he,hnorm]
        rw [norm_smul,Real.norm_eq_abs,abs_norm]
      _ ≤ ‖y-x‖*B := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = B*dist x y := by rw [← dist_eq_norm,dist_comm y x,mul_comm]
  have hinc : ∀ x∈ball c r,∀ y∈ball c r,∀ v:E,x+v∈ball c r → y+v∈ball c r →
      ‖g (x+v)-g x-(g (y+v)-g y)‖≤U*‖v‖*dist x y^a := by
    intro x hx y hy v hxv _
    have hv : ‖v‖<2*r := by simpa only [add_sub_cancel_left] using hsmall hx hxv
    have hh := hc ⟨v,hv⟩ x hx y hy
    rw [hnorm v x,hnorm v y,← smul_sub,norm_smul,Real.norm_eq_abs,abs_norm]
    exact (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hh)
      (norm_nonneg v)).trans_eq (by rw [← dist_eq_norm]; ring)
  obtain ⟨h1,h2⟩ := QuotientBootstrap.contDiffOn_one_of_quotients μ hLip isOpen_ball ha hU hinc
  exact ⟨h1,U,hU,h2⟩
end FiniteDifference
namespace MomentQuotient
open Set Metric InnerProductSpace
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
variable {E : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [DecidableEq ι]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : TopologicalSpace (Matrix ι ι ℝ) :=
  (inferInstance : PseudoMetricSpace (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
theorem C3_local (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    (b:OrthonormalBasis ι ℝ E) {u V:E→ℝ} (hu:ContDiff ℝ 2 u) (hV:ContDiff ℝ 2 V)
    {d:ℝ} (heq:∀x,Real.log (matrixHessian b u x).det=V (gradient u x)+d-u x)
    (hp:∀x,(matrixHessian b u x).PosDef) {a C R:ℝ} {c:E}
    (ha:0<a) (ha1:a<1) (hC:0≤C) (hR:0<R)
    (hhold:∀x∈ball c R,∀y∈ball c R,dist (matrixHessian b u x) (matrixHessian b u y)≤C*dist x y^a) :
    ∃r:ℝ,0<r ∧ ContDiffOn ℝ 3 u (ball c r) ∧
      ∃U:ℝ,0≤U ∧ ∀x∈ball c r,∀y∈ball c r,
        dist (fderiv ℝ (HessianInterpolation.hessian u) x)
          (fderiv ℝ (HessianInterpolation.hessian u) y)≤U*dist x y^a := by
  let A₀ := HessianTrace.fromMatrix b ((matrixHessian b u c)⁻¹)
  have hA₀:∀x:E,x≠0 → 0<⟪x,A₀ x⟫_ℝ :=
    HessianTrace.inner_pos_fromMatrix b (hp c).inv
  obtain ⟨e,he,hs⟩ := HolderControl.interior_ball (J:={v:E // ‖v‖<1}) b A₀ hA₀ ha ha1
  have hgu:ContDiff ℝ 1 (gradient u) :=
    (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp (hu.fderiv_right (by norm_num))
  have hHm:Continuous (matrixHessian b u) := by
    have hc := (HessianTrace.fromMatrix b).symm.continuous.comp
      (contDiff_one_iff_fderiv.mp hgu).2
    change Continuous (⇑(HessianTrace.fromMatrix b).symm ∘ fderiv ℝ (gradient u))
    exact hc
  obtain ⟨r,hr,hrR,hA,hclose⟩ := LogDetSegment.local_mean_control
    (HessianTrace.fromMatrix b).toContinuousLinearMap hHm hp hR hC hhold he
  let v : {v:E // ‖v‖<1} → E := fun w => r • w.val
  have hv (w:{v:E // ‖v‖<1}) : ‖v w‖<r := by
    dsimp only [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    nlinarith [w.prop]
  let K := closedBall c (R/2)
  have hKr : ball c r⊆K := by
    intro x hx
    exact mem_closedBall.mpr (by linarith [mem_ball.mp hx])
  have hshift (w:{v:E // ‖v‖<1}) (x:E) (hx:x∈ball c r) : x+v w∈K := by
    have hb := dist_triangle (x+v w) x c
    rw [dist_eq_norm (x+v w) x,add_sub_cancel_left] at hb
    exact mem_closedBall.mpr (by linarith [mem_ball.mp hx,hv w])
  have hHK:HolderControl.Controlled a K (fun _:Unit => HessianInterpolation.hessian u) := by
    have hhc:Continuous (HessianInterpolation.hessian u) :=
      ((contDiff_one_iff_fderiv.mp (hu.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2))).2)
    obtain ⟨B,hB⟩ := (isCompact_closedBall c (R/2)).exists_bound_of_continuousOn hhc.continuousOn
    let D := ‖(toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap‖*
      ‖(HessianTrace.fromMatrix b).toContinuousLinearMap‖
    have hD:0≤D := by dsimp only [D]; positivity
    refine ⟨max 0 B,D*C,le_max_left _ _,mul_nonneg hD hC,?_,?_⟩
    · exact fun _ x hx => (hB x hx).trans (le_max_right _ _)
    · intro _ x hx y hy
      have hxR:x∈ball c R := mem_ball.mpr (by linarith [mem_closedBall.mp hx])
      have hyR:y∈ball c R := mem_ball.mpr (by linarith [mem_closedBall.mp hy])
      exact (HessianTrace.holder_transfer hu b x y).trans
        ((mul_le_mul_of_nonneg_left (hhold x hxR y hyR) hD).trans_eq (by dsimp only [D]; ring))
  obtain ⟨hQ,hDQ,hPQ,hHQ⟩ := data b hu hV heq hp ha ha1
    (isCompact_closedBall c (R/2)) (convex_closedBall c (R/2)) hKr hHK v hshift
  have hAr:HolderControl.Controlled a (ball c r) (fun w => coefficient b u (v w)) :=
    hA.reindex (fun w => ⟨v w,hv w⟩)
  have hQr := hs c r hr (fun w => quotient u (v w)) (fun w => coefficient b u (v w))
    (fun w => quotient_contDiff hu (v w)) (fun w x hx => hclose ⟨v w,hv w⟩ x hx)
    hAr hQ hDQ hPQ hHQ
  have hsmall (w:{w:E // ‖w‖<2*(r/4)}) : ‖r⁻¹ • w.val‖<1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    apply (inv_mul_lt_iff₀ hr).2
    nlinarith [w.prop]
  have hnorm:HolderControl.Controlled a (ball c (r/4))
      (fun w:{w:E // ‖w‖<2*(r/4)} => FiniteDifference.normalized (HessianInterpolation.hessian u) w.val) := by
    have hh := hQr.reindex (fun w:{w:E // ‖w‖<2*(r/4)} => ⟨r⁻¹ • w.val,hsmall w⟩)
    apply hh.congr
    intro w x _
    rw [hessian_quotient hu]
    simp only [v,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    rfl
  obtain ⟨hC1,U,hU,hUH⟩ := FiniteDifference.C1_of_controlled_normalized μ
    (by positivity : 0<r/4) ha hnorm
  have hC2:ContDiffOn ℝ 2 (fderiv ℝ u) (ball c (r/4)) := by
    rw [show (2:ℕ∞ω)=1+1 from by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨(hu.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable one_ne_zero |>.differentiableOn,by simp,hC1⟩
  have hC3:ContDiffOn ℝ 3 u (ball c (r/4)) := by
    rw [show (3:ℕ∞ω)=2+1 from by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨(hu.differentiable (by norm_num : (2:ℕ∞ω)≠0)).differentiableOn,by simp,hC2⟩
  exact ⟨r/4,by positivity,hC3,U,hU,hUH⟩
end MomentQuotient
namespace CoefficientTrace
open scoped InnerProductSpace
variable {E : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
public def bilinear (b:OrthonormalBasis ι ℝ E) :
    (E→L[ℝ]E→L[ℝ]ℝ) →L[ℝ] (E→L[ℝ]E) →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun (H:E→L[ℝ]E→L[ℝ]ℝ) (A:E→L[ℝ]E) => trace b H A)
    (by intros; simp only [trace,add_apply,Finset.sum_add_distrib])
    (by intros; simp only [trace,_root_.smul_apply,smul_eq_mul,Finset.mul_sum])
    (by intros; simp only [trace,add_apply,map_add,Finset.sum_add_distrib])
    (by intros; simp only [trace,_root_.smul_apply,map_smul,smul_eq_mul,Finset.mul_sum])).mkContinuous₂
      (Fintype.card ι) (norm_bound b)
lemma bilinear_apply (b:OrthonormalBasis ι ℝ E) (H:E→L[ℝ]E→L[ℝ]ℝ) (A:E→L[ℝ]E) :
    bilinear b H A=trace b H A := rfl
end CoefficientTrace
namespace LinearSchauder
open Set Metric InnerProductSpace MomentQuotient
open scoped ContDiff InnerProductSpace
variable {E : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq ι] in
lemma quotient_equation (b:OrthonormalBasis ι ℝ E) {u S:E→ℝ} {A:E→E→L[ℝ]E}
    (hu:ContDiff ℝ 2 u) (heq:∀x,CoefficientTrace.trace b (HessianInterpolation.hessian u x) (A x)=S x)
    (v x:E) :
    CoefficientTrace.trace b (HessianInterpolation.hessian (quotient u v) x) (A x)=
      FiniteDifference.normalized S v x-CoefficientTrace.trace b (HessianInterpolation.hessian u (x+v))
        (FiniteDifference.normalized A v x) := by
  rw [hessian_quotient hu]
  change CoefficientTrace.bilinear b (‖v‖⁻¹ • (_-_)) (A x)=_
  rw [map_smul,map_sub]
  change ‖v‖⁻¹*(CoefficientTrace.trace b (HessianInterpolation.hessian u (x+v)) (A x)-
    CoefficientTrace.trace b (HessianInterpolation.hessian u x) (A x))=_
  rw [heq]
  unfold FiniteDifference.normalized FiniteDifference.increment
  change _=‖v‖⁻¹*(S (x+v)-S x)-CoefficientTrace.bilinear b
    (HessianInterpolation.hessian u (x+v)) (‖v‖⁻¹ • (A (x+v)-A x))
  rw [map_smul,map_sub]
  change _=‖v‖⁻¹*(S (x+v)-S x)-‖v‖⁻¹*
    (CoefficientTrace.trace b (HessianInterpolation.hessian u (x+v)) (A (x+v))-
      CoefficientTrace.trace b (HessianInterpolation.hessian u (x+v)) (A x))
  rw [heq]
  ring
omit [DecidableEq ι] in
theorem C3_local (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    (b:OrthonormalBasis ι ℝ E) {u S:E→ℝ} {A:E→E→L[ℝ]E}
    (hu:ContDiff ℝ 2 u) (hA:ContDiff ℝ 1 A) (hS:ContDiff ℝ 1 S)
    (heq:∀x,CoefficientTrace.trace b (HessianInterpolation.hessian u x) (A x)=S x)
    {c:E} (hp:∀x:E,x≠0 → 0<⟪x,A c x⟫_ℝ) {R a:ℝ} (hR:0<R) (ha:0<a) (ha1:a<1)
    (hH:HolderControl.Controlled a (closedBall c R) (fun _:Unit => HessianInterpolation.hessian u))
    (hDA:HolderControl.Controlled a (closedBall c R) (fun _:Unit => fderiv ℝ A))
    (hDS:HolderControl.Controlled a (closedBall c R) (fun _:Unit => fderiv ℝ S)) :
    ∃r:ℝ,0<r ∧ ContDiffOn ℝ 3 u (ball c r) ∧
      ∃U:ℝ,0≤U ∧ ∀x∈ball c r,∀y∈ball c r,
        dist (fderiv ℝ (HessianInterpolation.hessian u) x)
          (fderiv ℝ (HessianInterpolation.hessian u) y)≤U*dist x y^a := by
  obtain ⟨e,he,hs⟩ := HolderControl.interior_ball (J:={v:E // ‖v‖<1}) b (A c) hp ha ha1
  obtain ⟨d,hd,hnear⟩ := Metric.continuousAt_iff.mp (hA.continuous.continuousAt (x:=c)) e he
  let r:ℝ:=min R d/4
  have hr:0<r := div_pos (lt_min hR hd) (by norm_num)
  have hrR:r≤R/4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hrd:r≤d/4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let v:{v:E // ‖v‖<1}→E := fun w=>r • w.val
  have hv (w:{v:E // ‖v‖<1}) : ‖v w‖<r := by
    dsimp only [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    nlinarith [w.prop]
  have hKr : ball c r⊆closedBall c R := by
    intro x hx
    exact mem_closedBall.mpr (by linarith [mem_ball.mp hx])
  have hshift (w:{v:E // ‖v‖<1}) (x:E) (hx:x∈ball c r) : x+v w∈closedBall c R := by
    have hb := dist_triangle (x+v w) x c
    rw [dist_eq_norm (x+v w) x,add_sub_cancel_left] at hb
    exact mem_closedBall.mpr (by linarith [mem_ball.mp hx,hv w])
  have hDuc := HolderControl.compact_convex_C1 (J:=Unit) ha.le ha1.le
    (isCompact_closedBall c R) (convex_closedBall c R)
    (hu.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2))
  have hQ := FiniteDifference.normalized_controlled (convex_closedBall c R)
    (hu.of_le (by norm_num : (1:ℕ∞ω)≤2)) hDuc v hKr hshift
  have hDQ := FiniteDifference.normalized_controlled (convex_closedBall c R)
    (hu.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)) hH v hKr hshift
  have hSQ := FiniteDifference.normalized_controlled (convex_closedBall c R) hS hDS v hKr hshift
  have hAQ := FiniteDifference.normalized_controlled (convex_closedBall c R) hA hDA v hKr hshift
  have hHshift:HolderControl.Controlled a (ball c r)
      (fun w x => HessianInterpolation.hessian u (x+v w)) := by
    obtain ⟨B,C,hB,hC,hb,hc⟩ := hH
    refine ⟨B,C,hB,hC,fun w x hx => hb () (x+v w) (hshift w x hx),?_⟩
    intro w x hx y hy
    simpa only [dist_add_right] using hc () (x+v w) (hshift w x hx) (y+v w) (hshift w y hy)
  have hP := hSQ.sub (hHshift.bilinear (CoefficientTrace.bilinear b) hAQ)
  have hAc := HolderControl.compact_convex_C1 (J:=Unit) ha.le ha1.le
    (isCompact_closedBall c R) (convex_closedBall c R) hA
  have hQr := hs c r hr (fun w => quotient u (v w)) (fun _ x => A x)
    (fun w => quotient_contDiff hu (v w)) (fun _ x hx => by
      rw [← dist_eq_norm,dist_comm]
      exact (hnear (by linarith [mem_ball.mp hx])).le)
    (hAc.mono hKr).of_single
    (hQ.congr (fun _ _ _ => rfl))
    (hDQ.congr (fun w x _ => (FiniteDifference.fderiv_normalized
      (hu.of_le (by norm_num : (1:ℕ∞ω)≤2)) (v w) x).symm))
    (hP.congr (fun w x _ => (quotient_equation b hu heq (v w) x).symm))
    (fun w => normalized_hessian_finite hu hH hKr (v w) (hshift w))
  have hsmall (w:{w:E // ‖w‖<2*(r/4)}) : ‖r⁻¹ • w.val‖<1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    apply (inv_mul_lt_iff₀ hr).2
    nlinarith [w.prop]
  have hnorm:HolderControl.Controlled a (ball c (r/4))
      (fun w:{w:E // ‖w‖<2*(r/4)} => FiniteDifference.normalized (HessianInterpolation.hessian u) w.val) := by
    have hh := hQr.reindex (fun w:{w:E // ‖w‖<2*(r/4)} => ⟨r⁻¹ • w.val,hsmall w⟩)
    apply hh.congr
    intro w x _
    rw [hessian_quotient hu]
    simp only [v,smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
    rfl
  obtain ⟨hC1,U,hU,hUH⟩ := FiniteDifference.C1_of_controlled_normalized μ
    (by positivity : 0<r/4) ha hnorm
  have hC2:ContDiffOn ℝ 2 (fderiv ℝ u) (ball c (r/4)) := by
    rw [show (2:ℕ∞ω)=1+1 from by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨(hu.fderiv_right (by norm_num : (1:ℕ∞ω)+1≤2)).differentiable one_ne_zero |>.differentiableOn,by simp,hC1⟩
  have hC3:ContDiffOn ℝ 3 u (ball c (r/4)) := by
    rw [show (3:ℕ∞ω)=2+1 from by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨(hu.differentiable (by norm_num : (2:ℕ∞ω)≠0)).differentiableOn,by simp,hC2⟩
  exact ⟨r/4,by positivity,hC3,U,hU,hUH⟩
end LinearSchauder
end
noncomputable section
namespace HolderJets
open Set Metric
open scoped ContDiff
universe u
variable {E F G H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
public def Local (f:E→F) : Prop := ∀c:E,∃a r:ℝ,0<a ∧ a<1 ∧ 0<r ∧
  HolderControl.Controlled a (closedBall c r) (fun _:Unit => f)
lemma Local.of_C1 {f:E→F} (hf:ContDiff ℝ 1 f) : Local f := by
  intro c
  exact ⟨1/2,1,by norm_num,by norm_num,by norm_num,
    HolderControl.compact_convex_C1 (by norm_num) (by norm_num)
      (isCompact_closedBall c 1) (convex_closedBall c 1) hf⟩
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
lemma restrict_exponent {f:E→F} {a d r R:ℝ} {c:E} (hd:0≤d) (hda:d≤a)
    (hr:r≤R) (hr1:r≤1/2)
    (hf:HolderControl.Controlled a (closedBall c R) (fun _:Unit => f)) :
    HolderControl.Controlled d (closedBall c r) (fun _:Unit => f) := by
  obtain ⟨B,C,hB,hC,hb,hc⟩ := hf
  have sub:closedBall c r⊆closedBall c R := closedBall_subset_closedBall hr
  refine ⟨B,C,hB,hC,fun j x hx=>hb j x (sub hx),?_⟩
  intro j x hx y hy
  apply (hc j x (sub hx) y (sub hy)).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow_of_exponent_ge' dist_nonneg _ hd hda
  have ht := dist_triangle x c y
  rw [dist_comm c y] at ht
  linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] in
lemma Local.common {f:E→F} {g:E→G} (hf:Local f) (hg:Local g) (c:E) :
    ∃a r:ℝ,0<a ∧ a<1 ∧ 0<r ∧
      HolderControl.Controlled a (closedBall c r) (fun _:Unit=>f) ∧
      HolderControl.Controlled a (closedBall c r) (fun _:Unit=>g) := by
  obtain ⟨a,R,ha,ha1,hR,hf⟩ := hf c
  obtain ⟨d,S,hd,_,hS,hg⟩ := hg c
  refine ⟨min a d,min (min R S) (1/2),lt_min ha hd,
    (min_le_left _ _).trans_lt ha1,lt_min (lt_min hR hS) (by norm_num),?_,?_⟩
  · exact restrict_exponent (le_of_lt (lt_min ha hd)) (min_le_left _ _)
      ((min_le_left _ _).trans (min_le_left _ _)) (min_le_right _ _) hf
  · exact restrict_exponent (le_of_lt (lt_min ha hd)) (min_le_right _ _)
      ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) hg
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Local.linear (T:F→L[ℝ]G) {f:E→F} (hf:Local f) : Local (fun x=>T (f x)) := by
  intro c
  obtain ⟨a,r,ha,ha1,hr,hf⟩ := hf c
  exact ⟨a,r,ha,ha1,hr,hf.linear T⟩
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
lemma Local.add {f g:E→F} (hf:Local f) (hg:Local g) : Local (fun x=>f x+g x) := by
  intro c
  obtain ⟨a,r,ha,ha1,hr,hf,hg⟩ := hf.common hg c
  exact ⟨a,r,ha,ha1,hr,hf.add hg⟩
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Local.bilinear (T:F→L[ℝ]G→L[ℝ]H) {f:E→F} {g:E→G}
    (hf:Local f) (hg:Local g) : Local (fun x=>T (f x) (g x)) := by
  intro c
  obtain ⟨a,r,ha,ha1,hr,hf,hg⟩ := hf.common hg c
  exact ⟨a,r,ha,ha1,hr,hf.bilinear T hg⟩
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Local.comp_C1 {f:E→F} {g:F→G} (hc:Continuous f) (hf:Local f)
    (hg:∀x,ContDiffAt ℝ 1 g (f x)) : Local (g∘f) := by
  intro c
  obtain ⟨a,R,ha,ha1,hR,B,C,hB,hC,hb,hholder⟩ := hf c
  obtain ⟨K,t,ht,hK⟩ := (hg c).exists_lipschitzOnWith
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds ht)
  let s:=min R r/2
  have hs:0<s := div_pos (lt_min hR hr) (by norm_num)
  have hsR:s≤R := by dsimp only [s]; linarith [min_le_left R r]
  have hsr:s<r := by dsimp only [s]; linarith [min_le_right R r]
  have hst (x:E) (hx:x∈closedBall c s) : f x∈t := hsub (mem_ball.mpr
    ((mem_closedBall.mp hx).trans_lt hsr))
  have hcR:c∈closedBall c R := mem_closedBall_self hR.le
  have hcs:c∈closedBall c s := mem_closedBall_self hs.le
  refine ⟨a,s,ha,ha1,hs,‖g (f c)‖+K*(2*B),K*C,by positivity,by positivity,?_,?_⟩
  · intro _ x hx
    have hdist := hK.dist_le_mul (f x) (hst x hx) (f c) (hst c hcs)
    have hn : dist (f x) (f c)≤2*B := by
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hb () x (closedBall_subset_closedBall hsR hx),hb () c hcR])
    have htriangle := norm_le_insert (g (f c)) (g (f x))
    rw [←dist_eq_norm,dist_comm] at htriangle
    change ‖g (f x)‖≤_
    linarith [mul_le_mul_of_nonneg_left hn K.coe_nonneg]
  · intro _ x hx y hy
    exact (hK.dist_le_mul (f x) (hst x hx) (f y) (hst y hy)).trans
      ((mul_le_mul_of_nonneg_left (hholder () x (closedBall_subset_closedBall hsR hx)
        y (closedBall_subset_closedBall hsR hy)) K.coe_nonneg).trans_eq (by ring))
public def Regular (n:ℕ) {F:Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] (f:E→F) : Prop :=
  match n with
  | 0 => Continuous f ∧ Local f
  | n+1 => Differentiable ℝ f ∧ Regular n (fderiv ℝ f)
termination_by structural n
omit [FiniteDimensional ℝ E] in
lemma Regular.contDiff {n:ℕ} {f:E→F} (hf:Regular n f) : ContDiff ℝ n f := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr hf.1
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,contDiff_succ_iff_fderiv]
    exact ⟨hf.1,by simp,ih hf.2⟩
omit [FiniteDimensional ℝ E] in
lemma Regular.continuous {n:ℕ} {f:E→F} (hf:Regular n f) : Continuous f := hf.contDiff.continuous
lemma Regular.local {n:ℕ} {f:E→F} (hf:Regular n f) : Local f := by
  cases n with
  | zero => exact hf.2
  | succ n => exact Local.of_C1 (hf.contDiff.of_le (by exact_mod_cast Nat.succ_pos n))
lemma Regular.pred {n:ℕ} {f:E→F} (hf:Regular (n+1) f) : Regular n f := by
  induction n generalizing F with
  | zero => exact ⟨hf.continuous,hf.local⟩
  | succ n ih => exact ⟨hf.1,ih hf.2⟩
omit [FiniteDimensional ℝ E] in
lemma Regular.linear (T:F→L[ℝ]G) {n:ℕ} {f:E→F} (hf:Regular n f) :
    Regular n (fun x=>T (f x)) := by
  induction n generalizing F G with
  | zero => exact ⟨T.continuous.comp hf.1,hf.2.linear T⟩
  | succ n ih =>
    have he: fderiv ℝ (fun x=>T (f x))=fun x=>T.comp (fderiv ℝ f x) := by
      funext x; exact (T.hasFDerivAt.comp x (hf.1 x).hasFDerivAt).fderiv
    exact ⟨T.differentiable.comp hf.1,he ▸ ih (ContinuousLinearMap.compL ℝ E F G T) hf.2⟩
omit [FiniteDimensional ℝ E] in
lemma Regular.add {n:ℕ} {f g:E→F} (hf:Regular n f) (hg:Regular n g) :
    Regular n (fun x=>f x+g x) := by
  induction n generalizing F with
  | zero => exact ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  | succ n ih =>
    have he:fderiv ℝ (fun x=>f x+g x)=fun x=>fderiv ℝ f x+fderiv ℝ g x := by
      funext x; exact ((hf.1 x).hasFDerivAt.add (hg.1 x).hasFDerivAt).fderiv
    exact ⟨hf.1.add hg.1,he ▸ ih hf.2 hg.2⟩
lemma Regular.bilinear (T:F→L[ℝ]G→L[ℝ]H) {n:ℕ} {f:E→F} {g:E→G}
    (hf:Regular n f) (hg:Regular n g) : Regular n (fun x=>T (f x) (g x)) := by
  induction n generalizing F G H with
  | zero => exact ⟨(T.continuous.comp hf.1).clm_apply hg.1,hf.2.bilinear T hg.2⟩
  | succ n ih =>
    have he:fderiv ℝ (fun x=>T (f x) (g x))=fun x=>
        T.precompR E (f x) (fderiv ℝ g x)+T.precompL E (fderiv ℝ f x) (g x) := by
      funext x; exact T.fderiv_of_bilinear (hf.1 x) (hg.1 x)
    refine ⟨fun x=>(T.hasFDerivAt_of_bilinear (hf.1 x).hasFDerivAt (hg.1 x).hasFDerivAt).differentiableAt,?_⟩
    rw [he]
    exact (ih (T.precompR E) hf.pred hg.2).add (ih (T.precompL E) hf.2 hg.pred)
lemma Regular.comp_smooth {n:ℕ} {f:E→F} {g:F→G} (hf:Regular n f)
    (hg:∀x,ContDiffAt ℝ ∞ g (f x)) : Regular n (g∘f) := by
  induction n generalizing F G with
  | zero =>
    exact ⟨continuous_iff_continuousAt.mpr (fun x=>(hg x).continuousAt.comp hf.1.continuousAt),
      hf.2.comp_C1 hf.1 (fun x=>(hg x).of_le (by first | exact WithTop.coe_le_coe.mpr le_top | exact le_top | simp))⟩
  | succ n ih =>
    have hdg (x:E) := (hg x).differentiableAt (by simp : (∞:ℕ∞ω)≠0)
    have he:fderiv ℝ (g∘f)=fun x=>(fderiv ℝ g (f x)).comp (fderiv ℝ f x) := by
      funext x; exact ((hdg x).hasFDerivAt.comp x (hf.1 x).hasFDerivAt).fderiv
    refine ⟨fun x=>(hdg x).comp x (hf.1 x),?_⟩
    rw [he]
    exact (ih hf.pred (fun x=>(hg x).fderiv_right (m:=∞) (by simp))).bilinear
      (ContinuousLinearMap.compL ℝ E F G) hf.2
lemma Regular.of_Cnext {n:ℕ} {f:E→F} (hf:ContDiff ℝ (n+1) f) : Regular n f := by
  induction n generalizing F with
  | zero => exact ⟨hf.continuous,Local.of_C1 (by simpa using hf)⟩
  | succ n ih =>
    exact ⟨hf.differentiable (by simp),ih (hf.fderiv_right (m:=n+1) (by simp [Nat.cast_add]))⟩
lemma Regular.of_smooth {n:ℕ} {f:E→F} (hf:ContDiff ℝ ∞ f) : Regular n f :=
  Regular.of_Cnext (n:=n) (hf.of_le (by exact_mod_cast (le_top : (n+1:ℕ∞)≤⊤)))
lemma Regular.mono {n m:ℕ} {f:E→F} (hf:Regular n f) (hm:m≤n) : Regular m f := by
  induction n generalizing F m with
  | zero =>
    have he:m=0:=by omega
    subst m
    exact hf
  | succ n ih =>
    cases m with
    | zero => exact ⟨hf.continuous,hf.local⟩
    | succ m => exact ⟨hf.1,ih hf.2 (by omega)⟩
omit [FiniteDimensional ℝ E] in
lemma Regular.prod {n:ℕ} {f:E→F} {g:E→G} (hf:Regular n f) (hg:Regular n g) :
    Regular n (fun x=>(f x,g x)) := by
  simpa only [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,
    add_zero,zero_add] using
    (hf.linear (ContinuousLinearMap.inl ℝ F G)).add (hg.linear (ContinuousLinearMap.inr ℝ F G))
lemma Regular.sum {ι:Type*} (s:Finset ι) {n:ℕ} {f:ι→E→F} (hf:∀i∈s,Regular n (f i)) :
    Regular n (fun x=>∑i∈s,f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Regular.of_smooth (n:=n) (contDiff_const (c:=(0:F))))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj)))
lemma Regular.clm_of_basis {ι:Type*} [Fintype ι] (b:Module.Basis ι ℝ F)
    [FiniteDimensional ℝ F] {n:ℕ} {f:E→F→L[ℝ]G}
    (hf:∀i,Regular n (fun x=>f x (b i))) : Regular n f := by
  let T:ι→G→L[ℝ]F→L[ℝ]G := fun i=>ContinuousLinearMap.smulRightL ℝ F G
    (b.coord i).toContinuousLinearMap
  have hs:Regular n (fun x=>∑i,T i (f x (b i))) := Regular.sum Finset.univ
    (fun i _=>(hf i).linear (T i))
  have he:(fun x=>∑i,T i (f x (b i)))=f := by
    funext x
    ext v
    simp only [sum_apply]
    change (∑i,(b.repr v i) • f x (b i))=f x v
    simpa only [map_sum,map_smul] using congrArg (f x) (b.sum_repr v)
  rwa [he] at hs
end HolderJets
namespace HessianDirectional
open scoped ContDiff
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma derivative_direction {u:E→F} (hu:ContDiff ℝ 3 u) (v x:E) :
    (HessianInterpolation.hessian) (fun x=>fderiv ℝ u x v) x = (fderiv ℝ ((HessianInterpolation.hessian) u) x v) := by
  have hD:ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hH:ContDiff ℝ 1 ((HessianInterpolation.hessian) u) := hD.fderiv_right (by norm_num)
  have hd:=hD.differentiable (by norm_num : (2:ℕ∞ω)≠0)
  have hh:=hH.differentiable one_ne_zero
  let T:(E→L[ℝ]F)→L[ℝ]F:=ContinuousLinearMap.apply ℝ F v
  have hfirst : fderiv ℝ (fun x=>fderiv ℝ u x v)=fun x=>T.comp ((HessianInterpolation.hessian) u x) := by
    funext x
    exact (T.hasFDerivAt.comp x (hd x).hasFDerivAt).fderiv
  have hsecond : (HessianInterpolation.hessian) (fun x=>fderiv ℝ u x v) x=
      (ContinuousLinearMap.compL ℝ E (E→L[ℝ]F) F T).comp (fderiv ℝ ((HessianInterpolation.hessian) u) x) := by
    unfold HessianInterpolation.hessian
    rw [hfirst]
    exact ((ContinuousLinearMap.compL ℝ E (E→L[ℝ]F) F T).hasFDerivAt.comp x (hh x).hasFDerivAt).fderiv
  have hs (y z:E) : fderiv ℝ ((HessianInterpolation.hessian) u) x y z v=fderiv ℝ ((HessianInterpolation.hessian) u) x y v z := by
    have he:(fun t=>(HessianInterpolation.hessian) u t z v)=(fun t=>(HessianInterpolation.hessian) u t v z) := by
      funext t
      exact hu.contDiffAt.isSymmSndFDerivAt (by norm_num) z v
    have hze:=congrArg (fun f:E→F=>fderiv ℝ f x y) he
    simpa only [fderiv_clm_apply (hh x) (differentiableAt_const _),
      fderiv_clm_apply ((hh x).clm_apply (differentiableAt_const _)) (differentiableAt_const _),
      fderiv_const_apply,ContinuousLinearMap.comp_zero,zero_add,
      ContinuousLinearMap.flip_apply] using hze
  ext y z
  rw [hsecond]
  change fderiv ℝ ((HessianInterpolation.hessian) u) x y z v=fderiv ℝ ((HessianInterpolation.hessian) u) x v y z
  rw [hs]
  exact congrArg (fun T:E→L[ℝ]F=>T z)
    (hD.contDiffAt.isSymmSndFDerivAt (by norm_num) y v)
end HessianDirectional
namespace LinearSchauder
open Set Metric HolderJets
open scoped ContDiff InnerProductSpace
variable {E:Type} {ι:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := ContinuousLinearMap.toNormedSpace
lemma regular_three (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    (b:OrthonormalBasis ι ℝ E) {u S:E→ℝ} {A:E→E→L[ℝ]E}
    (hu:Regular 2 u) (hA:Regular 1 A) (hS:Regular 1 S)
    (heq:∀x,CoefficientTrace.trace b ((HessianInterpolation.hessian) u x) (A x)=S x)
    (hp:∀c x:E,x≠0 → 0<⟪x,A c x⟫_ℝ) : Regular 3 u := by
  have hH:Local ((HessianInterpolation.hessian) u) := hu.2.2.2
  have hDA:Regular 0 (fderiv ℝ A) := hA.2
  have hDS:Regular 0 (fderiv ℝ S) := hS.2
  have hdata:Local (fun x=>(fderiv ℝ A x,fderiv ℝ S x)) := (hDA.prod hDS).local
  have hgain (c:E) : ∃a r:ℝ,0<a ∧ a<1 ∧ 0<r ∧ ContDiffOn ℝ 3 u (ball c r) ∧
      ∃U:ℝ,0≤U ∧ ∀x∈ball c r,∀y∈ball c r,
        dist (fderiv ℝ ((HessianInterpolation.hessian) u) x) (fderiv ℝ ((HessianInterpolation.hessian) u) y)≤U*dist x y^a := by
    obtain ⟨a,r,ha,ha1,hr,hh,hd⟩ := hH.common hdata c
    have hda:=hd.linear (ContinuousLinearMap.fst ℝ (E→L[ℝ]E→L[ℝ]E) (E→L[ℝ]ℝ))
    have hds:=hd.linear (ContinuousLinearMap.snd ℝ (E→L[ℝ]E→L[ℝ]E) (E→L[ℝ]ℝ))
    obtain ⟨s,hs,hu3,hhold⟩ := C3_local μ b hu.contDiff hA.contDiff hS.contDiff heq
      (hp c) hr ha ha1 hh hda hds
    exact ⟨a,s,ha,ha1,hs,hu3,hhold⟩
  have hu3:ContDiff ℝ 3 u := contDiff_iff_contDiffAt.mpr (fun c=>by
    obtain ⟨a,r,ha,ha1,hr,hc,hhold⟩ := hgain c
    exact hc.contDiffAt (ball_mem_nhds c hr))
  have hHC:ContDiff ℝ 1 ((HessianInterpolation.hessian) u) :=
    (hu3.fderiv_right (m:=2) (by norm_num)).fderiv_right (by norm_num)
  have hDHC:Continuous (fderiv ℝ ((HessianInterpolation.hessian) u)) := (contDiff_one_iff_fderiv.mp hHC).2
  refine ⟨hu.1,hu.2.1,hHC.differentiable one_ne_zero,hDHC,?_⟩
  intro c
  obtain ⟨a,r,ha,ha1,hr,_,C,hC,hhold⟩ := hgain c
  obtain ⟨B,hB⟩ := (isCompact_closedBall c (r/2)).exists_bound_of_continuousOn hDHC.continuousOn
  have hsub:closedBall c (r/2)⊆ball c r := closedBall_subset_ball (by linarith)
  exact ⟨a,r/2,ha,ha1,by positivity,max 0 B,C,le_max_left _ _,hC,
    fun _ x hx=>(hB x hx).trans (le_max_right _ _),fun _ x hx y hy=>hhold x (hsub hx) y (hsub hy)⟩
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma differentiated_equation (b:OrthonormalBasis ι ℝ E) {u S:E→ℝ} {A:E→E→L[ℝ]E}
    (hu:ContDiff ℝ 3 u) (hA:Differentiable ℝ A) (_hS:Differentiable ℝ S)
    (heq:∀x,CoefficientTrace.trace b ((HessianInterpolation.hessian) u x) (A x)=S x) (v x:E) :
    CoefficientTrace.trace b ((HessianInterpolation.hessian) (fun z=>fderiv ℝ u z v) x) (A x)=
      fderiv ℝ S x v-CoefficientTrace.trace b ((HessianInterpolation.hessian) u x) (fderiv ℝ A x v) := by
  have hH:ContDiff ℝ 1 ((HessianInterpolation.hessian) u) :=
    (hu.fderiv_right (m:=2) (by norm_num)).fderiv_right (by norm_num)
  have he:(fun x=>CoefficientTrace.bilinear b ((HessianInterpolation.hessian) u x) (A x))=S := funext heq
  have hd:HasFDerivAt S ((CoefficientTrace.bilinear b).precompR E ((HessianInterpolation.hessian) u x) (fderiv ℝ A x)+
      (CoefficientTrace.bilinear b).precompL E (fderiv ℝ ((HessianInterpolation.hessian) u) x) (A x)) x := by
    rw [←he]
    exact (CoefficientTrace.bilinear b).hasFDerivAt_of_bilinear
      (hH.differentiable one_ne_zero x).hasFDerivAt (hA x).hasFDerivAt
  have hv:=congrArg (fun T:E→L[ℝ]ℝ=>T v) hd.fderiv
  rw [HessianDirectional.derivative_direction hu v x]
  change CoefficientTrace.bilinear b (fderiv ℝ ((HessianInterpolation.hessian) u) x v) (A x)=
    fderiv ℝ S x v-CoefficientTrace.bilinear b ((HessianInterpolation.hessian) u x) (fderiv ℝ A x v)
  change fderiv ℝ S x v=CoefficientTrace.bilinear b ((HessianInterpolation.hessian) u x) (fderiv ℝ A x v)+
    CoefficientTrace.bilinear b (fderiv ℝ ((HessianInterpolation.hessian) u) x v) (A x) at hv
  linarith
theorem higher (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    (b:OrthonormalBasis ι ℝ E) (n:ℕ) {u S:E→ℝ} {A:E→E→L[ℝ]E}
    (hu:Regular 2 u) (hA:Regular (n+1) A) (hS:Regular (n+1) S)
    (heq:∀x,CoefficientTrace.trace b ((HessianInterpolation.hessian) u x) (A x)=S x)
    (hp:∀c x:E,x≠0 → 0<⟪x,A c x⟫_ℝ) : Regular (n+3) u := by
  induction n generalizing u S with
  | zero => exact regular_three μ b hu hA hS heq hp
  | succ n ih =>
    have hug:Regular (n+3) u := ih hu hA.pred hS.pred heq
    have hu3:ContDiff ℝ 3 u := (hug.mono (m:=3) (by omega)).contDiff
    have hDu:Regular (n+2) (fderiv ℝ u) := hug.2
    have hHu:Regular (n+1) ((HessianInterpolation.hessian) u) := hDu.2
    have hdirs (v:E) : Regular (n+3) (fun x=>fderiv ℝ u x v) := by
      let Sv:E→ℝ:=fun x=>fderiv ℝ S x v-
        CoefficientTrace.trace b ((HessianInterpolation.hessian) u x) (fderiv ℝ A x v)
      have hSv:Regular (n+1) Sv := by
        have h₁:=hS.2.linear (ContinuousLinearMap.apply ℝ ℝ v)
        have h₂:=hHu.bilinear (CoefficientTrace.bilinear b)
          (hA.2.linear (ContinuousLinearMap.apply ℝ (E→L[ℝ]E) v))
        exact h₁.add (h₂.linear (-ContinuousLinearMap.id ℝ ℝ))
      apply ih ((hDu.mono (m:=2) (by omega)).linear (ContinuousLinearMap.apply ℝ ℝ v)) hA.pred hSv
      exact differentiated_equation b hu3 (hA.mono (by omega : 1≤n+1+1)).1
        (hS.mono (by omega : 1≤n+1+1)).1 heq v
    exact ⟨hug.1,Regular.clm_of_basis b.toBasis (fun i=>hdirs (b i))⟩
end LinearSchauder
namespace MomentSchauder
open Set Metric Matrix InnerProductSpace HolderJets MomentQuotient
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise
variable {E:Type} {ι:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : TopologicalSpace (Matrix ι ι ℝ) :=
  (inferInstance : PseudoMetricSpace (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace
public def scalarToVector : (E→L[ℝ]E→L[ℝ]ℝ) →L[ℝ] (E→L[ℝ]E) :=
  ContinuousLinearMap.compL ℝ E (E→L[ℝ]ℝ) E
    (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
public def scalarToMatrix (b:OrthonormalBasis ι ℝ E) : (E→L[ℝ]E→L[ℝ]ℝ) →L[ℝ] (Matrix ι ι ℝ) :=
  (HessianTrace.fromMatrix b).symm.toContinuousLinearMap.comp scalarToVector
omit [MeasurableSpace E] [BorelSpace E] in
lemma scalarToVector_hessian {u:E→ℝ} (hu:ContDiff ℝ 2 u) (x:E) :
    scalarToVector ((HessianInterpolation.hessian) u x)=fderiv ℝ (gradient u) x := by
  have hDu:=hu.fderiv_right (m:=1) (by norm_num)
  exact ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x
    (hDu.differentiable one_ne_zero x).hasFDerivAt).fderiv.symm
omit [MeasurableSpace E] [BorelSpace E] in
lemma scalarToMatrix_hessian (b:OrthonormalBasis ι ℝ E) {u:E→ℝ} (hu:ContDiff ℝ 2 u) (x:E) :
    scalarToMatrix b ((HessianInterpolation.hessian) u x)=matrixHessian b u x := by
  change (HessianTrace.fromMatrix b).symm (scalarToVector ((HessianInterpolation.hessian) u x))=_
  rw [scalarToVector_hessian hu]
  rfl
omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
lemma inverse_smooth_at {A:(Matrix ι ι ℝ)} (ha:A.det≠0) : ContDiffAt ℝ ∞ (fun M:(Matrix ι ι ℝ)=>M⁻¹) A := by
  have hadj:ContDiff ℝ ∞ (fun M:(Matrix ι ι ℝ)=>M.adjugate) := by
    apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro j
    simp_rw [Matrix.adjugate_apply]
    apply MomentDifferential.smooth_det.comp
    apply contDiff_pi.mpr
    intro k
    apply contDiff_pi.mpr
    intro l
    by_cases h:j=k
    · subst k
      simp only [Matrix.updateRow_apply,ite_true]
      exact contDiff_const
    · simp only [Matrix.updateRow_apply,if_neg (Ne.symm h)]
      let ev : (Matrix ι ι ℝ) →L[ℝ] ℝ :=
        ({ toFun := fun M => M k l
           map_add' := fun M N => rfl
           map_smul' := fun r M => rfl } : (Matrix ι ι ℝ) →ₗ[ℝ] ℝ).toContinuousLinearMap
      exact ev.contDiff
  have hi := (MomentDifferential.smooth_det.contDiffAt.inv ha).smul hadj.contDiffAt
  convert hi using 1
  ext M i j
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply]
  rfl
omit [MeasurableSpace E] [BorelSpace E] in
lemma trace_scalar_matrix (b:OrthonormalBasis ι ℝ E) {u:E→ℝ} (hu:ContDiff ℝ 2 u)
    (A:(Matrix ι ι ℝ)) (x:E) : CoefficientTrace.trace b ((HessianInterpolation.hessian) u x) (HessianTrace.fromMatrix b A)=
      (A*scalarToMatrix b ((HessianInterpolation.hessian) u x)).trace := by
  rw [HessianTrace.trace_eq_matrix hu,scalarToMatrix_hessian b hu]
  congr 2
  exact (HessianTrace.fromMatrix b).symm_apply_apply A
omit [MeasurableSpace E] [BorelSpace E] in
lemma equation (b:OrthonormalBasis ι ℝ E) {u V:E→ℝ} (hu:ContDiff ℝ 3 u)
    (hV:Differentiable ℝ V) {d:ℝ}
    (heq:∀x,Real.log (matrixHessian b u x).det=V (gradient u x)+d-u x)
    (hp:∀x,(matrixHessian b u x).PosDef) (v x:E) :
    CoefficientTrace.trace b ((HessianInterpolation.hessian) (fun y=>fderiv ℝ u y v) x)
      (HessianTrace.fromMatrix b ((matrixHessian b u x)⁻¹))=
      fderiv ℝ V (gradient u x) (scalarToVector ((HessianInterpolation.hessian) u x) v)-fderiv ℝ u x v := by
  have hu2:ContDiff ℝ 2 u:=hu.of_le (by norm_num)
  have hDu:ContDiff ℝ 2 (fderiv ℝ u):=hu.fderiv_right (by norm_num)
  have hH:ContDiff ℝ 1 ((HessianInterpolation.hessian) u):=hDu.fderiv_right (by norm_num)
  have hM:ContDiff ℝ 1 (matrixHessian b u) := by
    have he:matrixHessian b u=fun y=>scalarToMatrix b ((HessianInterpolation.hessian) u y):=funext fun y=>(scalarToMatrix_hessian b hu2 y).symm
    rw [he]
    exact (scalarToMatrix b).contDiff.comp hH
  have hMD:fderiv ℝ (matrixHessian b u) x=
      (scalarToMatrix b).comp (fderiv ℝ ((HessianInterpolation.hessian) u) x) := by
    have he:matrixHessian b u=fun y=>scalarToMatrix b ((HessianInterpolation.hessian) u y):=funext fun y=>(scalarToMatrix_hessian b hu2 y).symm
    rw [he]
    exact ((scalarToMatrix b).hasFDerivAt.comp x (hH.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have hlog:=((MomentDifferential.detMultilinear.hasFDerivAt (matrixHessian b u x)).comp x
    (hM.differentiable one_ne_zero x).hasFDerivAt).log (hp x).det_pos.ne'
  have hg:ContDiff ℝ 2 (gradient u) :=
    (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp hDu
  have hr:=(((hV (gradient u x)).hasFDerivAt.comp x (hg.differentiable (by norm_num) x).hasFDerivAt).add_const d).sub
    (hu.differentiable (by norm_num) x).hasFDerivAt
  have hfun:(fun y=>Real.log (matrixHessian b u y).det)=(fun y=>V (gradient u y)+d-u y):=funext heq
  change HasFDerivAt (fun y=>Real.log (matrixHessian b u y).det)
    ((matrixHessian b u x).det⁻¹ •
      (MomentDifferential.detMultilinear.linearDeriv (matrixHessian b u x)).comp
        (fderiv ℝ (matrixHessian b u) x)) x at hlog
  rw [hfun] at hlog
  have hd:=congrArg (fun T:E→L[ℝ]ℝ=>T v) (hlog.unique hr)
  have hmat: (((matrixHessian b u x)⁻¹)*scalarToMatrix b (fderiv ℝ ((HessianInterpolation.hessian) u) x v)).trace=
      (((matrixHessian b u x).adjugate)*scalarToMatrix b (fderiv ℝ ((HessianInterpolation.hessian) u) x v)).trace /
        (matrixHessian b u x).det := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,div_eq_mul_inv]
    ring
  have hv2:ContDiff ℝ 2 (fun y=>fderiv ℝ u y v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp hDu
  rw [trace_scalar_matrix b hv2,
    HessianDirectional.derivative_direction hu,hmat]
  rw [scalarToVector_hessian hu2]
  change (matrixHessian b u x).det⁻¹ *
    MomentDifferential.detMultilinear.linearDeriv (matrixHessian b u x)
      (fderiv ℝ (matrixHessian b u) x v) =
        fderiv ℝ V (gradient u x) (fderiv ℝ (gradient u) x v)-fderiv ℝ u x v at hd
  rw [hMD,ContinuousLinearMap.comp_apply,MomentDifferential.det_linearDeriv] at hd
  simpa only [div_eq_mul_inv,mul_comm] using hd
theorem smooth_of_regular_three (μ:MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    (b:OrthonormalBasis ι ℝ E) {u V:E→ℝ} (hu:Regular 3 u) (hV:ContDiff ℝ ∞ V)
    {d:ℝ} (heq:∀x,Real.log (matrixHessian b u x).det=V (gradient u x)+d-u x)
    (hp:∀x,(matrixHessian b u x).PosDef) : ContDiff ℝ ∞ u := by
  have hu3:ContDiff ℝ 3 u:=hu.contDiff
  have hu2:ContDiff ℝ 2 u:=hu3.of_le (by norm_num)
  let A:E→E→L[ℝ]E:=fun x=>HessianTrace.fromMatrix b ((matrixHessian b u x)⁻¹)
  have hAp(c x:E)(hx:x≠0):0<⟪x,A c x⟫_ℝ:=HessianTrace.inner_pos_fromMatrix b (hp c).inv x hx
  have hreg (n:ℕ):Regular (n+3) u := by
    induction n with
    | zero => exact hu
    | succ n ih =>
      have hDu:Regular (n+2) (fderiv ℝ u):=ih.2
      have hHu:Regular (n+1) ((HessianInterpolation.hessian) u):=hDu.2
      have hM:Regular (n+1) (matrixHessian b u) := by
        have hm:=hHu.linear (scalarToMatrix b)
        simpa only [scalarToMatrix_hessian b hu2] using hm
      have hA:Regular (n+1) A := (hM.comp_smooth (fun x=>inverse_smooth_at (hp x).det_pos.ne')).linear
        (HessianTrace.fromMatrix b).toContinuousLinearMap
      have hgu:Regular (n+1) (gradient u) :=
        (hDu.mono (by omega)).linear (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
      have hDV:Regular (n+1) (fun x=>fderiv ℝ V (gradient u x)) :=
        hgu.comp_smooth (fun _=>(hV.fderiv_right (m:=∞) (by simp)).contDiffAt)
      have hdirs(v:E):Regular (n+3) (fun x=>fderiv ℝ u x v) := by
        let S:E→ℝ:=fun x=>fderiv ℝ V (gradient u x) (scalarToVector ((HessianInterpolation.hessian) u x) v)-fderiv ℝ u x v
        have hS:Regular (n+1) S := by
          have hgv:Regular (n+1) (fun x=>scalarToVector ((HessianInterpolation.hessian) u x) v):=
            (hHu.linear scalarToVector).linear (ContinuousLinearMap.apply ℝ E v)
          have hP:=hDV.bilinear (ContinuousLinearMap.apply ℝ ℝ).flip hgv
          exact hP.add (((hDu.mono (by omega)).linear (ContinuousLinearMap.apply ℝ ℝ v)).linear
            (-ContinuousLinearMap.id ℝ ℝ))
        apply LinearSchauder.higher μ b n
          ((hu.2:Regular 2 (fderiv ℝ u)).linear (ContinuousLinearMap.apply ℝ ℝ v)) hA hS
          (equation b hu3 (hV.differentiable (by simp)) heq hp v) hAp
      exact ⟨hu.1,Regular.clm_of_basis b.toBasis (fun i=>hdirs (b i))⟩
  rw [contDiff_infty]
  intro n
  exact (hreg n).contDiff.of_le (by exact_mod_cast (show n≤n+3 by omega))
end MomentSchauder
namespace CompactMomentVariational
open Set Metric Matrix Filter MeasureTheory HolderJets
open scoped InnerProductSpace NNReal ENNReal ContDiff Matrix.Norms.Elementwise
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
local instance : NormedAddCommGroup ((EuclideanSpace ℝ ι) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ((EuclideanSpace ℝ ι) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
local instance : NormedAddCommGroup ((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ ((EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
theorem C2_to_smooth (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ V : (EuclideanSpace ℝ ι) → ℝ}
    (hc : ConvexOn ℝ univ φ) (hφ : ContDiff ℝ 2 φ)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient φ))
    (hs : Function.Surjective (gradient φ)) (hVc : ConvexOn ℝ univ V)
    (hV : ContDiff ℝ ∞ V) (hI : Integrable (fun x => Real.exp (-V x)) volume)
    (hm : Measure.map (gradient φ) (volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      normalizedSource volume V) : ContDiff ℝ ∞ φ := by
  have hV2:ContDiff ℝ 2 V:=hV.of_le (WithTop.coe_le_coe.mpr le_top)
  have hpos := C2_positive_MA b hc hφ hL hs hV.continuous hI hm
  have hp:∀x,(MomentQuotient.matrixHessian b φ x).PosDef := fun x=>(hpos x).1
  have heq:∀x,Real.log (MomentQuotient.matrixHessian b φ x).det=
      V (gradient φ x)+Real.log (∫ x,Real.exp (-V x))-φ x := by
    intro x
    simpa only [MomentQuotient.matrixHessian,LinearMap.det_toMatrix] using (hpos x).2
  have hgain (c:(EuclideanSpace ℝ ι)) : ∃a r:ℝ,0<a ∧ a<1 ∧ 0<r ∧ ContDiffOn ℝ 3 φ (ball c r) ∧
      ∃U:ℝ,0≤U ∧ ∀x∈ball c r,∀y∈ball c r,
        dist (fderiv ℝ (HessianInterpolation.hessian φ) x)
          (fderiv ℝ (HessianInterpolation.hessian φ) y)≤U*dist x y^a := by
    obtain ⟨a,C,R,ha,ha1,hC,hR,hh⟩ := C2_local_holder b hc hφ hL hs hVc
      (hV.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | exact le_top | simp)) hI hm c
    obtain ⟨r,hr,h3,hhold⟩ := MomentQuotient.C3_local volume b hφ
      hV2 heq hp ha ha1 hC hR hh
    exact ⟨a,r,ha,ha1,hr,h3,hhold⟩
  have h3:ContDiff ℝ 3 φ := contDiff_iff_contDiffAt.mpr (fun c=>by
    obtain ⟨a,r,ha,ha1,hr,hc,hhold⟩:=hgain c
    exact hc.contDiffAt (ball_mem_nhds c hr))
  have hH:ContDiff ℝ 1 (HessianInterpolation.hessian φ) :=
    (h3.fderiv_right (m:=2) (by norm_num)).fderiv_right (by norm_num)
  have hDC:Continuous (fderiv ℝ (HessianInterpolation.hessian φ)) :=
    (contDiff_one_iff_fderiv.mp hH).2
  have hreg:Regular 3 φ := by
    refine ⟨h3.differentiable (by norm_num),
      (h3.fderiv_right (m:=2) (by norm_num)).differentiable (by norm_num),
      hH.differentiable one_ne_zero,hDC,?_⟩
    intro c
    obtain ⟨a,r,ha,ha1,hr,_,C,hC,hh⟩ := hgain c
    obtain ⟨B,hB⟩ := (isCompact_closedBall c (r/2)).exists_bound_of_continuousOn hDC.continuousOn
    have hsub:closedBall c (r/2)⊆ball c r := closedBall_subset_ball (by linarith)
    exact ⟨a,r/2,ha,ha1,by positivity,max 0 B,C,le_max_left _ _,hC,
      fun _ x hx=>(hB x hx).trans (le_max_right _ _),fun _ x hx y hy=>hh x (hsub hx) y (hsub hy)⟩
  exact MomentSchauder.smooth_of_regular_three volume b hreg hV heq hp
end CompactMomentVariational
end
noncomputable section
namespace MomentCoordinatesBridge
open MeasureTheory Set Matrix MomentCoordinates
open scoped InnerProductSpace ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]
public def coord : (EuclideanSpace ℝ ι) ≃L[ℝ] ((ι → ℝ)) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)
public def ob : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι) := EuclideanSpace.basisFun ι ℝ
lemma coord_basis (i:ι) : (coord (ι:=ι)).symm (basis i)=ob i := by
  ext j
  simp [coord,ob,EuclideanSpace.basisFun_apply,basis]
lemma grad_pull {φ:(EuclideanSpace ℝ ι)→ℝ} (hφ:Differentiable ℝ φ) (x:((ι → ℝ))) :
    grad (fun z=>φ (coord.symm z)) x=coord (gradient φ (coord.symm x)) := by
  ext i
  change fderiv ℝ (fun z=>φ (coord.symm z)) x (basis i)=_
  have hd:=((hφ (coord.symm x)).hasGradientAt.hasFDerivAt.comp x (coord (ι:=ι)).symm.toContinuousLinearMap.hasFDerivAt).fderiv
  dsimp only [Function.comp_def] at hd
  rw [hd,ContinuousLinearMap.comp_apply]
  change ⟪gradient φ (coord.symm x),coord.symm (basis i)⟫_ℝ=_
  rw [coord_basis]
  exact EuclideanSpace.inner_basisFun_real ι _ i
lemma pd_pull {φ:(EuclideanSpace ℝ ι)→ℝ} (hφ:Differentiable ℝ φ) (i:ι) :
    pd i (fun z=>φ (coord.symm z))=fun x=>(coord (gradient φ (coord.symm x))) i := by
  funext x
  exact congrFun (grad_pull hφ x) i
lemma hess_pull {φ:(EuclideanSpace ℝ ι)→ℝ} (hφ:ContDiff ℝ ∞ φ) (x:((ι → ℝ))) :
    hess (fun z=>φ (coord.symm z)) x=
      MomentLinearization.hessian ob φ (coord.symm x) := by
  have hG:ContDiff ℝ ∞ (gradient φ):=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearEquiv.contDiff.comp
      (hφ.fderiv_right (by simp))
  ext i j
  change pd j (pd i (fun z=>φ (coord.symm z))) x=_
  rw [pd_pull (hφ.differentiable (by simp))]
  let ev : (EuclideanSpace ℝ ι)→L[ℝ]ℝ := (ContinuousLinearMap.proj i).comp coord.toContinuousLinearMap
  have hd:=((ev.hasFDerivAt.comp (coord.symm x)
    (hG.differentiable (by simp) (coord.symm x)).hasFDerivAt).comp x (coord (ι:=ι)).symm.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (fun z=>ev (gradient φ (coord.symm z))) x (basis j)=_
  dsimp only [Function.comp_def] at hd
  rw [hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  simp only [ev,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  change (coord ((fderiv ℝ (gradient φ) (coord.symm x)) (coord.symm (basis j)))) i=_
  rw [coord_basis]
  simp [MomentLinearization.hessian,LinearMap.toMatrix_apply,ob,coord,
    OrthonormalBasis.coe_toBasis_repr_apply]
end MomentCoordinatesBridge
namespace SoftEuclidean
open MeasureTheory Set SoftSlab
open scoped InnerProductSpace ContDiff
variable {ι κ:Type} [Fintype ι] [Fintype κ]
lemma convex_summand {q:ℕ} (hq:Even q) (p:ι→ℝ) (h:ℝ) :
    ConvexOn ℝ univ (summand p h q) := by
  have hh:ConvexOn ℝ univ (fun t:ℝ=>t^q):=hq.convexOn_pow
  change ConvexOn ℝ univ (fun x => (linear p x/h)^q)
  simpa only [preimage_univ,Function.comp_def,LinearMap.smul_apply,ContinuousLinearMap.coe_coe,smul_eq_mul,div_eq_mul_inv,mul_comm] using
    hh.comp_linearMap (h⁻¹ • (linear p).toLinearMap)
lemma convex_sum {q:ℕ} (hq:Even q) (p:κ→ι→ℝ) (h:κ→ℝ) :
    ConvexOn ℝ univ (fun x:(EuclideanSpace ℝ ι)=>∑i,summand (p i) (h i) q ((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) x)) := by
  refine ⟨convex_univ,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [map_add,map_smul,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (convex_summand hq (p i) (h i)).2
    (mem_univ _) (mem_univ _) ha hb hab
lemma midpoint_curvature {q:ℕ} (hq:Even q) (ε:ℝ) (p:κ→ι→ℝ) (h:κ→ℝ) (x y:(EuclideanSpace ℝ ι)) :
    ε/8*‖x-y‖^2 ≤
      (potential ε p h q ((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) x)+potential ε p h q ((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) y))/2-
        potential ε p h q ((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) ((1/2:ℝ) • (x+y))) := by
  have hh: (∑i,summand (p i) (h i) q ((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) ((1/2:ℝ) • (x+y)))) ≤
      ((∑i,summand (p i) (h i) q ((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) x))+(∑i,summand (p i) (h i) q ((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) y)))/2 := by
    have ht := (convex_sum hq p h).2 (mem_univ x) (mem_univ y)
      (by norm_num:(0:ℝ)≤1/2) (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1:ℝ)/2+1/2=1)
    simp only [← smul_add,smul_eq_mul] at ht
    linarith
  have hn (z:(EuclideanSpace ℝ ι)) : ∑i,((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) z) i^2=‖z‖^2 := (EuclideanSpace.real_norm_sq_eq z).symm
  simp only [potential,hn]
  rw [norm_smul, mul_pow, Real.norm_eq_abs,abs_of_pos (by norm_num:(0:ℝ)<1/2),
    norm_add_sq_real,norm_sub_sq_real]
  nlinarith
lemma convex_potential {q:ℕ} (hq:Even q) {ε:ℝ} (hε:0≤ε) (p:κ→ι→ℝ) (h:κ→ℝ) :
    ConvexOn ℝ univ (fun x:(EuclideanSpace ℝ ι)=>potential ε p h q ((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) x)) := by
  have hsq : ConvexOn ℝ univ (fun x:(EuclideanSpace ℝ ι)=>∑i,((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) x) i^2) := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact (even_two.convexOn_pow (𝕜:=ℝ)).2 (mem_univ (((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) x) i))
      (mem_univ (((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) y) i)) ha hb hab
  exact (hsq.smul (div_nonneg hε (by norm_num))).add (convex_sum hq p h)
lemma integrable_potential {q:ℕ} (hq:Even q) {ε:ℝ} (hε:0<ε)
    (p:κ→ι→ℝ) (h:κ→ℝ) :
    Integrable (fun x:(EuclideanSpace ℝ ι)=>Real.exp (-potential ε p h q ((PiLp.continuousLinearEquiv 2 ℝ (fun _:ι=>ℝ)) x))) volume := by
  have hi := GaussianPolynomial.partition_integrable (smooth_potential ε p h q).continuous
    (b:=ε/2) (c:=0) (by positivity) (fun x=>by simpa using potential_lower hq ε p h x)
  exact ((PiLp.volume_preserving_ofLp ι).integrable_comp hi.aestronglyMeasurable).mpr hi
end SoftEuclidean
namespace MomentHessianCap
open MeasureTheory Set Filter Matrix
open scoped InnerProductSpace Topology ContDiff
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma inner_cap {φ:E→ℝ} (hφ:ContDiff ℝ 2 φ) {C:ℝ}
    (hb:∀h z,WeakMomentBound.secondDiff φ h z≤C*‖h‖^2) (x v:E) :
    ⟪(fderiv ℝ (gradient φ) x) v,v⟫_ℝ≤C*‖v‖^2 := by
  have hg:ContDiff ℝ 1 (gradient φ):=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (hφ.fderiv_right (by norm_num))
  apply le_of_tendsto (SecondQuotient.gradient_limit (hφ.differentiable (by norm_num))
    (hg.differentiable one_ne_zero x) (e:=v))
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0:t≠0:=ht
  apply (div_le_iff₀ (sq_pos_of_ne_zero ht0)).mpr
  have hh:=hb (t • v) x
  simpa only [WeakMomentBound.secondDiff,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_assoc,mul_comm,mul_left_comm] using hh
lemma matrix_cap (b:OrthonormalBasis ι ℝ E) {φ:E→ℝ} (hφ:ContDiff ℝ 2 φ)
    (hp:∀x,(MomentLinearization.hessian b φ x).PosDef) {C:ℝ}
    (hb:∀h z,WeakMomentBound.secondDiff φ h z≤C*‖h‖^2) (x:E) :
    (C • (1:Matrix ι ι ℝ)-MomentLinearization.hessian b φ x).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_one.smul (k:=C) (by simp [IsSelfAdjoint])).sub (hp x).isHermitian)
  intro v
  have hi:=inner_cap hφ hb x (HessianCoordinates.vector b v)
  rw [←HessianCoordinates.quadratic_toMatrix b] at hi
  have hn:‖HessianCoordinates.vector b v‖^2=∑i,v i^2 := by
    rw [HessianCoordinates.vector,LinearIsometryEquiv.norm_map,EuclideanSpace.real_norm_sq_eq]
  rw [hn] at hi
  change FiniteElliptic.quadratic (C • (1:Matrix ι ι ℝ)-MomentLinearization.hessian b φ x) v ≥ 0
  simp only [FiniteElliptic.quadratic,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul]
  change 0≤C*(v ⬝ᵥ v)-FiniteElliptic.quadratic (MomentLinearization.hessian b φ x) v
  rw [show v ⬝ᵥ v=∑i,v i^2 by simp only [dotProduct,pow_two]]
  exact sub_nonneg.mpr hi
lemma positive_derivative (b:OrthonormalBasis ι ℝ E) {φ:E→ℝ}
    (hp:∀x,(MomentLinearization.hessian b φ x).PosDef) (x v:E) (hv:v≠0) :
    0<⟪v,(fderiv ℝ (gradient φ) x) v⟫_ℝ := by
  let w:ι→ℝ:=fun i=>b.repr v i
  have hw:w≠0 := by
    intro hh
    apply hv
    apply b.repr.injective
    ext i
    simpa [w] using congrFun hh i
  have hh:0<FiniteElliptic.quadratic (MomentLinearization.hessian b φ x) w:=
    (hp x).dotProduct_mulVec_pos hw
  unfold MomentLinearization.hessian at hh
  rw [HessianCoordinates.quadratic_toMatrix] at hh
  have he:HessianCoordinates.vector b w=v := by
    apply b.repr.injective
    ext i
    simp [HessianCoordinates.vector,w]
  simpa only [he,real_inner_comm] using hh
end MomentHessianCap
namespace PositiveDiffeomorphism
open scoped ContDiff InnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
lemma injective {G:E→E} (hG:Differentiable ℝ G)
    (hp:∀x v:E,v≠0 → 0<⟪v,fderiv ℝ G x v⟫_ℝ) : Function.Injective G := by
  intro x y he
  by_contra hxy
  let v:=y-x
  have hv:v≠0:=sub_ne_zero.mpr (Ne.symm hxy)
  let f:ℝ→ℝ:=fun t=>⟪v,G (x+t • v)⟫_ℝ
  have hf(t:ℝ):HasDerivAt f ⟪v,fderiv ℝ G (x+t • v) v⟫_ℝ t := by
    have hl:HasDerivAt (fun t:ℝ=>x+t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact (InnerProductSpace.toDual ℝ E v).hasFDerivAt.comp_hasDerivAt t
      ((hG (x+t • v)).hasFDerivAt.comp_hasDerivAt t hl)
  have hh:=strictMono_of_hasDerivAt_pos hf (fun t=>hp _ v hv) (by norm_num : (0:ℝ)<1)
  dsimp only [f] at hh
  simp only [zero_smul,add_zero,one_smul] at hh
  have hsum:x+v=y := by dsimp [v]; abel
  rw [hsum,he] at hh
  exact (lt_irrefl _ hh)
theorem exists_homeomorph {G:E→E} (hG:ContDiff ℝ ∞ G)
    (hp:∀x v:E,v≠0 → 0<⟪v,fderiv ℝ G x v⟫_ℝ)
    (hs:Function.Surjective G) :
    ∃Φ:E≃ₜE,(Φ:E→E)=G ∧ ContDiff ℝ ∞ (Φ.symm:E→E) := by
  have hd:=hG.differentiable (by simp)
  have hbij(x:E):Function.Bijective (fderiv ℝ G x) := by
    have hi:Function.Injective (fderiv ℝ G x) := by
      apply LinearMap.ker_eq_bot.mp
      rw [LinearMap.ker_eq_bot']
      intro v hv
      by_contra hn
      have hh:=hp x v hn
      change (fderiv ℝ G x) v=0 at hv
      simp only [hv,inner_zero_right] at hh
      exact (lt_irrefl _ hh)
    exact ⟨hi,(LinearMap.injective_iff_surjective (f:=(fderiv ℝ G x).toLinearMap)).mp hi⟩
  let A:E→E≃L[ℝ]E:=fun x=>ContinuousLinearEquiv.ofBijective (fderiv ℝ G x) (LinearMap.ker_eq_bot.mpr (hbij x).1) (LinearMap.range_eq_top.mpr (hbij x).2)
  have hAd(x:E):HasFDerivAt G (A x:E→L[ℝ]E) x := (hd x).hasFDerivAt
  have ho:IsOpenMap G:=isOpenMap_of_hasStrictFDerivAt_equiv (fun x=>
    show HasStrictFDerivAt G (A x:E→L[ℝ]E) x from hG.contDiffAt.hasStrictFDerivAt (by simp))
  let Φ:E≃ₜE:=(Equiv.ofBijective G ⟨injective hd hp,hs⟩).toHomeomorphOfContinuousOpen hG.continuous ho
  exact ⟨Φ,rfl,Φ.contDiff_symm hAd hG⟩
end PositiveDiffeomorphism
namespace MeasureCoordinates
open MeasureTheory Set
variable {E : Type*} {F : Type*} [MeasurableSpace E] [MeasurableSpace F]
lemma map_density (e:E≃ᵐF) {μ:Measure E} {ν:Measure F}
    (he:MeasurePreserving e μ ν) {f:F→ENNReal} (hf:Measurable f) :
    Measure.map e (μ.withDensity (fun x=>f (e x)))=ν.withDensity f := by
  ext S hS
  rw [Measure.map_apply e.measurable hS,withDensity_apply _ (e.measurable hS),withDensity_apply _ hS,
    ←he.map_eq,setLIntegral_map hS hf e.measurable]
end MeasureCoordinates
namespace MomentCoordinatesBridge
open MeasureTheory MomentCoordinates TargetCoordinates
open scoped ContDiff
variable {ι:Type} [Fintype ι]
lemma coord_integral (f:((ι→ℝ))→ℝ) : (∫x:(EuclideanSpace ℝ ι),f (((coord (ι:=ι))) x))=∫x:((ι→ℝ)),f x :=
  (PiLp.volume_preserving_ofLp ι).integral_comp
    (((coord (ι:=ι)))).toHomeomorph.toMeasurableEquiv.measurableEmbedding f
lemma coord_density {f:((ι→ℝ))→ENNReal} (hf:Measurable f) :
    Measure.map ((coord (ι:=ι))) (volume.withDensity (fun x:(EuclideanSpace ℝ ι)=>f (((coord (ι:=ι))) x)))=volume.withDensity f :=
  MeasureCoordinates.map_density (((coord (ι:=ι)))).toHomeomorph.toMeasurableEquiv
    (PiLp.volume_preserving_ofLp ι) hf
lemma coord_source {φ:(EuclideanSpace ℝ ι)→ℝ} (hφ:ContDiff ℝ ∞ φ) :
    Measure.map ((coord (ι:=ι))) (volume.withDensity (fun x:(EuclideanSpace ℝ ι)=>ENNReal.ofReal (Real.exp (-φ x))))=
      sourceMeasure volume (fun x:((ι→ℝ))=>φ ((((coord (ι:=ι)))).symm x)) := by
  have ht:=coord_density (ι:=ι)
    (f:=fun x:((ι→ℝ))=>ENNReal.ofReal (Real.exp (-φ ((((coord (ι:=ι)))).symm x))))
    ((hφ.comp (((coord (ι:=ι)))).symm.contDiff).continuous.neg.rexp.measurable.ennreal_ofReal)
  simpa only [(((coord (ι:=ι)))).symm_apply_apply,sourceMeasure,WeightedCalculus.weight] using ht
lemma coord_normalized {V:((ι→ℝ))→ℝ} (hV:ContDiff ℝ ∞ V) :
    Measure.map ((coord (ι:=ι))) (CompactMomentVariational.normalizedSource volume (fun x:(EuclideanSpace ℝ ι)=>V (((coord (ι:=ι))) x)))=
      targetMeasure volume V (∫x:((ι→ℝ)),Real.exp (-V x)) := by
  unfold CompactMomentVariational.normalizedSource targetMeasure WeightedCalculus.weight
  rw [coord_integral (ι:=ι) (fun x:((ι→ℝ))=>Real.exp (-V x))]
  exact coord_density (ι:=ι)
    (f:=fun x:((ι→ℝ))=>ENNReal.ofReal (Real.exp (-V x)/(∫y:((ι→ℝ)),Real.exp (-V y))))
    ((hV.continuous.neg.rexp.div_const (∫y:((ι→ℝ)),Real.exp (-V y))).measurable.ennreal_ofReal)
end MomentCoordinatesBridge
namespace ActualMoment
section
open MeasureTheory Set Matrix MomentCoordinatesBridge
open scoped InnerProductSpace ContDiff
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
theorem euclidean {q:ℕ} (hq:Even q) {ε:ℝ} (hε:0<ε)
    (p:κ→ι→ℝ) (h:κ→ℝ) :
    ∃φ:(EuclideanSpace ℝ ι)→ℝ, ContDiff ℝ ∞ φ ∧
      (∀x,(MomentLinearization.hessian ob φ x).PosDef) ∧
      (∀x,((4/ε) • (1:Matrix ι ι ℝ)-MomentLinearization.hessian ob φ x).PosSemidef) ∧
      (∀x, Real.log (MomentLinearization.hessian ob φ x).det=
        SoftSlab.potential ε p h q (((coord (ι:=ι))) (gradient φ x))+
        Real.log (∫x:(EuclideanSpace ℝ ι),Real.exp (-SoftSlab.potential ε p h q (((coord (ι:=ι))) x)))-φ x) ∧
      ∃Φ:(EuclideanSpace ℝ ι)≃ₜ(EuclideanSpace ℝ ι),(Φ:(EuclideanSpace ℝ ι)→(EuclideanSpace ℝ ι))=gradient φ ∧ ContDiff ℝ ∞ (Φ.symm:(EuclideanSpace ℝ ι)→(EuclideanSpace ℝ ι)) ∧
        Measure.map (gradient φ) (volume.withDensity (fun x=>ENNReal.ofReal (Real.exp (-φ x))))=
          CompactMomentVariational.normalizedSource volume (fun x:(EuclideanSpace ℝ ι)=>SoftSlab.potential ε p h q (((coord (ι:=ι))) x)) := by
  let V:(EuclideanSpace ℝ ι)→ℝ:=fun x=>SoftSlab.potential ε p h q (((coord (ι:=ι))) x)
  have hV:ContDiff ℝ ∞ V := (SoftSlab.smooth_potential ε p h q).comp (((coord (ι:=ι)))).contDiff
  have hVc:=SoftEuclidean.convex_potential hq hε.le p h
  have hI:=SoftEuclidean.integrable_potential hq hε p h
  obtain ⟨φ,hc,_,hC1,hL,hcap,_,_,hm,hs⟩:=
    CompactMomentVariational.exists_C11_global volume ob hV.continuous
      (fun x=>by simpa only [V,map_neg] using SoftSlab.potential_even hq ε p h (((coord (ι:=ι))) x))
      hI hε (SoftEuclidean.midpoint_curvature hq ε p h)
  have hC2:=CompactMomentVariational.C11_to_C2 ob hc hC1 hL hs hVc
    (hV.of_le (by first | exact WithTop.coe_le_coe.mpr le_top | exact le_top | simp)) hI hm
  have hSmooth:=CompactMomentVariational.C2_to_smooth ob hc hC2 hL hs hVc hV hI hm
  have hMA:=CompactMomentVariational.C2_positive_MA ob hc hC2 hL hs hV.continuous hI hm
  have hp:∀x,(MomentLinearization.hessian ob φ x).PosDef:=fun x=>(hMA x).1
  have hG:ContDiff ℝ ∞ (gradient φ):=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearEquiv.contDiff.comp
      (hSmooth.fderiv_right (by simp))
  obtain ⟨Φ,hΦ,hInv⟩:=PositiveDiffeomorphism.exists_homeomorph hG
    (MomentHessianCap.positive_derivative ob hp) hs
  refine ⟨φ,hSmooth,hp,MomentHessianCap.matrix_cap ob hC2 hp hcap,?_,Φ,hΦ,hInv,hm⟩
  intro x
  simpa only [MomentLinearization.hessian,LinearMap.det_toMatrix] using (hMA x).2
end
section
open MeasureTheory Set Matrix MomentCoordinatesBridge MomentCoordinates TargetCoordinates
open scoped InnerProductSpace ContDiff
variable {ι κ:Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
theorem coordinates {q:ℕ} (hq:Even q) {ε:ℝ} (hε:0<ε)
    (p:κ→ι→ℝ) (h:κ→ℝ) :
    ∃φ:((ι→ℝ))→ℝ, ContDiff ℝ ∞ φ ∧ (∀x,(hess φ x).PosDef) ∧
      (∀x,((4/ε) • (1:Matrix ι ι ℝ)-hess φ x).PosSemidef) ∧
      (∀x, Real.log (hess φ x).det=SoftSlab.potential ε p h q (grad φ x)+
        Real.log (∫x:((ι→ℝ)),Real.exp (-SoftSlab.potential ε p h q x))-φ x) ∧
      ∃Φ:((ι→ℝ))≃ₜ((ι→ℝ)),(Φ:((ι→ℝ))→((ι→ℝ)))=grad φ ∧ ContDiff ℝ ∞ (Φ.symm:((ι→ℝ))→((ι→ℝ))) ∧
        Measure.map (grad φ) (sourceMeasure volume φ)=SoftSlab.law ε p h q := by
  obtain ⟨φ,hφ,hpos,hcap,heq,Φ,hΦ,hInv,hm⟩:=euclidean hq hε p h
  let ψ:((ι→ℝ))→ℝ:=fun x=>φ ((((coord (ι:=ι)))).symm x)
  have hψ:ContDiff ℝ ∞ ψ:=hφ.comp (((coord (ι:=ι)))).symm.contDiff
  let Ψ:((ι→ℝ))≃ₜ((ι→ℝ)):=((((coord (ι:=ι)))).symm.toHomeomorph.trans Φ).trans (((coord (ι:=ι)))).toHomeomorph
  have hg:∀x,grad ψ x=((coord (ι:=ι))) (gradient φ ((((coord (ι:=ι)))).symm x)):=grad_pull (hφ.differentiable (by simp))
  have hh:∀x,hess ψ x=MomentLinearization.hessian ob φ ((((coord (ι:=ι)))).symm x):=hess_pull hφ
  have hΨ:(Ψ:((ι→ℝ))→((ι→ℝ)))=grad ψ := by
    funext x
    rw [hg]
    change ((coord (ι:=ι))) (Φ ((((coord (ι:=ι)))).symm x))=_
    rw [hΦ]
  have hΨi:ContDiff ℝ ∞ (Ψ.symm:((ι→ℝ))→((ι→ℝ))):=(((coord (ι:=ι)))).contDiff.comp (hInv.comp (((coord (ι:=ι)))).symm.contDiff)
  have hZ:=coord_integral (ι:=ι) (fun x:((ι→ℝ))=>Real.exp (-SoftSlab.potential ε p h q x))
  have hsrc:Measure.map ((coord (ι:=ι))) (volume.withDensity (fun x:(EuclideanSpace ℝ ι)=>ENNReal.ofReal (Real.exp (-φ x))))=
      sourceMeasure volume ψ := coord_source hφ
  have htar:Measure.map ((coord (ι:=ι))) (CompactMomentVariational.normalizedSource volume
      (fun x:(EuclideanSpace ℝ ι)=>SoftSlab.potential ε p h q (((coord (ι:=ι))) x)))=SoftSlab.law ε p h q :=
    coord_normalized (SoftSlab.smooth_potential ε p h q)
  have hmap:Measure.map (grad ψ) (sourceMeasure volume ψ)=SoftSlab.law ε p h q := by
    rw [←hsrc,Measure.map_map (smooth_grad hψ).continuous.measurable (((coord (ι:=ι)))).continuous.measurable]
    have hgC:(grad ψ) ∘ ((coord (ι:=ι)))=((coord (ι:=ι))) ∘ (gradient φ) := by
      funext x
      simp only [Function.comp_apply,hg,(((coord (ι:=ι)))).symm_apply_apply]
    rw [hgC,←Measure.map_map (((coord (ι:=ι)))).continuous.measurable]
    · rw [hm,htar]
    · exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearEquiv.contDiff.comp
        (hφ.fderiv_right (m:=∞) (by simp))).continuous.measurable
  refine ⟨ψ,hψ,(fun x=>by rw [hh];exact hpos _),
    (fun x=>by rw [hh];exact hcap _),?_,Ψ,hΨ,hΨi,hmap⟩
  intro x
  rw [hh,hg]
  simpa only [hZ] using heq ((((coord (ι:=ι)))).symm x)
end
open MeasureTheory Set Matrix MomentCoordinates TargetCoordinates SoftSlab
open scoped ContDiff
variable {ι κ:Type} [Fintype ι] [Fintype κ]
lemma feature_eval (p:ι→ℝ) (h:ℝ) (q:ℕ) (x:ι→ℝ) :
    MvPolynomial.eval x (SlabReduction.feature p h q)=summand p h q x := by
  rw [SlabReduction.eval_feature,summand_eq]
  rfl
lemma density_eq (p:κ→ι→ℝ) (h:κ→ℝ) (ε:ℝ) (q:ℕ) :
    SlabPartition.density ε (SlabReduction.features p h q) (fun _=>0) 0=
      fun x=>Real.exp (-potential ε p h q x) := by
  funext x
  unfold SlabPartition.density SlabPartition.potential potential
  rw [SlabPartition.variation_eq]
  simp only [pow_zero,zero_mul,Real.exp_zero,one_mul,SlabReduction.features,feature_eval]
lemma mean_eq {q:ℕ} (hq:Even q) {ε:ℝ} (hε:0<ε)
    (p:κ→ι→ℝ) (h:κ→ℝ) (F:(ι→ℝ)→ℝ) :
    SlabPartition.mean ε (SlabReduction.features p h q) (fun _=>0) 0 F=
      ∫x,F x ∂law ε p h q := by
  change _ = ∫x,F x ∂targetMeasure volume (potential ε p h q)
    (∫x,Real.exp (-potential ε p h q x))
  rw [target_integral volume (smooth_potential ε p h q) (potential_partition_pos hq hε p h)]
  unfold SlabPartition.mean SlabPartition.partition normalizedE WeightedCalculus.expectation
  rw [density_eq]
  rfl
lemma variance_eq {q:ℕ} (hq:Even q) {ε:ℝ} (hε:0<ε)
    (p:κ→ι→ℝ) (h:κ→ℝ) (b:κ→ℝ) :
    SlabPartition.variance ε (SlabReduction.features p h q) (fun _=>0) 0
      (fun x=>∑i,b i*MvPolynomial.eval x (SlabReduction.features p h q i))=
    (∫x,(∑i,b i*summand (p i) (h i) q x)^2 ∂law ε p h q)-
      (∫x,∑i,b i*summand (p i) (h i) q x ∂law ε p h q)^2 := by
  classical
  let P:MvPolynomial ι ℝ:=∑i,MvPolynomial.C (b i)*SlabReduction.features p h q i
  have hP: (fun x=>MvPolynomial.eval x P)=
      (fun x=>∑i,b i*MvPolynomial.eval x (SlabReduction.features p h q i)) := by
    funext x
    simp [P]
  rw [←hP,SlabPartition.variance_eq hε (SlabReduction.features_nonneg p h hq)]
  simp only [mean_eq hq hε p h,P,map_sum,map_mul,MvPolynomial.eval_C,
    SlabReduction.features,feature_eval]
lemma covariance_rhs {q:ℕ} (hq:Even q) {ε:ℝ} (hε:0<ε)
    (p:κ→ι→ℝ) (h:κ→ℝ) (b:κ→ℝ) :
    SlabPartition.mean ε (SlabReduction.features p h q) (fun _=>0) 0
      (fun x=>∑i,b i^2*MvPolynomial.eval x (SlabReduction.features p h q i))=
      ∑i,b i^2*(∫x,summand (p i) (h i) q x ∂law ε p h q) := by
  rw [mean_eq hq hε p h]
  simp only [SlabReduction.features,feature_eval]
  rw [integral_finsetSum _ (fun i _=>(integrable_summand hq hε p h (p i) (h i) q).const_mul _)]
  simp only [integral_const_mul]
end ActualMoment
namespace LogBrunnMinkowski
open MeasureTheory Set
open scoped InnerProductSpace ENNReal ContDiff
theorem softVariance : SoftVarianceStatement := by
  intro n hn κ _ _ q hq hq2 ε hε p hp h hh b
  classical
  let : Nonempty (Fin n):=Fin.pos_iff_nonempty.mp (by omega)
  have hqm:Even (q-2):=(Nat.even_sub hq2).mpr (iff_of_true hq even_two)
  have hqq:q-2+2=q:=Nat.sub_add_cancel hq2
  obtain ⟨φ,hφ,hpos,hcap,heq,Φ,hΦ,hInv,hm⟩:=
    ActualMoment.coordinates (hqm.add even_two) hε p h
  have hv:=MomentSlab.variance_from_moment hqm hε p h hp hh hφ hpos hcap heq Φ hΦ hInv hm b
  simp only [hqq] at hv
  rw [ActualMoment.variance_eq hq hε p h b,ActualMoment.covariance_rhs hq hε p h b]
  exact hv
theorem main (n : ℕ) (hn : 1 ≤ n) (K L : Set (Space n))
    (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hsK : OriginSymmetric K) (hsL : OriginSymmetric L)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (volume K) ^ (1 - t) * (volume L) ^ t ≤ volume (logCombination K L t) := by
  exact main_of_softVariance softVariance n hn K L hK hL hsK hsL t ht0 ht1
end LogBrunnMinkowski
end

end OAI


section ScalarBBridge
open MeasureTheory Set Filter Topology Real
open scoped InnerProductSpace ENNReal

private lemma nonneg_of_even_convex {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    (hC : ConvexOn ℝ univ F) (hE : ∀ x, F (-x) = F x) (h0 : F 0 = 0) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ F x := by
  have h := hC.2 (mem_univ x) (mem_univ (-x)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x) = 0 := by module
  rw [hmid, h0, hE x] at h
  simp only [smul_eq_mul] at h
  linarith

private noncomputable def GR (R : ℝ) (G : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  G x - 2 * Real.log (1 - ‖x‖ ^ 2 / R ^ 2)

private lemma one_sub_norm_sq_div_pos {R : ℝ} (hR : 0 < R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ < R) : 0 < 1 - ‖x‖ ^ 2 / R ^ 2 := by
  have hsq : ‖x‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg x]
  have hlt : ‖x‖ ^ 2 / R ^ 2 < 1 := (div_lt_one (by positivity)).mpr hsq
  linarith

private lemma GR_nonneg {R : ℝ} (hR : 0 < R) {G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hG0 : ∀ x, 0 ≤ G x) {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < R) :
    0 ≤ GR R G x := by
  unfold GR
  have hpos := one_sub_norm_sq_div_pos hR hx
  have hle : 1 - ‖x‖ ^ 2 / R ^ 2 ≤ 1 := by
    have : 0 ≤ ‖x‖ ^ 2 / R ^ 2 := by positivity
    linarith
  have hlog : Real.log (1 - ‖x‖ ^ 2 / R ^ 2) ≤ 0 := Real.log_nonpos hpos.le hle
  linarith [hG0 x]

private lemma GR_even (R : ℝ) {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hE : ∀ x, G (-x) = G x)
    (x : EuclideanSpace ℝ (Fin 2)) : GR R G (-x) = GR R G x := by
  simp [GR, hE]

private lemma GR_zero (R : ℝ) {G : EuclideanSpace ℝ (Fin 2) → ℝ} (h0 : G 0 = 0) :
    GR R G 0 = 0 := by
  simp [GR, h0]

private lemma GR_convexOn {R : ℝ} (hR : 0 < R) {G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCG : ConvexOn ℝ univ G) :
    ConvexOn ℝ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) (GR R G) := by
  refine ⟨convex_ball 0 R, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx' : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hy' : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hy
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have h1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        have hb' : b = 1 - a := by linarith
        rw [hb']; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
    exact h1.trans h2
  have hR2 : 0 < R ^ 2 := by positivity
  have harg : a * (1 - ‖x‖ ^ 2 / R ^ 2) + b * (1 - ‖y‖ ^ 2 / R ^ 2) ≤
      1 - ‖a • x + b • y‖ ^ 2 / R ^ 2 := by
    have hd : ‖a • x + b • y‖ ^ 2 / R ^ 2 ≤ (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) / R ^ 2 :=
      div_le_div_of_nonneg_right hsq hR2.le
    have heq : a * (1 - ‖x‖ ^ 2 / R ^ 2) + b * (1 - ‖y‖ ^ 2 / R ^ 2) =
        1 - (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) / R ^ 2 := by
      have : a + b = 1 := hab
      field_simp [hR2.ne']; nlinarith
    linarith
  have hpx := one_sub_norm_sq_div_pos hR hx'
  have hpy := one_sub_norm_sq_div_pos hR hy'
  have hpa : 0 < a * (1 - ‖x‖ ^ 2 / R ^ 2) + b * (1 - ‖y‖ ^ 2 / R ^ 2) := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simpa using hpy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hpx) (mul_nonneg hb hpy.le)
  have hlog1 : a * Real.log (1 - ‖x‖ ^ 2 / R ^ 2) + b * Real.log (1 - ‖y‖ ^ 2 / R ^ 2) ≤
      Real.log (a * (1 - ‖x‖ ^ 2 / R ^ 2) + b * (1 - ‖y‖ ^ 2 / R ^ 2)) :=
    strictConcaveOn_log_Ioi.concaveOn.2 hpx hpy ha hb hab
  have hlog2 := Real.log_le_log hpa harg
  have hG := hCG.2 (mem_univ x) (mem_univ y) ha hb hab
  unfold GR
  simp only [smul_eq_mul] at hG hlog1 ⊢
  linarith

private lemma exp_neg_GR {R : ℝ} (hR : 0 < R) (G : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ < R) :
    Real.exp (-GR R G x) =
      OMA.S_mo_222316.lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2 := by
  have hpos := one_sub_norm_sq_div_pos hR hx
  rw [max_eq_left hpos.le, GR, OMA.S_mo_222316.lc]
  rw [show -(G x - 2 * Real.log (1 - ‖x‖ ^ 2 / R ^ 2)) =
      -G x + 2 * Real.log (1 - ‖x‖ ^ 2 / R ^ 2) by ring, Real.exp_add]
  congr 1
  rw [show 2 * Real.log (1 - ‖x‖ ^ 2 / R ^ 2) =
      Real.log (1 - ‖x‖ ^ 2 / R ^ 2) + Real.log (1 - ‖x‖ ^ 2 / R ^ 2) by ring,
    Real.exp_add, Real.exp_log hpos]
  ring

private noncomputable def p2 {M : ℕ} (w : OAI.LogBrunnMinkowski.Space (2 + M)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => w ⟨i.1, by omega⟩)

private noncomputable def pM {M : ℕ} (w : OAI.LogBrunnMinkowski.Space (2 + M)) :
    Fin M → ℝ :=
  fun j => w ⟨2 + j.1, by omega⟩

private noncomputable def px {M : ℕ} (v : OAI.LogBrunnMinkowski.Space (2 + M + M)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => v ⟨i.1, by omega⟩)

private noncomputable def py {M : ℕ} (v : OAI.LogBrunnMinkowski.Space (2 + M + M)) :
    Fin M → ℝ :=
  fun j => v ⟨2 + j.1, by omega⟩

private noncomputable def pz {M : ℕ} (v : OAI.LogBrunnMinkowski.Space (2 + M + M)) :
    Fin M → ℝ :=
  fun j => v ⟨2 + M + j.1, by omega⟩

private noncomputable def projXY (M : ℕ) :
    OAI.LogBrunnMinkowski.Space (2 + M + M) →ₗ[ℝ] OAI.LogBrunnMinkowski.Space (2 + M) where
  toFun v := WithLp.toLp 2 (fun i : Fin (2 + M) => v ⟨i.1, by omega⟩)
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

private noncomputable def projXZ (M : ℕ) :
    OAI.LogBrunnMinkowski.Space (2 + M + M) →ₗ[ℝ] OAI.LogBrunnMinkowski.Space (2 + M) where
  toFun v := WithLp.toLp 2 (fun i : Fin (2 + M) =>
    if h : i.1 < 2 then v ⟨i.1, by omega⟩ else v ⟨i.1 + M, by omega⟩)
  map_add' u v := by
    ext i; change (if h : i.1 < 2 then (u + v) ⟨i.1, by omega⟩ else (u + v) ⟨i.1 + M, by omega⟩) =
      (if h : i.1 < 2 then u ⟨i.1, by omega⟩ else u ⟨i.1 + M, by omega⟩) +
      (if h : i.1 < 2 then v ⟨i.1, by omega⟩ else v ⟨i.1 + M, by omega⟩)
    split_ifs <;> rfl
  map_smul' c v := by
    ext i; change (if h : i.1 < 2 then (c • v) ⟨i.1, by omega⟩ else (c • v) ⟨i.1 + M, by omega⟩) =
      c * (if h : i.1 < 2 then v ⟨i.1, by omega⟩ else v ⟨i.1 + M, by omega⟩)
    split_ifs <;> rfl

private noncomputable def embXY (M : ℕ) :
    OAI.LogBrunnMinkowski.Space (2 + M) →ₗ[ℝ] OAI.LogBrunnMinkowski.Space (2 + M + M) where
  toFun u := WithLp.toLp 2 (fun i : Fin (2 + M + M) =>
    if h : i.1 < 2 + M then u ⟨i.1, h⟩ else 0)
  map_add' u v := by
    ext i; change (if h : i.1 < 2 + M then (u + v) ⟨i.1, h⟩ else 0) =
      (if h : i.1 < 2 + M then u ⟨i.1, h⟩ else 0) + (if h : i.1 < 2 + M then v ⟨i.1, h⟩ else 0)
    split_ifs <;> simp
  map_smul' c u := by
    ext i; change (if h : i.1 < 2 + M then (c • u) ⟨i.1, h⟩ else 0) =
      c * (if h : i.1 < 2 + M then u ⟨i.1, h⟩ else 0)
    split_ifs <;> simp

private noncomputable def embXZ (M : ℕ) :
    OAI.LogBrunnMinkowski.Space (2 + M) →ₗ[ℝ] OAI.LogBrunnMinkowski.Space (2 + M + M) where
  toFun u := WithLp.toLp 2 (fun i : Fin (2 + M + M) =>
    if h1 : i.1 < 2 then u ⟨i.1, by omega⟩
    else if h2 : 2 + M ≤ i.1 then u ⟨i.1 - M, by omega⟩
    else 0)
  map_add' u v := by
    ext i
    change (if h1 : i.1 < 2 then (u + v) ⟨i.1, by omega⟩
        else if h2 : 2 + M ≤ i.1 then (u + v) ⟨i.1 - M, by omega⟩ else 0) =
      (if h1 : i.1 < 2 then u ⟨i.1, by omega⟩
        else if h2 : 2 + M ≤ i.1 then u ⟨i.1 - M, by omega⟩ else 0) +
      (if h1 : i.1 < 2 then v ⟨i.1, by omega⟩
        else if h2 : 2 + M ≤ i.1 then v ⟨i.1 - M, by omega⟩ else 0)
    split_ifs <;> simp
  map_smul' c u := by
    ext i
    change (if h1 : i.1 < 2 then (c • u) ⟨i.1, by omega⟩
        else if h2 : 2 + M ≤ i.1 then (c • u) ⟨i.1 - M, by omega⟩ else 0) =
      c * (if h1 : i.1 < 2 then u ⟨i.1, by omega⟩
        else if h2 : 2 + M ≤ i.1 then u ⟨i.1 - M, by omega⟩ else 0)
    split_ifs <;> simp

private lemma inner_embXY (M : ℕ) (v : OAI.LogBrunnMinkowski.Space (2 + M + M))
    (u : OAI.LogBrunnMinkowski.Space (2 + M)) :
    ⟪v, embXY M u⟫_ℝ = ⟪projXY M v, u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_add (a := 2 + M) (b := M)]
  have h0 : ∑ j : Fin M, (embXY M u).ofLp (Fin.natAdd (2 + M) j) * v.ofLp (Fin.natAdd (2 + M) j) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    have hlt : ¬ (2 + M + j.1 < 2 + M) := by omega
    change (if h : 2 + M + j.1 < 2 + M then u ⟨2 + M + j.1, h⟩ else 0) * _ = 0
    rw [dif_neg hlt, zero_mul]
  rw [h0, add_zero]
  apply Finset.sum_congr rfl; intro i _
  change (if h : i.1 < 2 + M then u ⟨i.1, h⟩ else 0) * v.ofLp (Fin.castAdd M i) =
    u.ofLp i * v.ofLp ⟨i.1, by omega⟩
  rw [dif_pos i.2]; rfl

private lemma inner_embXZ (M : ℕ) (v : OAI.LogBrunnMinkowski.Space (2 + M + M))
    (u : OAI.LogBrunnMinkowski.Space (2 + M)) :
    ⟪v, embXZ M u⟫_ℝ = ⟪projXZ M v, u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fin.sum_univ_add (a := 2 + M) (b := M), Fin.sum_univ_add (a := 2) (b := M),
    Fin.sum_univ_add (a := 2) (b := M)]
  have hmid : ∑ j : Fin M,
      (embXZ M u).ofLp (Fin.castAdd M (Fin.natAdd 2 j)) *
        v.ofLp (Fin.castAdd M (Fin.natAdd 2 j)) = 0 := by
    apply Finset.sum_eq_zero; intro j _
    have h1 : ¬ (2 + j.1 < 2) := by omega
    have h2 : ¬ (2 + M ≤ 2 + j.1) := by omega
    change (if h1 : 2 + j.1 < 2 then u ⟨2 + j.1, by omega⟩
      else if h2 : 2 + M ≤ 2 + j.1 then u ⟨2 + j.1 - M, by omega⟩ else 0) * _ = 0
    rw [dif_neg h1, dif_neg h2, zero_mul]
  rw [hmid, add_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl; intro i _
    have hi : i.1 < 2 := i.2
    change (if h1 : i.1 < 2 then u ⟨i.1, by omega⟩
        else if h2 : 2 + M ≤ i.1 then u ⟨i.1 - M, by omega⟩ else 0) *
      v.ofLp (Fin.castAdd M (Fin.castAdd M i)) =
      u.ofLp (Fin.castAdd M i) *
      (if h : i.1 < 2 then v.ofLp ⟨i.1, by omega⟩ else v.ofLp ⟨i.1 + M, by omega⟩)
    rw [dif_pos hi, dif_pos hi]; rfl
  · apply Finset.sum_congr rfl; intro j _
    have h1 : ¬ (2 + M + j.1 < 2) := by omega
    have h2 : 2 + M ≤ 2 + M + j.1 := by omega
    have h3 : ¬ (2 + j.1 < 2) := by omega
    change (if h1 : 2 + M + j.1 < 2 then u ⟨2 + M + j.1, by omega⟩
        else if h2 : 2 + M ≤ 2 + M + j.1 then u ⟨2 + M + j.1 - M, by omega⟩ else 0) *
      v.ofLp (Fin.natAdd (2 + M) j) =
      u.ofLp (Fin.natAdd 2 j) *
      (if h : 2 + j.1 < 2 then v.ofLp ⟨2 + j.1, by omega⟩ else v.ofLp ⟨2 + j.1 + M, by omega⟩)
    rw [dif_neg h1, dif_pos h2, dif_neg h3]
    congr 1
    · exact congrArg u.ofLp (Fin.ext (by simp [Fin.natAdd]; omega))
    · exact congrArg v.ofLp (Fin.ext (by simp [Fin.natAdd]; omega))

private lemma mem_of_forall_inner_le_support {k : ℕ} {C : Set (OAI.LogBrunnMinkowski.Space k)}
    (hclosed : IsClosed C) (hconv : Convex ℝ C) (h0 : (0 : OAI.LogBrunnMinkowski.Space k) ∈ C)
    (hcomp : IsCompact C) {x : OAI.LogBrunnMinkowski.Space k}
    (hx : ∀ u : OAI.LogBrunnMinkowski.Space k, ⟪x, u⟫_ℝ ≤ OAI.LogBrunnMinkowski.support C u) :
    x ∈ C := by
  by_contra hxC
  obtain ⟨f, s, hfx, hfC⟩ := geometric_hahn_banach_point_closed hconv hclosed hxC
  let u := (InnerProductSpace.toDual ℝ (OAI.LogBrunnMinkowski.Space k)).symm (-f)
  have hfu : ∀ y, ⟪y, u⟫_ℝ = -f y := fun y => by
    rw [real_inner_comm]
    simpa [u] using (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (E := OAI.LogBrunnMinkowski.Space k) (y := -f) (x := y))
  have hne : ((fun y => ⟪y, u⟫_ℝ) '' C).Nonempty := ⟨0, ⟨0, h0, by simp⟩⟩
  have hsup : OAI.LogBrunnMinkowski.support C u ≤ -s := by
    apply csSup_le hne
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [hfu y]
    linarith [hfC y hy]
  have hle := hx u
  rw [hfu x] at hle
  linarith

private lemma support_nonneg_of_zero_mem {k : ℕ} {C : Set (OAI.LogBrunnMinkowski.Space k)}
    (h0 : (0 : OAI.LogBrunnMinkowski.Space k) ∈ C) (hcomp : IsCompact C)
    (u : OAI.LogBrunnMinkowski.Space k) : 0 ≤ OAI.LogBrunnMinkowski.support C u := by
  have hbdd : BddAbove ((fun y => ⟪y, u⟫_ℝ) '' C) :=
    (hcomp.image (continuous_id.inner continuous_const)).bddAbove
  have hmem : (0 : ℝ) ∈ (fun y => ⟪y, u⟫_ℝ) '' C := ⟨0, h0, by simp⟩
  exact le_csSup hbdd hmem

private lemma support_homog {k : ℕ} {C : Set (OAI.LogBrunnMinkowski.Space k)}
    (h0 : (0 : OAI.LogBrunnMinkowski.Space k) ∈ C) (hcomp : IsCompact C)
    {c : ℝ} (hc : 0 < c) (u : OAI.LogBrunnMinkowski.Space k) :
    OAI.LogBrunnMinkowski.support C (c • u) = c * OAI.LogBrunnMinkowski.support C u := by
  unfold OAI.LogBrunnMinkowski.support
  have hset : (fun x => ⟪x, c • u⟫_ℝ) '' C = (fun r => c * r) '' ((fun x => ⟪x, u⟫_ℝ) '' C) := by
    ext r; simp only [mem_image, inner_smul_right]; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟪x, u⟫_ℝ, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [hset]
  have hne : ((fun x => ⟪x, u⟫_ℝ) '' C).Nonempty := ⟨0, ⟨0, h0, by simp⟩⟩
  have hbdd : BddAbove ((fun x => ⟪x, u⟫_ℝ) '' C) :=
    (hcomp.image (continuous_id.inner continuous_const)).bddAbove
  exact (Monotone.map_csSup_of_continuousAt (f := fun r => c * r)
    (continuous_const.mul continuous_id).continuousAt
    (fun _ _ h => mul_le_mul_of_nonneg_left h hc.le) hne hbdd).symm

private lemma mem_logCombination_forall {k : ℕ} {K L : Set (OAI.LogBrunnMinkowski.Space k)}
    (hK0 : (0 : OAI.LogBrunnMinkowski.Space k) ∈ K) (hL0 : (0 : OAI.LogBrunnMinkowski.Space k) ∈ L)
    (hKc : IsCompact K) (hLc : IsCompact L)
    {v : OAI.LogBrunnMinkowski.Space k}
    (hv : v ∈ OAI.LogBrunnMinkowski.logCombination K L (1 / 2))
    (w : OAI.LogBrunnMinkowski.Space k) :
    ⟪v, w⟫_ℝ ≤ (OAI.LogBrunnMinkowski.support K w) ^ (1 / 2 : ℝ) *
      (OAI.LogBrunnMinkowski.support L w) ^ (1 / 2 : ℝ) := by
  by_cases hw : w = 0
  · subst hw
    simp only [inner_zero_right]
    exact mul_nonneg (Real.rpow_nonneg (support_nonneg_of_zero_mem hK0 hKc 0) _)
      (Real.rpow_nonneg (support_nonneg_of_zero_mem hL0 hLc 0) _)
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let u := ‖w‖⁻¹ • w
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
    have hvu := hv u hu
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12] at hvu
    have hwu : w = ‖w‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hwn.ne']
    rw [hwu, inner_smul_right, support_homog hK0 hKc hwn, support_homog hL0 hLc hwn,
      Real.mul_rpow hwn.le (support_nonneg_of_zero_mem hK0 hKc u),
      Real.mul_rpow hwn.le (support_nonneg_of_zero_mem hL0 hLc u)]
    have hsq : ‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ) = ‖w‖ := by
      rw [← Real.rpow_add hwn]; norm_num
    calc ‖w‖ * ⟪v, u⟫_ℝ ≤ ‖w‖ * (OAI.LogBrunnMinkowski.support K u ^ (1 / 2 : ℝ) *
          OAI.LogBrunnMinkowski.support L u ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hvu hwn.le
      _ = (‖w‖ ^ (1 / 2 : ℝ) * ‖w‖ ^ (1 / 2 : ℝ)) *
          (OAI.LogBrunnMinkowski.support K u ^ (1 / 2 : ℝ) *
           OAI.LogBrunnMinkowski.support L u ^ (1 / 2 : ℝ)) := by rw [hsq]
      _ = (‖w‖ ^ (1 / 2 : ℝ) * OAI.LogBrunnMinkowski.support K u ^ (1 / 2 : ℝ)) *
          (‖w‖ ^ (1 / 2 : ℝ) * OAI.LogBrunnMinkowski.support L u ^ (1 / 2 : ℝ)) := by ring

private lemma volume_fin_box {M : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    (volume : Measure (Fin M → ℝ)) {y : Fin M → ℝ | ∀ j, |y j| ≤ a} =
      (ENNReal.ofReal (2 * a)) ^ M := by
  have hset : {y : Fin M → ℝ | ∀ j, |y j| ≤ a} = Set.univ.pi (fun _ : Fin M => Set.Icc (-a) a) := by
    ext y; simp [abs_le, Pi.le_def, forall_and]
  rw [hset, MeasureTheory.volume_pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private noncomputable def splitMeasEquiv (M : ℕ) :
    OAI.LogBrunnMinkowski.Space (2 + M + M) ≃ᵐ
      (EuclideanSpace ℝ (Fin 2) × ((Fin M → ℝ) × (Fin M → ℝ))) :=
  (MeasurableEquiv.toLp 2 (Fin (2 + M + M) → ℝ)).symm.trans
    (((MeasurableEquiv.piCongrLeft (fun _ : Fin (2 + M + M) => ℝ)
        (((finSumFinEquiv (m := 2) (n := M)).sumCongr (Equiv.refl (Fin M))).trans
          (finSumFinEquiv (m := 2 + M) (n := M)))).symm).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin 2 ⊕ Fin M) ⊕ Fin M => ℝ)).trans
        ((((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin M => ℝ)).trans
            ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).prodCongr
              (MeasurableEquiv.refl (Fin M → ℝ)))).prodCongr
          (MeasurableEquiv.refl (Fin M → ℝ))).trans
          MeasurableEquiv.prodAssoc)))

private lemma splitMeasEquiv_mp (M : ℕ) :
    MeasurePreserving (splitMeasEquiv M) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin (2 + M + M) → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin (2 + M + M))).symm
  have h2 : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin (2 + M + M) => ℝ)
        (((finSumFinEquiv (m := 2) (n := M)).sumCongr (Equiv.refl (Fin M))).trans
          (finSumFinEquiv (m := 2 + M) (n := M)))).symm) volume volume :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ => ℝ) _).symm
  have h3 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin 2 ⊕ Fin M) ⊕ Fin M => ℝ)) volume volume :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi _
  have h4 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin M => ℝ)) volume volume :=
    MeasureTheory.volume_measurePreserving_sumPiEquivProdPi _
  have h5 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin 2)
  have h6 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := EuclideanSpace ℝ (Fin 2))
      (β := Fin M → ℝ) (γ := Fin M → ℝ)) volume volume :=
    MeasureTheory.volume_preserving_prodAssoc
  have h45 : MeasurePreserving
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin M => ℝ)).trans
        ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).prodCongr
          (MeasurableEquiv.refl (Fin M → ℝ)))) volume volume :=
    (h5.prod (MeasurePreserving.id volume)).comp h4
  exact h6.comp ((h45.prod (MeasurePreserving.id volume)).comp (h3.comp (h2.comp h1)))

private lemma splitMeasEquiv_apply (M : ℕ) (v : OAI.LogBrunnMinkowski.Space (2 + M + M)) :
    splitMeasEquiv M v = (px v, (py v, pz v)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i; rfl
  · ext j; rfl
  · ext j; rfl

private lemma pow_one_sub_div_le_exp {c : ℝ} (M : ℕ) (hM : 0 < M) :
    (max (1 - c / (M : ℝ)) 0) ^ M ≤ Real.exp (-c) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  by_cases h : c ≤ M
  · have h0 : 0 ≤ 1 - c / M := by
      have : c / M ≤ 1 := (div_le_one hMpos).mpr h
      linarith
    rw [max_eq_left h0]
    have hstep : 1 - c / M ≤ Real.exp (-(c / M)) := by
      have := Real.add_one_le_exp (-(c / M))
      linarith
    calc (1 - c / M) ^ M ≤ (Real.exp (-(c / M))) ^ M := pow_le_pow_left₀ h0 hstep M
      _ = Real.exp ((M : ℝ) * (-(c / M))) := (Real.exp_nat_mul _ M).symm
      _ = Real.exp (-c) := by congr 1; field_simp [hMpos.ne']
  · rw [max_eq_right]
    · rw [zero_pow hM.ne']; exact (Real.exp_pos _).le
    · have : 1 < c / M := (one_lt_div hMpos).mpr (lt_of_not_ge h)
      linarith

private lemma tendsto_pow_max_one_sub_div (c : ℝ) :
    Tendsto (fun M : ℕ => (max (1 - c / (M : ℝ)) 0) ^ M) atTop (𝓝 (Real.exp (-c))) := by
  have hbase : Tendsto (fun M : ℕ => (1 + (-c) / (M : ℝ)) ^ M) atTop (𝓝 (Real.exp (-c))) :=
    Real.tendsto_one_add_div_pow_exp (-c)
  apply hbase.congr'
  filter_upwards [eventually_gt_atTop (Nat.ceil (max c 0))] with M hM
  have hle : c ≤ (M : ℝ) := by
    have h1 : c ≤ max c 0 := le_max_left _ _
    have h2 : max c 0 ≤ (Nat.ceil (max c 0) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (max c 0) : ℝ) < M := Nat.cast_lt.mpr hM
    linarith
  have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.mpr hM)
  have h0 : 0 ≤ 1 - c / M := by
    have : c / M ≤ 1 := (div_le_one hMpos).mpr hle
    linarith
  rw [max_eq_left h0, sub_eq_add_neg, neg_div]

private noncomputable def CFset (F : EuclideanSpace ℝ (Fin 2) → ℝ) (L : ℝ) (M : ℕ) :
    Set (OAI.LogBrunnMinkowski.Space (2 + M)) :=
  {w | ‖p2 w‖ ≤ L ∧ ∀ j : Fin M, F (p2 w) + (M : ℝ) * |pM w j| ≤ M}

private noncomputable def CGset (G : EuclideanSpace ℝ (Fin 2) → ℝ) (R : ℝ) (M : ℕ) :
    Set (OAI.LogBrunnMinkowski.Space (2 + M)) :=
  {w | ‖p2 w‖ < R ∧ ∀ j : Fin M, GR R G (p2 w) + (M : ℝ) * |pM w j| ≤ M}

private noncomputable def Kset (F G : EuclideanSpace ℝ (Fin 2) → ℝ) (L R : ℝ) (M : ℕ) (u : ℝ) :
    Set (OAI.LogBrunnMinkowski.Space (2 + M + M)) :=
  projXY M ⁻¹' CFset F L M ∩ (fun v => Real.exp u • projXZ M v) ⁻¹' CGset G R M

private lemma continuous_p2 (M : ℕ) : Continuous (p2 (M := M)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => PiLp.continuous_apply 2 _ _)

private lemma continuous_pM (M : ℕ) (j : Fin M) : Continuous (fun w => pM (M := M) w j) :=
  PiLp.continuous_apply 2 _ _

private lemma CFset_props {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCF : ConvexOn ℝ univ F) (hFcont : Continuous F) (hFnn : ∀ x, 0 ≤ F x) (hF0 : F 0 = 0)
    {L : ℝ} (hLpos : 0 < L) {M : ℕ} (hM1 : 1 ≤ M) :
    IsClosed (CFset F L M) ∧ IsCompact (CFset F L M) ∧ Convex ℝ (CFset F L M) ∧
      (0 : OAI.LogBrunnMinkowski.Space (2 + M)) ∈ CFset F L M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hcl : IsClosed (CFset F L M) := by
    have h1 : IsClosed {w : OAI.LogBrunnMinkowski.Space (2 + M) | ‖p2 w‖ ≤ L} :=
      isClosed_le (continuous_p2 M).norm continuous_const
    have h2 : IsClosed {w : OAI.LogBrunnMinkowski.Space (2 + M) |
        ∀ j : Fin M, F (p2 w) + (M : ℝ) * |pM w j| ≤ M} := by
      rw [show {w | ∀ j : Fin M, F (p2 w) + (M : ℝ) * |pM w j| ≤ M} =
          ⋂ j : Fin M, {w | F (p2 w) + (M : ℝ) * |pM w j| ≤ M} by ext; simp]
      exact isClosed_iInter fun j =>
        isClosed_le ((hFcont.comp (continuous_p2 M)).add (continuous_const.mul (continuous_pM M j).abs))
          continuous_const
    exact h1.inter h2
  have hcp : IsCompact (CFset F L M) := by
    refine Metric.isCompact_of_isClosed_isBounded hcl ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt (L ^ 2 + M), fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖w‖ ^ 2 ≤ L ^ 2 + M := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add (a := 2) (b := M)]
      have h1 : ∑ i : Fin 2, ‖w (Fin.castAdd M i)‖ ^ 2 ≤ L ^ 2 := by
        have : ∑ i : Fin 2, ‖w (Fin.castAdd M i)‖ ^ 2 = ‖p2 w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; rfl
        rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) hw.1 2
      have h2 : ∑ j : Fin M, ‖w (Fin.natAdd 2 j)‖ ^ 2 ≤ M := by
        calc ∑ j : Fin M, ‖w (Fin.natAdd 2 j)‖ ^ 2
            ≤ ∑ _j : Fin M, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
              have hj := hw.2 j
              have hF0' := hFnn (p2 w)
              have habs : |pM w j| ≤ 1 := by nlinarith
              have hnorm : ‖w (Fin.natAdd 2 j)‖ ≤ 1 := by
                simpa only [Real.norm_eq_abs, pM, Fin.natAdd] using habs
              nlinarith [norm_nonneg (w (Fin.natAdd 2 j))]
          _ = M := by simp
      linarith
    exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm) (Real.sqrt_nonneg _)
  have hcv : Convex ℝ (CFset F L M) := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    have hp2_lin : p2 (a • w₁ + b • w₂) = a • p2 w₁ + b • p2 w₂ := by ext i; simp [p2]
    have hpM_lin : ∀ j, pM (a • w₁ + b • w₂) j = a * pM w₁ j + b * pM w₂ j := fun j => by
      simp [pM]
    refine ⟨?_, fun j => ?_⟩
    · rw [hp2_lin]
      calc ‖a • p2 w₁ + b • p2 w₂‖ ≤ ‖a • p2 w₁‖ + ‖b • p2 w₂‖ := norm_add_le _ _
        _ = a * ‖p2 w₁‖ + b * ‖p2 w₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * L + b * L := add_le_add (mul_le_mul_of_nonneg_left hw₁.1 ha)
            (mul_le_mul_of_nonneg_left hw₂.1 hb)
        _ = L := by nlinarith
    · rw [hp2_lin, hpM_lin j]
      have hF' := hCF.2 (mem_univ (p2 w₁)) (mem_univ (p2 w₂)) ha hb hab
      simp only [smul_eq_mul] at hF'
      have habs : |a * pM w₁ j + b * pM w₂ j| ≤ a * |pM w₁ j| + b * |pM w₂ j| := by
        calc |a * pM w₁ j + b * pM w₂ j| ≤ |a * pM w₁ j| + |b * pM w₂ j| := abs_add_le _ _
          _ = a * |pM w₁ j| + b * |pM w₂ j| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      nlinarith [hw₁.2 j, hw₂.2 j]
  have h0 : (0 : OAI.LogBrunnMinkowski.Space (2 + M)) ∈ CFset F L M := by
    refine ⟨?_, fun j => ?_⟩
    · have : p2 (0 : OAI.LogBrunnMinkowski.Space (2 + M)) = 0 := by ext i; simp [p2]
      rw [this, norm_zero]; exact hLpos.le
    · have h1 : p2 (0 : OAI.LogBrunnMinkowski.Space (2 + M)) = 0 := by ext i; simp [p2]
      have h2 : pM (0 : OAI.LogBrunnMinkowski.Space (2 + M)) j = 0 := by simp [pM]
      rw [h1, h2, hF0, abs_zero, mul_zero, add_zero]; exact hMpos.le
  exact ⟨hcl, hcp, hcv, h0⟩

private lemma CGset_props {G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCG : ConvexOn ℝ univ G) (hGcont : Continuous G) (hGnn : ∀ x, 0 ≤ G x) (hG0 : G 0 = 0)
    {R : ℝ} (hR : 0 < R) {M : ℕ} (hM1 : 1 ≤ M) :
    let RM := R * Real.sqrt (1 - Real.exp (-(M : ℝ) / 2))
    (0 < RM ∧ RM < R) ∧
    (∀ w ∈ CGset G R M, ‖p2 w‖ ≤ RM) ∧
    IsClosed (CGset G R M) ∧ IsCompact (CGset G R M) ∧ Convex ℝ (CGset G R M) ∧
      (0 : OAI.LogBrunnMinkowski.Space (2 + M)) ∈ CGset G R M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let RM : ℝ := R * Real.sqrt (1 - Real.exp (-(M : ℝ) / 2))
  have hexp_lt1 : Real.exp (-(M : ℝ) / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsub_pos : 0 < 1 - Real.exp (-(M : ℝ) / 2) := by linarith
  have hsub_lt1 : 1 - Real.exp (-(M : ℝ) / 2) < 1 := by linarith [Real.exp_pos (-(M : ℝ) / 2)]
  have hRM_pos : 0 < RM := by positivity
  have hRM_lt : RM < R := by
    have hsq : Real.sqrt (1 - Real.exp (-(M : ℝ) / 2)) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; simpa using hsub_lt1
    nlinarith
  have hCG_norm : ∀ w ∈ CGset G R M, ‖p2 w‖ ≤ RM := by
    intro w ⟨hwR, hwM⟩
    have hGRle : GR R G (p2 w) ≤ M := by
      have h0 := hwM ⟨0, by omega⟩
      have : 0 ≤ (M : ℝ) * |pM w ⟨0, by omega⟩| := by positivity
      linarith
    have hlog : -(M : ℝ) / 2 ≤ Real.log (1 - ‖p2 w‖ ^ 2 / R ^ 2) := by
      have hG0' := hGnn (p2 w)
      unfold GR at hGRle; linarith
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (one_sub_norm_sq_div_pos hR hwR)] at hexp
    have hsq : ‖p2 w‖ ^ 2 ≤ RM ^ 2 := by
      dsimp [RM]
      rw [mul_pow, Real.sq_sqrt hsub_pos.le]
      have h1 : ‖p2 w‖ ^ 2 / R ^ 2 ≤ 1 - Real.exp (-(M : ℝ) / 2) := by linarith
      exact ((div_le_iff₀ (by positivity : (0 : ℝ) < R ^ 2)).mp h1).trans_eq (mul_comm _ _)
    exact le_of_sq_le_sq hsq hRM_pos.le
  have hCG_eq : CGset G R M =
      {w | ‖p2 w‖ ≤ RM ∧ ∀ j : Fin M, GR R G (p2 w) + (M : ℝ) * |pM w j| ≤ M} := by
    ext w; constructor
    · intro hw; exact ⟨hCG_norm w hw, hw.2⟩
    · rintro ⟨hwRM, hwM⟩; exact ⟨hwRM.trans_lt hRM_lt, hwM⟩
  have hcl : IsClosed (CGset G R M) := by
    rw [hCG_eq]
    have h1 : IsClosed {w : OAI.LogBrunnMinkowski.Space (2 + M) | ‖p2 w‖ ≤ RM} :=
      isClosed_le (continuous_p2 M).norm continuous_const
    have hGRcont : ContinuousOn (fun w : OAI.LogBrunnMinkowski.Space (2 + M) => GR R G (p2 w))
        {w | ‖p2 w‖ ≤ RM} := by
      apply ContinuousOn.sub (hGcont.comp (continuous_p2 M)).continuousOn
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.log
      · exact (continuous_const.sub (((continuous_p2 M).norm.pow 2).div_const _)).continuousOn
      · intro w hw; exact (one_sub_norm_sq_div_pos hR (lt_of_le_of_lt hw hRM_lt)).ne'
    have h2 : ∀ j : Fin M, IsClosed ({w | ‖p2 w‖ ≤ RM} ∩
        {w | GR R G (p2 w) + (M : ℝ) * |pM w j| ≤ M}) := fun j =>
      (hGRcont.add (continuous_const.mul (continuous_pM M j).abs).continuousOn).preimage_isClosed_of_isClosed
        h1 isClosed_Iic
    have heq : {w | ‖p2 w‖ ≤ RM ∧ ∀ j : Fin M, GR R G (p2 w) + (M : ℝ) * |pM w j| ≤ M} =
        {w | ‖p2 w‖ ≤ RM} ∩ ⋂ j : Fin M, ({w | ‖p2 w‖ ≤ RM} ∩
          {w | GR R G (p2 w) + (M : ℝ) * |pM w j| ≤ M}) := by
      ext w; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j => ⟨h1, h2 j⟩⟩, fun ⟨h1, h2⟩ => ⟨h1, fun j => (h2 j).2⟩⟩
    rw [heq]
    exact h1.inter (isClosed_iInter h2)
  have hcp : IsCompact (CGset G R M) := by
    refine Metric.isCompact_of_isClosed_isBounded hcl ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt (RM ^ 2 + M), fun w hw => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖w‖ ^ 2 ≤ RM ^ 2 + M := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add (a := 2) (b := M)]
      have h1 : ∑ i : Fin 2, ‖w (Fin.castAdd M i)‖ ^ 2 ≤ RM ^ 2 := by
        have : ∑ i : Fin 2, ‖w (Fin.castAdd M i)‖ ^ 2 = ‖p2 w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; rfl
        rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) (hCG_norm w hw) 2
      have h2 : ∑ j : Fin M, ‖w (Fin.natAdd 2 j)‖ ^ 2 ≤ M := by
        calc ∑ j : Fin M, ‖w (Fin.natAdd 2 j)‖ ^ 2
            ≤ ∑ _j : Fin M, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
              have hj := hw.2 j
              have hGR0 := GR_nonneg hR hGnn hw.1
              have habs : |pM w j| ≤ 1 := by nlinarith
              have hnorm : ‖w (Fin.natAdd 2 j)‖ ≤ 1 := by
                simpa only [Real.norm_eq_abs, pM, Fin.natAdd] using habs
              nlinarith [norm_nonneg (w (Fin.natAdd 2 j))]
          _ = M := by simp
      linarith
    exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm) (Real.sqrt_nonneg _)
  have hcv : Convex ℝ (CGset G R M) := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    have hp2_lin : p2 (a • w₁ + b • w₂) = a • p2 w₁ + b • p2 w₂ := by ext i; simp [p2]
    have hpM_lin : ∀ j, pM (a • w₁ + b • w₂) j = a * pM w₁ j + b * pM w₂ j := fun j => by
      simp [pM]
    have hlt : ‖a • p2 w₁ + b • p2 w₂‖ < R := by
      have h1 : ‖a • p2 w₁ + b • p2 w₂‖ ≤ a * ‖p2 w₁‖ + b * ‖p2 w₂‖ := by
        calc ‖a • p2 w₁ + b • p2 w₂‖ ≤ ‖a • p2 w₁‖ + ‖b • p2 w₂‖ := norm_add_le _ _
          _ = a * ‖p2 w₁‖ + b * ‖p2 w₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      have h2 : a * ‖p2 w₁‖ + b * ‖p2 w₂‖ < a * R + b * R := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · have : b = 1 := by linarith
          subst this; simpa using hw₂.1
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hw₁.1 ha')
            (mul_le_mul_of_nonneg_left hw₂.1.le hb)
      have h3 : a * R + b * R = R := by nlinarith
      linarith
    refine ⟨hp2_lin ▸ hlt, fun j => ?_⟩
    rw [hp2_lin, hpM_lin j]
    have hGR' := (GR_convexOn hR hCG).2
      (by simpa [Metric.mem_ball, dist_zero_right] using hw₁.1)
      (by simpa [Metric.mem_ball, dist_zero_right] using hw₂.1) ha hb hab
    simp only [smul_eq_mul] at hGR'
    have habs : |a * pM w₁ j + b * pM w₂ j| ≤ a * |pM w₁ j| + b * |pM w₂ j| := by
      calc |a * pM w₁ j + b * pM w₂ j| ≤ |a * pM w₁ j| + |b * pM w₂ j| := abs_add_le _ _
        _ = a * |pM w₁ j| + b * |pM w₂ j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith [hw₁.2 j, hw₂.2 j]
  have h0 : (0 : OAI.LogBrunnMinkowski.Space (2 + M)) ∈ CGset G R M := by
    refine ⟨?_, fun j => ?_⟩
    · have : p2 (0 : OAI.LogBrunnMinkowski.Space (2 + M)) = 0 := by ext i; simp [p2]
      rw [this, norm_zero]; exact hR
    · have h1 : p2 (0 : OAI.LogBrunnMinkowski.Space (2 + M)) = 0 := by ext i; simp [p2]
      have h2 : pM (0 : OAI.LogBrunnMinkowski.Space (2 + M)) j = 0 := by simp [pM]
      rw [h1, h2, GR_zero R hG0, abs_zero, mul_zero, add_zero]; exact hMpos.le
  exact ⟨⟨hRM_pos, hRM_lt⟩, hCG_norm, hcl, hcp, hcv, h0⟩

private lemma Kset_bound1 {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hFnn : ∀ x, 0 ≤ F x) {L : ℝ} {M : ℕ} (hM1 : 1 ≤ M)
    {v : OAI.LogBrunnMinkowski.Space (2 + M + M)} (hvCF : projXY M v ∈ CFset F L M) :
    ‖projXY M v‖ ^ 2 ≤ L ^ 2 + M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add (a := 2) (b := M)]
  have ha : ∑ i : Fin 2, ‖projXY M v (Fin.castAdd M i)‖ ^ 2 ≤ L ^ 2 := by
    have : ∑ i : Fin 2, ‖projXY M v (Fin.castAdd M i)‖ ^ 2 = ‖p2 (projXY M v)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    rw [this]; exact pow_le_pow_left₀ (norm_nonneg _) hvCF.1 2
  have hb : ∑ j : Fin M, ‖projXY M v (Fin.natAdd 2 j)‖ ^ 2 ≤ M := by
    calc ∑ j : Fin M, ‖projXY M v (Fin.natAdd 2 j)‖ ^ 2
        ≤ ∑ _j : Fin M, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          have hj := hvCF.2 j
          have hF0' := hFnn (p2 (projXY M v))
          have habs : |pM (projXY M v) j| ≤ 1 := by nlinarith
          have hnorm : ‖projXY M v (Fin.natAdd 2 j)‖ ≤ 1 := by
            simpa only [Real.norm_eq_abs, pM, Fin.natAdd] using habs
          nlinarith [norm_nonneg (projXY M v (Fin.natAdd 2 j))]
      _ = M := by simp
  linarith

private lemma Kset_bound2 {G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hGnn : ∀ x, 0 ≤ G x) {R : ℝ} (hR : 0 < R) {M : ℕ} (hM1 : 1 ≤ M) (u : ℝ)
    {v : OAI.LogBrunnMinkowski.Space (2 + M + M)}
    (hvCG : Real.exp u • projXZ M v ∈ CGset G R M) :
    ∑ j : Fin M, ‖v (Fin.natAdd (2 + M) j)‖ ^ 2 ≤ Real.exp (-2 * u) * M := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  calc ∑ j : Fin M, ‖v (Fin.natAdd (2 + M) j)‖ ^ 2
      ≤ ∑ _j : Fin M, Real.exp (-2 * u) := Finset.sum_le_sum fun j _ => by
        have hj := hvCG.2 j
        have hGR0 := GR_nonneg hR hGnn hvCG.1
        have habs : |pM (Real.exp u • projXZ M v) j| ≤ 1 := by nlinarith
        have hcoord : pM (Real.exp u • projXZ M v) j =
            Real.exp u * v (Fin.natAdd (2 + M) j) := by
          have hlt : ¬ (2 + j.1 < 2) := by omega
          change Real.exp u * (if h : 2 + j.1 < 2 then v ⟨2 + j.1, by omega⟩
            else v ⟨2 + j.1 + M, by omega⟩) = Real.exp u * v (Fin.natAdd (2 + M) j)
          rw [dif_neg hlt]
          exact congrArg (fun k => Real.exp u * v k) (Fin.ext (by dsimp [Fin.natAdd]; omega))
        rw [hcoord, abs_mul, abs_of_pos (Real.exp_pos u)] at habs
        have hle : |v (Fin.natAdd (2 + M) j)| ≤ Real.exp (-u) := by
          rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos u)]; linarith
        have hsq : ‖v (Fin.natAdd (2 + M) j)‖ ^ 2 ≤ (Real.exp (-u)) ^ 2 := by
          rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-u) = -2 * u by push_cast; ring] at hsq
    _ = M * Real.exp (-2 * u) := by simp
    _ = Real.exp (-2 * u) * M := mul_comm _ _

private lemma Kset_compact {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCF : ConvexOn ℝ univ F) (hCG : ConvexOn ℝ univ G)
    (hFcont : Continuous F) (hGcont : Continuous G)
    (hFnn : ∀ x, 0 ≤ F x) (hGnn : ∀ x, 0 ≤ G x) (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    {L R : ℝ} (hLpos : 0 < L) (hR : 0 < R) {M : ℕ} (hM1 : 1 ≤ M) (u : ℝ) :
    IsCompact (Kset F G L R M u) := by
  obtain ⟨hCF_closed, _, _, _⟩ := CFset_props hCF hFcont hFnn hF0 hLpos hM1
  obtain ⟨_, _, hCG_closed, _, _, _⟩ := CGset_props hCG hGcont hGnn hG0 hR hM1
  have hpXY_cont : Continuous (projXY M) := (projXY M).continuous_of_finiteDimensional
  have hpXZ_cont : Continuous (projXZ M) := (projXZ M).continuous_of_finiteDimensional
  have hK_closed : IsClosed (Kset F G L R M u) :=
    (hCF_closed.preimage hpXY_cont).inter
      (hCG_closed.preimage ((continuous_const_smul (Real.exp u)).comp hpXZ_cont))
  refine Metric.isCompact_of_isClosed_isBounded hK_closed ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt (L ^ 2 + M + Real.exp (-2 * u) * M), fun v hv => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := Kset_bound1 hFnn hM1 hv.1
  have h2 := Kset_bound2 hGnn hR hM1 u hv.2
  have hsq : ‖v‖ ^ 2 ≤ L ^ 2 + M + Real.exp (-2 * u) * M := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add (a := 2 + M) (b := M)]
    have hxy : ∑ i : Fin (2 + M), ‖v (Fin.castAdd M i)‖ ^ 2 = ‖projXY M v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; rfl
    linarith
  exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm) (Real.sqrt_nonneg _)

private lemma Kset_int {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCG : ConvexOn ℝ univ G)
    (hFcont : Continuous F) (hGcont : Continuous G)
    (hGnn : ∀ x, 0 ≤ G x) (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    {L R : ℝ} (hLpos : 0 < L) (hR : 0 < R) {M : ℕ} (hM1 : 1 ≤ M) (u : ℝ) :
    (interior (Kset F G L R M u)).Nonempty := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  obtain ⟨⟨hRM_pos, hRM_lt⟩, _, _, _, _, _⟩ := CGset_props hCG hGcont hGnn hG0 hR hM1
  let RM : ℝ := R * Real.sqrt (1 - Real.exp (-(M : ℝ) / 2))
  have hpXY_cont : Continuous (projXY M) := (projXY M).continuous_of_finiteDimensional
  have hpXZ_cont : Continuous (projXZ M) := (projXZ M).continuous_of_finiteDimensional
  refine ⟨0, mem_interior.mpr ?_⟩
  let U1 : Set (OAI.LogBrunnMinkowski.Space (2 + M + M)) :=
    {v | ‖p2 (projXY M v)‖ < L ∧ F (p2 (projXY M v)) < M / 2 ∧
      ∀ j : Fin M, (M : ℝ) * |pM (projXY M v) j| < M / 2}
  let g : OAI.LogBrunnMinkowski.Space (2 + M + M) → OAI.LogBrunnMinkowski.Space (2 + M) :=
    fun v => Real.exp u • projXZ M v
  let U2 : Set (OAI.LogBrunnMinkowski.Space (2 + M + M)) :=
    ({v | ‖p2 (g v)‖ < RM} ∩
      {v | -2 * Real.log (1 - ‖p2 (g v)‖ ^ 2 / R ^ 2) < M / 4}) ∩
    ({v | G (p2 (g v)) < M / 4} ∩ {v | ∀ j : Fin M, (M : ℝ) * |pM (g v) j| < M / 2})
  refine ⟨U1 ∩ U2, ?_, ?_, ?_⟩
  · rintro v ⟨⟨h1a, h1b, h1c⟩, ⟨⟨h2a, h2c⟩, ⟨h2b, h2d⟩⟩⟩
    change ‖p2 (g v)‖ < RM at h2a
    change -2 * Real.log (1 - ‖p2 (g v)‖ ^ 2 / R ^ 2) < M / 4 at h2c
    change G (p2 (g v)) < M / 4 at h2b
    change ∀ j : Fin M, (M : ℝ) * |pM (g v) j| < M / 2 at h2d
    refine ⟨⟨h1a.le, fun j => by linarith [h1c j]⟩,
      ⟨lt_trans h2a hRM_lt, fun j => by unfold GR; linarith [h2b, h2c, h2d j]⟩⟩
  · have hU1 : IsOpen U1 := by
      have ha : IsOpen {v | ‖p2 (projXY M v)‖ < L} :=
        isOpen_lt ((continuous_p2 M).comp hpXY_cont).norm continuous_const
      have hb : IsOpen {v | F (p2 (projXY M v)) < M / 2} :=
        isOpen_lt (hFcont.comp ((continuous_p2 M).comp hpXY_cont)) continuous_const
      have hc : IsOpen {v | ∀ j : Fin M, (M : ℝ) * |pM (projXY M v) j| < M / 2} := by
        rw [show {v | ∀ j : Fin M, (M : ℝ) * |pM (projXY M v) j| < M / 2} =
            ⋂ j : Fin M, {v | (M : ℝ) * |pM (projXY M v) j| < M / 2} by ext; simp]
        exact isOpen_iInter_of_finite fun j =>
          isOpen_lt (continuous_const.mul ((continuous_pM M j).comp hpXY_cont).abs) continuous_const
      exact ha.inter (hb.inter hc)
    have hU2 : IsOpen U2 := by
      have hg : Continuous g := (continuous_const_smul (Real.exp u)).comp hpXZ_cont
      have ha : IsOpen {v | ‖p2 (g v)‖ < RM} :=
        isOpen_lt ((continuous_p2 M).comp hg).norm continuous_const
      have hb : IsOpen {v | G (p2 (g v)) < M / 4} :=
        isOpen_lt (hGcont.comp ((continuous_p2 M).comp hg)) continuous_const
      have hc : IsOpen ({v | ‖p2 (g v)‖ < RM} ∩
          {v | -2 * Real.log (1 - ‖p2 (g v)‖ ^ 2 / R ^ 2) < M / 4}) := by
        have hcont : ContinuousOn (fun v => -2 * Real.log (1 - ‖p2 (g v)‖ ^ 2 / R ^ 2))
            {v | ‖p2 (g v)‖ < RM} := by
          apply ContinuousOn.mul continuousOn_const
          apply ContinuousOn.log
          · exact (continuous_const.sub ((((continuous_p2 M).comp hg).norm.pow 2).div_const _)).continuousOn
          · intro v hv; exact (one_sub_norm_sq_div_pos hR (hv.trans hRM_lt)).ne'
        exact hcont.isOpen_inter_preimage ha isOpen_Iio
      have hd : IsOpen {v | ∀ j : Fin M, (M : ℝ) * |pM (g v) j| < M / 2} := by
        rw [show {v | ∀ j : Fin M, (M : ℝ) * |pM (g v) j| < M / 2} =
            ⋂ j : Fin M, {v | (M : ℝ) * |pM (g v) j| < M / 2} by ext; simp]
        exact isOpen_iInter_of_finite fun j =>
          isOpen_lt (continuous_const.mul ((continuous_pM M j).comp hg).abs) continuous_const
      exact hc.inter (hb.inter hd)
    exact hU1.inter hU2
  · have hp2_0 : p2 (0 : OAI.LogBrunnMinkowski.Space (2 + M)) = 0 := by ext i; simp [p2]
    have hpM_0 : ∀ j, pM (0 : OAI.LogBrunnMinkowski.Space (2 + M)) j = 0 := fun j => by simp [pM]
    have hg0 : g 0 = 0 := by simp [g]
    refine ⟨⟨?_, ?_, fun j => ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, fun j => ?_⟩⟩⟩
    · simp [map_zero, hp2_0, hLpos]
    · simp [map_zero, hp2_0, hF0]; linarith
    · simp [map_zero, hpM_0]; linarith
    · simp [hg0, hp2_0]; exact hRM_pos
    · simp [hg0, hp2_0]; linarith
    · simp [hg0, hp2_0, hG0]; linarith
    · simp [hg0, hpM_0]; linarith

private lemma Kset_props {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCF : ConvexOn ℝ univ F) (hCG : ConvexOn ℝ univ G)
    (hEF : ∀ x, F (-x) = F x) (hEG : ∀ x, G (-x) = G x)
    (hFcont : Continuous F) (hGcont : Continuous G)
    (hFnn : ∀ x, 0 ≤ F x) (hGnn : ∀ x, 0 ≤ G x) (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    {L R : ℝ} (hLpos : 0 < L) (hR : 0 < R) {M : ℕ} (hM1 : 1 ≤ M) (u : ℝ) :
    OAI.LogBrunnMinkowski.IsConvexBody (Kset F G L R M u) ∧
    OAI.LogBrunnMinkowski.OriginSymmetric (Kset F G L R M u) ∧
    (0 : OAI.LogBrunnMinkowski.Space (2 + M + M)) ∈ Kset F G L R M u := by
  obtain ⟨_, _, hCF_conv, hCF0⟩ := CFset_props hCF hFcont hFnn hF0 hLpos hM1
  obtain ⟨_, _, _, _, hCG_conv, hCG0⟩ := CGset_props hCG hGcont hGnn hG0 hR hM1
  have hK_compact := Kset_compact hCF hCG hFcont hGcont hFnn hGnn hF0 hG0 hLpos hR hM1 u
  have hK_conv : Convex ℝ (Kset F G L R M u) :=
    (hCF_conv.linear_preimage (projXY M)).inter (hCG_conv.linear_preimage (Real.exp u • projXZ M))
  have hK0 : (0 : OAI.LogBrunnMinkowski.Space (2 + M + M)) ∈ Kset F G L R M u := by
    refine ⟨?_, ?_⟩
    · change projXY M 0 ∈ CFset F L M; rw [map_zero]; exact hCF0
    · change Real.exp u • projXZ M 0 ∈ CGset G R M; rw [map_zero, smul_zero]; exact hCG0
  have hK_int := Kset_int hCG hFcont hGcont hGnn hF0 hG0 hLpos hR hM1 u
  have hK_sym : OAI.LogBrunnMinkowski.OriginSymmetric (Kset F G L R M u) := by
    have hCF_sym : ∀ w, w ∈ CFset F L M ↔ -w ∈ CFset F L M := fun w => by
      have hp2_neg : p2 (-w) = -p2 w := by ext i; simp [p2]
      have hpM_neg : ∀ j, pM (-w) j = -pM w j := fun j => by simp [pM]
      simp [CFset, hp2_neg, hpM_neg, hEF]
    have hCG_sym : ∀ w, w ∈ CGset G R M ↔ -w ∈ CGset G R M := fun w => by
      have hp2_neg : p2 (-w) = -p2 w := by ext i; simp [p2]
      have hpM_neg : ∀ j, pM (-w) j = -pM w j := fun j => by simp [pM]
      simp [CGset, hp2_neg, hpM_neg, GR_even R hEG]
    intro v
    change (projXY M v ∈ CFset F L M ∧ Real.exp u • projXZ M v ∈ CGset G R M) ↔
      (projXY M (-v) ∈ CFset F L M ∧ Real.exp u • projXZ M (-v) ∈ CGset G R M)
    rw [map_neg, map_neg, smul_neg, ← hCF_sym, ← hCG_sym]
  exact ⟨⟨hK_compact, hK_conv, hK_int⟩, hK_sym, hK0⟩

private lemma Kset_log_sub {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCF : ConvexOn ℝ univ F) (hCG : ConvexOn ℝ univ G)
    (hEF : ∀ x, F (-x) = F x) (hEG : ∀ x, G (-x) = G x)
    (hFcont : Continuous F) (hGcont : Continuous G)
    (hFnn : ∀ x, 0 ≤ F x) (hGnn : ∀ x, 0 ≤ G x) (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    {L R : ℝ} (hLpos : 0 < L) (hR : 0 < R) {M : ℕ} (hM1 : 1 ≤ M) (h : ℝ) :
    OAI.LogBrunnMinkowski.logCombination (Kset F G L R M h) (Kset F G L R M (-h)) (1 / 2) ⊆
      Kset F G L R M 0 := by
  obtain ⟨hCF_closed, hCF_compact, hCF_conv, hCF0⟩ := CFset_props hCF hFcont hFnn hF0 hLpos hM1
  obtain ⟨_, _, hCG_closed, hCG_compact, hCG_conv, hCG0⟩ := CGset_props hCG hGcont hGnn hG0 hR hM1
  have hKh := Kset_props hCF hCG hEF hEG hFcont hGcont hFnn hGnn hF0 hG0 hLpos hR hM1 h
  have hKnh := Kset_props hCF hCG hEF hEG hFcont hGcont hFnn hGnn hF0 hG0 hLpos hR hM1 (-h)
  have hsupXY : ∀ u ξ, OAI.LogBrunnMinkowski.support (Kset F G L R M u) (embXY M ξ) ≤
      OAI.LogBrunnMinkowski.support (CFset F L M) ξ := by
    intro u ξ
    have hKu := Kset_props hCF hCG hEF hEG hFcont hGcont hFnn hGnn hF0 hG0 hLpos hR hM1 u
    have hne : (Set.image (fun x => ⟪x, embXY M ξ⟫_ℝ) (Kset F G L R M u)).Nonempty :=
      ⟨0, 0, hKu.2.2, by simp⟩
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [inner_embXY]
    exact le_csSup ((hCF_compact.image (continuous_id.inner continuous_const)).bddAbove)
      ⟨projXY M x, hx.1, rfl⟩
  have hsupXZ : ∀ u ζ, OAI.LogBrunnMinkowski.support (Kset F G L R M u) (embXZ M ζ) ≤
      Real.exp (-u) * OAI.LogBrunnMinkowski.support (CGset G R M) ζ := by
    intro u ζ
    have hKu := Kset_props hCF hCG hEF hEG hFcont hGcont hFnn hGnn hF0 hG0 hLpos hR hM1 u
    have hne : (Set.image (fun x => ⟪x, embXZ M ζ⟫_ℝ) (Kset F G L R M u)).Nonempty :=
      ⟨0, 0, hKu.2.2, by simp⟩
    apply csSup_le hne
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [inner_embXZ]
    have hle : ⟪Real.exp u • projXZ M x, ζ⟫_ℝ ≤ OAI.LogBrunnMinkowski.support (CGset G R M) ζ :=
      le_csSup ((hCG_compact.image (continuous_id.inner continuous_const)).bddAbove)
        ⟨Real.exp u • projXZ M x, hx.2, rfl⟩
    rw [inner_smul_left, conj_trivial] at hle
    calc ⟪projXZ M x, ζ⟫_ℝ = Real.exp (-u) * (Real.exp u * ⟪projXZ M x, ζ⟫_ℝ) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-u) * OAI.LogBrunnMinkowski.support (CGset G R M) ζ :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  intro v hv
  refine ⟨?_, ?_⟩
  · apply mem_of_forall_inner_le_support hCF_closed hCF_conv hCF0 hCF_compact
    intro ξ
    have hle := mem_logCombination_forall hKh.2.2 hKnh.2.2 hKh.1.1 hKnh.1.1 hv (embXY M ξ)
    rw [inner_embXY] at hle
    have hSnn := support_nonneg_of_zero_mem hCF0 hCF_compact ξ
    have h1 := Real.rpow_le_rpow (support_nonneg_of_zero_mem hKh.2.2 hKh.1.1 _)
      (hsupXY h ξ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := Real.rpow_le_rpow (support_nonneg_of_zero_mem hKnh.2.2 hKnh.1.1 _)
      (hsupXY (-h) ξ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc ⟪projXY M v, ξ⟫_ℝ
        ≤ OAI.LogBrunnMinkowski.support (CFset F L M) ξ ^ (1 / 2 : ℝ) *
          OAI.LogBrunnMinkowski.support (CFset F L M) ξ ^ (1 / 2 : ℝ) :=
          hle.trans (mul_le_mul h1 h2 (Real.rpow_nonneg (support_nonneg_of_zero_mem hKnh.2.2 hKnh.1.1 _) _)
            (Real.rpow_nonneg hSnn _))
      _ = OAI.LogBrunnMinkowski.support (CFset F L M) ξ := by
          rcases eq_or_lt_of_le hSnn with h0 | hpos
          · rw [← h0]; norm_num
          · rw [← Real.rpow_add hpos]; norm_num
  · change Real.exp 0 • projXZ M v ∈ CGset G R M
    rw [Real.exp_zero, one_smul]
    apply mem_of_forall_inner_le_support hCG_closed hCG_conv hCG0 hCG_compact
    intro ζ
    have hle := mem_logCombination_forall hKh.2.2 hKnh.2.2 hKh.1.1 hKnh.1.1 hv (embXZ M ζ)
    rw [inner_embXZ] at hle
    have hSnn := support_nonneg_of_zero_mem hCG0 hCG_compact ζ
    have h1 := Real.rpow_le_rpow (support_nonneg_of_zero_mem hKh.2.2 hKh.1.1 _)
      (hsupXZ h ζ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := Real.rpow_le_rpow (support_nonneg_of_zero_mem hKnh.2.2 hKnh.1.1 _)
      (hsupXZ (-h) ζ) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hcancel : (Real.exp (-h) * OAI.LogBrunnMinkowski.support (CGset G R M) ζ) ^ (1 / 2 : ℝ) *
        (Real.exp (- -h) * OAI.LogBrunnMinkowski.support (CGset G R M) ζ) ^ (1 / 2 : ℝ) =
        OAI.LogBrunnMinkowski.support (CGset G R M) ζ := by
      rw [neg_neg, Real.mul_rpow (Real.exp_pos _).le hSnn,
        Real.mul_rpow (Real.exp_pos _).le hSnn]
      have he : Real.exp (-h) ^ (1 / 2 : ℝ) * Real.exp h ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, Real.one_rpow]
      have hS : OAI.LogBrunnMinkowski.support (CGset G R M) ζ ^ (1 / 2 : ℝ) *
          OAI.LogBrunnMinkowski.support (CGset G R M) ζ ^ (1 / 2 : ℝ) =
          OAI.LogBrunnMinkowski.support (CGset G R M) ζ := by
        rcases eq_or_lt_of_le hSnn with h0 | hpos
        · rw [← h0]; norm_num
        · rw [← Real.rpow_add hpos]; norm_num
      calc Real.exp (-h) ^ (1 / 2 : ℝ) * OAI.LogBrunnMinkowski.support (CGset G R M) ζ ^ (1 / 2 : ℝ) *
            (Real.exp h ^ (1 / 2 : ℝ) * OAI.LogBrunnMinkowski.support (CGset G R M) ζ ^ (1 / 2 : ℝ))
          = (Real.exp (-h) ^ (1 / 2 : ℝ) * Real.exp h ^ (1 / 2 : ℝ)) *
            (OAI.LogBrunnMinkowski.support (CGset G R M) ζ ^ (1 / 2 : ℝ) *
              OAI.LogBrunnMinkowski.support (CGset G R M) ζ ^ (1 / 2 : ℝ)) := by ring
        _ = 1 * OAI.LogBrunnMinkowski.support (CGset G R M) ζ := by rw [he, hS]
        _ = OAI.LogBrunnMinkowski.support (CGset G R M) ζ := one_mul _
    exact hle.trans ((mul_le_mul h1 h2
      (Real.rpow_nonneg (support_nonneg_of_zero_mem hKnh.2.2 hKnh.1.1 _) _)
      (Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le hSnn) _)).trans_eq hcancel)

private noncomputable def Iapprox (F G : EuclideanSpace ℝ (Fin 2) → ℝ) (R : ℝ) (M : ℕ) (u : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin 2),
    if ‖Real.exp u • x‖ < R then
      (max (1 - F x / (M : ℝ)) 0) ^ M *
      (max (1 - GR R G (Real.exp u • x) / (M : ℝ)) 0) ^ M
    else 0

private lemma phi_aestronglyMeasurable {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hFcont : Continuous F) (hGcont : Continuous G) {R : ℝ} (hR : 0 < R) (u : ℝ) (M : ℕ) :
    AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) =>
      if ‖Real.exp u • x‖ < R then
        (max (1 - F x / (M : ℝ)) 0) ^ M *
        (max (1 - GR R G (Real.exp u • x) / (M : ℝ)) 0) ^ M
      else 0) volume := by
  let s : Set (EuclideanSpace ℝ (Fin 2)) := {x | ‖Real.exp u • x‖ < R}
  have hsmul : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => Real.exp u • x) :=
    continuous_const_smul (Real.exp u)
  have hopen : IsOpen s := isOpen_lt hsmul.norm continuous_const
  have h1 : ContinuousOn (fun x => (max (1 - F x / (M : ℝ)) 0) ^ M) s :=
    (((continuous_const.sub (hFcont.div_const _)).max continuous_const).pow M).continuousOn
  have hlog : ContinuousOn (fun x => Real.log (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2)) s := by
    refine ContinuousOn.log ?_ (fun x hx => (one_sub_norm_sq_div_pos hR hx).ne')
    exact (continuous_const.sub ((hsmul.norm.pow 2).div_const _)).continuousOn
  have hGRc : ContinuousOn (fun x => GR R G (Real.exp u • x)) s :=
    (hGcont.comp hsmul).continuousOn.sub (continuousOn_const.mul hlog)
  have h2 : ContinuousOn (fun x => (max (1 - GR R G (Real.exp u • x) / (M : ℝ)) 0) ^ M) s :=
    ((continuous_id.max continuous_const).comp_continuousOn
      (continuousOn_const.sub (hGRc.div_const (M : ℝ)))).pow M
  have h12 : ContinuousOn (fun x => (max (1 - F x / (M : ℝ)) 0) ^ M *
      (max (1 - GR R G (Real.exp u • x) / (M : ℝ)) 0) ^ M) s := h1.mul h2
  exact (aestronglyMeasurable_indicator_iff hopen.measurableSet).mpr
    (h12.aestronglyMeasurable hopen.measurableSet)

private lemma Kset_vol {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hCF : ConvexOn ℝ univ F) (hCG : ConvexOn ℝ univ G)
    (hEF : ∀ x, F (-x) = F x) (hEG : ∀ x, G (-x) = G x)
    (hFcont : Continuous F) (hGcont : Continuous G)
    (hFnn : ∀ x, 0 ≤ F x) (hGnn : ∀ x, 0 ≤ G x) (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    {R h u : ℝ} (hR : 0 < R) (hu : |u| ≤ |h|) {M : ℕ} (hM1 : 1 ≤ M) :
    (volume (Kset F G (Real.exp |h| * R) R M u)).toReal =
      (4 : ℝ) ^ M * Real.exp (-(M : ℝ) * u) * Iapprox F G R M u := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let L : ℝ := Real.exp |h| * R
  have hLpos : 0 < L := by positivity
  have hK_meas : MeasurableSet (Kset F G L R M u) :=
    (Kset_props hCF hCG hEF hEG hFcont hGcont hFnn hGnn hF0 hG0 hLpos hR hM1 u).1.1.isClosed.measurableSet
  let S : Set (EuclideanSpace ℝ (Fin 2) × ((Fin M → ℝ) × (Fin M → ℝ))) :=
    (splitMeasEquiv M).symm ⁻¹' Kset F G L R M u
  have hS_meas : MeasurableSet S := hK_meas.preimage (splitMeasEquiv M).symm.measurable
  have hvol_eq : volume (Kset F G L R M u) = volume S := by
    have hmp := (splitMeasEquiv_mp M).symm
    rw [← hmp.measure_preimage hK_meas.nullMeasurableSet]
  have hS_mem : ∀ x y z, (x, (y, z)) ∈ S ↔
      (‖Real.exp u • x‖ < R ∧
        (∀ j, F x + (M : ℝ) * |y j| ≤ M) ∧
        (∀ j, GR R G (Real.exp u • x) + (M : ℝ) * (Real.exp u * |z j|) ≤ M)) := by
    intro x y z
    have hinv : splitMeasEquiv M ((splitMeasEquiv M).symm (x, (y, z))) = (x, (y, z)) :=
      (splitMeasEquiv M).apply_symm_apply _
    rw [splitMeasEquiv_apply] at hinv
    obtain ⟨hx, hy, hz⟩ : px ((splitMeasEquiv M).symm (x, (y, z))) = x ∧
        py ((splitMeasEquiv M).symm (x, (y, z))) = y ∧
        pz ((splitMeasEquiv M).symm (x, (y, z))) = z :=
      ⟨congrArg Prod.fst hinv, congrArg (fun p => p.2.1) hinv, congrArg (fun p => p.2.2) hinv⟩
    let v := (splitMeasEquiv M).symm (x, (y, z))
    have hp2XY : p2 (projXY M v) = x := by rw [← hx]; ext i; rfl
    have hpMXY : ∀ j, pM (projXY M v) j = y j := fun j => by rw [← hy]; rfl
    have hp2XZ : p2 (Real.exp u • projXZ M v) = Real.exp u • x := by
      rw [← hx]; ext i
      change Real.exp u * (if h : i.1 < 2 then v ⟨i.1, by omega⟩ else v ⟨i.1 + M, by omega⟩) =
        Real.exp u * v ⟨i.1, by omega⟩
      rw [dif_pos i.2]
    have hpMXZ : ∀ j, |pM (Real.exp u • projXZ M v) j| = Real.exp u * |z j| := fun j => by
      rw [← hz]
      have h1 : ¬ (2 + j.1 < 2) := by omega
      have heq : pM (Real.exp u • projXZ M v) j = Real.exp u * pz v j := by
        change Real.exp u * (if h : 2 + j.1 < 2 then v ⟨2 + j.1, by omega⟩
          else v ⟨2 + j.1 + M, by omega⟩) = Real.exp u * v ⟨2 + M + j.1, by omega⟩
        rw [dif_neg h1]
        exact congrArg (fun k => Real.exp u * v k) (Fin.ext (by dsimp; omega))
      rw [heq, abs_mul, abs_of_pos (Real.exp_pos u)]
    change (projXY M v ∈ CFset F L M ∧ Real.exp u • projXZ M v ∈ CGset G R M) ↔ _
    simp only [CFset, CGset, mem_setOf_eq, hp2XY, hpMXY, hp2XZ, hpMXZ]
    constructor
    · rintro ⟨⟨_, hFy⟩, ⟨hR', hGz⟩⟩; exact ⟨hR', hFy, hGz⟩
    · rintro ⟨hR', hFy, hGz⟩
      have hxL : ‖x‖ ≤ L := by
        have hnorm : Real.exp u * ‖x‖ < R := by
          simpa only [norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le] using hR'
        have hneg : -u ≤ |h| := (neg_le_abs u).trans hu
        calc ‖x‖ = Real.exp (-u) * (Real.exp u * ‖x‖) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp |h| * R :=
              mul_le_mul (Real.exp_le_exp.mpr hneg) hnorm.le (by positivity) (Real.exp_pos _).le
      exact ⟨⟨hxL, hFy⟩, ⟨hR', hGz⟩⟩
  have hvol_S : volume S = ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (if ‖Real.exp u • x‖ < R then
        (4 : ℝ) ^ M * Real.exp (-(M : ℝ) * u) *
          ((max (1 - F x / (M : ℝ)) 0) ^ M *
           (max (1 - GR R G (Real.exp u • x) / (M : ℝ)) 0) ^ M)
      else 0) := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS_meas]
    apply lintegral_congr; intro x
    by_cases hxR : ‖Real.exp u • x‖ < R
    · rw [if_pos hxR]
      have hslice : Prod.mk x ⁻¹' S =
          {y : Fin M → ℝ | ∀ j, F x + (M : ℝ) * |y j| ≤ M} ×ˢ
          {z : Fin M → ℝ | ∀ j, GR R G (Real.exp u • x) + (M : ℝ) * (Real.exp u * |z j|) ≤ M} := by
        ext ⟨y, z⟩; simp only [mem_preimage, mem_prod, mem_setOf_eq, hS_mem, hxR, true_and]
      rw [hslice, Measure.volume_eq_prod, Measure.prod_prod]
      have hy_vol : (volume : Measure (Fin M → ℝ)) {y | ∀ j, F x + (M : ℝ) * |y j| ≤ M} =
          ENNReal.ofReal ((2 : ℝ) ^ M * (max (1 - F x / (M : ℝ)) 0) ^ M) := by
        by_cases hFM : F x ≤ M
        · have ha : 0 ≤ 1 - F x / M := by
            have : F x / M ≤ 1 := (div_le_one hMpos).mpr hFM
            linarith
          have heq : {y : Fin M → ℝ | ∀ j, F x + (M : ℝ) * |y j| ≤ M} =
              {y | ∀ j, |y j| ≤ 1 - F x / M} := by
            ext y; simp only [mem_setOf_eq]; apply forall_congr'; intro j
            constructor <;> intro hj
            · rw [le_sub_iff_add_le]; field_simp [hMpos.ne']; linarith
            · have h2 := mul_le_mul_of_nonneg_left hj hMpos.le
              have h3 : (M : ℝ) * (1 - F x / M) = M - F x := by field_simp [hMpos.ne']
              linarith
          rw [heq, volume_fin_box ha, max_eq_left ha, ← ENNReal.ofReal_pow (by positivity), mul_pow]
        · have hle : 1 - F x / M ≤ 0 := by
            have : 1 < F x / M := (one_lt_div hMpos).mpr (lt_of_not_ge hFM)
            linarith
          have hempty : {y : Fin M → ℝ | ∀ j, F x + (M : ℝ) * |y j| ≤ M} = ∅ := by
            ext y; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall]
            refine ⟨⟨0, by omega⟩, ?_⟩
            have : 0 ≤ (M : ℝ) * |y ⟨0, by omega⟩| := by positivity
            linarith [lt_of_not_ge hFM]
          rw [hempty, measure_empty, max_eq_right hle, zero_pow (by omega), mul_zero,
            ENNReal.ofReal_zero]
      have hz_vol : (volume : Measure (Fin M → ℝ))
          {z | ∀ j, GR R G (Real.exp u • x) + (M : ℝ) * (Real.exp u * |z j|) ≤ M} =
          ENNReal.ofReal ((2 : ℝ) ^ M * Real.exp (-(M : ℝ) * u) *
            (max (1 - GR R G (Real.exp u • x) / (M : ℝ)) 0) ^ M) := by
        by_cases hGM : GR R G (Real.exp u • x) ≤ M
        · have hb : 0 ≤ 1 - GR R G (Real.exp u • x) / M := by
            have : GR R G (Real.exp u • x) / M ≤ 1 := (div_le_one hMpos).mpr hGM
            linarith
          have hbe : 0 ≤ Real.exp (-u) * (1 - GR R G (Real.exp u • x) / M) := by positivity
          have heq : {z : Fin M → ℝ | ∀ j,
                GR R G (Real.exp u • x) + (M : ℝ) * (Real.exp u * |z j|) ≤ M} =
              {z | ∀ j, |z j| ≤ Real.exp (-u) * (1 - GR R G (Real.exp u • x) / M)} := by
            ext z; simp only [mem_setOf_eq]; apply forall_congr'; intro j
            have hepos := Real.exp_pos u
            constructor <;> intro hj
            · have h1 : Real.exp u * |z j| ≤ 1 - GR R G (Real.exp u • x) / M := by
                rw [le_sub_iff_add_le]; field_simp [hMpos.ne']; linarith
              calc |z j| = Real.exp (-u) * (Real.exp u * |z j|) := by
                    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
                _ ≤ Real.exp (-u) * (1 - GR R G (Real.exp u • x) / M) :=
                    mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
            · have h1 : Real.exp u * |z j| ≤ 1 - GR R G (Real.exp u • x) / M := by
                calc Real.exp u * |z j|
                    ≤ Real.exp u * (Real.exp (-u) * (1 - GR R G (Real.exp u • x) / M)) :=
                      mul_le_mul_of_nonneg_left hj hepos.le
                  _ = 1 - GR R G (Real.exp u • x) / M := by
                      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
              have h2 := mul_le_mul_of_nonneg_left h1 hMpos.le
              have h3 : (M : ℝ) * (1 - GR R G (Real.exp u • x) / M) =
                  M - GR R G (Real.exp u • x) := by field_simp [hMpos.ne']
              linarith
          rw [heq, volume_fin_box hbe, max_eq_left hb, ← ENNReal.ofReal_pow (by positivity)]
          congr 1
          rw [show 2 * (Real.exp (-u) * (1 - GR R G (Real.exp u • x) / M)) =
              (2 * Real.exp (-u)) * (1 - GR R G (Real.exp u • x) / M) by ring,
            mul_pow, mul_pow, ← Real.exp_nat_mul, show (M : ℝ) * (-u) = -(M : ℝ) * u by ring]
        · have hle : 1 - GR R G (Real.exp u • x) / M ≤ 0 := by
            have : 1 < GR R G (Real.exp u • x) / M := (one_lt_div hMpos).mpr (lt_of_not_ge hGM)
            linarith
          have hempty : {z : Fin M → ℝ | ∀ j,
              GR R G (Real.exp u • x) + (M : ℝ) * (Real.exp u * |z j|) ≤ M} = ∅ := by
            ext z; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall]
            refine ⟨⟨0, by omega⟩, ?_⟩
            have : 0 ≤ (M : ℝ) * (Real.exp u * |z ⟨0, by omega⟩|) := by positivity
            linarith [lt_of_not_ge hGM]
          rw [hempty, measure_empty, max_eq_right hle, zero_pow (by omega), mul_zero,
            ENNReal.ofReal_zero]
      rw [hy_vol, hz_vol, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show (4 : ℝ) ^ M = (2 : ℝ) ^ M * (2 : ℝ) ^ M by rw [← mul_pow]; norm_num]
      ring
    · rw [if_neg hxR, ENNReal.ofReal_zero]
      have hempty : Prod.mk x ⁻¹' S = ∅ := by
        ext ⟨y, z⟩; simp only [mem_preimage, mem_empty_iff_false, iff_false, hS_mem]
        exact fun h => hxR h.1
      rw [hempty, measure_empty]
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
    if ‖Real.exp u • x‖ < R then
      (max (1 - F x / (M : ℝ)) 0) ^ M *
      (max (1 - GR R G (Real.exp u • x) / (M : ℝ)) 0) ^ M
    else 0
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x => by dsimp only [φ]; split_ifs <;> positivity
  have hφ_le : ∀ x, φ x ≤ Set.indicator (Metric.ball 0 (Real.exp (-u) * R)) (fun _ => (1 : ℝ)) x := by
    intro x
    dsimp only [φ]
    split_ifs with hxR
    · have hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp (-u) * R) := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : Real.exp u * ‖x‖ < R := by
          simpa only [norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le] using hxR
        calc ‖x‖ = Real.exp (-u) * (Real.exp u * ‖x‖) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ < Real.exp (-u) * R := mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
      rw [Set.indicator_of_mem hxB]
      have h1 : (max (1 - F x / (M : ℝ)) 0) ^ M ≤ 1 :=
        (pow_one_sub_div_le_exp M (by omega)).trans
          (Real.exp_le_one_iff.mpr (by linarith [hFnn x]))
      have h2 : (max (1 - GR R G (Real.exp u • x) / (M : ℝ)) 0) ^ M ≤ 1 :=
        (pow_one_sub_div_le_exp M (by omega)).trans
          (Real.exp_le_one_iff.mpr (by linarith [GR_nonneg hR hGnn hxR]))
      exact mul_le_one₀ h1 (by positivity) h2
    · exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hφ_meas : AEStronglyMeasurable φ volume :=
    phi_aestronglyMeasurable hFcont hGcont hR u M
  have hφ_int : Integrable φ volume := by
    have hdom : Integrable (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp (-u) * R))
        (fun _ => (1 : ℝ))) volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    exact hdom.mono' hφ_meas (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hφ_nn x)]; exact hφ_le x)
  have hc : (0 : ℝ) ≤ (4 : ℝ) ^ M * Real.exp (-(M : ℝ) * u) := by positivity
  rw [hvol_eq, hvol_S]
  have hpull : (∫⁻ x, ENNReal.ofReal (if ‖Real.exp u • x‖ < R then
        (4 : ℝ) ^ M * Real.exp (-(M : ℝ) * u) *
          ((max (1 - F x / (M : ℝ)) 0) ^ M *
           (max (1 - GR R G (Real.exp u • x) / (M : ℝ)) 0) ^ M)
      else 0)) = ENNReal.ofReal ((4 : ℝ) ^ M * Real.exp (-(M : ℝ) * u) * Iapprox F G R M u) := by
    rw [show (fun x => ENNReal.ofReal (if ‖Real.exp u • x‖ < R then
          (4 : ℝ) ^ M * Real.exp (-(M : ℝ) * u) *
            ((max (1 - F x / (M : ℝ)) 0) ^ M *
             (max (1 - GR R G (Real.exp u • x) / (M : ℝ)) 0) ^ M)
        else 0)) = fun x => ENNReal.ofReal (((4 : ℝ) ^ M * Real.exp (-(M : ℝ) * u)) * φ x) by
      funext x; dsimp only [φ]; split_ifs <;> simp]
    rw [← ofReal_integral_eq_lintegral_ofReal (hφ_int.const_mul _)
      (Eventually.of_forall fun x => mul_nonneg hc (hφ_nn x)), integral_const_mul]
    rfl
  have hnn_rhs : 0 ≤ (4 : ℝ) ^ M * Real.exp (-(M : ℝ) * u) * Iapprox F G R M u :=
    mul_nonneg hc (integral_nonneg hφ_nn)
  rw [hpull, ENNReal.toReal_ofReal hnn_rhs]

private lemma Iapprox_tendsto {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hFcont : Continuous F) (hGcont : Continuous G)
    (hFnn : ∀ x, 0 ≤ F x) (hGnn : ∀ x, 0 ≤ G x) {R : ℝ} (hR : 0 < R) (u : ℝ) :
    Tendsto (fun M : ℕ => Iapprox F G R M u) atTop
      (𝓝 (∫ x, OMA.S_mo_222316.lc F x *
        (OMA.S_mo_222316.lc G (Real.exp u • x) *
          (max (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2) 0) ^ 2))) := by
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ :=
    Set.indicator (Metric.ball 0 (Real.exp (-u) * R)) (fun _ => (1 : ℝ))
  have hdom : Integrable bound volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  apply tendsto_integral_filter_of_dominated_convergence bound
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    exact phi_aestronglyMeasurable hFcont hGcont hR u M
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    refine Eventually.of_forall fun x => ?_
    split_ifs with hxR
    · rw [Real.norm_of_nonneg (by positivity)]
      have hxB : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (Real.exp (-u) * R) := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : Real.exp u * ‖x‖ < R := by
          simpa only [norm_smul, Real.norm_of_nonneg (Real.exp_pos u).le] using hxR
        calc ‖x‖ = Real.exp (-u) * (Real.exp u * ‖x‖) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ < Real.exp (-u) * R := mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
      rw [show bound x = 1 from Set.indicator_of_mem hxB _]
      have h1 : (max (1 - F x / (M : ℝ)) 0) ^ M ≤ 1 :=
        (pow_one_sub_div_le_exp M (by omega)).trans
          (Real.exp_le_one_iff.mpr (by linarith [hFnn x]))
      have h2 : (max (1 - GR R G (Real.exp u • x) / (M : ℝ)) 0) ^ M ≤ 1 :=
        (pow_one_sub_div_le_exp M (by omega)).trans
          (Real.exp_le_one_iff.mpr (by linarith [GR_nonneg hR hGnn hxR]))
      exact mul_le_one₀ h1 (by positivity) h2
    · rw [norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
  · exact hdom
  · refine Eventually.of_forall fun x => ?_
    by_cases hxR : ‖Real.exp u • x‖ < R
    · simp_rw [if_pos hxR]
      rw [← exp_neg_GR hR G hxR, OMA.S_mo_222316.lc]
      exact (tendsto_pow_max_one_sub_div (F x)).mul
        (tendsto_pow_max_one_sub_div (GR R G (Real.exp u • x)))
    · simp_rw [if_neg hxR]
      have hzero : max (1 - ‖Real.exp u • x‖ ^ 2 / R ^ 2) 0 = 0 := by
        apply max_eq_right
        have hge : R ≤ ‖Real.exp u • x‖ := not_lt.mp hxR
        have hsq : R ^ 2 ≤ ‖Real.exp u • x‖ ^ 2 := pow_le_pow_left₀ hR.le hge 2
        have hdiv : 1 ≤ ‖Real.exp u • x‖ ^ 2 / R ^ 2 := (one_le_div (by positivity)).mpr hsq
        linarith
      rw [hzero, zero_pow (by decide : 2 ≠ 0), mul_zero, mul_zero]
      exact tendsto_const_nhds

private lemma scalarB_midpoint_exact
    (F G : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hCF : ConvexOn ℝ univ F) (hCG : ConvexOn ℝ univ G)
    (hEF : ∀ x, F (-x) = F x) (hEG : ∀ x, G (-x) = G x)
    (hSF : ContDiff ℝ (⊤ : ℕ∞) F) (hSG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    {R h : ℝ} (hR : 0 < R) :
    (∫ x, OMA.S_mo_222316.lc F x *
      (OMA.S_mo_222316.lc G (Real.exp h • x) *
        (max (1 - ‖Real.exp h • x‖ ^ 2 / R ^ 2) 0) ^ 2)) *
    (∫ x, OMA.S_mo_222316.lc F x *
      (OMA.S_mo_222316.lc G (Real.exp (-h) • x) *
        (max (1 - ‖Real.exp (-h) • x‖ ^ 2 / R ^ 2) 0) ^ 2)) ≤
    (∫ x, OMA.S_mo_222316.lc F x *
      (OMA.S_mo_222316.lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2)) ^ 2 := by
  have hFnn : ∀ x, 0 ≤ F x := nonneg_of_even_convex hCF hEF hF0
  have hGnn : ∀ x, 0 ≤ G x := nonneg_of_even_convex hCG hEG hG0
  have hFcont : Continuous F := hSF.continuous
  have hGcont : Continuous G := hSG.continuous
  let L : ℝ := Real.exp |h| * R
  have hLpos : 0 < L := by positivity
  have hIM_ineq : ∀ M : ℕ, 1 ≤ M → Iapprox F G R M h * Iapprox F G R M (-h) ≤ (Iapprox F G R M 0) ^ 2 := by
    intro M hM1
    have hKh := Kset_props hCF hCG hEF hEG hFcont hGcont hFnn hGnn hF0 hG0 hLpos hR hM1 h
    have hKnh := Kset_props hCF hCG hEF hEG hFcont hGcont hFnn hGnn hF0 hG0 hLpos hR hM1 (-h)
    have hK0 := Kset_props hCF hCG hEF hEG hFcont hGcont hFnn hGnn hF0 hG0 hLpos hR hM1 0
    have hlbm := OAI.LogBrunnMinkowski.main (2 + M + M) (by omega)
      (Kset F G L R M h) (Kset F G L R M (-h)) hKh.1 hKnh.1 hKh.2.1 hKnh.2.1
      (1 / 2) (by norm_num) (by norm_num)
    have hlog_sub := Kset_log_sub hCF hCG hEF hEG hFcont hGcont hFnn hGnn hF0 hG0 hLpos hR hM1 h
    have hcomb := hlbm.trans (measure_mono hlog_sub)
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12] at hcomb
    have hreal : (volume (Kset F G L R M h)).toReal ^ (1 / 2 : ℝ) *
        (volume (Kset F G L R M (-h))).toReal ^ (1 / 2 : ℝ) ≤
        (volume (Kset F G L R M 0)).toReal := by
      have h1 := ENNReal.toReal_mono hK0.1.1.measure_lt_top.ne hcomb
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at h1
    have hsq : (volume (Kset F G L R M h)).toReal * (volume (Kset F G L R M (-h))).toReal ≤
        (volume (Kset F G L R M 0)).toReal ^ 2 := by
      have hnn1 : 0 ≤ (volume (Kset F G L R M h)).toReal := ENNReal.toReal_nonneg
      have hnn2 : 0 ≤ (volume (Kset F G L R M (-h))).toReal := ENNReal.toReal_nonneg
      rw [← Real.mul_rpow hnn1 hnn2] at hreal
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg hnn1 hnn2) _) hreal 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hnn1 hnn2)] at hpow
      simpa using hpow
    rw [Kset_vol hCF hCG hEF hEG hFcont hGcont hFnn hGnn hF0 hG0 hR le_rfl hM1,
        Kset_vol hCF hCG hEF hEG hFcont hGcont hFnn hGnn hF0 hG0 hR (by simp) hM1,
        Kset_vol hCF hCG hEF hEG hFcont hGcont hFnn hGnn hF0 hG0 hR (by simp) hM1] at hsq
    have hpref_pos : (0 : ℝ) < ((4 : ℝ) ^ M) ^ 2 := by positivity
    have hlhs : ((4 : ℝ) ^ M * Real.exp (-(M : ℝ) * h) * Iapprox F G R M h) *
        ((4 : ℝ) ^ M * Real.exp (-(M : ℝ) * -h) * Iapprox F G R M (-h)) =
        ((4 : ℝ) ^ M) ^ 2 * (Iapprox F G R M h * Iapprox F G R M (-h)) := by
      have hexp : Real.exp (-(M : ℝ) * h) * Real.exp (-(M : ℝ) * -h) = 1 := by
        rw [← Real.exp_add]; simp
      calc ((4 : ℝ) ^ M * Real.exp (-(M : ℝ) * h) * Iapprox F G R M h) *
            ((4 : ℝ) ^ M * Real.exp (-(M : ℝ) * -h) * Iapprox F G R M (-h))
          = ((4 : ℝ) ^ M) ^ 2 * (Real.exp (-(M : ℝ) * h) * Real.exp (-(M : ℝ) * -h)) *
            (Iapprox F G R M h * Iapprox F G R M (-h)) := by ring
        _ = ((4 : ℝ) ^ M) ^ 2 * (Iapprox F G R M h * Iapprox F G R M (-h)) := by rw [hexp, mul_one]
    have hrhs : ((4 : ℝ) ^ M * Real.exp (-(M : ℝ) * 0) * Iapprox F G R M 0) ^ 2 =
        ((4 : ℝ) ^ M) ^ 2 * (Iapprox F G R M 0) ^ 2 := by
      simp only [mul_zero, Real.exp_zero, mul_one]; ring
    rw [hlhs, hrhs] at hsq
    exact le_of_mul_le_mul_left hsq hpref_pos
  have hlim_lhs := (Iapprox_tendsto hFcont hGcont hFnn hGnn hR h).mul
    (Iapprox_tendsto hFcont hGcont hFnn hGnn hR (-h))
  have hlim_rhs := (Iapprox_tendsto hFcont hGcont hFnn hGnn hR 0).pow 2
  have h0_eq : (∫ x, OMA.S_mo_222316.lc F x *
      (OMA.S_mo_222316.lc G (Real.exp 0 • x) *
        (max (1 - ‖Real.exp 0 • x‖ ^ 2 / R ^ 2) 0) ^ 2)) =
      ∫ x, OMA.S_mo_222316.lc F x *
        (OMA.S_mo_222316.lc G x * (max (1 - ‖x‖ ^ 2 / R ^ 2) 0) ^ 2) := by
    simp only [Real.exp_zero, one_smul]
  rw [h0_eq] at hlim_rhs
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (eventually_ge_atTop (1 : ℕ) |>.mono hIM_ineq)

end ScalarBBridge


theorem OMA.solution : OMA.R_mo_222316_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro _ F G hCF hCG hEF hEG hSF hSG hF0 hG0 _ _ _ _ _ ε hε
  refine ⟨1, zero_lt_one, fun R hR => ⟨1, zero_lt_one, fun h hh _ => ?_⟩⟩
  have hmain := scalarB_midpoint_exact F G hCF hCG hEF hEG hSF hSG hF0 hG0 (R := R) (hR := by linarith) (h := h)
  have hεh : 0 ≤ ε * h ^ 2 := by positivity
  exact hmain.trans (le_add_of_nonneg_right hεh)
