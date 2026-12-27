import OMAReductions.R_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

namespace OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

noncomputable section
private abbrev Paths := Fin 3 → NNReal → ℝ
private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Ambient := Space × ℝ
private abbrev Candidate := C(Ambient, Ambient) × C(Ambient, Ambient)

private def sample (f : Paths) (q : ℚ) : Space :=
  WithLp.toLp 2 (fun i ↦ f i (Real.toNNReal (q : ℝ)))

private def trace (f : Paths) : Set Space := closure (range (sample f))

private def gap (f : Paths) (x : Space) : ℝ := Metric.infDist x (trace f)

private def liftPoint (f : Paths) (x : Space) : Ambient := (x, (gap f x)⁻¹)

private def tableControl (B L : ℕ → ℕ) (n : ℕ) {s : Finset Ambient} (f : s → Ambient) : Prop :=
  ∀ r ≤ n,
    (∀ x : s, ‖x.val‖ ≤ (r : ℝ) + 1 → ‖f x‖ ≤ B r) ∧
    (∀ x y : s, ‖x.val‖ ≤ (r : ℝ) + 1 → ‖y.val‖ ≤ (r : ℝ) + 1 →
      dist (f x) (f y) ≤ (L r : ℝ) * dist x.val y.val)

private def tableTrials (B L : ℕ → ℕ) (n : ℕ) : Set (Paths × Paths) :=
  {p | ∃ (s t : Finset Ambient) (e : s ≃ t),
    (∀ x : s, gap p.1 x.val.1 * x.val.2 = 1) ∧
    (∀ y : t, gap p.2 y.val.1 * y.val.2 = 1) ∧
    tableControl B L n (fun x ↦ (e x).val) ∧ tableControl B L n (fun y ↦ (e.symm y).val) ∧
    ∀ i ≤ n,
      (0 < gap p.1 (denseSeq Space i) → liftPoint p.1 (denseSeq Space i) ∈ s) ∧
      (0 < gap p.2 (denseSeq Space i) → liftPoint p.2 (denseSeq Space i) ∈ t)}

private def lifted (f : Paths) : Set Ambient := {z | gap f z.1 * z.2 = 1}

private def LocalMatch (p : Paths × Paths) : Prop :=
  ∃ e : lifted p.1 ≃ lifted p.2, LocallyLipschitz e ∧ LocallyLipschitz e.symm

private def domain (f : Paths) : Set Space := (trace f)ᶜ

private def DomainMatch (p : Paths × Paths) : Prop :=
  ∃ e : domain p.1 ≃ domain p.2, LocallyLipschitz e ∧ LocallyLipschitz e.symm

private theorem gapPos (f : Paths) (x : Space) : x ∈ domain f ↔ 0 < gap f x :=
  isClosed_closure.notMem_iff_infDist_pos (range_nonempty (sample f)).closure

private theorem liftedGap {f : Paths} (z : lifted f) : 0 < gap f z.val.1 := by
  have h : gap f z.val.1 * z.val.2 = 1 := z.property
  have hne : gap f z.val.1 ≠ 0 := by
    intro hz
    simp [hz] at h
  exact lt_of_le_of_ne Metric.infDist_nonneg hne.symm

private def liftEquiv (f : Paths) : domain f ≃ lifted f where
  toFun x := ⟨liftPoint f x.val, mul_inv_cancel₀ ((gapPos f x.val).mp x.property).ne'⟩
  invFun z := ⟨z.val.1, (gapPos f z.val.1).mpr (liftedGap z)⟩
  left_inv _ := rfl
  right_inv z := Subtype.ext (Prod.ext rfl (inv_eq_of_mul_eq_one_right z.property))

private theorem locallyLipschitz_subtype {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {g : X → Y} {s : Set Y}
    (hg : LocallyLipschitz g) (hs : ∀ x, g x ∈ s) :
    LocallyLipschitz (fun x ↦ (⟨g x, hs x⟩ : s)) := by
  intro x
  obtain ⟨K, t, ht, hf⟩ := hg x
  exact ⟨K, t, ht, hf⟩

private theorem localLift (f : Paths) : LocallyLipschitz (liftEquiv f) := by
  let positiveGap (x : domain f) : Ioi (0 : ℝ) := ⟨gap f x.val, (gapPos f x.val).mp x.property⟩
  have hg : LipschitzWith 1 positiveGap := by
    intro x y
    change edist (gap f x.val) (gap f y.val) ≤ ((1 : ℝ≥0) : ℝ≥0∞) * edist x.val y.val
    exact Metric.lipschitz_infDist_pt (trace f) x.val y.val
  have hinv : ContDiffOn ℝ 1 (fun y : ℝ ↦ y⁻¹) (Ioi 0) :=
    (contDiffOn_inv ℝ).mono (fun _ hx ↦ ne_of_gt hx)
  have hi := (hinv.locallyLipschitzOn (convex_Ioi _)).restrict
  have hv : LocallyLipschitz (fun x : domain f ↦ liftPoint f x.val) :=
    (LipschitzWith.subtype_val _).locallyLipschitz.prodMk (hi.comp hg.locallyLipschitz)
  exact locallyLipschitz_subtype hv (fun x ↦ (liftEquiv f x).property)

private theorem localProj (f : Paths) : LocallyLipschitz (liftEquiv f).symm :=
  ((LipschitzWith.prod_fst.comp (LipschitzWith.subtype_val (lifted f))).subtype_mk
    (fun z ↦ (gapPos f z.val.1).mpr (liftedGap z))).locallyLipschitz

private theorem domainToLiftedMatch (p : Paths × Paths) (hp : DomainMatch p) : LocalMatch p := by
  obtain ⟨e, he, he'⟩ := hp
  exact ⟨((liftEquiv p.1).symm.trans e).trans (liftEquiv p.2),
    (localLift p.2).comp (he.comp (localProj p.1)),
    ((localLift p.1).comp he').comp (localProj p.2)⟩
private theorem liftedClosed (f : Paths) : IsClosed (lifted f) :=
  isClosed_eq ((Metric.continuous_infDist_pt (trace f)).comp continuous_fst |>.mul continuous_snd)
    continuous_const

private def smallGraph (f : Paths) (r : ℕ) : Set (lifted f) :=
  {x | ‖x.val‖ ≤ (r : ℝ) + 1}

private theorem smallGraphCompact (f : Paths) (r : ℕ) : IsCompact (smallGraph f r) := by
  have h := (liftedClosed f).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_closedBall (0 : Ambient) ((r : ℝ) + 1))
  simpa only [smallGraph, Metric.closedBall, dist_zero_right, preimage_ofPred_eq] using h

private theorem graphBounds {f g : Paths} (u : lifted f → lifted g)
    (hu : LocallyLipschitz u) (r : ℕ) :
    ∃ k : ℕ,
      (∀ x ∈ smallGraph f r, ‖(u x).val‖ ≤ k) ∧
      (∀ x ∈ smallGraph f r, ∀ y ∈ smallGraph f r,
        dist (u x).val (u y).val ≤ (k : ℝ) * dist x.val y.val) := by
  have hc := smallGraphCompact f r
  obtain ⟨b, hb⟩ := hc.bddAbove_image
    ((continuous_subtype_val.comp hu.continuous).norm.continuousOn)
  obtain ⟨L, hL⟩ := hu.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  obtain ⟨k, hk⟩ := exists_nat_gt (max b (L : ℝ))
  exact ⟨k, fun x hx ↦ (hb (mem_image_of_mem _ hx)).trans ((le_max_left _ _).trans hk.le),
    fun x hx y hy ↦ (hL.dist_le_mul x hx y hy).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hk.le) dist_nonneg)⟩

private def sites (f : Paths) (n : ℕ) : Set (lifted f) :=
  {x | ∃ i ≤ n, x.val = liftPoint f (denseSeq Space i)}

private theorem sitesFinite (f : Paths) (n : ℕ) : (sites f n).Finite := by
  have h := ((finite_le_nat n).image (liftPoint f ∘ denseSeq Space)).preimage
    (Subtype.val_injective (p := (· ∈ lifted f))).injOn
  convert h using 1
  ext x
  simp only [sites, preimage, mem_ofPred_eq, mem_image, Function.comp_apply]
  exact exists_congr (fun i ↦ and_congr_right fun _ ↦ eq_comm)

private def ambientSites {u : Set Ambient} {A : Set u} (hA : A.Finite) : Finset Ambient :=
  (hA.image Subtype.val).toFinset

private def ambientSitesEquiv {u : Set Ambient} {A : Set u} (hA : A.Finite) :
    A ≃ ambientSites hA :=
  (Equiv.Set.image Subtype.val A Subtype.val_injective).trans
    (hA.image Subtype.val).subtypeEquivToFinset

private theorem ambientSitesVal {u : Set Ambient} {A : Set u} (hA : A.Finite) (x : A) :
    (ambientSitesEquiv hA x).val = x.val.val := rfl

set_option maxHeartbeats 700000 in
private theorem localMatchTrials (p : Paths × Paths) (hp : LocalMatch p) :
    ∃ b : ℕ → ℕ, ∀ n, p ∈ tableTrials b b n := by
  classical
  obtain ⟨e, he, he'⟩ := hp
  choose B hB using graphBounds e he
  choose D hD using graphBounds e.symm he'
  let b (r : ℕ) := max (B r) (D r)
  refine ⟨b, fun n ↦ ?_⟩
  let A := sites p.1 n ∪ e.symm '' sites p.2 n
  let T := e '' A
  have hA : A.Finite := (sitesFinite p.1 n).union ((sitesFinite p.2 n).image e.symm)
  have hT : T.Finite := hA.image e
  let iA := ambientSitesEquiv hA
  let iT := ambientSitesEquiv hT
  let k := ((iA.symm.trans (e.image A)).trans iT)
  have hval (x : ambientSites hA) : x.val = (iA.symm x).val.val := by
    rw [← ambientSitesVal hA (iA.symm x)]
    exact congrArg Subtype.val (iA.apply_symm_apply x).symm
  have hval' (y : ambientSites hT) : y.val = (iT.symm y).val.val := by
    rw [← ambientSitesVal hT (iT.symm y)]
    exact congrArg Subtype.val (iT.apply_symm_apply y).symm
  have hk (x : ambientSites hA) : (k x).val = (e (iA.symm x).val).val := rfl
  have hk' (y : ambientSites hT) : (k.symm y).val = (e.symm (iT.symm y).val).val := rfl
  refine ⟨ambientSites hA, ambientSites hT, k, fun x ↦ ?_, fun y ↦ ?_, ?_, ?_, ?_⟩
  · rw [hval]
    exact (iA.symm x).val.property
  · rw [hval']
    exact (iT.symm y).val.property
  · intro r _
    constructor
    · intro x hx
      simp only [hk]
      exact ((hB r).1 _ (by simpa only [smallGraph, mem_ofPred_eq, hval] using hx)).trans
        (by exact_mod_cast le_max_left (B r) (D r))
    · intro x y hx hy
      simp only [hk, hval]
      exact ((hB r).2 _ (by simpa only [smallGraph, mem_ofPred_eq, hval] using hx) _ (by simpa only [smallGraph, mem_ofPred_eq, hval] using hy)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left (B r) (D r)) dist_nonneg)
  · intro r _
    constructor
    · intro y hy
      simp only [hk']
      exact ((hD r).1 _ (by simpa only [smallGraph, mem_ofPred_eq, hval'] using hy)).trans
        (by exact_mod_cast le_max_right (B r) (D r))
    · intro x y hx hy
      simp only [hk', hval']
      exact ((hD r).2 _ (by simpa only [smallGraph, mem_ofPred_eq, hval'] using hx) _ (by simpa only [smallGraph, mem_ofPred_eq, hval'] using hy)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right (B r) (D r)) dist_nonneg)
  · intro i hi
    constructor
    · intro hx
      let x : lifted p.1 := ⟨liftPoint p.1 (denseSeq Space i), mul_inv_cancel₀ hx.ne'⟩
      have hxA : x ∈ A := Or.inl ⟨i, hi, rfl⟩
      exact (hA.image Subtype.val).mem_toFinset.mpr ⟨x, hxA, rfl⟩
    · intro hy
      let y : lifted p.2 := ⟨liftPoint p.2 (denseSeq Space i), mul_inv_cancel₀ hy.ne'⟩
      have hyA : e.symm y ∈ A := Or.inr ⟨y, ⟨i, hi, rfl⟩, rfl⟩
      have hyT : y ∈ T := ⟨e.symm y, hyA, e.apply_symm_apply y⟩
      exact (hT.image Subtype.val).mem_toFinset.mpr ⟨y, hyT, rfl⟩


end

theorem finiteTables : OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro p hp
  exact localMatchTrials p (domainToLiftedMatch p hp)

end OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2.finiteTables
