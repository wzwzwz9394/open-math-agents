import OMAReductions.R_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped NNReal ENNReal

namespace OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1

noncomputable section

private abbrev Space := EuclideanSpace ℝ (Fin 3)
private abbrev Paths := Fin 3 → NNReal → ℝ

private def domain (a : Space → ℝ) : Set Space := {x | 0 < a x}

private def window (a : Space → ℝ) (r : ℕ) : Set Space :=
  {x | ‖x‖ < (r : ℝ) ∧ 1 < (r : ℝ) * a x}

theorem exists_window (a : Space → ℝ) (x : domain a) : ∃ r, x.val ∈ window a r := by
  have hx : 0 < a x.val := x.property
  obtain ⟨r, hr⟩ := exists_nat_gt (max ‖x.val‖ (1 / a x.val))
  refine ⟨r, (le_max_left _ _).trans_lt hr, ?_⟩
  exact (div_lt_iff₀ hx).mp ((le_max_right _ _).trans_lt hr)

private def radius (a : Space → ℝ) (x : domain a) : ℕ := by
  classical
  exact Nat.find (exists_window a x)

private abbrev Profile (a : Space → ℝ) (B : ℕ → ℕ) :=
  ∀ x : domain a, Metric.closedBall (0 : Space) (B (radius a x) : ℝ)

private def slopeBound (a : Space → ℝ) (L : ℕ → ℕ) (r : ℕ)
    (x x' y y' : Space) : Prop :=
  x ∈ window a r → x' ∈ window a r → dist y y' ≤ (L r : ℝ) * dist x x'

-- Only the values at s and t enter the finite comparison.

private def fits (a b : Space → ℝ) (B L : ℕ → ℕ)
    (s : Finset (domain a)) (t : Finset (domain b)) (n : ℕ) :
    Set (Profile a B × Profile b B) :=
  {w |
    (∀ x ∈ s, 1 ≤ (B (radius a x) : ℝ) * b (w.1 x).val) ∧
    (∀ y ∈ t, 1 ≤ (B (radius b y) : ℝ) * a (w.2 y).val) ∧
    ∀ x ∈ s, ∀ y ∈ t, ∀ r ≤ n,
      slopeBound a L r x.val (w.2 y).val (w.1 x).val y.val ∧
      slopeBound b L r (w.1 x).val y.val x.val (w.2 y).val}

private def finiteMatch (a b : Space → ℝ) (B L : ℕ → ℕ) : Prop :=
  ∀ s t n, (fits a b B L s t n).Nonempty

private def localMatch (a b : Space → ℝ) : Prop :=
  ∃ e : domain a ≃ domain b, LocallyLipschitz e ∧ LocallyLipschitz e.symm

private theorem windowOpen {a : Space → ℝ} (ha : Continuous a) (r : ℕ) :
    IsOpen (window a r) :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_const.mul ha))

private def sampled (a : Space → ℝ) (x : domain a) : Prop :=
  x.val ∈ range (denseSeq Space)

private def denseMatch (a b : Space → ℝ) (B L : ℕ → ℕ) : Prop :=
  ∀ s t n, (∀ x ∈ s, sampled a x) → (∀ y ∈ t, sampled b y) →
    (fits a b B L s t n).Nonempty


private def sample (f : Paths) (q : ℚ) : Space :=
  WithLp.toLp 2 (fun i ↦ f i (Real.toNNReal (q : ℝ)))

private def trace (f : Paths) : Set Space := closure (range (sample f))

private def gap (f : Paths) (x : Space) : ℝ := Metric.infDist x (trace f)

private def stage (a b : Space → ℝ) (B L : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ s t, (∀ x ∈ s, ∃ i ≤ n, denseSeq Space i = x.val) →
    (∀ y ∈ t, ∃ j ≤ n, denseSeq Space j = y.val) →
    (fits a b B L s t n).Nonempty

private theorem slopeClosed {X : Type*} [TopologicalSpace X] {a : Space → ℝ}
    (ha : Continuous a) (L : ℕ → ℕ) (r : ℕ)
    {x x' y y' : X → Space} (hx : Continuous x) (hx' : Continuous x')
    (hy : Continuous y) (hy' : Continuous y') :
    IsClosed {w | slopeBound a L r (x w) (x' w) (y w) (y' w)} := by
  simp only [slopeBound, imp_iff_not_or]
  exact (((windowOpen ha r).preimage hx).isClosed_compl).union
    ((((windowOpen ha r).preimage hx').isClosed_compl).union
      (isClosed_le (hy.dist hy') (continuous_const.mul (hx.dist hx'))))

private theorem fitsClosed {a b : Space → ℝ} (ha : Continuous a) (hb : Continuous b)
    (B L : ℕ → ℕ) (s : Finset (domain a)) (t : Finset (domain b)) (n : ℕ) :
    IsClosed (fits a b B L s t n) := by
  have hu (x : domain a) : Continuous (fun w : Profile a B × Profile b B ↦ (w.1 x).val) :=
    continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
  have hv (y : domain b) : Continuous (fun w : Profile a B × Profile b B ↦ (w.2 y).val) :=
    continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd)
  unfold fits
  simp only [ofPred_and, ofPred_forall]
  refine (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_const.mul (hb.comp (hu x)))).inter ?_
  refine (isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_const.mul (ha.comp (hv y)))).inter ?_
  refine isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦ ?_
  exact (slopeClosed ha L r continuous_const (hv y) (hu x) continuous_const).inter
    (slopeClosed hb L r (hu x) continuous_const continuous_const (hv y))

private theorem allFits {a b : Space → ℝ} (ha : Continuous a) (hb : Continuous b)
    {B L : ℕ → ℕ} (h : finiteMatch a b B L) :
    ∃ w, ∀ s t n, w ∈ fits a b B L s t n := by
  classical
  have (r : ℝ) : CompactSpace (Metric.closedBall (0 : Space) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let I := Finset (domain a) × Finset (domain b) × ℕ
  let F (i : I) := fits a b B L i.1 i.2.1 i.2.2
  have hclosed (i : I) : IsClosed (F i) := fitsClosed ha hb B L i.1 i.2.1 i.2.2
  have hmono {s s' : Finset (domain a)} {t t' : Finset (domain b)} {n n' : ℕ}
      (hs : s ⊆ s') (ht : t ⊆ t') (hn : n ≤ n') :
      fits a b B L s' t' n' ⊆ fits a b B L s t n := by
    intro w hw
    exact ⟨fun x hx ↦ hw.1 x (hs hx), fun y hy ↦ hw.2.1 y (ht hy),
      fun x hx y hy r hr ↦ hw.2.2 x (hs hx) y (ht hy) r (hr.trans hn)⟩
  have hd : Directed (· ⊇ ·) F := by
    rintro ⟨s, t, n⟩ ⟨s', t', n'⟩
    exact ⟨(s ∪ s', t ∪ t', max n n'),
      hmono Finset.subset_union_left Finset.subset_union_left (le_max_left _ _),
      hmono Finset.subset_union_right Finset.subset_union_right (le_max_right _ _)⟩
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    F hd (fun i ↦ h i.1 i.2.1 i.2.2) (fun i ↦ (hclosed i).isCompact) hclosed
  exact ⟨w, fun s t n ↦ mem_iInter.mp hw (s, t, n)⟩

private theorem windowLipschitz {a b : Space → ℝ} (ha : Continuous a) {L : ℕ → ℕ}
    {f : domain a → domain b}
    (hs : ∀ r (x x' : domain a), slopeBound a L r x.val x'.val (f x).val (f x').val) :
    LocallyLipschitz f := by
  intro x
  obtain ⟨r, hr⟩ := exists_window a x
  let U : Set (domain a) := Subtype.val ⁻¹' window a r
  refine ⟨(L r : ℝ≥0), U, ((windowOpen ha r).preimage continuous_subtype_val).mem_nhds hr, ?_⟩
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun p hp q hq ↦ ?_
  simpa only [NNReal.coe_natCast, Subtype.dist_eq] using hs r p q hp hq

private theorem window_positive {a : Space → ℝ} {r : ℕ} {x : Space}
    (h : x ∈ window a r) : 0 < a x := by
  by_contra! hx
  have hmul : (r : ℝ) * a x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
  have hh := h.2
  linarith

private theorem approx {a : Space → ℝ} (ha : Continuous a) (x : domain a) :
    ∃ q : ℕ → domain a, (∀ m, sampled a (q m)) ∧
      (∀ m, radius a (q m) ≤ radius a x) ∧
      Tendsto (fun m ↦ (q m).val) atTop (𝓝 x.val) := by
  classical
  have hx : x.val ∈ window a (radius a x) := Nat.find_spec (exists_window a x)
  have h : x.val ∈ closure (window a (radius a x) ∩ range (denseSeq Space)) :=
    (windowOpen ha _).inter_closure ⟨hx, denseRange_denseSeq Space x.val⟩
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.mp h
  let Q (m : ℕ) : domain a := ⟨q m, window_positive (hq m).1⟩
  exact ⟨Q, fun m ↦ (hq m).2, fun m ↦ Nat.find_min' (exists_window a (Q m)) (hq m).1, hlim⟩

private theorem slope_limit {a : Space → ℝ} (ha : Continuous a) (L : ℕ → ℕ) (r : ℕ)
    {x x' y y' : ℕ → Space} {p p' q q' : Space}
    (hx : Tendsto x atTop (𝓝 p)) (hx' : Tendsto x' atTop (𝓝 p'))
    (hy : Tendsto y atTop (𝓝 q)) (hy' : Tendsto y' atTop (𝓝 q'))
    (h : ∀ k, slopeBound a L r (x k) (x' k) (y k) (y' k)) : slopeBound a L r p p' q q' := by
  intro hp hp'
  have h₁ : ∀ᶠ k in atTop, x k ∈ window a r := hx ((windowOpen ha r).mem_nhds hp)
  have h₂ : ∀ᶠ k in atTop, x' k ∈ window a r := hx' ((windowOpen ha r).mem_nhds hp')
  apply le_of_tendsto_of_tendsto (hy.dist hy') (tendsto_const_nhds.mul (hx.dist hx'))
  filter_upwards [h₁, h₂] with k hk hk'
  exact h k hk hk'

-- The finite comparisons with one fixed template retain a uniform mass.
def H1 : Prop :=
  ∀ ν : Measure (NNReal → ℝ), IsProjectiveLimit ν BrownianReal.projectiveFamily →
    let μ : Measure Paths := Measure.pi (fun _ : Fin 3 ↦ ν)
    ∃ (a : Space → ℝ) (B L : ℕ → ℕ) (δ : ℝ≥0∞) (A : ℕ → Set Paths),
      Continuous a ∧ Monotone B ∧ δ ≠ 0 ∧ Antitone A ∧
      ∀ n, MeasurableSet (A n) ∧ δ ≤ μ (A n) ∧ ∀ f ∈ A n, stage a (gap f) B L n

-- Compactness joins the finite comparisons into one locally Lipschitz equivalence.
def H2 : Prop :=
  ∀ (a b : Space → ℝ) (B L : ℕ → ℕ), Continuous a → Continuous b →
    finiteMatch a b B L → localMatch a b

-- Continuity permits dense sample points in the comparisons.
def H3 : Prop :=
  ∀ (a b : Space → ℝ) (B L : ℕ → ℕ), Continuous a → Continuous b →
    Monotone B → denseMatch a b B L → finiteMatch a b B L

theorem finiteMatch_to_localMatch : H2 := by
  classical
  intro a b B L ha hb h
  obtain ⟨w, hw⟩ := allFits ha hb h
  have hu (x : domain a) : 0 < b (w.1 x).val := by
    have hx := (hw {x} ∅ 0).1 x (Finset.mem_singleton_self _)
    by_contra! hn
    have hh : (B (radius a x) : ℝ) * b (w.1 x).val ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
    linarith
  have hv (y : domain b) : 0 < a (w.2 y).val := by
    have hy := (hw ∅ {y} 0).2.1 y (Finset.mem_singleton_self _)
    by_contra! hn
    have hh : (B (radius b y) : ℝ) * a (w.2 y).val ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
    linarith
  let u (x : domain a) : domain b := ⟨(w.1 x).val, hu x⟩
  let v (y : domain b) : domain a := ⟨(w.2 y).val, hv y⟩
  have hpair (x : domain a) (y : domain b) (r : ℕ) :
      slopeBound a L r x.val (v y).val (u x).val y.val ∧
      slopeBound b L r (u x).val y.val x.val (v y).val :=
    (hw {x} {y} r).2.2 x (Finset.mem_singleton_self _) y (Finset.mem_singleton_self _) r le_rfl
  have hleft (x : domain a) : v (u x) = x := by
    obtain ⟨r, hr⟩ := exists_window b (u x)
    have hz := (hpair x (u x) r).2 hr hr
    rw [dist_self, mul_zero] at hz
    exact Subtype.ext (dist_eq_zero.mp (le_antisymm hz dist_nonneg)).symm
  have hright (y : domain b) : u (v y) = y := by
    obtain ⟨r, hr⟩ := exists_window a (v y)
    have hz := (hpair (v y) y r).1 hr hr
    rw [dist_self, mul_zero] at hz
    exact Subtype.ext (dist_eq_zero.mp (le_antisymm hz dist_nonneg))
  let e : domain a ≃ domain b := ⟨u, v, hleft, hright⟩
  refine ⟨e, windowLipschitz ha (L := L) ?_, windowLipschitz hb (L := L) ?_⟩
  · intro r x x'
    change slopeBound a L r x.val x'.val (u x).val (u x').val
    simpa only [hleft] using (hpair x (u x') r).1
  · intro r y y'
    change slopeBound b L r y.val y'.val (v y).val (v y').val
    simpa only [hright] using (hpair (v y) y' r).2


theorem denseMatch_to_finiteMatch : H3 := by
  classical
  intro a b B L ha hb hB h s t n
  choose xs hxs hxr hxl using fun x : s ↦ approx ha x.val
  choose ys hys hyr hyl using fun y : t ↦ approx hb y.val
  let S (m : ℕ) := s.attach.image (fun x ↦ xs x m)
  let T (m : ℕ) := t.attach.image (fun y ↦ ys y m)
  have hm (m : ℕ) : (fits a b B L (S m) (T m) n).Nonempty := by
    apply h
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hxs i m
    · intro y hy
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      exact hys j m
  choose w hw using hm
  let E := (∀ x : s, Metric.closedBall (0 : Space) (B (radius a x.val) : ℝ)) ×
    (∀ y : t, Metric.closedBall (0 : Space) (B (radius b y.val) : ℝ))
  have (r : ℝ) : CompactSpace (Metric.closedBall (0 : Space) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let z (m : ℕ) : E :=
    (fun x ↦ ⟨(w m).1 (xs x m), Metric.closedBall_subset_closedBall
      (by exact_mod_cast hB (hxr x m)) ((w m).1 (xs x m)).property⟩,
    fun y ↦ ⟨(w m).2 (ys y m), Metric.closedBall_subset_closedBall
      (by exact_mod_cast hB (hyr y m)) ((w m).2 (ys y m)).property⟩)
  have : CompactSpace E := by dsimp only [E]; infer_instance
  have : FirstCountableTopology E := by dsimp only [E]; infer_instance
  obtain ⟨v, φ, hφ, hv⟩ := CompactSpace.tendsto_subseq z
  let wf (x : domain a) : Metric.closedBall (0 : Space) (B (radius a x) : ℝ) :=
    if hx : x ∈ s then v.1 ⟨x, hx⟩ else ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  let wg (y : domain b) : Metric.closedBall (0 : Space) (B (radius b y) : ℝ) :=
    if hy : y ∈ t then v.2 ⟨y, hy⟩ else ⟨0, Metric.mem_closedBall_self (by positivity)⟩
  have hφtop := hφ.tendsto_atTop
  have hxS (x : s) (m : ℕ) : xs x m ∈ S m :=
    Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
  have hyT (y : t) (m : ℕ) : ys y m ∈ T m :=
    Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
  have hu (x : s) :
      Tendsto (fun m ↦ ((w (φ m)).1 (xs x (φ m))).val) atTop (𝓝 (v.1 x).val) := by
    have hc : Continuous (fun z : E ↦ (z.1 x).val) :=
      continuous_subtype_val.comp ((continuous_apply x).comp continuous_fst)
    exact (hc.tendsto v).comp hv
  have hg (y : t) :
      Tendsto (fun m ↦ ((w (φ m)).2 (ys y (φ m))).val) atTop (𝓝 (v.2 y).val) := by
    have hc : Continuous (fun z : E ↦ (z.2 y).val) :=
      continuous_subtype_val.comp ((continuous_apply y).comp continuous_snd)
    exact (hc.tendsto v).comp hv
  refine ⟨(wf, wg), ?_, ?_, ?_⟩
  · intro x hx
    change 1 ≤ (B (radius a x) : ℝ) * b (wf x).val
    simp only [wf, dif_pos hx]
    let i : s := ⟨x, hx⟩
    apply ge_of_tendsto (tendsto_const_nhds.mul ((hb.tendsto _).comp (hu i)))
    refine Eventually.of_forall fun m ↦ ?_
    have h₁ := (hw (φ m)).1 (xs i (φ m)) (hxS i (φ m))
    have h₂ : (B (radius a (xs i (φ m))) : ℝ) ≤ B (radius a x) := by
      exact_mod_cast hB (hxr i (φ m))
    have hbpos : 0 ≤ b ((w (φ m)).1 (xs i (φ m))).val := by
      by_contra! hn
      have hz := mul_nonpos_of_nonneg_of_nonpos (by positivity :
        0 ≤ (B (radius a (xs i (φ m))) : ℝ)) hn.le
      linarith
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ hbpos)
  · intro y hy
    change 1 ≤ (B (radius b y) : ℝ) * a (wg y).val
    simp only [wg, dif_pos hy]
    let j : t := ⟨y, hy⟩
    apply ge_of_tendsto (tendsto_const_nhds.mul ((ha.tendsto _).comp (hg j)))
    refine Eventually.of_forall fun m ↦ ?_
    have h₁ := (hw (φ m)).2.1 (ys j (φ m)) (hyT j (φ m))
    have h₂ : (B (radius b (ys j (φ m))) : ℝ) ≤ B (radius b y) := by
      exact_mod_cast hB (hyr j (φ m))
    have hapos : 0 ≤ a ((w (φ m)).2 (ys j (φ m))).val := by
      by_contra! hn
      have hz := mul_nonpos_of_nonneg_of_nonpos (by positivity :
        0 ≤ (B (radius b (ys j (φ m))) : ℝ)) hn.le
      linarith
    exact h₁.trans (mul_le_mul_of_nonneg_right h₂ hapos)
  · intro x hx y hy r hr
    change slopeBound a L r x.val (wg y).val (wf x).val y.val ∧
      slopeBound b L r (wf x).val y.val x.val (wg y).val
    simp only [wf, wg, dif_pos hx, dif_pos hy]
    let i : s := ⟨x, hx⟩
    let j : t := ⟨y, hy⟩
    have h₁ := (hxl i).comp hφtop
    have h₂ := (hyl j).comp hφtop
    have hp (m : ℕ) :=
      (hw (φ m)).2.2 (xs i (φ m)) (hxS i (φ m)) (ys j (φ m)) (hyT j (φ m)) r hr
    exact ⟨slope_limit ha L r h₁ (hg j) (hu i) h₂ (fun m ↦ (hp m).1),
      slope_limit hb L r (hu i) h₂ h₁ (hg j) (fun m ↦ (hp m).2)⟩

private theorem denseMatch_of_stages {a b : Space → ℝ} {B L : ℕ → ℕ}
    (h : ∀ n, stage a b B L n) : denseMatch a b B L := by
  classical
  intro s t n hs ht
  choose i hi using fun x : s ↦ hs x.val x.property
  choose j hj using fun y : t ↦ ht y.val y.property
  let k := max n (max (s.attach.sup i) (t.attach.sup j))
  have hk : n ≤ k := le_max_left _ _
  have hs' (x : domain a) (hx : x ∈ s) : ∃ m ≤ k, denseSeq Space m = x.val := by
    let xi : s := ⟨x, hx⟩
    refine ⟨i xi, ?_, hi xi⟩
    exact (Finset.le_sup (f := i) (Finset.mem_attach _ xi)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have ht' (y : domain b) (hy : y ∈ t) : ∃ m ≤ k, denseSeq Space m = y.val := by
    let yj : t := ⟨y, hy⟩
    refine ⟨j yj, ?_, hj yj⟩
    exact (Finset.le_sup (f := j) (Finset.mem_attach _ yj)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨w, hw⟩ := h k s t hs' ht'
  exact ⟨w, hw.1, hw.2.1, fun x hx y hy r hr ↦ hw.2.2 x hx y hy r (hr.trans hk)⟩

private theorem gapDomain (f : Paths) : domain (gap f) = (trace f)ᶜ := by
  ext x
  exact (isClosed_closure.notMem_iff_infDist_pos (range_nonempty (sample f)).closure).symm

private theorem match_congr {s s' t t' : Set Space} (hs : s = s') (ht : t = t') :
    (∃ e : s ≃ t, LocallyLipschitz e ∧ LocallyLipschitz e.symm) →
      (∃ e : s' ≃ t', LocallyLipschitz e ∧ LocallyLipschitz e.symm) := by
  subst s'
  subst t'
  exact id

theorem main : H1 → H2 → H3 → OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h₁ h₂ h₃ ν hν
  let μ : Measure Paths := Measure.pi (fun _ : Fin 3 ↦ ν)
  let : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  obtain ⟨a, B, L, δ, A, ha, hB, hδ, hanti, hA⟩ := h₁ ν hν
  let C := ⋂ n, A n
  have hC : μ C ≠ 0 := by
    change μ (⋂ n, A n) ≠ 0
    rw [hanti.measure_iInter (fun n ↦ (hA n).1.nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
    exact ne_of_gt ((bot_lt_iff_ne_bot.mpr hδ).trans_le (le_iInf fun n ↦ (hA n).2.1))
  have hmatch (f : Paths) (hf : f ∈ C) : localMatch a (gap f) := by
    have hb : Continuous (gap f) := Metric.continuous_infDist_pt (trace f)
    have hd : denseMatch a (gap f) B L := denseMatch_of_stages fun n ↦
      (hA n).2.2 f (mem_iInter.mp hf n)
    exact h₂ a (gap f) B L ha hb (h₃ a (gap f) B L ha hb hB hd)
  let E : Set (Paths × Paths) :=
    {p | ∃ e : ↥((trace p.1)ᶜ) ≃ ↥((trace p.2)ᶜ), LocallyLipschitz e ∧ LocallyLipschitz e.symm}
  have hsub : C ×ˢ C ⊆ E := by
    intro p hp
    obtain ⟨e, he, he'⟩ := hmatch p.1 hp.1
    obtain ⟨f, hf, hf'⟩ := hmatch p.2 hp.2
    have hm : localMatch (gap p.1) (gap p.2) :=
      ⟨e.symm.trans f, hf.comp he', he.comp hf'⟩
    exact match_congr (gapDomain p.1) (gapDomain p.2) hm
  change (μ.prod μ) E ≠ 0
  have hp : (μ.prod μ) (C ×ˢ C) ≠ 0 := by
    rw [Measure.prod_prod]
    exact mul_ne_zero hC hC
  exact ne_of_gt ((bot_lt_iff_ne_bot.mpr hp).trans_le (measure_mono hsub))

end

end OMA.R_mo_500979_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
