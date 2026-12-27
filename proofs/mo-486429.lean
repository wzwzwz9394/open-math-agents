import OMAStatements.S_mo_486429

/-!
Use ordered strings of partial derivatives. Bounded derivatives on a
compact ball give the required quadratic estimates. Conversely, vary the
locations of the samples in a product space. The set of locations
admitting a global table is closed by compactness of the boxes. For
rational locations a global table exists by the finite intersection
property, so we also get one at all real locations. Its Taylor estimates
force actual derivatives of all orders. Finally a local perturbation
shows why a criterion using only finitely many germs cannot suffice.
-/

open OMA.S_mo_486429
open Set Filter
open scoped ContDiff Topology

namespace HarmonicTest
noncomputable section

variable {n : ℕ} {f : Point n → ℝ}

private lemma partial_smooth {g : Point n → ℝ} (hg : ContDiff ℝ ∞ g) (j : Fin n) :
    ContDiff ℝ ∞ (d g j) :=
  (contDiff_infty_iff_fderiv.mp hg).2.clm_apply contDiff_const

private lemma partial_C1 (hf : ContDiff ℝ 2 f) (j : Fin n) :
    ContDiff ℝ 1 (d f j) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma divergence (hf : ContDiff ℝ 2 f)
    {A : Point n → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) (x : Point n) :
    (∑ i, d (fun y => ∑ j, A y i j * d f j y) i x) =
      ∑ i, ∑ j, (d (fun y => A y i j) i x * d f j x + A x i j * d (d f j) i x) := by
  have ha (i j) := (hA i j).differentiable (by simp) x
  have hd (j) := (partial_C1 hf j).differentiable one_ne_zero x
  apply Finset.sum_congr rfl
  intro i _
  unfold d at *
  rw [fderiv_fun_sum (A := fun j y => A y i j * (fderiv ℝ f y) (direction j))
    (fun j _ => (ha i j).mul (hd j)), sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [fderiv_fun_mul (ha i j) (hd j)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma coords (L : Point n →L[ℝ] ℝ) (z : Point n) :
    L z = ∑ i, L (direction i) * z i := by
  have he : z = ∑ i, z i • direction i := by
    ext j
    simp [Finset.sum_apply, direction, Pi.single_apply]
  conv => lhs; rw [he]
  simp [map_sum, mul_comm]

private lemma estimate {g : Point n → ℝ} (hg : ContDiff ℝ ∞ g) (r : ℕ) :
    ∃ b : ℕ, (∀ x, ‖x‖ < r → ‖g x‖ ≤ b) ∧
      ∀ x y, ‖x‖ < r → ‖y‖ < r →
        ‖g y - g x - ∑ k, d g k x * (y - x) k‖ ≤ (b : ℝ) * ‖y - x‖ ^ 2 := by
  let S := Metric.closedBall (0 : Point n) r
  have hc : IsCompact S := isCompact_closedBall _ _
  have hv : Convex ℝ S := convex_closedBall _ _
  have hm {x : Point n} (hx : ‖x‖ < r) : x ∈ S := by simpa [S] using hx.le
  obtain ⟨hd, hg'⟩ := contDiff_infty_iff_fderiv.mp hg
  obtain ⟨hd', hg''⟩ := contDiff_infty_iff_fderiv.mp hg'
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨D, hD⟩ := hc.exists_bound_of_continuousOn hg''.continuous.continuousOn
  obtain ⟨b,hb⟩ := exists_nat_gt (max C D)
  obtain ⟨hC', hD'⟩ := max_le_iff.mp hb.le
  refine ⟨b, fun x hx => (hC x (hm hx)).trans hC', fun x y hx hy => ?_⟩
  have hs := hv.segment_subset (hm hx) (hm hy)
  have hl (z) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ (b : ℝ) * ‖y - x‖ := by
    have hl' := hv.norm_image_sub_le_of_norm_fderiv_le (fun u _ => hd' u)
      (fun u hu => (hD u hu).trans hD') (hm hx) (hs hz)
    have hl'' := Metric.mem_closedBall.mp (segment_subset_closedBall_left _ _ hz)
    rw [dist_comm x y, dist_eq_norm, dist_eq_norm] at hl''
    exact hl'.trans (mul_le_mul_of_nonneg_left hl'' (by positivity))
  unfold d
  rw [← coords, sq, ← mul_assoc]
  exact (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' (fun u _ => hd u)
    hl (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

private def jet (g : Point n → ℝ) : List (Fin n) → Point n → ℝ
  | [] => g
  | k::w => d (jet g w) k

private lemma jet_smooth {g : Point n → ℝ} (hg : ContDiff ℝ ∞ g)
    (w : List (Fin n)) : ContDiff ℝ ∞ (jet g w) := by
  induction w with
  | nil => exact hg
  | cons k w ih => exact partial_smooth ih k

private lemma necessity (hf : ContDiff ℝ 2 f) (h : HarmonicMetric f) : FiniteTests f := by
  classical
  obtain ⟨A, hA, hp, htwo, he⟩ := h
  have hdet := (continuous_matrix (f := A) (fun i j => (hA i j).continuous)).matrix_det
  have hpos (x) := (hp x).det_pos
  have hrec := hdet.inv₀ (fun x => (hpos x).ne')
  have detbound (r : ℕ) : ∃ b : ℕ, ∀ x, ‖x‖ < r → 1 ≤ (b : ℝ) * (A x).det := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Point n) (r : ℝ)).exists_bound_of_continuousOn
      hrec.continuousOn
    obtain ⟨b,hb⟩ := exists_nat_gt C
    refine ⟨b, fun x hx => ?_⟩
    have hu := (hC x (by simpa using hx.le)).trans hb.le
    rw [← div_le_iff₀ (hpos x), one_div]
    exact (le_abs_self _).trans hu
  choose D hD using detbound
  let U (x : Point n) (a : Index n) := jet (fun y => A y a.1 a.2.1) a.2.2 x
  choose B hB hT using fun (r : ℕ) (a : Index n) =>
    estimate (jet_smooth (hA a.1 a.2.1) a.2.2) r
  let table (p : ℕ × RationalPoint n) : Box B p.1 := fun a =>
    if h : ‖embed p.2‖ < p.1 then
      ⟨U (embed p.2) a, abs_le.mp (hB p.1 a _ h)⟩
    else ⟨0, by constructor <;> simp⟩
  have ht (p : ℕ × RationalPoint n) (h : ‖embed p.2‖ < p.1) :
      values (table p) = U (embed p.2) := by
    ext a
    simp [values, table, h]
  refine ⟨B, D, fun S N => ⟨table, ?_⟩⟩
  intro p _ q _ hp' hq' r _ hx hy
  rw [ht _ hp', ht _ hq']
  refine ⟨(hp _).posSemidef, hD _ _ hx, fun e => htwo e _, ?_, ?_⟩
  · exact (divergence hf hA _).symm.trans (he _)
  · intro i j w _
    exact hT r (i,j,w) _ _ hx hy

section Closed

variable {X : Type} [TopologicalSpace X]

private lemma closed_imp {p q : X → Prop}
    (hp : IsOpen {z | p z}) (hq : IsClosed {z | q z}) :
    IsClosed {z | p z → q z} := by
  simpa only [ofPred_or, imp_iff_not_or] using! hp.isClosed_compl.union hq

private lemma closed_all {ι : Sort*} {p : ι → X → Prop}
    (hp : ∀ i, IsClosed {z | p i z}) : IsClosed {z | ∀ i, p i z} := by
  rw [ofPred_forall]
  exact isClosed_iInter hp

private lemma closed_psd {A : X → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) :
    IsClosed {z | (A z).PosSemidef} := by
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, ofPred_and]
  exact (isClosed_eq hA.matrix_conjTranspose hA).inter (closed_all fun x =>
    isClosed_le continuous_const (continuous_const.dotProduct
      (hA.matrix_mulVec continuous_const)))

private lemma closed_pair (hf : ContDiff ℝ 2 f) (B : Budget n) (D : ℕ → ℕ) (r : ℕ)
    {x y : X → Point n} (hx : Continuous x) (hy : Continuous y)
    {u v : X → Index n → ℝ} (hu : ∀ a, Continuous fun z => u z a)
    (hv : ∀ a, Continuous fun z => v z a) :
    IsClosed {z | PairTest f B D r (x z) (y z) (u z) (v z)} := by
  have hd (j : Fin n) := (partial_C1 hf j).continuous.comp hx
  have hd' (j i : Fin n) : Continuous (d (d f j) i ∘ x) :=
    (((partial_C1 hf j).fderiv_right (m := 0) (by simp)).continuous.clm_apply
      continuous_const).comp hx
  have ha : Continuous (fun z => entries (u z)) := continuous_matrix
    (fun i j => hu (i,j,[]))
  unfold PairTest
  apply closed_imp (isOpen_lt hx.norm continuous_const)
  apply closed_imp (isOpen_lt hy.norm continuous_const)
  simp only [ofPred_and]
  refine (closed_psd ha).inter ((isClosed_le continuous_const
    (continuous_const.mul ha.matrix_det)).inter ((closed_all fun _ =>
      isClosed_eq ha.matrix_det continuous_const).inter (IsClosed.inter ?_ ?_)))
  · exact isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
      ((hu (i,j,[i])).mul (hd j)).add ((hu (i,j,[])).mul (hd' j i))))) continuous_const
  · refine closed_all (fun i => closed_all (fun j => closed_all
      (fun w => closed_all (fun _ => isClosed_le ?_ ?_))))
    · exact (((hv (i,j,w)).sub (hu (i,j,w))).sub (continuous_finsetSum _ (fun k _ =>
        (hu (i,j,k::w)).mul ((continuous_apply k).comp (hy.sub hx))))).norm
    · exact continuous_const.mul ((hy.sub hx).norm.pow 2)

end Closed

private def rad (x : Point n) := ⌈‖x‖⌉₊ + 1

private abbrev Table (B : Budget n) := (x : Point n) → Box B (rad x)

private def checkAt (f : Point n → ℝ) (B : Budget n) (D : ℕ → ℕ)
    (t : ℕ × Point n × Point n) (φ : Point n → Point n) (U : Table B) : Prop :=
  ‖φ t.2.1‖ < rad t.2.1 → ‖φ t.2.2‖ < rad t.2.2 →
    PairTest f B D t.1 (φ t.2.1) (φ t.2.2) (values (U t.2.1)) (values (U t.2.2))

private lemma check_closed (hf : ContDiff ℝ 2 f) (B : Budget n) (D : ℕ → ℕ)
    (t : ℕ × Point n × Point n) :
    IsClosed {z : (Point n → Point n) × Table B | checkAt f B D t z.1 z.2} := by
  have hx (a : Point n) : Continuous (fun z : (Point n → Point n) × Table B => z.1 a) :=
    (continuous_apply a).comp continuous_fst
  have hu (a : Point n) (i : Index n) :
      Continuous (fun z : (Point n → Point n) × Table B => values (z.2 a) i) :=
    continuous_subtype_val.comp ((continuous_apply i).comp
      ((continuous_apply a).comp continuous_snd))
  exact closed_imp (isOpen_lt (hx _).norm continuous_const)
    (closed_imp (isOpen_lt (hx _).norm continuous_const)
      (closed_pair hf B D t.1 (hx _) (hx _) (hu _) (hu _)))

private lemma realize (hf : ContDiff ℝ 2 f) (h : FiniteTests f) :
    ∃ (B : Budget n) (D : ℕ → ℕ) (U : Point n → Index n → ℝ),
      ∀ r x y, PairTest f B D r x y (U x) (U y) := by
  classical
  obtain ⟨B,D,h⟩ := h
  let C := {z : (Point n → Point n) × Table B | ∀ t, checkAt f B D t z.1 z.2}
  have hc : IsClosed C := closed_all (check_closed hf B D)
  have hrange : DenseRange (embed (n := n)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hd : DenseRange (fun q : Point n → RationalPoint n => fun x => embed (q x)) :=
    DenseRange.piMap (fun _ => hrange)
  have hi : id ∈ Prod.fst '' C := by
    refine hd.induction_on (p := fun φ => φ ∈ Prod.fst '' C) id
      (isClosedMap_fst_of_compactSpace C hc) ?_
    intro q
    let φ := fun x => embed (q x)
    let p := fun x => (rad x, q x)
    let M (t : ℕ × Point n × Point n) := {U : Table B | checkAt f B D t φ U}
    have hm (t) : IsClosed (M t) :=
      (check_closed hf B D t).preimage (f := fun U => (φ,U)) (continuous_const.prodMk continuous_id)
    have hfin (s : Finset (ℕ × Point n × Point n)) :
        (univ ∩ ⋂ t ∈ s, M t).Nonempty := by
      let S := (s.image fun t => p t.2.1) ∪ (s.image fun t => p t.2.2)
      obtain ⟨U, hU⟩ := h S (s.sup Prod.fst)
      refine ⟨fun x => U (p x), mem_univ _, mem_iInter.mpr fun t => mem_iInter.mpr fun ht => ?_⟩
      exact fun hx hy => hU _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
        _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)) hx hy _ (Finset.le_sup ht)
    obtain ⟨U, _, hU⟩ := isCompact_univ.inter_iInter_nonempty M hm hfin
    exact ⟨(φ,U), fun t => mem_iInter.mp hU t, rfl⟩
  obtain ⟨⟨φ,U⟩, hU, he⟩ := hi
  change φ = id at he
  subst φ
  have hrad (x : Point n) : ‖x‖ < rad x := by
    unfold rad
    push_cast
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  exact ⟨B, D, fun x => values (U x), fun r x y => hU (r,x,y) (hrad x) (hrad y)⟩

private def row (u : Point n) : Point n →L[ℝ] ℝ :=
  ∑ i, u i • (ContinuousLinearMap.proj i : Point n →L[ℝ] ℝ)

private lemma row_apply (u z : Point n) : row u z = ∑ i, u i * z i := by
  simp [row, smul_eq_mul]

private lemma row_direction (u : Point n) (i : Fin n) : row u (direction i) = u i := by
  simp [row_apply, direction, Pi.single_apply]

private lemma reconstruct {B : Budget n} {D : ℕ → ℕ} {U : Point n → Index n → ℝ}
    (h : ∀ r x y, PairTest f B D r x y (U x) (U y))
    (i j : Fin n) (w : List (Fin n)) (x : Point n) :
    HasFDerivAt (fun z => U z (i,j,w)) (row (fun k => U x (i,j,k::w))) x := by
  obtain ⟨m,hm⟩ := exists_nat_gt ‖x‖
  let r := m + w.length
  have hx : ‖x‖ < r := hm.trans_le (by exact_mod_cast Nat.le_add_right m w.length)
  let b := (B r (i,j,w) : ℝ)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have h1 : ∀ᶠ z in 𝓝 (0 : Point n), ‖x+z‖ < r :=
    (isOpen_lt (continuous_const.add continuous_id).norm continuous_const).mem_nhds
      (by simpa using hx)
  have h2 : ∀ᶠ z in 𝓝 (0 : Point n), b * ‖z‖ < c :=
    (isOpen_lt (continuous_const.mul continuous_id.norm) continuous_const).mem_nhds
      (by simpa using hc)
  filter_upwards [h1,h2] with z hz hz'
  have ht := (h r x (x+z) hx hz).2.2.2.2 i j w (Nat.le_add_left _ _)
  rw [add_sub_cancel_left, sq, ← mul_assoc] at ht
  rw [row_apply]
  exact ht.trans (mul_le_mul_of_nonneg_right hz'.le (norm_nonneg _))

private lemma smooth_table {B : Budget n} {D : ℕ → ℕ} {U : Point n → Index n → ℝ}
    (h : ∀ r x y, PairTest f B D r x y (U x) (U y))
    (i j : Fin n) (w : List (Fin n)) : ContDiff ℝ ∞ (fun z => U z (i,j,w)) := by
  rw [contDiff_infty]
  intro l
  induction l generalizing w with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (reconstruct h i j w x).continuousAt
  | succ l ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (reconstruct h i j w x).differentiableAt, by simp, fun y => ?_⟩
    simp only [(reconstruct h i j w _).fderiv, row_apply]
    exact ContDiff.sum fun k _ => (ih (k::w)).mul contDiff_const

private lemma sufficiency (hf : ContDiff ℝ 2 f) (h : FiniteTests f) : HarmonicMetric f := by
  obtain ⟨B,D,U,hU⟩ := realize hf h
  let A (x) := entries (U x)
  have hA (i j) : ContDiff ℝ ∞ (fun x => A x i j) := smooth_table hU i j []
  have ha (x : Point n) : (A x).PosDef ∧ (n = 2 → (A x).det = 1) ∧
      (∑ i, ∑ j, (U x (i,j,[i]) * d f j x + U x (i,j,[]) * d (d f j) i x)) = 0 := by
    obtain ⟨r,hr⟩ := exists_nat_gt ‖x‖
    obtain ⟨hps, hd, ht, he, _⟩ := hU r x x hr hr
    refine ⟨hps.posDef_iff_det_ne_zero.mpr ?_, ht, he⟩
    intro hdet
    norm_num [hdet] at hd
  refine ⟨A, hA, fun x => (ha x).1, fun e x => (ha x).2.1 e, fun x => ?_⟩
  rw [divergence hf hA]
  have hd (i j) : d (fun y => A y i j) i x = U x (i,j,[i]) := by
    change fderiv ℝ (fun y => U y (i,j,[])) x (direction i) = _
    rw [(reconstruct hU i j [] x).fderiv, row_direction]
  simp only [hd]
  exact (ha x).2.2

private lemma zero_harmonic (n : ℕ) : HarmonicMetric (fun _ : Point n => (0 : ℝ)) := by
  refine ⟨fun _ => 1, fun i j => contDiff_const, fun _ => Matrix.PosDef.one,
    fun _ _ => Matrix.det_one, fun x => ?_⟩
  simp [d]

private lemma prod_rule {u v : Point n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (i : Fin n) :
    d (fun x => u x * v x) i = fun x => u x * d v i x + v x * d u i x := by
  ext x
  simp only [d, fderiv_fun_mul (hu.differentiable (by simp) x) (hv.differentiable (by simp) x),
    add_apply, smul_apply, smul_eq_mul]

private lemma sum_rule {u v : Point n → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (i : Fin n) :
    d (fun x => u x + v x) i = fun x => d u i x + d v i x := by
  ext x
  simp only [d, fderiv_fun_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x),
    add_apply]

private lemma obstacle {g : Point n → ℝ} (hg : ContDiff ℝ ∞ g)
    (x : Point n) (k : Fin n) (hx : g x = 0) (hd : ∀ j, d g j x = if k = j then 1 else 0) :
    ¬ HarmonicMetric (fun z => g z * g z) := by
  intro h
  obtain ⟨A, hA, hp, _, he⟩ := h
  have hf : ContDiff ℝ 2 (fun z => g z * g z) := by simpa using contDiff_infty.mp (hg.mul hg) 2
  have hy := he x
  rw [divergence hf hA] at hy
  have h2 (j i : Fin n) :
      d (d (fun z => g z * g z) j) i x = 2 * d g j x * d g i x := by
    have hs := hg.mul (partial_smooth hg j)
    rw [prod_rule hg hg, sum_rule hs hs, prod_rule hg (partial_smooth hg j)]
    simp only [hx]
    ring
  have h1 (j : Fin n) : d (fun z => g z * g z) j x = 0 := by
    rw [prod_rule hg hg]
    simp [hx]
  simp only [h2, h1, hd, mul_zero, zero_add] at hy
  simp [mul_ite] at hy
  exact ((hp x).diag_pos (i := k)).ne' hy

private lemma fool (hn : 0 < n) (S : Finset (Point n)) :
    ∃ g : Point n → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x ∈ S, ∀ᶠ y in 𝓝 x, g y = 0) ∧ ¬ HarmonicMetric g := by
  let k : Fin n := ⟨0,hn⟩
  let : Nonempty (Fin n) := ⟨k⟩
  obtain ⟨x,hx⟩ := S.finite_toSet.exists_notMem
  obtain ⟨b, hsub, _, hb, _, hbx⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hx)
  let L := (ContinuousLinearMap.proj k : Point n →L[ℝ] ℝ)
  let u (y : Point n) := L y - L x
  let g (y : Point n) := u y * b y
  have hu : ContDiff ℝ ∞ u := L.contDiff.sub contDiff_const
  have hg : ContDiff ℝ ∞ g := hu.mul hb
  refine ⟨fun z => g z * g z, hg.mul hg, ?_,
    obstacle hg x k (by simp [g, u]) ?_⟩
  · intro a ha
    have hnot : a ∉ tsupport b := fun h => hsub h ha
    filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds hnot] with y hy
    have hy' : b y = 0 := by
      by_contra h
      exact hy (subset_tsupport b h)
    simp [g, hy']
  · intro j
    unfold g
    rw [prod_rule hu hb]
    have hL : fderiv ℝ u x = L := ((L.hasFDerivAt).sub_const (L x)).fderiv
    simp [hbx, show u x = 0 from sub_self _, d, hL, L, direction, Pi.single_apply]

end
end HarmonicTest

open HarmonicTest

theorem OMA.solution : type_of% @OMA.S_mo_486429.main := by
  exact ⟨fun _ _ hf => ⟨necessity hf, sufficiency hf⟩,
    fun n hn => ⟨zero_harmonic n, fool hn⟩⟩
