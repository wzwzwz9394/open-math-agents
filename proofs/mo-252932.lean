import OMAStatements.S_mo_252932

open Set Metric Filter Topology MeasureTheory OMA.S_mo_252932
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section
namespace FullChart

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

set_option maxHeartbeats 800000 in
private theorem perturb (g : F → F) (hg : ContDiff ℝ ∞ g) {c : ℝ≥0}
    (hl : LipschitzWith c g) (hc : c < 1) :
    ∃ d : F ≃ₘ[ℝ] F, ∀ z, d z = z - g z := by
  let A := ContinuousLinearEquiv.refl ℝ F
  have ha : ApproximatesLinearOn (fun z => z - g z) (A : F →L[ℝ] F) univ c := by
    intro x _ y _
    change ‖x - g x - (y - g y) - (x - y)‖ ≤ _
    rw [show x - g x - (y - g y) - (x - y) = g y - g x by abel, norm_sub_rev]
    exact lipschitzWith_iff_norm_sub_le.mp hl x y
  have hc' : Subsingleton F ∨ c < ‖(A.symm : F →L[ℝ] F)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial F with h|h
    · exact Or.inl h
    right
    change c < ‖ContinuousLinearMap.id ℝ F‖₊⁻¹
    rwa [ContinuousLinearMap.nnnorm_id, inv_one]
  let e := ha.toHomeomorph (f' := A) _ hc'
  have he : ContDiff ℝ ∞ (e : F → F) := contDiff_id.sub hg
  have hnorm (x : F) : ‖fderiv ℝ g x‖ < 1 :=
    (norm_fderiv_le_of_lipschitz ℝ hl).trans_lt (by exact_mod_cast hc)
  let B (x : F) := ContinuousLinearEquiv.ofUnit (Units.oneSub _ (hnorm x))
  have hd (x : F) : HasFDerivAt e (B x : F →L[ℝ] F) x :=
    (hasFDerivAt_id x).sub ((hg.differentiable (by simp) x).hasFDerivAt)
  exact ⟨⟨e.toEquiv, he.contMDiff, (e.contDiff_symm hd he).contMDiff⟩, fun z => rfl⟩

-- 迭代一个紧支撑的小扰动，使内球按固定比例收缩，外球以外的点保持不动。
set_option maxHeartbeats 800000 in
private theorem squeeze (a : F) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {V : Set F} (hv : V ∈ 𝓝 a) :
    ∃ d : F ≃ₘ[ℝ] F, EqOn d id (closedBall a R)ᶜ ∧ MapsTo d (closedBall a r) V := by
  let b : ContDiffBump a := ⟨r, R, hr, hR⟩
  let f : F → F := fun z => b z • (z - a)
  have hf : ContDiff ℝ ∞ f := b.contDiff.smul (contDiff_id.sub contDiff_const)
  have hs : HasCompactSupport f :=
    b.hasCompactSupport.smul_right (f' := fun z => z - a)
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hf (by simp)
  obtain ⟨t,ht,h₁⟩ := exists_between (show (0:ℝ) < ((C : ℝ) + 1)⁻¹ by positivity)
  have ht' : t * ((C : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity : (0:ℝ) < C + 1)).mp (by rwa [one_div])
  have ht2 : t < 1 := by nlinarith [C.coe_nonneg]
  have hl : LipschitzWith (‖t‖₊ * C) (fun z => t • f z) :=
    (lipschitzWith_smul t).comp hC
  obtain ⟨d,hd⟩ := perturb (fun z => t • f z) (contDiff_const.smul hf) hl (by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, abs_of_pos ht,
      NNReal.coe_one]
    linarith)
  have fix : EqOn d id (closedBall a R)ᶜ := by
    intro z hz
    have hb : b z = 0 := b.zero_of_le_dist (le_of_not_ge hz)
    simp [hd, f, hb]
  have step {z : F} (hz : z ∈ closedBall a r) :
      dist (d z) a = (1 - t) * dist z a := by
    have hb := b.one_of_mem_closedBall hz
    rw [hd, show f z = z - a by simp [f,hb], dist_eq_norm, dist_eq_norm,
      show z - t • (z - a) - a = (1 - t) • (z - a) by rw [sub_smul, one_smul]; abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht2)]
  have aux (k : ℕ) : ∃ p : F ≃ₘ[ℝ] F, EqOn p id (closedBall a R)ᶜ ∧
      ∀ z ∈ closedBall a r, dist (p z) a = (1-t)^k * dist z a := by
    induction k with
    | zero => exact ⟨Diffeomorph.refl 𝓘(ℝ, F) F ∞, fun _ _ => rfl, fun z _ => by simp⟩
    | succ k ih =>
      obtain ⟨p,hp,hq⟩ := ih
      refine ⟨d.trans p, fun z hz => (congrArg p (fix hz)).trans (hp hz), fun z hz => ?_⟩
      have hz' : d z ∈ closedBall a r := by
        rw [mem_closedBall, step hz]
        exact (mul_le_of_le_one_left dist_nonneg (by linarith)).trans hz
      change dist (p (d z)) a = _
      rw [hq _ hz', step hz, pow_succ, mul_assoc]
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hv
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr ht2.le)
    (show 1 - t < 1 by linarith)).mul_const r
  obtain ⟨k,hk⟩ := (htend.eventually (gt_mem_nhds (show 0*r < ε by simpa))).exists
  obtain ⟨p,hp,hq⟩ := aux k
  refine ⟨p,hp, fun z hz => hsub ?_⟩
  rw [mem_ball, hq _ hz]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz)
    (pow_nonneg (by linarith) _)) hk


variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace F X]
  [IsManifold 𝓘(ℝ, F) ∞ X]

omit [FiniteDimensional ℝ F] in
set_option maxHeartbeats 800000 in
private theorem transport (x : X) {B : Set F} (hB : IsCompact B)
    (hs : B ⊆ (chartAt F x).target) (d : F ≃ₘ[ℝ] F) (hf : EqOn d id Bᶜ) :
    ∃ p : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) X X ∞, EqOn p id ((chartAt F x).symm '' B)ᶜ ∧
      ∀ y ∈ (chartAt F x).target, p ((chartAt F x).symm y) = (chartAt F x).symm (d y) := by
  classical
  let e := chartAt F x
  let f (q : F ≃ₘ[ℝ] F) (z : X) := if z ∈ e.source then e.symm (q (e z)) else z
  have aux (q : F ≃ₘ[ℝ] F) (hq : EqOn q id Bᶜ) :
      MapsTo q e.target e.target ∧ EqOn (f q) id (e.symm '' B)ᶜ ∧
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (f q) ∧ ∀ y ∈ e.target, f q (e.symm y) = e.symm (q y) := by
    have hm : MapsTo q e.target e.target := by
      intro y hy
      by_contra h
      have he : q y = y := q.injective (hq (show q y ∈ Bᶜ from fun a => h (hs a)))
      exact h (he.symm ▸ hy)
    have fix : EqOn (f q) id (e.symm '' B)ᶜ := by
      intro z hz
      by_cases h : z ∈ e.source
      · have hn : e z ∈ Bᶜ := fun hh => hz ⟨_,hh,e.left_inv h⟩
        simp [f,h,hq hn,e.left_inv h]
      · simp [f,h]
    refine ⟨hm,fix,?_,fun y hy => by simp [f,e.map_target hy,e.right_inv hy]⟩
    intro z
    by_cases h : z ∈ e.source
    · have hc : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ e z :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) h
      have hi : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ e.symm (q (e z)) :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)
          (hm (e.map_source h))
      apply (hi.comp z (q.contMDiffAt.comp z hc)).congr_of_eventuallyEq
      filter_upwards [e.open_source.mem_nhds h] with w hw
      exact if_pos hw
    · have hz : z ∈ (e.symm '' B)ᶜ := by
        rintro ⟨y,hy,rfl⟩
        exact h (e.map_target (hs hy))
      apply contMDiffAt_id.congr_of_eventuallyEq
      filter_upwards [(hB.image_of_continuousOn (e.symm.continuousOn.mono hs)).isClosed.isOpen_compl.mem_nhds hz] with w hw
      exact fix hw
  have hf' : EqOn d.symm id Bᶜ := fun y hy => by
    change d.symm y = y
    exact d.injective ((d.apply_symm_apply y).trans (hf hy).symm)
  obtain ⟨hm,fix,hc,hq⟩ := aux d hf
  obtain ⟨hm',_,hc',hq'⟩ := aux d.symm hf'
  have left : Function.LeftInverse (f d.symm) (f d) := by
    intro z
    by_cases h : z ∈ e.source
    · rw [show f d z = e.symm (d (e z)) from if_pos h, hq' _ (hm (e.map_source h)),
        d.symm_apply_apply, e.left_inv h]
    · simp [f,h]
  have right : Function.RightInverse (f d.symm) (f d) := by
    intro z
    by_cases h : z ∈ e.source
    · rw [show f d.symm z = e.symm (d.symm (e z)) from if_pos h, hq _ (hm' (e.map_source h)),
        d.apply_symm_apply, e.left_inv h]
    · simp [f,h]
  exact ⟨⟨⟨f d,f d.symm,left,right⟩,hc,hc'⟩,fix,hq⟩


private theorem absorb (x : X) {K U : Set X} (hU : IsOpen U)
    (a : F) {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hs : closedBall a R ⊆ (chartAt F x).target ∩ (chartAt F x).symm ⁻¹' Kᶜ)
    (d : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) X X ∞) (hf : EqOn d id K) (ha : d ((chartAt F x).symm a) ∈ U) :
    ∃ p : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) X X ∞, EqOn p id K ∧ MapsTo p ((chartAt F x).symm '' closedBall a r) U := by
  let e := chartAt F x
  have ht : closedBall a R ⊆ e.target := hs.trans inter_subset_left
  have h₀ := ht (mem_closedBall_self (hr.trans hR).le)
  have hv : e.symm ⁻¹' (d ⁻¹' U) ∈ 𝓝 a :=
    (e.symm.continuousAt h₀) ((hU.preimage d.continuous).mem_nhds ha)
  obtain ⟨q,hq,hm⟩ := squeeze a hr hR hv
  obtain ⟨p,hp,hp'⟩ := transport x (isCompact_closedBall a R) ht q hq
  refine ⟨p.trans d, fun z hz => ?_, ?_⟩
  · have hz' : z ∈ (e.symm '' closedBall a R)ᶜ := by
      rintro ⟨y,hy,rfl⟩
      exact (hs hy).2 hz
    exact (congrArg d (hp hz')).trans (hf hz)
  · rintro _ ⟨y,hy,rfl⟩
    change d (p _) ∈ U
    rw [hp' y (ht (closedBall_subset_closedBall hR.le hy))]
    exact hm hy

variable [ConnectedSpace X]

-- 能在固定 K 的条件下移入 U 的点构成开闭集。闭性由局部压缩得到。
private theorem reach {K U : Set X} (hK : IsClosed K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hne : U.Nonempty) (z : X) :
    ∃ d : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) X X ∞, EqOn d id K ∧ d z ∈ U := by
  let S : Set X := {w | ∃ d : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) X X ∞, EqOn d id K ∧ d w ∈ U}
  have hu : U ⊆ S := fun w hw => ⟨Diffeomorph.refl 𝓘(ℝ, F) X ∞,fun _ _ => rfl,hw⟩
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨d,hf,hw⟩
    exact mem_of_superset ((hU.preimage d.continuous).mem_nhds hw)
      (fun y hy => ⟨d,hf,hy⟩)
  have hc : IsClosed S := by
    apply isClosed_of_closure_subset
    intro x hx
    by_cases h : x ∈ K
    · exact hu (hKU h)
    let e := chartAt F x
    have hx' : x ∈ e.source := mem_chart_source F x
    have hw : e.target ∩ e.symm ⁻¹' Kᶜ ∈ 𝓝 (e x) :=
      (e.isOpen_inter_preimage_symm hK.isOpen_compl).mem_nhds
        ⟨e.map_source hx',by simpa [e.left_inv hx']⟩
    obtain ⟨R,hR,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hw
    have hb : e ⁻¹' ball (e x) (R/4) ∈ 𝓝 x :=
      e.continuousAt hx' (ball_mem_nhds _ (by positivity))
    obtain ⟨w,⟨hw',hw''⟩,d,hf,hd⟩ := mem_closure_iff_nhds.mp hx _
      (inter_mem (e.open_source.mem_nhds hx') hb)
    have hw₁ : dist (e w) (e x) < R/4 := hw''
    have hs' : closedBall (e w) (R/2) ⊆ e.target ∩ e.symm ⁻¹' Kᶜ :=
      (closedBall_subset_closedBall' (by linarith : R/2 + dist (e w) (e x) ≤ R)).trans hs
    have hd' : d (e.symm (e w)) ∈ U := by rwa [e.left_inv hw']
    obtain ⟨p,hp,hq⟩ := absorb x hU (e w) (show 0 < R/4 by positivity)
      (show R/4 < R/2 by linarith) hs' d hf hd'
    exact ⟨p,hp,hq ⟨e x,mem_closedBall.mpr (by rw [dist_comm]; exact hw₁.le),e.left_inv hx'⟩⟩
  exact (show z ∈ S by rw [IsClopen.eq_univ ⟨hc,ho⟩ (hne.mono hu)]; trivial)


-- 每添加一个球，就把此前处理的球并入需要固定的紧集。
set_option maxHeartbeats 800000 in
private theorem absorbMany (x : X) {K U : Set X} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hne : U.Nonempty) {α : Type} (a : α → F) (r : α → ℝ)
    (hr : ∀ i, 0 < r i)
    (hs : ∀ i, closedBall (a i) (r i) ⊆ (chartAt F x).target ∩ (chartAt F x).symm ⁻¹' Kᶜ)
    (hd : Pairwise (fun i j => Disjoint (closedBall (a i) (r i)) (closedBall (a j) (r j))))
    (t : Finset α) :
    ∃ L : Set X, IsCompact L ∧ (chartAt F x).symm '' (⋃ i ∈ t, closedBall (a i) (r i)) ⊆ L ∧
      ∃ p : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) X X ∞, EqOn p id K ∧ MapsTo p L U := by
  classical
  let e := chartAt F x
  let B i := closedBall (a i) (r i)
  let A (s : Finset α) := ⋃ i ∈ s, B i
  have hA (s : Finset α) : A s ⊆ e.target :=
    iUnion₂_subset fun i _ => (hs i).trans inter_subset_left
  have hC (s : Finset α) : IsCompact (e.symm '' A s) :=
    (s.finite_toSet.isCompact_biUnion (fun i _ => isCompact_closedBall (a i) (r i))).image_of_continuousOn
      (e.symm.continuousOn.mono (hA s))
  refine ⟨_,hC t,Subset.rfl,?_⟩
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl 𝓘(ℝ, F) X ∞, fun _ _ => rfl, by simp [A, MapsTo]⟩
  | @insert i t hit ih =>
    obtain ⟨p,hp,hp'⟩ := ih
    let K' := K ∪ e.symm '' A t
    have hk : IsCompact K' := hK.union (hC t)
    have hu : IsOpen (p ⁻¹' U) := hU.preimage p.continuous
    have hn : (p ⁻¹' U).Nonempty := hne.preimage p.surjective
    have hku : K' ⊆ p ⁻¹' U := union_subset (fun z hz => by
      change p z ∈ U
      rw [hp hz]
      exact hKU hz) hp'
    have hs' : B i ⊆ e.target ∩ e.symm ⁻¹' K'ᶜ := by
      intro y hy
      refine ⟨(hs i hy).1, ?_⟩
      rintro (h | ⟨w,hw,he⟩)
      · exact (hs i hy).2 h
      have he' := e.symm.injOn (hA t hw) (hs i hy).1 he
      subst w
      obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hw
      exact disjoint_left.mp (hd (show i ≠ j by rintro rfl; contradiction)) hy hj'
    obtain ⟨δ,hδ,hsub⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open
      (e.isOpen_inter_preimage_symm hk.isClosed.isOpen_compl) hs'
    rw [cthickening_closedBall hδ.le (hr i).le] at hsub
    obtain ⟨d,hf,hz⟩ := reach (F := F) hk.isClosed hu hku hn (e.symm (a i))
    obtain ⟨q,hq,hq'⟩ := absorb x hu (a i) (hr i) (lt_add_of_pos_left _ hδ) hsub d hf hz
    refine ⟨q.trans p, fun z hz => (congrArg p (hq (Or.inl hz))).trans (hp hz), ?_⟩
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hy
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hq' ⟨y,hj',rfl⟩
    · have hy' : e.symm y ∈ e.symm '' A t := ⟨y,mem_iUnion₂.mpr ⟨j,hj,hj'⟩,rfl⟩
      change p (q (e.symm y)) ∈ U
      rw [hq (Or.inr hy')]
      exact hp' hy'


variable [MeasurableSpace F] [BorelSpace F]

-- 从 Besicovitch 给出的几乎处处覆盖中取有限子族，使剩余测度小于 ε。
set_option maxHeartbeats 800000 in
private theorem capture (x : X) {W : Set F} (hW : IsCompact W) (ht : W ⊆ (chartAt F x).target)
    (μ : Measure F) [IsLocallyFiniteMeasure μ] {ε : ℝ≥0∞} (hε : 0 < ε)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hne : U.Nonempty) :
    ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧ μ (W \ (chartAt F x).symm ⁻¹' L) < ε ∧
      ∃ p : Diffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) X X ∞, EqOn p id K ∧ MapsTo p L U := by
  classical
  let e := chartAt F x
  let V := e.target ∩ e.symm ⁻¹' Kᶜ
  have ho : IsOpen V := e.isOpen_inter_preimage_symm hK.isClosed.isOpen_compl
  let S := W ∩ V
  let f (a : F) := {r : ℝ | closedBall a r ⊆ V}
  have hf : ∀ a ∈ S, ∀ δ > 0, (f a ∩ Ioo 0 δ).Nonempty := by
    intro a ha δ hδ
    obtain ⟨R,hR,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha.2)
    obtain ⟨r,hr,h⟩ := exists_between (lt_min hR hδ)
    exact ⟨r,(closedBall_subset_closedBall (lt_min_iff.mp h).1.le).trans hs,hr,(lt_min_iff.mp h).2⟩
  obtain ⟨t,r,htc,_,hr,hnull,hdis⟩ :=
    Besicovitch.exists_disjoint_closedBall_covering_ae μ f S hf (fun _ => 1) (by intros; exact zero_lt_one)
  let : Countable t := htc.to_subtype
  let A (s : Finset t) := ⋃ i ∈ s, closedBall i.val (r i)
  let T (s : Finset t) := S \ A s
  have hm : Antitone T := by
    intro s u hsu
    exact sdiff_subset_sdiff_right (biUnion_subset_biUnion_left hsu)
  have hz : μ (⋂ s, T s) = 0 := by
    apply measure_mono_null _ hnull
    intro y hy
    refine ⟨(mem_iInter.mp hy ∅).1, ?_⟩
    intro h
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp h
    exact (mem_iInter.mp hy {⟨i,hi⟩}).2
      (mem_iUnion₂.mpr ⟨⟨i,hi⟩,Finset.mem_singleton_self _,hi'⟩)
  have hmeas (s : Finset t) : NullMeasurableSet (T s) μ :=
    ((hW.measurableSet.inter ho.measurableSet).diff
      (s.isCompact_biUnion fun i _ => isCompact_closedBall i.val (r i)).measurableSet).nullMeasurableSet
  rw [hm.measure_iInter hmeas ⟨∅,ne_of_lt (lt_of_le_of_lt
    (measure_mono (sdiff_subset.trans inter_subset_left)) hW.measure_lt_top)⟩] at hz
  obtain ⟨s,hsmall⟩ := iInf_lt_iff.mp (hz.trans_lt hε)
  obtain ⟨L,hL,hsub,p,hp,hp'⟩ := absorbMany x hK hU hKU hne (fun i : t => i.val)
    (fun i => r i) (fun i => (hr i i.property).2.1) (fun i => (hr i i.property).1)
    (fun i j hij => hdis i.property j.property (fun h => hij (Subtype.ext h))) s
  refine ⟨K ∪ L,hK.union hL,subset_union_left,lt_of_le_of_lt (measure_mono ?_) hsmall,
    p,hp,?_⟩
  · rintro y ⟨hy,hy'⟩
    exact ⟨⟨hy,ht hy,fun h => hy' (Or.inl h)⟩,fun h => hy' (Or.inr (hsub ⟨y,h,rfl⟩))⟩
  · rintro z (hz | hz)
    · rw [hp hz]
      exact hKU hz
    · exact hp' hz


/-- 每一步都保留一个闭坐标球，坐标图在稍大的开集上有定义。 -/
structure Stage (F X : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [TopologicalSpace X] [ChartedSpace F X] where
  e : OpenPartialHomeomorph X F
  c : F
  r : ℝ
  pos : 0 < r
  incl : closedBall c r ⊆ e.target
  fw : ∀ z ∈ e.source, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e z
  bw : ∀ y ∈ e.target, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e.symm y

namespace Stage
variable (s : Stage F X)

def dom : Set X := s.e.source ∩ s.e ⁻¹' ball s.c s.r

def ran : Set F := ball s.c s.r

section
omit [FiniteDimensional ℝ F] [T2Space X] [IsManifold 𝓘(ℝ, F) ∞ X] [ConnectedSpace X]
  [MeasurableSpace F] [BorelSpace F]

theorem domOpen : IsOpen s.dom := s.e.isOpen_inter_preimage isOpen_ball

theorem ranOpen : IsOpen s.ran := isOpen_ball

theorem inTarget : s.ran ⊆ s.e.target := ball_subset_closedBall.trans s.incl

theorem back {y : F} (hy : y ∈ s.ran) : s.e.symm y ∈ s.dom :=
  ⟨s.e.map_target (s.inTarget hy),by
    change s.e (s.e.symm y) ∈ s.ran
    rwa [s.e.right_inv (s.inTarget hy)]⟩

def Ext (t : Stage F X) : Prop := s.dom ⊆ t.dom ∧ EqOn t.e s.e s.dom

end

set_option maxHeartbeats 800000 in
theorem advance (x : X) {W : Set F} (hW : IsCompact W) (ht : W ⊆ (chartAt F x).target)
    (μ : Measure F) [IsLocallyFiniteMeasure μ] {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t : Stage F X, s.Ext t ∧ μ (W \ (chartAt F x).symm ⁻¹' t.dom) < ε := by
  let K := s.e.symm '' closedBall s.c s.r
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    (s.e.symm.continuousOn.mono s.incl)
  have hd : s.dom ⊆ K := fun z hz => ⟨s.e z,ball_subset_closedBall hz.2,s.e.left_inv hz.1⟩
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open
    s.e.open_target s.incl
  rw [cthickening_closedBall hδ.le s.pos.le] at hsub
  let R := δ + s.r
  have hR : s.r < R := lt_add_of_pos_left _ hδ
  let U := s.e.source ∩ s.e ⁻¹' ball s.c R
  have hk : K ⊆ U := by
    rw [show K = _ from s.e.symm_image_eq_source_inter_preimage s.incl]
    exact inter_subset_inter_right _ (preimage_mono (closedBall_subset_ball hR))
  have hn : U.Nonempty := ((nonempty_closedBall.mpr s.pos.le).image s.e.symm).mono hk
  obtain ⟨L,hL,hkl,hsmall,p,hp,hmap⟩ := capture x hW ht μ hε hK
    (s.e.isOpen_inter_preimage isOpen_ball) hk hn
  let g := p.toHomeomorph.transOpenPartialHomeomorph s.e
  have hgl : L ⊆ g.source := fun z hz => (hmap hz).1
  have hg : g '' L ⊆ ball s.c R := image_subset_iff.mpr (fun z hz => (hmap hz).2)
  obtain ⟨r,hr,hb⟩ := exists_pos_lt_subset_ball (s.pos.trans hR)
    (hL.image_of_continuousOn (g.continuousOn.mono hgl)).isClosed hg
  let t : Stage F X :=
    { e := g
      c := s.c
      r := r
      pos := hr.1
      incl := (closedBall_subset_closedBall hr.2.le).trans hsub
      fw := fun z hz => (s.fw _ hz).comp z p.contMDiffAt
      bw := fun y hy => p.symm.contMDiffAt.comp y (s.bw y hy) }
  have hlt : L ⊆ t.dom := fun z hz => ⟨hgl hz,hb ⟨z,hz,rfl⟩⟩
  exact ⟨t,⟨hd.trans (hkl.trans hlt),fun z hz => congrArg s.e (hp (hd hz))⟩,
    lt_of_le_of_lt (measure_mono (sdiff_subset_sdiff_right (preimage_mono hlt))) hsmall⟩
end Stage


private theorem compatible {α β : Type} (U : ℕ → Set α) (f : ℕ → α → β)
    (h : ∀ i j, i ≤ j → EqOn (f j) (f i) (U i)) :
    ∃ g : α → β, ∀ i, EqOn g (f i) (U i) := by
  classical
  let g (x : α) := if hx : ∃ i, x ∈ U i then f hx.choose x else f 0 x
  refine ⟨g, fun i x hx => ?_⟩
  have hex : ∃ j, x ∈ U j := ⟨i,hx⟩
  rw [show g x = _ from dif_pos hex]
  rcases le_total i hex.choose with hi | hi
  · exact h _ _ hi hx
  · exact (h _ _ hi hex.choose_spec).symm

omit [FiniteDimensional ℝ F] [T2Space X] [IsManifold 𝓘(ℝ,F) ∞ X] [ConnectedSpace X]
  [MeasurableSpace F] [BorelSpace F] in
set_option maxHeartbeats 800000 in
private theorem assemble (s : ℕ → Stage F X) (hs : ∀ i, (s i).Ext (s (i+1))) :
    ∃ e : OpenPartialHomeomorph X F, IsConnected e.target ∧
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ e.symm e.target ∧
      e.source = ⋃ i, (s i).dom := by
  have he (i j : ℕ) (h : i ≤ j) : (s i).Ext (s j) := by
    induction j, h using Nat.le_induction with
    | base => exact ⟨Subset.rfl,fun _ _ => rfl⟩
    | succ j _ ih =>
      exact ⟨ih.1.trans (hs j).1,fun z hz => ((hs j).2 (ih.1 hz)).trans (ih.2 hz)⟩
  have hb (i j : ℕ) (h : i ≤ j) (y : F) (hy : y ∈ (s i).ran) :
      y ∈ (s j).ran ∧ (s j).e.symm y = (s i).e.symm y := by
    have hx := (s i).back hy
    have hx' := (he i j h).1 hx
    have hy' := ((he i j h).2 hx).trans ((s i).e.right_inv ((s i).inTarget hy))
    rw [← hy']
    exact ⟨hx'.2,by rw [(s j).e.left_inv hx'.1,hy']⟩
  obtain ⟨f,hf⟩ := compatible (fun i => (s i).dom) (fun i => ⇑(s i).e)
    (fun i j h => (he i j h).2)
  obtain ⟨g,hg⟩ := compatible (fun i => (s i).ran) (fun i => ⇑(s i).e.symm)
    (fun i j h y hy => (hb i j h y hy).2)
  let U := ⋃ i, (s i).dom
  let V := ⋃ i, (s i).ran
  have cf : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ f U := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    apply ContMDiffAt.contMDiffWithinAt
    apply ((s i).fw x hi.1).congr_of_eventuallyEq
    filter_upwards [(s i).domOpen.mem_nhds hi] with y hy
    exact hf i hy
  have cg : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ g V := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    apply ContMDiffAt.contMDiffWithinAt
    apply ((s i).bw y ((s i).inTarget hi)).congr_of_eventuallyEq
    filter_upwards [(s i).ranOpen.mem_nhds hi] with z hz
    exact hg i hz
  have m₁ (x : X) (hx : x ∈ U) : f x ∈ V ∧ g (f x) = x := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [hf i hi]
    exact ⟨mem_iUnion.mpr ⟨i,hi.2⟩,(hg i hi.2).trans ((s i).e.left_inv hi.1)⟩
  have m₂ (y : F) (hy : y ∈ V) : g y ∈ U ∧ f (g y) = y := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    rw [hg i hi]
    have h := (s i).back hi
    exact ⟨mem_iUnion.mpr ⟨i,h⟩,(hf i h).trans ((s i).e.right_inv ((s i).inTarget hi))⟩
  let e : OpenPartialHomeomorph X F :=
    { toFun := f
      invFun := g
      source := U
      target := V
      map_source' := fun x h => (m₁ x h).1
      map_target' := fun y h => (m₂ y h).1
      left_inv' := fun x h => (m₁ x h).2
      right_inv' := fun y h => (m₂ y h).2
      open_source := isOpen_iUnion fun i => (s i).domOpen
      open_target := isOpen_iUnion fun i => (s i).ranOpen
      continuousOn_toFun := cf.continuousOn
      continuousOn_invFun := cg.continuousOn }
  have h₀ : (s 0).c ∈ (s 0).ran := mem_ball_self (s 0).pos
  have hv : IsConnected V :=
    ⟨⟨_,mem_iUnion.mpr ⟨0,h₀⟩⟩,isPreconnected_iUnion
      ⟨_,mem_iInter.mpr (fun i => (hb 0 i (Nat.zero_le _) _ h₀).1)⟩
      (fun i => (convex_ball (s i).c (s i).r).isPreconnected)⟩
  exact ⟨e,hv,cf,cg,rfl⟩


-- 枚举坐标块和精度组成的所有数对，使每块上的剩余测度都趋于零。
set_option maxHeartbeats 800000 in
private theorem exhaust {α : Type} [Countable α] [Nonempty α] (x : α → X)
    (W : α → Set F) (hW : ∀ i, IsCompact (W i)) (ht : ∀ i, W i ⊆ (chartAt F (x i)).target)
    (μ : Measure F) [IsLocallyFiniteMeasure μ] :
    ∃ e : OpenPartialHomeomorph X F, IsConnected e.target ∧
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ e e.source ∧ ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ e.symm e.target ∧
      ∀ i, μ (W i \ (chartAt F (x i)).symm ⁻¹' e.source) = 0 := by
  classical
  obtain ⟨z⟩ := ‹ConnectedSpace X›.toNonempty
  let c := chartAt F z
  obtain ⟨r,hr,hin⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (c.open_target.mem_nhds (c.map_source (mem_chart_source F z)))
  let a : Stage F X :=
    ⟨c,c z,r,hr,hin,
      fun _ h => contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z) h,
      fun _ h => contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas z) h⟩
  obtain ⟨u,hu⟩ := exists_surjective_nat (α × ℕ)
  obtain ⟨ε,_,hε,he⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ≥0∞) < 1 from zero_lt_one)
  choose advance hadv using fun (k : ℕ) (s : Stage F X) =>
    s.advance (x (u k).1) (hW _) (ht _) μ (hε (u k).2).1
  let s : ℕ → Stage F X := Nat.rec a advance
  obtain ⟨e,hc,hf,hg,hs⟩ := assemble s (fun k => (hadv k (s k)).1)
  refine ⟨e,hc,hf,hg,fun i => le_antisymm ?_ bot_le⟩
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds he
  intro j
  obtain ⟨k,hk⟩ := hu (i,j)
  have h : μ (W (u k).1 \ (chartAt F (x (u k).1)).symm ⁻¹' (s (k+1)).dom) < ε (u k).2 :=
    (hadv k (s k)).2
  rw [hk] at h
  rw [hs]
  exact le_trans (measure_mono (sdiff_subset_sdiff_right
    (preimage_mono (subset_iUnion (fun n => (s n).dom) (k+1))))) h.le

end FullChart

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_252932.main := by
  classical
  intro n m M _ _ _ _ h
  let c (x : M) := chartAt (E n) x
  have small (x : M) : ∃ r > 0, closedBall (c x x) r ⊆ (c x).target :=
    Metric.nhds_basis_closedBall.mem_iff.mp
      ((c x).open_target.mem_nhds ((c x).map_source (mem_chart_source (E n) x)))
  choose r hr ht using small
  let W (x : M) := closedBall (c x x) (r x)
  let U (x : M) := (c x).symm '' ball (c x x) (r x)
  have ho (x : M) : IsOpen (U x) :=
    (c x).isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans (ht x))
  have cover : (univ : Set M) ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x,c x x,mem_ball_self (hr x),(c x).left_inv (mem_chart_source _ _)⟩
  obtain ⟨t,hcover⟩ := isCompact_univ.elim_finite_subcover U ho cover
  obtain ⟨z⟩ := (inferInstance : Nonempty M)
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hcover (mem_univ z))
  let : Nonempty (↥t) := ⟨⟨i,hi⟩⟩
  let μ : Measure (E n) := μH[Module.finrank ℝ (E n)]
  obtain ⟨e,hc,hf,hg,hnull⟩ := FullChart.exhaust (fun j : t => (j : M)) (fun j => W j)
    (fun j => isCompact_closedBall _ _) (fun j => ht j) μ
  refine ⟨e,hc,hf,hg,?_⟩
  let S (j : t) := W j \ (c j).symm ⁻¹' e.source
  let f (j : t) := (Subtype.val : M → E m) ∘ (c j).symm
  have hs (j : t) : μH[(n:ℝ)] (S j) = 0 := by
    simpa only [μ,E,finrank_euclideanSpace, Fintype.card_fin] using hnull j
  have him (j : t) : μH[(n:ℝ)] (f j '' S j) = 0 := by
    have hsymm : ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E n) ∞ (c j).symm (c j).target :=
      contMDiffOn_chart_symm
    have hdiff : ContDiffOn ℝ ∞ (f j) (W j) :=
      (h.contMDiff.comp_contMDiffOn hsymm).contDiffOn.mono (ht j)
    obtain ⟨C,hC⟩ := hdiff.exists_lipschitzOnWith (by simp) (convex_closedBall _ _)
      (isCompact_closedBall _ _)
    have hli : LipschitzOnWith C (f j) (S j) := hC.mono sdiff_subset
    exact le_antisymm ((hli.hausdorffMeasure_image_le (Nat.cast_nonneg n)).trans
      (by rw [hs,mul_zero])) bot_le
  apply measure_mono_null _ (measure_iUnion_null him)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨j,hj,y,hy,hy'⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  have hy'' : (c j).symm y ∉ e.source := by rwa [hy']
  exact mem_iUnion.mpr ⟨⟨j,hj⟩,y,⟨ball_subset_closedBall hy,hy''⟩,congrArg Subtype.val hy'⟩

