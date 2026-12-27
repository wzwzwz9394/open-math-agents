import OMAStatements.S_mo_310343
import Mathlib

open Set Function Filter Topology Metric
open scoped ContDiff Manifold NNReal
open OMA.S_mo_310343

/-
设 A、B 是补集的两个连通分支。证明分为三步。

一、在每个分支中，只需把任意紧集包含在一张以整个欧氏空间为定义域的
光滑坐标图中。Disk.extend 和 Disk.fit 使相邻坐标图能在越来越大的闭球上
完全一致，exhaust 据此构造全局微分同胚。

二、common 利用局部半球的连通性证明超曲面恰好是两个分支闭包的交。
因此嵌入是闭嵌入。由此可用一个有界参数球覆盖超曲面与任意闭球的交。

三、在原点附近将 A 拉直为负半空间。给定 A 中的紧集 K，取包含 K 的大球，
用 squeeze 固定 K 并把球中遇到的超曲面压入原点附近。pack 在反演坐标中
平移，把 A 的补集嵌入原点附近，且在更小的邻域中等于恒等映射。
最后用 move 把这一小块推进 A。合成映射在变形前的大球上给出所需坐标图。
-/

noncomputable section
namespace Plane
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

-- Reg 表示在一点有可逆导数的光滑映射。Disk 还要求全局单射，Auto 再要求满射。
def Reg (f : E → E) (x : E) : Prop :=
  ContDiffAt ℝ ∞ f x ∧ ∃ L : E ≃L[ℝ] E, HasFDerivAt f (L : E →L[ℝ] E) x

def Disk (f : E → E) : Prop := Injective f ∧ ∀ x, Reg f x
def Auto (f : E → E) : Prop := Disk f ∧ Surjective f

variable {f g : E → E} {x : E}

lemma Reg.mk {L : E →L[ℝ] E} (h : ContDiffAt ℝ ∞ f x) (hd : HasFDerivAt f L x)
    (hi : Injective L) : Reg f x :=
  ⟨h, (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv, hd⟩

lemma Reg.left (h : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g (f x))
    (he : ∀ᶠ y in 𝓝 x, g (f y) = y) : Reg f x := by
  have d := (h.differentiableAt (by simp)).hasFDerivAt
  have e := (hg.differentiableAt (by simp)).hasFDerivAt
  have hh := (e.comp x d).unique ((hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq he)
  refine Reg.mk h d (Injective.of_comp (f := fderiv ℝ g (f x)) ?_)
  change Injective (⇑((fderiv ℝ g (f x)).comp (fderiv ℝ f x)))
  rw [hh]
  exact injective_id

omit [FiniteDimensional ℝ E] in
lemma Reg.comp {y : E} (hg : Reg g (f y)) (hf : Reg f y) : Reg (g ∘ f) y := by
  obtain ⟨h, L, d⟩ := hf
  obtain ⟨h', L', d'⟩ := hg
  exact ⟨h'.comp _ h, L.trans L', d'.comp _ d⟩

omit [FiniteDimensional ℝ E] in
lemma Reg.congr (hf : Reg f x) (he : g =ᶠ[𝓝 x] f) : Reg g x := by
  obtain ⟨h,L,d⟩ := hf
  exact ⟨h.congr_of_eventuallyEq he, L, d.congr_of_eventuallyEq he⟩

lemma Reg.map (hf : Reg f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨h,L,d⟩ := hf
  exact (h.hasStrictFDerivAt' d (by simp)).map_nhds_eq_of_equiv

omit [FiniteDimensional ℝ E] in
lemma Disk.smooth (hf : Disk f) : ContDiff ℝ ∞ f :=
  contDiff_iff_contDiffAt.mpr fun x => (hf.2 x).1

lemma Disk.op (hf : Disk f) : IsOpenMap f :=
  isOpenMap_iff_nhds_le.mpr fun x => (hf.2 x).map.ge

lemma Disk.inv (hf : Disk f) (x : E) : Reg (invFun f) (f x) := by
  obtain ⟨h,L,d⟩ := hf.2 x
  have h1 : (∞ : ℕ∞ω) ≠ 0 := by simp
  have ht := h.to_localInverse d h1
  have he : invFun f =ᶠ[𝓝 (f x)] h.localInverse d h1 := by
    filter_upwards [(h.toOpenPartialHomeomorph f d h1).open_target.mem_nhds
      (h.image_mem_toOpenPartialHomeomorph_target d h1)] with y hy
    apply hf.1
    have hy' : f (h.localInverse d h1 y) = y := (h.toOpenPartialHomeomorph f d h1).right_inv hy
    exact (invFun_eq ⟨_, hy'⟩).trans hy'.symm
  apply Reg.left (ht.congr_of_eventuallyEq he) (hf.smooth.contDiffAt (x := invFun f (f x)))
  filter_upwards [hf.op.isOpen_range.mem_nhds (mem_range_self x)] with y hy
  exact invFun_eq hy

omit [FiniteDimensional ℝ E] in
lemma Disk.comp (hg : Disk g) (hf : Disk f) : Disk (g ∘ f) :=
  ⟨hg.1.comp hf.1, fun x => (hg.2 _).comp (hf.2 x)⟩

omit [FiniteDimensional ℝ E] in
lemma Auto.comp (hg : Auto g) (hf : Auto f) : Auto (g ∘ f) :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

lemma Auto.inv (hf : Auto f) : Auto (invFun f) := by
  refine ⟨⟨(rightInverse_invFun hf.2).injective, fun y => ?_⟩,
    (leftInverse_invFun hf.1.1).surjective⟩
  obtain ⟨x,rfl⟩ := hf.2 y
  exact hf.1.inv x

omit [FiniteDimensional ℝ E] in
lemma auto_id : Auto (@id E) :=
  ⟨⟨injective_id, fun x => ⟨contDiffAt_id, ContinuousLinearEquiv.refl ℝ E,
    hasFDerivAt_id x⟩⟩, surjective_id⟩

lemma small {K : ℝ≥0} (h : ContDiff ℝ ∞ f) (hl : LipschitzWith K f) (hk : K < 1) :
    Auto (fun x => x + f x) := by
  have hb : K < (1 : ℝ≥0)⁻¹ := by simpa
  refine ⟨⟨(isometry_id.antilipschitz.add_lipschitzWith hl hb).injective, fun x => ?_⟩, fun y => ?_⟩
  · have d := ((h.differentiable (by simp)) x).hasFDerivAt
    have hd : LipschitzWith K (fderiv ℝ f x) :=
      ContinuousLinearMap.opNorm_le_iff_lipschitz.mp (norm_fderiv_le_of_lipschitz ℝ hl)
    exact Reg.mk (contDiffAt_id.add h.contDiffAt) ((hasFDerivAt_id x).add d)
      (isometry_id.antilipschitz.add_lipschitzWith hd hb).injective
  · have ht : ContractingWith K (fun x => y - f x) := by
      refine ⟨hk, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      rw [dist_eq_norm, show y - f a - (y - f b) = f b - f a by abel, ← dist_eq_norm, dist_comm]
      exact hl.dist_le_mul a b
    obtain ⟨x,hx,-⟩ := ht.exists_fixedPoint 0 (edist_ne_top _ _)
    exact ⟨x, (sub_eq_iff_eq_add.mp hx).symm⟩

lemma cut {s : Set E} (hs : IsCompact s) {t : Set E} (ht : IsClosed t) (hd : Disjoint t s) :
    ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ (∀ x, b x ∈ Icc (0:ℝ) 1) ∧
    (∀ x ∈ s, ∀ᶠ y in 𝓝 x, b y = 1) ∧ (∀ x ∈ t, b x = 0) ∧
    ∃ R : ℝ, ∀ x, R ≤ ‖x‖ → b x = 0 := by
  obtain ⟨R,hR⟩ := hs.isBounded.subset_ball 0
  have hh : Disjoint (t ∪ (ball (0:E) R)ᶜ) s :=
    disjoint_union_left.mpr ⟨hd, disjoint_left.mpr fun _ hy hx => hy (hR hx)⟩
  obtain ⟨b,h0,h1,hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,E)
    (n := ⊤) (ht.union isOpen_ball.isClosed_compl) hs.isClosed hh
  refine ⟨b, contMDiff_iff_contDiff.mp b.contMDiff, hb,
    fun _ hx => h1.filter_mono (nhds_le_nhdsSet hx),
    fun _ hx => (h0.filter_mono (nhds_le_nhdsSet (s := t ∪ (ball (0:E) R)ᶜ) (Or.inl hx))).self_of_nhds, R,
    fun x hx => (h0.filter_mono (nhds_le_nhdsSet (s := t ∪ (ball (0:E) R)ᶜ) (Or.inr ?_))).self_of_nhds⟩
  simpa using hx

-- 变形的支集落在同一个闭球中，因此对充分小的参数，扰动的导数一致小于 1。
lemma deformation {u : ℝ → E → E} (hu : ContDiff ℝ ∞ (uncurry u))
    (h0 : ∀ x, u 0 x = 0) (R : ℝ) (hr : ∀ t x, R ≤ ‖x‖ → u t x = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Auto (fun x => x + u t x) := by
  let D := fun p : ℝ × E => fderiv ℝ (u p.1) p.2
  have hc : Continuous D := by
    have hc' : ContDiff ℝ ∞ (uncurry (fun p : ℝ × E => u p.1)) :=
      hu.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact (hc'.fderiv (n := 0) contDiff_snd (by simp)).continuous
  let S := {p | ‖D p‖ < ((1:ℝ≥0) / 2 : ℝ≥0)}
  have hs : IsOpen S := isOpen_lt hc.norm continuous_const
  have ht : {(0:ℝ)} ×ˢ closedBall (0:E) R ⊆ S := by
    rintro ⟨t,x⟩ ⟨ht,_⟩
    have h : u 0 = fun _ => 0 := funext h0
    change t = 0 at ht
    simp [S,D,ht,h]
  obtain ⟨a,b,ha,_,ha0,hb,h⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) hs ht
  filter_upwards [ha.mem_nhds (ha0 (mem_singleton 0))] with t ht
  have hu' : ContDiff ℝ ∞ (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
  apply small hu' _ (show (1:ℝ≥0) / 2 < 1 by norm_num)
  apply lipschitzWith_of_nnnorm_fderiv_le (hu'.differentiable (by simp))
  intro x
  by_cases hx : x ∈ closedBall (0:E) R
  · exact le_of_lt (show ‖D (t,x)‖ < (↑((1:ℝ≥0)/2) : ℝ) from h ⟨ht,hb hx⟩)
  · have he : u t =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      exact hr t y (by exact le_of_lt (by simpa using hy))
    simp [he.fderiv_eq]

omit [FiniteDimensional ℝ E] in
lemma auto_linear (L : E ≃L[ℝ] E) : Auto L :=
  ⟨⟨L.injective, fun _ => ⟨L.contDiff.contDiffAt, L, L.hasFDerivAt⟩⟩, L.surjective⟩

lemma auto_shift (p : E) : Auto (fun x => x + p) :=
  small contDiff_const (LipschitzWith.const p) zero_lt_one

lemma clamp : ∃ C : ℝ≥0, ∀ s ∈ 𝓝 (0:E), ∃ q : E → E, ContDiff ℝ ∞ q ∧
    LipschitzWith C q ∧ (∀ x, q x ∈ s) ∧ q =ᶠ[𝓝 0] id := by
  obtain ⟨b,hb,hr,h1,h0,-⟩ := cut (isCompact_singleton (x := (0:E)))
    (isOpen_ball (x := (0:E)) (ε := 1)).isClosed_compl
    (by simp)
  let q := fun x => b x • x
  have hq : ContDiff ℝ ∞ q := hb.smul contDiff_id
  have hq' : HasCompactSupport q := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1) ?_
    intro x hx
    by_contra h
    exact hx (by simp [q,h0 x (mt (@ball_subset_closedBall E _ 0 1 x) h)])
  obtain ⟨C,hC⟩ := hq.lipschitzWith_of_hasCompactSupport hq' (by simp)
  refine ⟨C, fun s hs => ?_⟩
  obtain ⟨r,hr',hrs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨fun x => r • q (r⁻¹ • x), by fun_prop, ?_, fun x => hrs ?_, ?_⟩
  · have h := (lipschitzWith_smul (β := E) r).comp (hC.comp (lipschitzWith_smul r⁻¹))
    rwa [nnnorm_inv, mul_left_comm, mul_inv_cancel₀ (nnnorm_ne_zero_iff.mpr hr'.ne'),mul_one] at h
  · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr'.le]
    apply mul_lt_of_lt_one_right hr'
    set z := r⁻¹ • x
    by_cases hz : z ∈ ball (0:E) 1
    · rw [show q z = b z • z from rfl,norm_smul,Real.norm_of_nonneg (hr z).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hr z).2).trans_lt (mem_ball_zero_iff.mp hz)
    · simp [q,h0 z hz]
  · have ht : Tendsto (fun x : E => r⁻¹ • x) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun x : E => r⁻¹ • x) := by fun_prop
      simpa using hc.tendsto 0
    filter_upwards [ht.eventually (h1 0 rfl)] with x hx
    simp [q,hx,smul_inv_smul₀ hr'.ne']

-- 先去掉一阶线性项，再用 Lipschitz 常数与尺度无关的截断映射延拓余项。
lemma germ {s : Set E} (hs : s ∈ 𝓝 x) (hf : ContDiffOn ℝ ∞ f s) (hr : Reg f x) :
    ∃ g, Auto g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨C,hC⟩ := clamp (E := E)
  obtain ⟨hd,L,d⟩ := hr
  let p := fun z : E => z + x
  let e := fun z : E => L.symm (f (p z)) - z
  have he : ContDiffOn ℝ ∞ e (p ⁻¹' s) := by
    exact (L.symm.contDiff.comp_contDiffOn (hf.comp (auto_shift x).1.smooth.contDiffOn
      (mapsTo_preimage _ _))).sub contDiffOn_id
  have he0 : HasFDerivAt e (0 : E →L[ℝ] E) 0 := by
    have d' : HasFDerivAt f (L : E →L[ℝ] E) (p 0) := by simpa [p] using d
    have h := (L.symm.hasFDerivAt.comp 0 (d'.comp 0
      ((hasFDerivAt_id (𝕜 := ℝ) (0:E)).add_const x))).sub (hasFDerivAt_id (𝕜 := ℝ) 0)
    convert h using 1 <;> ext z <;> simp [e]
  have hp : p ⁻¹' s ∈ 𝓝 (0:E) :=
    (auto_shift x).1.smooth.continuous.continuousAt.preimage_mem_nhds (by simpa [p])
  let k := (C + 1)⁻¹
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨u,hu,hl⟩ := ((he.contDiffAt hp).of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith_of_nnnorm_lt
    k (by simpa [he0.fderiv] using hk)
  obtain ⟨q,hq,hL,hU,hid⟩ := hC _ (inter_mem hu hp)
  have ht := he.comp_contDiff hq (fun x => (hU x).2)
  have hlt : LipschitzWith (k*C) (e ∘ q) :=
    lipschitzOnWith_univ.mp (hl.comp (lipschitzOnWith_univ.mpr hL) (fun x _ => (hU x).1))
  have hsmall := small ht hlt (by
    rw [mul_comm]; exact (mul_lt_mul_of_pos_right (lt_add_one C) hk).trans_eq
      (mul_inv_cancel₀ (by positivity)))
  refine ⟨_, (auto_linear L).comp (hsmall.comp (auto_shift (-x))), ?_⟩
  have hh : Tendsto (fun y : E => y + -x) (𝓝 x) (𝓝 0) := by
    simpa using (auto_shift (-x)).1.smooth.continuous.tendsto x
  filter_upwards [hh.eventually hid] with y hy
  simp [e,p,hy,add_sub_cancel]

omit [FiniteDimensional ℝ F] in
lemma extendLeft {i : F → E} {S : Set F} (hS : IsClosed (i '' S))
    (hl : ∀ z ∈ S, ∃ p : E → F, ∃ u ∈ 𝓝 (i z), ContDiffOn ℝ ∞ p u ∧
      ∀ y, i y ∈ u → p (i y) = y) :
    ∃ p : E → F, ContDiff ℝ ∞ p ∧ ∀ x ∈ S, p (i x) = x := by
  let t := fun y => {v : F | ∀ x ∈ S, i x = y → v = x}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y a ha b hb c d hc hd hcd x hx he
    rw [ha x hx he,hb x hx he,← add_smul,hcd,one_smul]
  have hloc : ∀ y : E, ∃ U ∈ 𝓝 y, ∃ p : E → F, ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ p U ∧
      ∀ z ∈ U, p z ∈ t z := by
    intro y
    by_cases hy : y ∈ i '' S
    · obtain ⟨z,hz,rfl⟩ := hy
      obtain ⟨p,u,hu,hp,he⟩ := hl z hz
      refine ⟨u,hu,p,contMDiffOn_iff_contDiffOn.mpr hp, ?_⟩
      rintro _ h x _ rfl
      exact he x h
    · exact ⟨_, hS.isOpen_compl.mem_nhds hy, fun _ => 0, contMDiffOn_const,
        fun _ h x hx he => (h ⟨x,hx,he⟩).elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,E) (n := ⊤) ht hloc
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun x hx => hg _ x hx rfl⟩

-- 沿参数空间的径向作小步收缩。每一步在 i 的像上都由参数缩放给出，
-- 缩放量由截断函数控制。若 p 在整个像上是左逆，介值定理保证像上的满射性。
lemma squeeze {i : F → E} {p : E → F} (hi : ContDiff ℝ ∞ i) (hp : ContDiff ℝ ∞ p)
    {R : ℝ} (he : ∀ x ∈ closedBall (0:F) R, p (i x) = x)
    {K : Set E} (hK : IsClosed K) (hdis : Disjoint K (i '' closedBall (0:F) R))
    {V : Set F} (hv : V ∈ 𝓝 0) :
    ∃ g : E → E, Auto g ∧ EqOn g id K ∧
      ((∀ x, p (i x) = x) → SurjOn g (range i) (range i)) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ x ∈ closedBall (0:F) R, r • x ∈ V ∧ g (i x) = i (r • x) := by
  obtain ⟨b,hb,hb',h1,h0,L,hL⟩ := cut ((isCompact_closedBall _ _).image hi.continuous) hK hdis
  let u := fun (t : ℝ) (y : E) => i ((1 - t*b y) • p y) - i (p y)
  have hu : ContDiff ℝ ∞ (uncurry u) := by unfold uncurry u; fun_prop
  have ev := deformation hu (by simp [u]) L (by intro t y hy; simp [u,hL y hy])
  obtain ⟨t,⟨ht,ht0⟩,ht1⟩ := ((ev.and (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  change 0 < t at ht1
  change t < 1 at ht0
  let a := 1-t
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a < 1 := by dsimp [a]; linarith
  let G := fun y => y + u t y
  have hg : ∀ x, p (i x) = x → G (i x) = i ((1-t*b (i x)) • x) := by
    intro x hx
    simp [G,u,hx]
  have fix : ∀ x ∈ K, G x = x := by intro x hx; simp [G,u,h0 x hx]
  have sur : (∀ x, p (i x) = x) → SurjOn G (range i) (range i) := by
    rintro hh _ ⟨x,rfl⟩
    let w := fun r : ℝ => (1 - t*b (i (r • x)))*r
    have hw : Continuous w := by unfold w; fun_prop
    have hbound : (1:ℝ) ∈ Icc (w 0) (w a⁻¹) := by
      refine ⟨by simp [w], ?_⟩
      calc
        (1:ℝ) = a * a⁻¹ := (mul_inv_cancel₀ ha.ne').symm
        _ ≤ w a⁻¹ := mul_le_mul_of_nonneg_right
          (sub_le_sub_left (mul_le_of_le_one_right ht1.le (hb' _).2) _) (by positivity)
    obtain ⟨r,_,hr⟩ := intermediate_value_Icc (inv_nonneg.mpr ha.le) hw.continuousOn hbound
    exact ⟨_,mem_range_self (r • x),by rw [hg _ (hh _), smul_smul, show (1 - t*b (i (r • x)))*r = 1 from hr,one_smul]⟩
  obtain ⟨δ,hδ,hv'⟩ := Metric.mem_nhds_iff.mp hv
  have hm := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').mul_const R
  obtain ⟨n,hn⟩ := (hm.eventually (gt_mem_nhds (show 0 * R < δ by simpa))).exists
  refine ⟨G^[n], ?_, ?_, ?_, a^n, pow_pos ha _, fun x hx => ⟨?_,?_⟩⟩
  · clear hn
    induction n with
    | zero => exact auto_id
    | succ n ih => rw [iterate_succ]; exact ih.comp ht
  · exact fun x hx => iterate_fixed (fix x hx) n
  · intro hh
    exact (sur hh).iterate n
  · apply hv'
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (pow_pos ha _).le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (pow_pos ha _).le).trans_lt hn
  · clear hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hx' : a^n • x ∈ closedBall (0:F) R := by
        rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (pow_pos ha _).le]
        exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ha.le ha'.le)).trans
          (mem_closedBall_zero_iff.mp hx)
      rw [iterate_succ_apply',ih,hg _ (he _ hx'),
        (h1 _ (mem_image_of_mem i hx')).self_of_nhds,mul_one,smul_smul,pow_succ']

lemma auto_scale {r : ℝ} (hr : 0 < r) : Auto (fun x : E => r • x) := by
  have hi : Injective (fun x : E => r • x) := by
    intro x y h
    simpa [smul_inv_smul₀ hr.ne',inv_smul_smul₀ hr.ne'] using congrArg (fun z : E => r⁻¹ • z) h
  exact ⟨⟨hi, fun x => Reg.mk (contDiffAt_const.smul contDiffAt_id)
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r) hi⟩,
    fun y => ⟨r⁻¹ • y,smul_inv_smul₀ hr.ne' _⟩⟩

-- 将参数球收缩到可用 germ 的邻域，延拓后撤销收缩。
lemma Disk.extend (hf : Disk f) {K : Set E} (hK : IsCompact K) :
    ∃ g, Auto g ∧ EqOn g f K := by
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall 0
  have hL : ∀ z ∈ closedBall (0:E) R, ∃ p : E → E, ∃ u ∈ 𝓝 (f z), ContDiffOn ℝ ∞ p u ∧
      ∀ y, f y ∈ u → p (f y) = y := by
    intro z _
    refine ⟨invFun f,range f,hf.op.isOpen_range.mem_nhds (mem_range_self z),
      hf.op.isOpen_range.contDiffOn_iff.mpr ?_,fun y _ => leftInverse_invFun hf.1 y⟩
    rintro _ ⟨y,rfl⟩
    exact (hf.inv y).1
  obtain ⟨p,hp,he⟩ := extendLeft ((isCompact_closedBall _ _).image hf.smooth.continuous).isClosed hL
  obtain ⟨g,hg,hge⟩ := germ univ_mem hf.smooth.contDiffOn (hf.2 0)
  obtain ⟨u,hu,_,_,r,hr,hu'⟩ := squeeze hf.smooth hp he isClosed_empty (by simp) hge
  refine ⟨_,hu.inv.comp (hg.comp (auto_scale hr)), fun x hx => ?_⟩
  obtain ⟨h1,h2⟩ := hu' x (hR hx)
  change g (r • x) = f (r • x) at h1
  simp only [comp_apply,h1,← h2,leftInverse_invFun hu.1.1 (f x)]

lemma Disk.fit (hf : Disk f) (hg : Disk g) {K : Set E} (hK : IsCompact K)
    (hs : f '' K ⊆ range g) :
    ∃ h, Disk h ∧ range h = range g ∧ EqOn h f K := by
  have hc : ContinuousOn (invFun g) (f '' K) := by
    intro x hx
    obtain ⟨y,rfl⟩ := hs hx
    exact (hg.inv y).1.continuousAt.continuousWithinAt
  obtain ⟨u,hu,hu'⟩ := hf.extend hK
  obtain ⟨v,hv,hv'⟩ := hg.extend ((hK.image hf.smooth.continuous).image_of_continuousOn hc)
  refine ⟨_,hg.comp (hv.inv.1.comp hu.1), (hv.inv.2.comp hu.2).range_comp g, fun x hx => ?_⟩
  have h := hv' (mem_image_of_mem (invFun g) (mem_image_of_mem f hx))
  have h' := invFun_eq (hs (mem_image_of_mem f hx))
  have h'' : invFun v (f x) = invFun g (f x) := by
    apply hv.1.1
    exact (invFun_eq (hv.2 _)).trans (h.trans h').symm
  simpa only [comp_apply, hu' hx,h''] using h'

def Engulfs (A : Set E) : Prop := ∀ K : Set E, IsCompact K → K ⊆ A →
    ∃ f, Disk f ∧ range f ⊆ A ∧ K ⊆ range f

lemma radius (hf : Disk f) {K : Set E} (hK : IsCompact K) (hs : K ⊆ range f)
    (m : ℝ) : ∃ r : ℝ, m < r ∧ K ⊆ f '' closedBall (0:E) r := by
  have hc : ContinuousOn (invFun f) K := by
    intro x hx
    obtain ⟨y,rfl⟩ := hs hx
    exact (hf.inv y).1.continuousAt.continuousWithinAt
  obtain ⟨r,hr,h⟩ := (hK.image_of_continuousOn hc).isBounded.subset_ball_lt m 0
  exact ⟨r,hr,fun x hx => ⟨_,ball_subset_closedBall (h (mem_image_of_mem _ hx)),invFun_eq (hs hx)⟩⟩

structure Stage (A : Set E) (K : ℕ → Set E) (n : ℕ) where
  f : E → E
  r : ℝ
  hr : n < r
  disk : Disk f
  sub : range f ⊆ A
  covers : K n ⊆ f '' closedBall 0 r

lemma exhaust {A : Set E} (ho : IsOpen A) (h : Engulfs A) : ∃ f, Disk f ∧ range f = A := by
  have : LocallyCompactSpace A := ho.locallyCompactSpace
  obtain ⟨K,hK,hU⟩ := (isSigmaCompact_iff_sigmaCompactSpace (s := A)).mpr inferInstance
  have sub (n) : K n ⊆ A := hU ▸ subset_iUnion K n
  have init : Nonempty (Stage A K 0) := by
    obtain ⟨f,hf,hf',hc⟩ := h _ (hK 0) (sub 0)
    obtain ⟨r,hr,hc'⟩ := radius hf (hK 0) hc 0
    exact ⟨f,r,by simpa,hf,hf',hc'⟩
  have step (n) (s : Stage A K n) : ∃ t : Stage A K (n+1), s.r < t.r ∧
      EqOn t.f s.f (closedBall 0 s.r) := by
    obtain ⟨g,hg,hg',hc⟩ := h _ (((isCompact_closedBall 0 s.r).image
      s.disk.smooth.continuous).union (hK (n+1))) (union_subset
        ((image_subset_range _ _).trans s.sub) (sub _))
    obtain ⟨u,hu,he,hu'⟩ := s.disk.fit hg (isCompact_closedBall _ _)
      (subset_union_left.trans hc)
    obtain ⟨r,hr,hr'⟩ := radius hu (hK (n+1))
      (show K (n+1) ⊆ range u by rw [he]; exact subset_union_right.trans hc)
      (max s.r (↑(n+1:ℕ)))
    exact ⟨⟨u,r,lt_of_le_of_lt (le_max_right _ _) hr,hu,he ▸ hg',hr'⟩,
      (lt_of_le_of_lt (le_max_left _ _) hr),hu'⟩
  choose nxt hn using step
  let s : ∀ n, Stage A K n := Nat.rec (motive := Stage A K) init.some nxt
  have rel (n) : (s n).r < (s (n+1)).r ∧
      EqOn (s (n+1)).f (s n).f (closedBall 0 (s n).r) := hn n (s n)
  have mono : Monotone (fun n => (s n).r) := monotone_nat_of_le_succ fun n => (rel n).1.le
  have agree {m n : ℕ} (hm : m ≤ n) : EqOn (s n).f (s m).f (closedBall 0 (s m).r) := by
    induction n, hm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ n hmn ih => exact ((rel n).2.mono (closedBall_subset_closedBall (mono hmn))).trans ih
  have large (x : E) : ∃ n, x ∈ ball 0 (s n).r := by
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n,mem_ball_zero_iff.mpr (hn.trans (s n).hr)⟩
  choose N hN using large
  let F := fun x => (s (N x)).f x
  have eq (n : ℕ) : EqOn F (s n).f (closedBall 0 (s n).r) := by
    intro x hx
    rcases le_total n (N x) with hle|hle
    · exact agree hle hx
    · exact (agree hle (ball_subset_closedBall (hN x))).symm
  refine ⟨F,⟨?_,?_⟩,Subset.antisymm ?_ ?_⟩
  · intro x y he
    let n := max (N x) (N y)
    apply (s n).disk.1
    rw [← eq n (closedBall_subset_closedBall (mono (le_max_left _ _)) (ball_subset_closedBall (hN x))),
        ← eq n (closedBall_subset_closedBall (mono (le_max_right _ _)) (ball_subset_closedBall (hN y)))]
    exact he
  · intro x
    exact ((s (N x)).disk.2 x).congr ((eq _).eventuallyEq_of_mem (closedBall_mem_nhds_of_mem (hN x)))
  · rintro _ ⟨x,rfl⟩
    exact (s (N x)).sub (mem_range_self x)
  · rw [← hU]
    refine iUnion_subset fun n x hx => ?_
    obtain ⟨y,hy,rfl⟩ := (s n).covers hx
    exact ⟨y,eq n hy⟩

def Flat (M : Set E) (z : E) : Prop :=
  ∃ (c : E → E) (l : E →L[ℝ] ℝ) (v : E), Auto c ∧ c z = 0 ∧ l v = 1 ∧
    ∀ᶠ y in 𝓝 z, y ∈ M ↔ l (c y) = 0

lemma coords {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : (F × G) ≃L[ℝ] E) (hd : Module.finrank ℝ E = Module.finrank ℝ F + 1) :
    ∃ l : E →L[ℝ] ℝ, (∃ v, l v = 1) ∧ ∀ x, l x = 0 ↔ (L.symm x).2 = 0 := by
  have : FiniteDimensional ℝ (F × G) := L.symm.finiteDimensional
  have : FiniteDimensional ℝ G := Module.Finite.of_surjective (LinearMap.snd ℝ F G)
    (fun x => ⟨(0,x),rfl⟩)
  have h := L.toLinearEquiv.finrank_eq
  rw [Module.finrank_prod,hd] at h
  obtain ⟨T⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (show Module.finrank ℝ G = Module.finrank ℝ ℝ by rw [Module.finrank_self]; omega)
  refine ⟨T.toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ F G).comp
    L.symm.toContinuousLinearMap), ⟨L (0,T.symm 1),?_⟩, fun x => ?_⟩ <;> simp

lemma patch {i : F → E} (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F + 1) (z : F) :
    Flat (range i) (i z) ∧ ∃ p : E → F, ∃ u ∈ 𝓝 (i z), ContDiffOn ℝ ∞ p u ∧
      ∀ y, i y ∈ u → p (i y) = y := by
  let h := hi.isImmersion.isImmersionAt z
  let a := h.domChart
  let b := h.codChart
  let L := h.equiv
  have ha : z ∈ a.source := h.mem_domChart_source
  have hb : i z ∈ b.source := h.mem_codChart_source
  have hba : ∀ x ∈ a.target, b (i (a.symm x)) = L (x,0) := by
    intro x hx
    apply h.writtenInCharts
    rw [OpenPartialHomeomorph.extend_target']
    exact ⟨x,hx,rfl⟩
  have hab (y) (hy : y ∈ a.source) : b (i y) = L (a y,0) := by
    simpa only [a.left_inv hy] using hba _ (a.map_source hy)
  have hc : ContDiffOn ℝ ∞ b b.source := contMDiffOn_iff_contDiffOn.mp
    (contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
  have hc' : ContDiffOn ℝ ∞ b.symm b.target := contMDiffOn_iff_contDiffOn.mp
    (contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas)
  have hd' : ContDiffOn ℝ ∞ a.symm a.target := contMDiffOn_iff_contDiffOn.mp
    (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas)
  have hr : Reg b (i z) :=
    Reg.left (hc.contDiffAt (b.open_source.mem_nhds hb))
      (hc'.contDiffAt (b.open_target.mem_nhds (b.map_source hb)))
      (eventually_of_mem (b.open_source.mem_nhds hb) fun _ => b.left_inv)
  have ho : IsOpen[TopologicalSpace.induced i inferInstance] a.source := by
    rw [← hi.isEmbedding.eq_induced]
    exact a.open_source
  obtain ⟨s,hs,he⟩ := isOpen_induced_iff.mp ho
  have hz : i z ∈ s := show z ∈ i ⁻¹' s from he.symm ▸ ha
  let q := fun y => (L.symm (b y)).1
  have hq : ContDiffOn ℝ ∞ q b.source := (L.symm.contDiff.comp_contDiffOn hc).fst
  have hqz : q (i z) ∈ a.target := by simpa [q,hab z ha] using a.map_source ha
  have hn := (hq.continuousOn.continuousAt (b.open_source.mem_nhds hb)).preimage_mem_nhds
    (a.open_target.mem_nhds hqz)
  constructor
  · obtain ⟨c,hc0,hce⟩ := germ (b.open_source.mem_nhds hb) hc hr
    obtain ⟨l,⟨v,hv⟩,hl⟩ := coords L hd
    have hl0 : l (b (i z)) = 0 := by simp [hl,hab z ha]
    refine ⟨_,l,v,(auto_shift (-b (i z))).comp hc0,by simp [hce.self_of_nhds],hv,?_⟩
    filter_upwards [hn,hce,b.open_source.mem_nhds hb,hs.mem_nhds hz] with y hy hy' hby hsy
    simp only [comp_apply,hy',map_add,map_neg,hl0,neg_zero,add_zero,hl]
    constructor
    · rintro ⟨w,rfl⟩
      have hw : w ∈ a.source := he ▸ (show w ∈ i ⁻¹' s from hsy)
      simp [hab w hw]
    · intro hzero
      refine ⟨a.symm (q y),b.injOn (h.source_subset_preimage_source (a.map_target hy)) hby ?_⟩
      rw [hba _ hy]
      change L ((L.symm (b y)).1,0) = b y
      rw [← hzero, Prod.mk.eta,L.apply_symm_apply]
  · refine ⟨a.symm ∘ q,s ∩ b.source ∩ q ⁻¹' a.target,
      inter_mem (inter_mem (hs.mem_nhds hz) (b.open_source.mem_nhds hb)) hn,
      hd'.comp (hq.mono (fun _ hy => hy.1.2)) (fun _ hy => hy.2),fun y hy => ?_⟩
    have hy' : y ∈ a.source := he ▸ (show y ∈ i ⁻¹' s from hy.1.1)
    simp [q,hab y hy',a.left_inv hy']

def Side (M A : Set E) : Prop := ∃ x ∈ Mᶜ, connectedComponentIn Mᶜ x = A

variable {M A B : Set E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Side.basic (h : Side M A) : A.Nonempty ∧ IsPreconnected A ∧ A ⊆ Mᶜ := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn,
    connectedComponentIn_subset _ _⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Side.atPoint (h : Side M A) (hx : x ∈ A) : connectedComponentIn Mᶜ x = A := by
  obtain ⟨z,_,rfl⟩ := h
  exact (connectedComponentIn_eq hx).symm

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Side.maximal (h : Side M A) {S : Set E} (hc : IsPreconnected S) (hs : S ⊆ Mᶜ)
    (ha : x ∈ A) (hx : x ∈ S) : S ⊆ A :=
  (hc.subset_connectedComponentIn hx hs).trans (h.atPoint ha).subset

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Side.limit (h : Side M A) (hm : x ∈ Mᶜ) (hx : x ∈ closure A) : x ∈ A := by
  obtain ⟨z,hz⟩ := h.basic.1
  exact h.maximal (h.basic.2.1.subset_closure (subset_insert x A)
    (insert_subset hx subset_closure)) (insert_subset hm h.basic.2.2) hz
      (mem_insert_of_mem x hz) (mem_insert x A)

lemma Side.pull (h : Side M A) (hg : Auto g) : Side (g ⁻¹' M) (g ⁻¹' A) := by
  obtain ⟨a,ha⟩ := h.basic.1
  obtain ⟨x,rfl⟩ := hg.2 a
  have hx : x ∈ (g ⁻¹' M)ᶜ := h.basic.2.2 ha
  refine ⟨x,hx,Subset.antisymm ?_ ?_⟩
  · intro y hy
    exact h.maximal (isPreconnected_connectedComponentIn.image g hg.1.smooth.continuous.continuousOn)
      (image_subset_iff.mpr (connectedComponentIn_subset _ _)) ha
      (mem_image_of_mem g (mem_connectedComponentIn hx)) (mem_image_of_mem g hy)
  · have he : g ⁻¹' A = invFun g '' A := by
      ext y
      exact ⟨fun hy => ⟨_,hy,leftInverse_invFun hg.1.1 y⟩,by
        rintro ⟨z,hz,rfl⟩
        exact show g (invFun g z) ∈ A from (invFun_eq (hg.2 z)).symm ▸ hz⟩
    have hc : IsPreconnected (g ⁻¹' A) := he.symm ▸
      h.basic.2.1.image _ hg.inv.1.smooth.continuous.continuousOn
    exact hc.subset_connectedComponentIn (show x ∈ g ⁻¹' A from ha) (fun _ hy => h.basic.2.2 hy)

omit [FiniteDimensional ℝ E] in
lemma reach {l : E →L[ℝ] ℝ} {v : E} (hv : l v = 1) {y : E} (hy : l y = 0)
    (he : ∀ᶠ z in 𝓝 y, l z < 0 → z ∈ A) : y ∈ closure A := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have hc : Continuous (fun t : ℝ => y - t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ => y - t • v) (𝓝 0) (𝓝 y) := by simpa using hc.tendsto 0
  obtain ⟨t,⟨h1,h2⟩,h3⟩ := ((ht.eventually ((eventually_mem_set.mpr hU).and he)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  exact ⟨_,h1,h2 (by simp [hy,hv,show 0 < t from h3])⟩

lemma closure_pull (hg : Auto g) : x ∈ closure (g ⁻¹' A) ↔ g x ∈ closure A := by
  rw [mem_closure_iff_frequently,mem_closure_iff_frequently,← (hg.1.2 x).map]
  rfl

omit [FiniteDimensional ℝ E] in
lemma direction {l : E →L[ℝ] ℝ} {v : E} (hv : l v = 1)
    (he : ∀ᶠ y in 𝓝 (0:E), y ∈ M ↔ l y = 0)
    (hA : Side M A) (hB : Side M B) (hd : Disjoint A B)
    (ha : (0:E) ∈ closure A) (hb : (0:E) ∈ closure B) :
    ∃ (m : E →L[ℝ] ℝ) (w : E), m w = 1 ∧ ∀ᶠ y in 𝓝 (0:E),
      (y ∈ A ↔ m y < 0) ∧ (y ∈ B ↔ 0 < m y) ∧ (y ∈ M ↔ m y = 0) := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp he
  let U := ball (0:E) r
  have H (y) (hy : y ∈ U) : y ∈ M ↔ l y = 0 := hr' hy
  have part (C : Set E) (hc : Side M C) (hcl : (0:E) ∈ closure C) :
      (∀ y ∈ U, l y < 0 → y ∈ C) ∨ (∀ y ∈ U, 0 < l y → y ∈ C) := by
    obtain ⟨y,hy,hcy⟩ := mem_closure_iff_nhds.mp hcl U (ball_mem_nhds _ hr)
    have hn : l y ≠ 0 := mt (H _ hy).mpr (hc.basic.2.2 hcy)
    rcases hn.lt_or_gt with h|h
    · left
      have hs := ((convex_ball (0:E) r).inter (convex_halfSpace_lt l.isLinear 0)).isPreconnected
      exact fun z hz h' => hc.maximal hs (fun t ht => mt (H t ht.1).mp (ne_of_lt ht.2))
        hcy ⟨hy,h⟩ ⟨hz,h'⟩
    · right
      have hs := ((convex_ball (0:E) r).inter (convex_halfSpace_gt l.isLinear 0)).isPreconnected
      exact fun z hz h' => hc.maximal hs (fun t ht => mt (H t ht.1).mp (ne_of_gt ht.2))
        hcy ⟨hy,h⟩ ⟨hz,h'⟩
  have finish (m : E →L[ℝ] ℝ)
      (hm : ∀ y ∈ U, y ∈ M ↔ m y = 0)
      (h1 : ∀ y ∈ U, m y < 0 → y ∈ A) (h2 : ∀ y ∈ U, 0 < m y → y ∈ B) :
      ∀ᶠ y in 𝓝 (0:E), (y ∈ A ↔ m y < 0) ∧ (y ∈ B ↔ 0 < m y) ∧ (y ∈ M ↔ m y = 0) := by
    filter_upwards [ball_mem_nhds (0:E) hr] with y hy
    refine ⟨⟨fun h => ?_,h1 y hy⟩,⟨fun h => ?_,h2 y hy⟩,hm y hy⟩
    · exact lt_of_le_of_ne (not_lt.mp fun h' => disjoint_left.mp hd h (h2 _ hy h'))
        (mt (hm _ hy).mpr (hA.basic.2.2 h))
    · exact lt_of_le_of_ne (not_lt.mp fun h' => disjoint_left.mp hd (h1 _ hy h') h)
        (Ne.symm (mt (hm _ hy).mpr (hB.basic.2.2 h)))
  have bad (m : E →L[ℝ] ℝ) (w : E) (hw : m w = 1)
      (h1 : ∀ y ∈ U, m y < 0 → y ∈ A) (h2 : ∀ y ∈ U, m y < 0 → y ∈ B) : False := by
    have h : (0:E) ∈ closure (∅ : Set E) :=
      reach hw (map_zero m) (eventually_of_mem (ball_mem_nhds _ hr)
        fun y hy hmy => (disjoint_left.mp hd (h1 _ hy hmy) (h2 _ hy hmy)).elim)
    simp at h
  rcases part A hA ha with a|a <;> rcases part B hB hb with b|b
  · exact (bad l v hv a b).elim
  · exact ⟨l,v,hv,finish l H a b⟩
  · refine ⟨-l,-v,by simp [hv],finish (-l) ?_ ?_ ?_⟩
    · intro y hy; simpa using H y hy
    · intro y hy; simpa using a y hy
    · intro y hy; simpa using b y hy
  · exact (bad (-l) (-v) (by simp [hv]) (fun y hy => by simpa using a y hy)
      (fun y hy => by simpa using b y hy)).elim

lemma sides_flat {z : E} (hf : Flat M z) (hA : Side M A) (hB : Side M B)
    (hd : Disjoint A B) (ha : z ∈ closure A) (hb : z ∈ closure B) :
    ∃ (d : E → E) (l : E →L[ℝ] ℝ) (v : E), Auto d ∧ d 0 = z ∧ l v = 1 ∧
      ∀ᶠ y in 𝓝 (0:E), (d y ∈ A ↔ l y < 0) ∧ (d y ∈ B ↔ 0 < l y) ∧ (d y ∈ M ↔ l y = 0) := by
  obtain ⟨c,l,v,hc,hz,hv,he⟩ := hf
  let d := invFun c
  have hdz : d 0 = z := by rw [← hz]; exact leftInverse_invFun hc.1.1 _
  have ht : Tendsto d (𝓝 0) (𝓝 z) := hdz ▸ hc.inv.1.smooth.continuous.tendsto 0
  have he' : ∀ᶠ y in 𝓝 (0:E), y ∈ d ⁻¹' M ↔ l y = 0 := by
    filter_upwards [ht.eventually he] with y hy
    simpa only [mem_preimage,d,invFun_eq (hc.2 y)] using hy
  obtain ⟨m,w,hw,hm⟩ := direction hv he' (hA.pull hc.inv) (hB.pull hc.inv) (hd.preimage d)
    ((closure_pull hc.inv).mpr (by change d 0 ∈ closure A; rwa [hdz])) ((closure_pull hc.inv).mpr (by change d 0 ∈ closure B; rwa [hdz]))
  exact ⟨d,m,w,hc.inv,hdz,hw,hm⟩

-- 两闭包的交拉回参数空间后既开又闭。非空性来自环境空间的连通性。
omit [FiniteDimensional ℝ F] in
lemma common {i : F → E} (hi : Continuous i) (hf : ∀ x, Flat (range i) (i x))
    (hA : Side (range i) A) (hB : Side (range i) B) (hd : Disjoint A B)
    (hu : (range i)ᶜ = A ∪ B) : range i = closure A ∩ closure B := by
  let M := range i
  let P := closure A ∩ closure B
  have hp : P ⊆ M := by
    intro z hz
    by_contra hm
    exact disjoint_left.mp hd (hA.limit hm hz.1) (hB.limit hm hz.2)
  have dense : univ ⊆ closure A ∪ closure B := by
    rw [← closure_union, ← hu]
    intro y _
    by_cases hy : y ∈ range i
    · obtain ⟨x,rfl⟩ := hy
      obtain ⟨c,l,v,hc,hz,hv,he⟩ := hf x
      rw [← leftInverse_invFun hc.1.1 (i x),← closure_pull hc.inv,hz]
      apply reach hv (map_zero l)
      have h0 : invFun c 0 = i x := by rw [← hz]; exact leftInverse_invFun hc.1.1 _
      filter_upwards [(hc.inv.1.smooth.continuous.tendsto 0).eventually (h0.symm ▸ he :
        ∀ᶠ y in 𝓝 (invFun c 0), y ∈ range i ↔ l (c y) = 0)] with y hy
      exact fun h h' => h.ne (by simpa only [invFun_eq (hc.2 y)] using hy.mp h')
    · exact subset_closure hy
  obtain ⟨a,ha⟩ := hA.basic.1
  obtain ⟨b,hb⟩ := hB.basic.1
  obtain ⟨z,_,hz⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    isClosed_closure isClosed_closure dense
    ⟨a,mem_univ _,subset_closure ha⟩ ⟨b,mem_univ _,subset_closure hb⟩
  have op : IsOpen (i ⁻¹' P) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    obtain ⟨d,l,v,hD,h0,hv,he⟩ := sides_flat (hf x) hA hB hd hx.1 hx.2
    have ev : ∀ᶠ y in 𝓝 (i x), y ∈ M → y ∈ P := by
      rw [← h0,← (hD.1.2 0).map, eventually_map]
      filter_upwards [he.eventually_nhds] with y hy hmy
      have hl := hy.self_of_nhds.2.2.mp hmy
      refine ⟨(closure_pull hD).mp (reach hv hl ?_),
        (closure_pull hD).mp (reach (l := -l) (v := -v) (by simp [hv]) (by simp [hl]) ?_)⟩
      · exact hy.mono fun _ h => h.1.mpr
      · exact hy.mono fun _ h ht => h.2.1.mpr (by simpa using ht)
    exact eventually_mem_set.mp ((hi.tendsto x).eventually ev |>.mono fun y h => h (mem_range_self y))
  obtain ⟨x,hx⟩ := hp hz
  have hall := (show IsClopen (i ⁻¹' P) from
    ⟨(isClosed_closure.inter isClosed_closure).preimage hi,op⟩).eq_univ ⟨x,by
      show i x ∈ P
      rw [hx]
      exact hz⟩
  exact Subset.antisymm (by rintro _ ⟨y,rfl⟩; exact show y ∈ i ⁻¹' P by rw [hall]; trivial) hp

lemma translation (v : E) (R : ℝ) :
    ∃ (g : E → E) (b : E → ℝ) (L : ℝ), Auto g ∧ (∀ x, g x = x + b x • v) ∧
      (∀ x, 0 ≤ b x) ∧ (∀ x, ‖x‖ ≤ R → b x = 1) ∧ ∀ x, L ≤ ‖x‖ → g x = x := by
  obtain ⟨b,hb,hb',h1,_,L,hL⟩ := cut (isCompact_closedBall (0:E) 1) isClosed_empty (by simp)
  let u := fun (t : ℝ) (x : E) => t • b x • v
  have he := deformation (u := u) (by unfold uncurry u; fun_prop)
    (by simp [u]) L (by intro t x hx; simp [u,hL x hx])
  have hev : ∀ᶠ t : ℝ in 𝓝 0, t * R < 1 := by
    exact (continuous_id.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simp))
  obtain ⟨t,⟨ht,htr⟩,ht0⟩ := ((he.and hev).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  change 0 < t at ht0
  let g := fun x => x + b (t • x) • v
  refine ⟨g, fun x => b (t • x), L/t, ?_, fun x => rfl,
    fun x => (hb' _).1, fun x hx => ?_, fun x hx => ?_⟩
  · have hg := (auto_scale (inv_pos.mpr ht0)).comp (ht.comp (auto_scale ht0))
    simpa [comp_def,u,smul_add,inv_smul_smul₀ ht0.ne',g] using hg
  · apply (h1 _ _).self_of_nhds
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg ht0.le]
    exact (mul_le_mul_of_nonneg_left hx ht0.le).trans htr.le
  · have hl : L ≤ ‖t • x‖ := by
      rw [norm_smul,Real.norm_of_nonneg ht0.le,mul_comm]
      exact (div_le_iff₀ ht0).mp hx
    simp [g,hL _ hl]

lemma push {l : E →L[ℝ] ℝ} {v : E} (hv : l v = 1) {R : ℝ} (hr : 0 < R) :
    ∃ (g : E → E) (L : ℝ), Auto g ∧ (∀ x, L ≤ ‖x‖ → g x = x) ∧
      ∀ x, ‖x‖ ≤ R ∨ 0 ≤ l x → R < ‖g x‖ ∧ 0 ≤ l (g x) := by
  let C := ‖l‖ * R
  let w := (C+C+1) • v
  have hc : 0 ≤ C := by unfold C; positivity
  have hw : l w = C+C+1 := by simp [w,hv]
  have bound (x) (hx : ‖x‖ ≤ R) : -C ≤ l x ∧ l x ≤ C :=
    abs_le.mp ((l.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _)))
  obtain ⟨g,b,L,hg,he,hb,h1,hL⟩ := translation w (R + ‖w‖)
  refine ⟨g,L,hg,hL,fun x hx => ⟨?_,?_⟩⟩
  · by_contra! h
    have ha := (bound _ h).2
    have ht : ‖g x - w‖ ≤ R + ‖w‖ :=
      (norm_sub_le _ _).trans (add_le_add_left h _)
    have heq : g x - w = x := hg.1.1 (by rw [he (g x - w),h1 _ ht,one_smul,sub_add_cancel])
    have hmin : -C ≤ l x := hx.elim (fun h => (bound x h).1) (fun h => by linarith)
    have heq' := congrArg l heq
    rw [map_sub,hw] at heq'
    linarith
  · rw [he,map_add,map_smul,smul_eq_mul,hw]
    rcases hx with hx|hx
    · rw [h1 x (hx.trans (le_add_of_nonneg_right (norm_nonneg _))),one_mul]
      linarith [(bound _ hx).1]
    · exact add_nonneg hx (mul_nonneg (hb _) (by linarith))

section Invert
open EuclideanGeometry
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

def J (x : H) := inversion 0 1 x

omit [FiniteDimensional ℝ H] in
lemma Jsq (x : H) : J (J x) = x := inversion_inversion 0 one_ne_zero x
omit [FiniteDimensional ℝ H] in
lemma Jne {x : H} (hx : x ≠ 0) : J x ≠ 0 := mt (inversion_eq_center one_ne_zero).mp hx
omit [FiniteDimensional ℝ H] in
lemma Jnorm (x : H) : ‖J x‖ = ‖x‖⁻¹ := by
  simpa [J] using dist_inversion_center (0:H) x 1
omit [FiniteDimensional ℝ H] in
lemma Jpos (l : H →L[ℝ] ℝ) {x : H} (h : 0 ≤ l x) : 0 ≤ l (J x) := by
  simp only [J,inversion_def,vsub_eq_sub,vadd_eq_add,sub_zero,add_zero,map_smul,smul_eq_mul]
  exact mul_nonneg (sq_nonneg _) h

lemma Jreg {x : H} (hx : x ≠ 0) : Reg J x := by
  have h (y : H) (hy : y ≠ 0) : ContDiffAt ℝ ∞ J y :=
    contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy
  exact Reg.left (h _ hx) (h _ (Jne hx)) (Eventually.of_forall Jsq)

-- 反演后，补集在某个大球外全在非负半空间。用紧支集平移将它移出大球，
-- 再反演回来。平移在无穷远处恒等，故合成映射在原点附近恒等。
lemma pack {S V : Set H} {l : H →L[ℝ] ℝ} {v : H} (hv : l v = 1)
    (he : ∀ᶠ x in 𝓝 (0:H), x ∈ S ↔ l x < 0) (hV : V ∈ 𝓝 0) :
    ∃ p : H → H, p =ᶠ[𝓝 0] id ∧ InjOn p Sᶜ ∧
      ∀ x ∈ Sᶜ, Reg p x ∧ p x ∈ Sᶜ ∧ p x ∈ V := by
  classical
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem he hV)
  have hloc (x : H) (hx : ‖x‖ < r) : (x ∈ S ↔ l x < 0) ∧ x ∈ V :=
    h (mem_ball_zero_iff.mpr hx)
  obtain ⟨g,L,hg,hL,hg'⟩ := push hv (inv_pos.mpr hr)
  let p := fun x : H => if x = 0 then 0 else J (g (J x))
  have hp : p =ᶠ[𝓝 0] id := by
    filter_upwards [ball_mem_nhds (0:H) (inv_pos.mpr (show 0 < |L|+1 by positivity))] with x hx
    by_cases hx0 : x = 0
    · simp [p,hx0]
    have ht : L ≤ ‖J x‖ := by
      rw [Jnorm]
      have hu := (lt_inv_comm₀ (norm_pos_iff.mpr hx0) (by positivity)).mp (mem_ball_zero_iff.mp hx)
      exact (le_abs_self L).trans ((le_add_of_nonneg_right zero_le_one).trans hu.le)
    simp [p,hx0,hL _ ht,Jsq]
  have ok (x : H) (hx : x ∈ Sᶜ) : r⁻¹ < ‖g (J x)‖ ∧ 0 ≤ l (g (J x)) := by
    apply hg'
    by_cases ht : ‖x‖ < r
    · exact Or.inr (Jpos l (not_lt.mp (mt (hloc x ht).1.mpr hx)))
    · rw [Jnorm]
      left; simpa using one_div_le_one_div_of_le hr (le_of_not_gt ht)
  have hn (x : H) (hx : x ∈ Sᶜ) : g (J x) ≠ 0 :=
    norm_pos_iff.mp ((inv_pos.mpr hr).trans (ok x hx).1)
  have hz (x : H) (hx : x ∈ Sᶜ) : p x = 0 ↔ x = 0 := by
    by_cases h : x = 0
    · simp [p,h]
    · simp [p,h,Jne (hn x hx)]
  refine ⟨p,hp,?_,fun x hx => ?_⟩
  · intro x hx y hy hxy
    by_cases h0 : x = 0
    · exact h0.trans (((hz y hy).mp (hxy.symm.trans ((hz x hx).mpr h0))).symm)
    have h1 : y ≠ 0 := fun he => h0 ((hz x hx).mp (hxy.trans ((hz y hy).mpr he)))
    simp only [p,if_neg h0,if_neg h1] at hxy
    have hj : Injective (@J H _ _) := (show Involutive J from Jsq).injective
    exact hj (hg.1.1 (hj hxy))
  · by_cases h0 : x = 0
    · subst x
      rw [hp.self_of_nhds]
      exact ⟨(auto_id.1.2 _).congr hp,hx,mem_of_mem_nhds hV⟩
    have heq : p =ᶠ[𝓝 x] J ∘ g ∘ J := by
      filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds h0] with y hy
      exact if_neg hy
    have ht : ‖p x‖ < r := by
      rw [heq.self_of_nhds,comp_apply,comp_apply,Jnorm]
      exact (inv_lt_comm₀ (norm_pos_iff.mpr (hn x hx)) hr).mpr (ok x hx).1
    refine ⟨(Reg.comp (f := g ∘ J) (y := x) (Jreg (hn x hx))
      (Reg.comp (f := J) (y := x) (hg.1.2 _) (Jreg h0))).congr heq,?_,(hloc _ ht).2⟩
    exact fun hmem => (not_lt.mpr (Jpos l (ok x hx).2))
      (by rw [← show p x = J (g (J x)) from heq.self_of_nhds]; exact (hloc _ ht).1.mp hmem)
end Invert

lemma move {l : E →L[ℝ] ℝ} {v : E} (hv : l v = 1)
    (he : ∀ᶠ x in 𝓝 (0:E), x ∈ A ↔ l x < 0)
    {K : Set E} (hK : IsCompact K) (hk : K ⊆ A) :
    ∃ T : E → E, Auto T ∧ EqOn T id K ∧ MapsTo T A A ∧ T 0 ∈ A := by
  have hz : (0:E) ∉ A := by simp [he.self_of_nhds]
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (inter_mem he
    (hK.isClosed.isOpen_compl.mem_nhds (show (0:E) ∈ Kᶜ from mt (@hk 0) hz)))
  obtain ⟨b,hb,hb',h1,h0,L,hL⟩ := cut (isCompact_singleton (x := (0:E)))
    (isOpen_ball (x := (0:E)) (ε := r)).isClosed_compl (by simp [hr])
  let u := fun (t : ℝ) (x : E) => (-t*b x) • v
  have ev := deformation (u := u) (by unfold uncurry u; fun_prop)
    (by simp [u]) L (by intro t x hx; simp [u,hL _ hx])
  obtain ⟨t,ht,ht0⟩ := ((ev.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  change 0 < t at ht0
  let T := fun x => x + u t x
  have fix (x : E) (hx : x ∉ ball (0:E) r) : T x = x := by simp [T,u,h0 _ hx]
  have sub (x : E) (hx : x ∈ ball (0:E) r) : T x ∈ ball (0:E) r := by
    by_contra hn
    have heq : T x = x := ht.1.1 (fix _ hn)
    exact hn (by rwa [heq])
  have H (x : E) (hx : x ∈ ball (0:E) r) : x ∈ A ↔ l x < 0 := (h hx).1
  refine ⟨T,ht,fun x hx => fix _ (fun hn => (h hn).2 hx),fun x hx => ?_,?_⟩
  · by_cases hx' : x ∈ ball (0:E) r
    · apply (H _ (sub x hx')).mpr
      simp only [T,u,map_add,map_smul,smul_eq_mul,hv,mul_one]
      exact add_neg_of_neg_of_nonpos ((H _ hx').mp hx)
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0.le) (hb' x).1)
    · rwa [fix _ hx']
  · apply (H _ (sub _ (mem_ball_self hr))).mpr
    simp [T,u,hv,(h1 0 rfl).self_of_nhds,ht0]

-- 在 A 上保留恒等映射，在其余部分使用 p，随后统一施加 T。
lemma stitch {p T : E → E} (hp : p =ᶠ[𝓝 0] id) (hi : InjOn p Aᶜ)
    (hr : ∀ x ∈ Aᶜ, Reg p x ∧ p x ∈ Aᶜ ∧ T (p x) ∈ A)
    (hT : Auto T) (hm : MapsTo T A A)
    (ho : IsOpen A) (hb : IsOpen B) (hdis : Disjoint A B) (hu : Mᶜ = A ∪ B) :
    ∃ q : E → E, Injective q ∧ range q ⊆ A ∧ EqOn q T A ∧
      ∀ᶠ z in 𝓝 (0:E), Reg q z ∧ ∀ x, x ∉ M → Reg q x := by
  classical
  let k := fun x => if x ∈ A then x else p x
  have ki : Injective k := by
    intro x y h
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [k,hx,hy,if_true,if_false] at h
    · exact h
    · exact ((hr y hy).2.1 (h ▸ hx)).elim
    · exact ((hr x hx).2.1 (h.symm ▸ hy)).elim
    · exact hi hx hy h
  have ke : k =ᶠ[𝓝 0] id := by
    filter_upwards [hp] with x hx
    simp [k,hx]
  refine ⟨T ∘ k,hT.1.1.comp ki,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ A
    · simpa [k,hx] using hm hx
    · simpa [k,hx] using (hr x hx).2.2
  · intro x hx
    simp [k,hx]
  · filter_upwards [ke.eventually_nhds] with z hz
    refine ⟨Reg.comp (f := k) (hT.1.2 _) ((auto_id.1.2 z).congr hz),fun x hx => ?_⟩
    apply Reg.comp (f := k) (hT.1.2 _)
    have hx' : x ∈ Mᶜ := hx
    rw [hu] at hx'
    rcases hx' with ha|hb'
    · apply (auto_id.1.2 x).congr
      filter_upwards [ho.mem_nhds ha] with y hy
      exact if_pos hy
    · apply (hr _ (show x ∈ Aᶜ from fun h => disjoint_left.mp hdis h hb')).1.congr
      filter_upwards [hb.mem_nhds hb'] with y hy
      exact if_neg (fun h => disjoint_left.mp hdis h hy)

section Engulf
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

lemma ballDisk {r : ℝ} (hr : 0 < r) : ∃ f : H → H, Disk f ∧ range f = ball 0 r := by
  let f := OpenPartialHomeomorph.univBall (0:H) r
  have hs (x : H) : x ∈ f.source := by simp [f, OpenPartialHomeomorph.univBall_source]
  have ht : f.target = ball 0 r := OpenPartialHomeomorph.univBall_target _ hr
  have hf (x : H) : f x ∈ ball 0 r := ht ▸ f.map_source (hs x)
  refine ⟨f,⟨fun x y h => f.injOn (hs x) (hs y) h,fun x => ?_⟩,Subset.antisymm
    (range_subset_iff.mpr hf) (fun y hy => ⟨_,f.right_inv (ht.symm ▸ hy)⟩)⟩
  exact Reg.left OpenPartialHomeomorph.contDiff_univBall.contDiffAt
    (OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds (hf x)))
    (Eventually.of_forall fun y => f.left_inv (hs y))

-- q 只需在 g 的球像上光滑。这个球像与分界面的交已落在两侧公式一致的区域。
lemma engulf {i : F → H} {A B : Set H} (hi : ContDiff ℝ ∞ i) (hc : IsClosedEmbedding i)
    (hz : i 0 = 0) {p : H → F} (hp : ContDiff ℝ ∞ p) (hp' : LeftInverse p i)
    {l : H →L[ℝ] ℝ} {v : H} (hv : l v = 1)
    (he : ∀ᶠ x in 𝓝 (0:H), x ∈ A ↔ l x < 0)
    (ho : IsOpen A) (hb : IsOpen B) (hdis : Disjoint A B) (hu : (range i)ᶜ = A ∪ B) :
    Engulfs A := by
  intro K hK hk
  obtain ⟨T,hT,hTk,hTa,hT0⟩ := move hv he hK hk
  obtain ⟨w,hw,hwi,hwr⟩ := pack hv he
    (hT.1.smooth.continuous.continuousAt.preimage_mem_nhds (ho.mem_nhds hT0))
  obtain ⟨q,hq,hqa,hqe,hqr⟩ := stitch hw hwi hwr hT hTa ho hb hdis hu
  obtain ⟨r,hr,hR⟩ := hK.isBounded.subset_ball_lt 0 0
  obtain ⟨f,hf,hfr⟩ := ballDisk (H := H) hr
  obtain ⟨R,hr'⟩ := (hc.isCompact_preimage (isCompact_closedBall 0 r)).isBounded.subset_closedBall 0
  have hdi : Disjoint K (i '' closedBall 0 R) := by
    apply disjoint_left.mpr
    rintro _ h ⟨x,_,rfl⟩
    have hx : i x ∈ (range i)ᶜ := hu.symm ▸ (show i x ∈ A ∪ B from Or.inl (hk h))
    exact hx (mem_range_self x)
  have hm : Tendsto i (𝓝 0) (𝓝 0) := by simpa [hz] using hi.continuous.tendsto 0
  obtain ⟨g,hg,hfix,hs,r',_,hsh⟩ := squeeze hi hp (fun x _ => hp' x) hK.isClosed hdi
    (hm.eventually hqr)
  have hreg (x : H) : Reg q (g (f x)) := by
    by_cases hx : g (f x) ∈ range i
    · obtain ⟨y,⟨z,rfl⟩,hy⟩ := hs hp' hx
      have hzy := hg.1.1 hy
      have hz' : z ∈ closedBall 0 R := hr' (show i z ∈ closedBall 0 r by
        rw [hzy]; exact ball_subset_closedBall (hfr ▸ mem_range_self x))
      obtain ⟨h1,h2⟩ := hsh z hz'
      rw [← hzy,h2]
      exact h1.1
    · exact hqr.self_of_nhds.2 _ hx
  refine ⟨q ∘ g ∘ f,⟨hq.comp (hg.1.1.comp hf.1), fun x =>
    Reg.comp (f := g ∘ f) (hreg x) ((hg.1.comp hf).2 x)⟩,
    (range_comp_subset_range _ _).trans hqa,fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := (show x ∈ range f by rw [hfr]; exact hR hx)
  exact ⟨y,by simp only [comp_apply,hfix hx,id_eq,hqe (hk hx),hTk hx]⟩

end Engulf

lemma Disk.model (hf : Disk f) (hr : range f = A) :
    ∃ U : TopologicalSpace.Opens E, (U : Set E) = A ∧
      Nonempty (Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) (↥U) E ∞) := by
  let U : TopologicalSpace.Opens E := ⟨range f,hf.op.isOpen_range⟩
  let e : (↥U) ≃ E :=
    { toFun := fun y => invFun f y.val
      invFun := fun x => ⟨f x,mem_range_self _⟩
      left_inv := fun y => Subtype.ext (invFun_eq y.property)
      right_inv := leftInverse_invFun hf.1 }
  refine ⟨U,hr,⟨⟨e,fun y => ?_,fun x => ?_⟩⟩⟩
  · apply (contMDiffAt_subtype_iff (f := invFun f) (x := y)).mpr
    apply contMDiffAt_iff_contDiffAt.mpr
    obtain ⟨x,hx⟩ := (show y.val ∈ range f from y.property)
    rw [← hx]
    exact (hf.inv x).1
  · have hsub := (Manifold.IsSmoothEmbedding.of_opens (I := 𝓘(ℝ,E)) (n := ∞) U).isImmersion
    apply (ContMDiffAt.iff_comp_isImmersionAt (f := e.symm)
      (hsub.isImmersionAt (e.symm x))).mpr
    exact ⟨hf.smooth.continuous.subtype_mk (fun y => mem_range_self y) |>.continuousAt,
      contMDiffAt_iff_contDiffAt.mpr (hf.2 x).1⟩

lemma component {d : ℕ} {i : Euclidean d → Euclidean (d+1)}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,Euclidean d) 𝓘(ℝ,Euclidean (d+1)) ∞ i)
    {A B : Set (Euclidean (d+1))} (hA : Side (range i) A) (hB : Side (range i) B)
    (hd : Disjoint A B) (hu : (range i)ᶜ = A ∪ B) : IsDiffeomorphicToEuclidean A := by
  have dim : Module.finrank ℝ (Euclidean (d+1)) = Module.finrank ℝ (Euclidean d) + 1 := by
    simp [Euclidean]
  have hi' := contMDiff_iff_contDiff.mp hi.contMDiff
  have hm := common hi'.continuous (fun x => (patch hi dim x).1) hA hB hd hu
  have hclosed : IsClosed (range i) := by rw [hm]; exact isClosed_closure.inter isClosed_closure
  have h0 : i 0 ∈ closure A ∩ closure B := hm ▸ mem_range_self 0
  obtain ⟨c,l,v,hc,hc0,hv,he⟩ := sides_flat (patch hi dim 0).1 hA hB hd h0.1 h0.2
  obtain ⟨p,hp,hpi⟩ := extendLeft (i := i) (S := univ) (by rwa [image_univ])
    (fun z _ => (patch hi dim z).2)
  let j := invFun c ∘ i
  have hj : ContDiff ℝ ∞ j := hc.inv.1.smooth.comp hi'
  have hj0 : j 0 = 0 := by
    change invFun c (i 0) = 0
    rw [← hc0,leftInverse_invFun hc.1.1 0]
  have hjr : range j = c ⁻¹' range i := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,(invFun_eq (hc.2 (i y))).symm⟩
    · rintro ⟨y,hy⟩
      exact ⟨y,by simp only [j,comp_apply,hy,leftInverse_invFun hc.1.1 x]⟩
  have hjc : IsClosedEmbedding j := by
    have hci := (isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨hc.inv.1.smooth.continuous,hc.inv.1.1,hc.inv.1.op⟩).isEmbedding
    exact ⟨hci.comp hi.isEmbedding,by rw [hjr]; exact hclosed.preimage hc.1.smooth.continuous⟩
  have hleft : LeftInverse (p ∘ c) j := by
    intro x
    simp only [j,comp_apply,invFun_eq (hc.2 (i x))]
    exact hpi x (mem_univ _)
  have ho (S) (h : Side (range i) S) : IsOpen (c ⁻¹' S) := by
    obtain ⟨x,_,rfl⟩ := h
    exact hclosed.isOpen_compl.connectedComponentIn.preimage hc.1.smooth.continuous
  have hu' : (range j)ᶜ = (c ⁻¹' A) ∪ (c ⁻¹' B) := by
    rw [hjr,← preimage_compl,hu,preimage_union]
  have h := engulf hj hjc hj0 (hp.comp hc.1.smooth) hleft hv
    (he.mono (fun _ h => h.1)) (ho _ hA) (ho _ hB) (hd.preimage c) hu'
  obtain ⟨f,hf,hr⟩ := exhaust (ho _ hA) h
  apply (hc.1.comp hf).model
  rw [range_comp,hr,image_preimage_eq _ hc.2]

end Plane

open Plane

theorem OMA.solution : type_of% @OMA.S_mo_310343.main := by
  intro d M hM hcard C hC
  obtain ⟨i,hi,rfl⟩ := hM
  obtain ⟨A,B,hab,hs⟩ := Set.encard_eq_two.mp hcard
  have hA : Side (range i) A := show A ∈ ComplementComponents (range i) by rw [hs]; simp
  have hB : Side (range i) B := show B ∈ ComplementComponents (range i) by rw [hs]; simp
  have hd : Disjoint A B := disjoint_left.mpr fun x ha hb =>
    hab ((hA.atPoint ha).symm.trans (hB.atPoint hb))
  have hu : (range i)ᶜ = A ∪ B := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset hA.basic.2.2 hB.basic.2.2)
    have h : connectedComponentIn (range i)ᶜ x ∈ ComplementComponents (range i) := ⟨x,hx,rfl⟩
    rw [hs,mem_insert_iff,mem_singleton_iff] at h
    rcases h with h|h
    · exact Or.inl (h ▸ mem_connectedComponentIn hx)
    · exact Or.inr (h ▸ mem_connectedComponentIn hx)
  rw [hs,mem_insert_iff,mem_singleton_iff] at hC
  rcases hC with rfl|rfl
  · exact component hi hA hB hd hu
  · exact component hi hB hA hd.symm (hu.trans (union_comm _ _))

end
