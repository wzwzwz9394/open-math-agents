import OMAStatements.S_mo_450455

-- Problem: Symmetric group-cocycle descends to symmetric product
-- Source: https://mathoverflow.net/questions/450455
-- Credit: @open-math-academy

/-!
# Disproof of MO 450455

We refute the statement at `n = 2` using the compact complex elliptic curve
`C = ℂ / (ℤ + i ℤ)` with holomorphic universal covering `p : ℂ → C` (lifted to an arbitrary
universe `u`) and the group 1-cocycle `e_{(γ₀, γ₁)}(z₀, z₁) = (-1)^{Re(γ₀)}` of
`Deck(p)² ≅ (ℤ² )²` taking constant values in `{1, -1} ⊆ ℂˣ`. Since each `e_γ` is constant,
it is holomorphic, nonvanishing, and symmetric in `(z₀, z₁)`. However, if `L_e` descended to
a holomorphic line bundle `M` on `C^{(2)} = C² / S₂`, comparing the pullback isomorphism
`q^* M ≅ L_e` along the coordinate swap `σ : (z₀, z₁) ↦ (z₁, z₀)` would yield a global
nonvanishing holomorphic function `r : ℂ² → ℂˣ` satisfying
`r(γ · z) = (e_γ(z) / e_{γ ∘ σ}(z ∘ σ)) · r(z)`. Its slice `h(w) = r(w, 0)` is an entire
nonvanishing function with `h(w + 1) = -h(w)` and `h(w + i) = h(w)`, hence `(2 ℤ + i ℤ)`-periodic
and bounded, contradicting Liouville's theorem.
-/

namespace MO450455Disproof

open OMA.S_mo_450455 Complex
open scoped Manifold ContDiff

universe u

/-! ## Section 1. Universe-lifted complex plane `UnivC` and Gaussian integer lattice -/

private def UnivC : Type u := ULift.{u} ℂ

private noncomputable instance instTopUnivC : TopologicalSpace UnivC.{u} :=
  TopologicalSpace.induced ULift.down inferInstance

private lemma isInducing_down : Topology.IsInducing (ULift.down : UnivC.{u} → ℂ) :=
  ⟨rfl⟩

private noncomputable def univHomeo : UnivC.{u} ≃ₜ ℂ where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := isInducing_down.continuous
  continuous_invFun := isInducing_down.continuous_iff.mpr continuous_id

private instance instT2UnivC : T2Space UnivC.{u} :=
  ⟨fun _ _ h =>
    separated_by_continuous isInducing_down.continuous (fun he => h (ULift.ext _ _ he))⟩

private instance instConnectedUnivC : ConnectedSpace UnivC.{u} :=
  Function.Surjective.connectedSpace univHomeo.symm.surjective univHomeo.symm.continuous

private instance instContractibleUnivC : ContractibleSpace UnivC.{u} :=
  univHomeo.contractibleSpace_iff.mpr inferInstance

private instance instSimplyConnectedUnivC : SimplyConnectedSpace UnivC.{u} :=
  inferInstance

private noncomputable instance instChartedUnivC : ChartedSpace ℂ UnivC.{u} where
  atlas := {univHomeo.toOpenPartialHomeomorph}
  chartAt _ := univHomeo.toOpenPartialHomeomorph
  mem_chart_source _ := trivial
  chart_mem_atlas _ := rfl

private instance instManifoldUnivC : IsManifold 𝓘(ℂ, ℂ) ⊤ UnivC.{u} where
  compatible := by
    intro e e' he he'
    rw [Set.mem_singleton_iff.mp he, Set.mem_singleton_iff.mp he']
    have hEq : univHomeo.{u}.toOpenPartialHomeomorph.symm.trans
        univHomeo.{u}.toOpenPartialHomeomorph = OpenPartialHomeomorph.refl ℂ := by
      ext z
      · rfl
      · rfl
      · simp
    rw [hEq]
    exact StructureGroupoid.id_mem (contDiffGroupoid ⊤ 𝓘(ℂ, ℂ))

private def IsGaussInt (w : ℂ) : Prop :=
  ∃ a b : ℤ, w = (a : ℂ) + (b : ℂ) * I

private lemma isGaussInt_zero : IsGaussInt 0 :=
  ⟨0, 0, by simp⟩

private lemma isGaussInt_neg {w : ℂ} (hw : IsGaussInt w) : IsGaussInt (-w) := by
  rcases hw with ⟨a, b, rfl⟩
  exact ⟨-a, -b, by push_cast; ring⟩

private lemma isGaussInt_add {w₁ w₂ : ℂ} (h₁ : IsGaussInt w₁) (h₂ : IsGaussInt w₂) :
    IsGaussInt (w₁ + w₂) := by
  rcases h₁ with ⟨a₁, b₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, rfl⟩
  exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩

private lemma isGaussInt_sub {w₁ w₂ : ℂ} (h₁ : IsGaussInt w₁) (h₂ : IsGaussInt w₂) :
    IsGaussInt (w₁ - w₂) := by
  simpa [sub_eq_add_neg] using isGaussInt_add h₁ (isGaussInt_neg h₂)

private lemma gaussInt_coords_unique {a₁ b₁ a₂ b₂ : ℤ}
    (h : (a₁ : ℂ) + (b₁ : ℂ) * I = (a₂ : ℂ) + (b₂ : ℂ) * I) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hre : (a₁ : ℝ) = (a₂ : ℝ) := by simpa using congrArg Complex.re h
  have him : (b₁ : ℝ) = (b₂ : ℝ) := by simpa using congrArg Complex.im h
  exact ⟨Int.cast_injective hre, Int.cast_injective him⟩

private lemma gaussInt_eq_zero_of_norm_lt_one {w : ℂ} (hw : IsGaussInt w) (hn : ‖w‖ < 1) :
    w = 0 := by
  rcases hw with ⟨a, b, rfl⟩
  have hsq : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 < 1 := by
    have h1 : Complex.normSq ((a : ℂ) + (b : ℂ) * I) = ‖(a : ℂ) + (b : ℂ) * I‖ ^ 2 :=
      Complex.normSq_eq_norm_sq _
    have h2 : Complex.normSq ((a : ℂ) + (b : ℂ) * I) = (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
      rw [Complex.normSq_apply]
      simp [sq]
    have h3 : ‖(a : ℂ) + (b : ℂ) * I‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg ((a : ℂ) + (b : ℂ) * I)]
    linarith
  have ha : a = 0 := by
    by_contra ha0
    have h1 : (1 : ℤ) ≤ a ^ 2 := by
      have habs : (1 : ℤ) ≤ |a| := Int.one_le_abs ha0
      nlinarith [sq_abs a]
    have h1r : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast h1
    nlinarith [sq_nonneg (b : ℝ)]
  have hb : b = 0 := by
    by_contra hb0
    have h1 : (1 : ℤ) ≤ b ^ 2 := by
      have habs : (1 : ℤ) ≤ |b| := Int.one_le_abs hb0
      nlinarith [sq_abs b]
    have h1r : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast h1
    nlinarith [sq_nonneg (a : ℝ)]
  simp [ha, hb]

private lemma exists_pos_norm_lower_bound_of_not_gaussInt {u : ℂ} (hu : ¬ IsGaussInt u) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, IsGaussInt w → δ ≤ ‖u - w‖ := by
  let a₀ : ℤ := ⌊u.re⌋
  let b₀ : ℤ := ⌊u.im⌋
  let S : Finset (ℤ × ℤ) := Finset.Icc (a₀ - 1) (a₀ + 2) ×ˢ Finset.Icc (b₀ - 1) (b₀ + 2)
  have hS_ne : S.Nonempty := by
    refine ⟨(a₀, b₀), Finset.mem_product.mpr ⟨?_, ?_⟩⟩ <;> simp [Finset.mem_Icc]
  let f : ℤ × ℤ → ℝ := fun p => ‖u - ((p.1 : ℂ) + (p.2 : ℂ) * I)‖
  have hf_pos : ∀ p ∈ S, 0 < f p := by
    intro p _
    refine norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    intro heq
    exact hu ⟨p.1, p.2, heq⟩
  obtain ⟨p₀, hp₀, hpmin⟩ := S.exists_min_image f hS_ne
  refine ⟨min (1 : ℝ) (f p₀), lt_min one_pos (hf_pos p₀ hp₀), ?_⟩
  rintro w ⟨a, b, rfl⟩
  by_cases hmem : (a, b) ∈ S
  · exact le_trans (min_le_right _ _) (hpmin (a, b) hmem)
  · refine le_trans (min_le_left _ _) ?_
    simp only [S, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hmem
    have hre_lb : (a₀ : ℝ) ≤ u.re := Int.floor_le u.re
    have hre_ub : u.re < (a₀ : ℝ) + 1 := Int.lt_floor_add_one u.re
    have him_lb : (b₀ : ℝ) ≤ u.im := Int.floor_le u.im
    have him_ub : u.im < (b₀ : ℝ) + 1 := Int.lt_floor_add_one u.im
    rcases hmem with ha | hb
    · have h1 : (1 : ℝ) ≤ |u.re - (a : ℝ)| := by
        rcases ha with ha1 | ha2
        · have hle : (a : ℝ) ≤ (a₀ : ℝ) - 2 := by
            have : a ≤ a₀ - 2 := by omega
            exact_mod_cast this
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hge : (a₀ : ℝ) + 3 ≤ (a : ℝ) := by
            have : a₀ + 3 ≤ a := by omega
            exact_mod_cast this
          rw [abs_of_nonpos (by linarith)]; linarith
      exact le_trans h1 (by simpa using Complex.abs_re_le_norm (u - ((a : ℂ) + (b : ℂ) * I)))
    · have h1 : (1 : ℝ) ≤ |u.im - (b : ℝ)| := by
        rcases hb with hb1 | hb2
        · have hle : (b : ℝ) ≤ (b₀ : ℝ) - 2 := by
            have : b ≤ b₀ - 2 := by omega
            exact_mod_cast this
          rw [abs_of_nonneg (by linarith)]; linarith
        · have hge : (b₀ : ℝ) + 3 ≤ (b : ℝ) := by
            have : b₀ + 3 ≤ b := by omega
            exact_mod_cast this
          rw [abs_of_nonpos (by linarith)]; linarith
      exact le_trans h1 (by simpa using Complex.abs_im_le_norm (u - ((a : ℂ) + (b : ℂ) * I)))

/-! ## Section 2. The compact elliptic curve `EllCurve = ℂ / (ℤ + i ℤ)` and its universal cover -/

private def ellSetoid : Setoid UnivC.{u} where
  r z₁ z₂ := IsGaussInt (z₂.down - z₁.down)
  iseqv :=
    { refl := fun _ => by simpa using isGaussInt_zero
      symm := fun h => by simpa [neg_sub] using isGaussInt_neg h
      trans := fun {z₁ z₂ z₃} h₁ h₂ => by
        have : z₃.down - z₁.down = (z₃.down - z₂.down) + (z₂.down - z₁.down) := by ring
        rw [this]; exact isGaussInt_add h₂ h₁ }

private def EllCurve : Type u := Quotient ellSetoid.{u}

private noncomputable instance instTopEllCurve : TopologicalSpace EllCurve.{u} :=
  instTopologicalSpaceQuotient

private def ellProj : UnivC.{u} → EllCurve.{u} :=
  Quotient.mk ellSetoid.{u}

private def ellMk (z : ℂ) : EllCurve.{u} :=
  ellProj.{u} (ULift.up z)

private lemma continuous_ellProj : Continuous ellProj.{u} :=
  continuous_quot_mk

private lemma continuous_ellMk : Continuous ellMk.{u} :=
  continuous_ellProj.comp univHomeo.symm.continuous

private lemma ellMk_eq_iff {z₁ z₂ : ℂ} :
    ellMk.{u} z₁ = ellMk.{u} z₂ ↔ IsGaussInt (z₂ - z₁) :=
  Quotient.eq

private lemma ellMk_add_gaussInt (z : ℂ) {w : ℂ} (hw : IsGaussInt w) :
    ellMk.{u} (z + w) = ellMk.{u} z :=
  ellMk_eq_iff.mpr (by simpa using isGaussInt_neg hw)

private lemma isOpenMap_ellProj : IsOpenMap ellProj.{u} := by
  intro U hU
  change IsOpen (ellProj.{u} ⁻¹' (ellProj.{u} '' U))
  have hpre : ellProj.{u} ⁻¹' (ellProj.{u} '' U) =
      ⋃ g : { w : ℂ // IsGaussInt w },
        (fun z : UnivC.{u} => ULift.up (z.down + g.1)) ⁻¹' U := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨z', hz', heq⟩
      have hgi : IsGaussInt (z'.down - z.down) := Quotient.exact heq.symm
      refine ⟨⟨z'.down - z.down, hgi⟩, ?_⟩
      have : ULift.up.{u} (z.down + (z'.down - z.down)) = z' := by
        cases z'; congr 1; ring
      change ULift.up.{u} (z.down + (z'.down - z.down)) ∈ U
      rwa [this]
    · rintro ⟨⟨w, hw⟩, hzw⟩
      refine ⟨ULift.up (z.down + w), hzw, Quotient.sound ?_⟩
      change IsGaussInt (z.down - (z.down + w))
      simpa using isGaussInt_neg hw
  rw [hpre]
  refine isOpen_iUnion (fun g => hU.preimage ?_)
  exact univHomeo.symm.continuous.comp (univHomeo.continuous.add continuous_const)

private lemma isOpenMap_ellMk : IsOpenMap ellMk.{u} :=
  isOpenMap_ellProj.comp univHomeo.symm.isOpenMap

private lemma injOn_ellMk_ball (z₀ : ℂ) {r : ℝ} (hr : r ≤ 1 / 2) :
    Set.InjOn ellMk.{u} (Metric.ball z₀ r) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hgi : IsGaussInt (z₂ - z₁) := ellMk_eq_iff.mp heq
  have hlt : ‖z₂ - z₁‖ < 1 := by
    have h1 : ‖z₁ - z₀‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz₁
    have h2 : ‖z₂ - z₀‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz₂
    have h3 : ‖z₂ - z₁‖ ≤ ‖z₂ - z₀‖ + ‖z₁ - z₀‖ := by
      simpa [norm_sub_rev] using norm_sub_le (z₂ - z₀) (z₁ - z₀)
    linarith
  exact (eq_of_sub_eq_zero (gaussInt_eq_zero_of_norm_lt_one hgi hlt)).symm

private instance instCompactEllCurve : CompactSpace EllCurve.{u} := by
  refine ⟨?_⟩
  let F : Set ℂ :=
    (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Set.Icc 0 1 ×ˢ Set.Icc 0 1)
  have hFc : IsCompact (ellMk.{u} '' F) :=
    ((isCompact_Icc.prod isCompact_Icc).image
      ((continuous_ofReal.comp continuous_fst).add
        ((continuous_ofReal.comp continuous_snd).mul continuous_const))).image continuous_ellMk
  have hEq : ellMk.{u} '' F = Set.univ := by
    ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    obtain ⟨⟨z⟩, rfl⟩ := Quotient.exists_rep x
    let a : ℤ := ⌊z.re⌋
    let b : ℤ := ⌊z.im⌋
    let w : ℂ := ((z.re - (a : ℝ) : ℝ) : ℂ) + ((z.im - (b : ℝ) : ℝ) : ℂ) * I
    refine ⟨w, ⟨(z.re - (a : ℝ), z.im - (b : ℝ)),
      ⟨⟨sub_nonneg.mpr (Int.floor_le z.re), by linarith [Int.lt_floor_add_one z.re]⟩,
       ⟨sub_nonneg.mpr (Int.floor_le z.im), by linarith [Int.lt_floor_add_one z.im]⟩⟩, rfl⟩, ?_⟩
    exact ellMk_eq_iff.mpr ⟨a, b, by apply Complex.ext <;> simp [w]⟩
  rwa [hEq] at hFc

private instance instConnectedEllCurve : ConnectedSpace EllCurve.{u} :=
  Function.Surjective.connectedSpace Quotient.mk_surjective continuous_ellProj

private instance instT2EllCurve : T2Space EllCurve.{u} := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨⟨z₁⟩, rfl⟩ := Quotient.exists_rep x
  obtain ⟨⟨z₂⟩, rfl⟩ := Quotient.exists_rep y
  have hng : ¬ IsGaussInt (z₂ - z₁) := fun h => hxy (ellMk_eq_iff.mpr h)
  obtain ⟨δ, hδ, hlb⟩ := exists_pos_norm_lower_bound_of_not_gaussInt hng
  let r : ℝ := min (1 / 4) (δ / 3)
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  refine ⟨ellMk.{u} '' Metric.ball z₁ r, ellMk.{u} '' Metric.ball z₂ r,
    isOpenMap_ellMk _ Metric.isOpen_ball, isOpenMap_ellMk _ Metric.isOpen_ball,
    ⟨z₁, Metric.mem_ball_self hr, rfl⟩, ⟨z₂, Metric.mem_ball_self hr, rfl⟩, ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
  have hgi : IsGaussInt (w₁ - w₂) := ellMk_eq_iff.mp heq
  have h1 : ‖w₁ - z₁‖ < δ / 3 := by
    have hw₁' : ‖w₁ - z₁‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw₁
    exact lt_of_lt_of_le hw₁' (min_le_right _ _)
  have h2 : ‖w₂ - z₂‖ < δ / 3 := by
    have hw₂' : ‖w₂ - z₂‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw₂
    exact lt_of_lt_of_le hw₂' (min_le_right _ _)
  have h3 : δ ≤ ‖(z₂ - z₁) - (w₂ - w₁)‖ :=
    hlb (w₂ - w₁) (by simpa [neg_sub] using isGaussInt_neg hgi)
  have h4 : ‖(z₂ - z₁) - (w₂ - w₁)‖ ≤ ‖w₁ - z₁‖ + ‖w₂ - z₂‖ := by
    have : (z₂ - z₁) - (w₂ - w₁) = (w₁ - z₁) - (w₂ - z₂) := by ring
    rw [this]; exact norm_sub_le _ _
  linarith

private noncomputable def chartRadius : ℝ := 1 / 4

private noncomputable def ellLocalInv (z₀ : ℂ) (x : EllCurve.{u}) : ℂ :=
  open Classical in
  if hx : x ∈ ellMk.{u} '' Metric.ball z₀ chartRadius then Classical.choose hx else z₀

private lemma ellLocalInv_mem {z₀ : ℂ} {x : EllCurve.{u}}
    (hx : x ∈ ellMk.{u} '' Metric.ball z₀ chartRadius) :
    ellLocalInv.{u} z₀ x ∈ Metric.ball z₀ chartRadius ∧ ellMk.{u} (ellLocalInv.{u} z₀ x) = x := by
  classical
  simp only [ellLocalInv, dif_pos hx]
  exact Classical.choose_spec hx

private lemma ellLocalInv_ellMk {z₀ w : ℂ} (hw : w ∈ Metric.ball z₀ chartRadius) :
    ellLocalInv.{u} z₀ (ellMk.{u} w) = w := by
  have hx : ellMk.{u} w ∈ ellMk.{u} '' Metric.ball z₀ chartRadius := ⟨w, hw, rfl⟩
  have hspec := ellLocalInv_mem hx
  exact injOn_ellMk_ball z₀ (by norm_num [chartRadius]) hspec.1 hw hspec.2

private noncomputable def ellChart (z₀ : ℂ) : OpenPartialHomeomorph EllCurve.{u} ℂ where
  toFun := ellLocalInv.{u} z₀
  invFun := ellMk.{u}
  source := ellMk.{u} '' Metric.ball z₀ chartRadius
  target := Metric.ball z₀ chartRadius
  map_source' _ hx := (ellLocalInv_mem hx).1
  map_target' w hw := ⟨w, hw, rfl⟩
  left_inv' _ hx := (ellLocalInv_mem hx).2
  right_inv' _ hw := ellLocalInv_ellMk hw
  open_source := isOpenMap_ellMk _ Metric.isOpen_ball
  open_target := Metric.isOpen_ball
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpenMap_ellMk _ Metric.isOpen_ball)]
    intro U hU
    have hEq : ellMk.{u} '' Metric.ball z₀ chartRadius ∩ ellLocalInv.{u} z₀ ⁻¹' U =
        ellMk.{u} '' (Metric.ball z₀ chartRadius ∩ U) := by
      ext x
      constructor
      · rintro ⟨hx, hU'⟩
        exact ⟨ellLocalInv.{u} z₀ x, ⟨(ellLocalInv_mem hx).1, hU'⟩, (ellLocalInv_mem hx).2⟩
      · rintro ⟨w, ⟨hw, hwU⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, by simpa [ellLocalInv_ellMk hw] using hwU⟩
    rw [hEq]
    exact isOpenMap_ellMk _ (Metric.isOpen_ball.inter hU)
  continuousOn_invFun := continuous_ellMk.continuousOn

private noncomputable instance instChartedEllCurve : ChartedSpace ℂ EllCurve.{u} where
  atlas := Set.range ellChart.{u}
  chartAt x := ellChart.{u} (Quotient.out x).down
  mem_chart_source x := by
    refine ⟨(Quotient.out x).down, ?_, Quotient.out_eq x⟩
    exact Metric.mem_ball_self (by norm_num [chartRadius])
  chart_mem_atlas x := ⟨(Quotient.out x).down, rfl⟩

private lemma chart_transition_contDiffOn (z₁ z₂ : ℂ) :
    ContDiffOn ℂ ⊤ ((ellChart.{u} z₁).symm ≫ₕ ellChart.{u} z₂)
      ((ellChart.{u} z₁).symm ≫ₕ ellChart.{u} z₂).source := by
  intro w hw
  rcases hw with ⟨hw₁, hw₂⟩
  change w ∈ Metric.ball z₁ chartRadius at hw₁
  change ellMk.{u} w ∈ ellMk.{u} '' Metric.ball z₂ chartRadius at hw₂
  let w' : ℂ := ellLocalInv.{u} z₂ (ellMk.{u} w)
  have hw'_mem : w' ∈ Metric.ball z₂ chartRadius := (ellLocalInv_mem hw₂).1
  have hw'_eq : ellMk.{u} w' = ellMk.{u} w := (ellLocalInv_mem hw₂).2
  have hgi : IsGaussInt (w' - w) := ellMk_eq_iff.mp hw'_eq.symm
  obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w hw₁
  obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w' hw'_mem
  have hev : (fun u : ℂ => ellLocalInv.{u} z₂ (ellMk.{u} u)) =ᶠ[nhds w]
      (fun u : ℂ => u + (w' - w)) := by
    filter_upwards [Metric.ball_mem_nhds w (lt_min hε₁ hε₂)] with u hu
    have hu₂ : u + (w' - w) ∈ Metric.ball z₂ chartRadius := by
      apply hb₂
      rw [Metric.mem_ball, Complex.dist_eq]
      have : (u + (w' - w)) - w' = u - w := by ring
      rw [this]
      exact lt_of_lt_of_le (by simpa [Complex.dist_eq] using Metric.mem_ball.mp hu)
        (min_le_right _ _)
    have hmk : ellMk.{u} (u + (w' - w)) = ellMk.{u} u := ellMk_add_gaussInt u hgi
    rw [← hmk]
    exact ellLocalInv_ellMk hu₂
  have hcd : ContDiffAt ℂ ⊤ (fun u : ℂ => u + (w' - w)) w :=
    contDiffAt_id.add contDiffAt_const
  exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

private instance instManifoldEllCurve : IsManifold 𝓘(ℂ, ℂ) ⊤ EllCurve.{u} where
  compatible := by
    rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩
    refine mem_groupoid_of_pregroupoid.mpr ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid] using chart_transition_contDiffOn.{u} z₁ z₂
    · simpa [contDiffPregroupoid] using chart_transition_contDiffOn.{u} z₂ z₁

private lemma mdifferentiable_ellProj : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ellProj.{u} := by
  intro z
  refine ⟨continuous_ellProj.continuousAt.continuousWithinAt, ?_⟩
  let z₀ : ℂ := (Quotient.out (ellProj.{u} z)).down
  have hmem : ellMk.{u} z.down ∈ (ellChart.{u} z₀).source :=
    mem_chart_source ℂ (ellProj.{u} z)
  let w' : ℂ := ellLocalInv.{u} z₀ (ellMk.{u} z.down)
  have hw'_mem : w' ∈ Metric.ball z₀ chartRadius := (ellLocalInv_mem hmem).1
  have hgi : IsGaussInt (w' - z.down) := ellMk_eq_iff.mp (ellLocalInv_mem hmem).2.symm
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball w' hw'_mem
  have hev : (fun u : ℂ => ellLocalInv.{u} z₀ (ellMk.{u} u)) =ᶠ[nhds z.down]
      (fun u : ℂ => u + (w' - z.down)) := by
    filter_upwards [Metric.ball_mem_nhds z.down hε] with u hu
    have hu' : u + (w' - z.down) ∈ Metric.ball z₀ chartRadius := by
      apply hb
      rw [Metric.mem_ball, Complex.dist_eq]
      have : (u + (w' - z.down)) - w' = u - z.down := by ring
      rw [this]
      simpa [Complex.dist_eq] using Metric.mem_ball.mp hu
    rw [← ellMk_add_gaussInt u hgi]
    exact ellLocalInv_ellMk hu'
  have hd : DifferentiableAt ℂ (fun u : ℂ => u + (w' - z.down)) z.down :=
    differentiableAt_id.add (differentiableAt_const _)
  exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

private instance instDiscreteGaussInt : DiscreteTopology { w : ℂ // IsGaussInt w } := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro ⟨w₀, hw₀⟩
  rw [isOpen_induced_iff]
  refine ⟨Metric.ball w₀ 1, Metric.isOpen_ball, ?_⟩
  ext ⟨w, hw⟩
  simp only [Set.mem_preimage, Metric.mem_ball, Complex.dist_eq, Set.mem_singleton_iff,
    Subtype.mk.injEq]
  constructor
  · intro hlt
    exact eq_of_sub_eq_zero (gaussInt_eq_zero_of_norm_lt_one (isGaussInt_sub hw hw₀) hlt)
  · rintro rfl; simp

private lemma isCoveringMap_ellProj : IsCoveringMap ellProj.{u} := by
  intro x
  let z₀ : ℂ := (Quotient.out x).down
  have hz₀x : ellMk.{u} z₀ = x := Quotient.out_eq x
  let V : Set EllCurve.{u} := ellMk.{u} '' Metric.ball z₀ chartRadius
  have hVopen : IsOpen V := isOpenMap_ellMk _ Metric.isOpen_ball
  have hxV : x ∈ V := ⟨z₀, Metric.mem_ball_self (by norm_num [chartRadius]), hz₀x⟩
  let F : Type u := ellProj.{u} ⁻¹' ({x} : Set EllCurve.{u})
  have hF_gi : ∀ q : F, IsGaussInt (q.1.down - z₀) := fun q =>
    ellMk_eq_iff.mp (hz₀x.trans q.2.symm)
  have hmkF : ∀ {w : ℂ}, IsGaussInt w →
      ellProj.{u} (ULift.up (z₀ + w)) ∈ ({x} : Set EllCurve.{u}) :=
    fun hw => (ellMk_add_gaussInt z₀ hw).trans hz₀x
  have hF_disc : DiscreteTopology F := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro q₀
    rw [isOpen_induced_iff]
    refine ⟨univHomeo.{u} ⁻¹' Metric.ball q₀.1.down 1,
      Metric.isOpen_ball.preimage univHomeo.continuous, ?_⟩
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hlt
      change dist q.1.down q₀.1.down < 1 at hlt
      rw [Complex.dist_eq] at hlt
      have hgi : IsGaussInt (q.1.down - q₀.1.down) := by
        have : q.1.down - q₀.1.down = (q.1.down - z₀) - (q₀.1.down - z₀) := by ring
        rw [this]; exact isGaussInt_sub (hF_gi q) (hF_gi q₀)
      exact Subtype.ext
        (ULift.ext _ _ (eq_of_sub_eq_zero (gaussInt_eq_zero_of_norm_lt_one hgi hlt)))
    · rintro rfl
      exact Metric.mem_ball_self one_pos
  have hdiff_gi : ∀ z : UnivC.{u}, ellProj.{u} z ∈ V →
      IsGaussInt (z.down - ellLocalInv.{u} z₀ (ellProj.{u} z)) :=
    fun z hz => ellMk_eq_iff.mp (ellLocalInv_mem hz).2
  have : DiscreteTopology F := hF_disc
  refine IsEvenlyCovered.of_trivialization (t :=
    { toFun := fun z =>
        open Classical in
        if hz : ellProj.{u} z ∈ V then
          (ellProj.{u} z,
            (⟨ULift.up (z₀ + (z.down - ellLocalInv.{u} z₀ (ellProj.{u} z))),
              hmkF (hdiff_gi z hz)⟩ : F))
        else
          (ellProj.{u} z, (⟨ULift.up (z₀ + 0), hmkF isGaussInt_zero⟩ : F))
      invFun := fun yq => ULift.up (ellLocalInv.{u} z₀ yq.1 + (yq.2.1.down - z₀))
      source := ellProj.{u} ⁻¹' V
      target := V ×ˢ Set.univ
      map_source' := fun z hz => by
        have hz' : ellProj.{u} z ∈ V := hz
        rw [dif_pos hz']
        exact ⟨hz', trivial⟩
      map_target' := fun yq hyq => by
        change ellMk.{u} (ellLocalInv.{u} z₀ yq.1 + (yq.2.1.down - z₀)) ∈ V
        rw [ellMk_add_gaussInt _ (hF_gi yq.2), (ellLocalInv_mem hyq.1).2]
        exact hyq.1
      left_inv' := fun z hz => by
        have hz' : ellProj.{u} z ∈ V := hz
        rw [dif_pos hz']
        exact ULift.ext _ _ (by dsimp; ring)
      right_inv' := fun yq hyq => by
        have hmk : ellMk.{u} (ellLocalInv.{u} z₀ yq.1 + (yq.2.1.down - z₀)) = yq.1 := by
          rw [ellMk_add_gaussInt _ (hF_gi yq.2), (ellLocalInv_mem hyq.1).2]
        have hz : ellProj.{u}
            (ULift.up (ellLocalInv.{u} z₀ yq.1 + (yq.2.1.down - z₀))) ∈ V := by
          change ellMk.{u} _ ∈ V; rw [hmk]; exact hyq.1
        dsimp only
        rw [dif_pos hz]
        rcases yq with ⟨y, q⟩
        refine Prod.ext hmk (Subtype.ext (ULift.ext _ _ ?_))
        change z₀ + ((ellLocalInv.{u} z₀ y + (q.1.down - z₀)) -
          ellLocalInv.{u} z₀ (ellMk.{u} (ellLocalInv.{u} z₀ y + (q.1.down - z₀)))) = q.1.down
        rw [hmk]; ring
      open_source := hVopen.preimage continuous_ellProj
      open_target := hVopen.prod isOpen_univ
      continuousOn_toFun := by
        intro z hz
        have h1 : ContinuousWithinAt ellProj.{u} (ellProj.{u} ⁻¹' V) z :=
          continuous_ellProj.continuousAt.continuousWithinAt
        let w₀ : ℂ := z.down - ellLocalInv.{u} z₀ (ellProj.{u} z)
        let q₀ : F := ⟨ULift.up (z₀ + w₀), hmkF (hdiff_gi z hz)⟩
        have hsub : ContinuousWithinAt (fun u : UnivC.{u} =>
            u.down - ellLocalInv.{u} z₀ (ellProj.{u} u)) (ellProj.{u} ⁻¹' V) z :=
          univHomeo.continuous.continuousAt.continuousWithinAt.sub
            (((ellChart.{u} z₀).continuousOn _ hz).comp h1 (fun _ hu => hu))
        have hev : (fun u : UnivC.{u} =>
            open Classical in
            if hu : ellProj.{u} u ∈ V then
              (ellProj.{u} u,
                (⟨ULift.up (z₀ + (u.down - ellLocalInv.{u} z₀ (ellProj.{u} u))),
                  hmkF (hdiff_gi u hu)⟩ : F))
            else (ellProj.{u} u, (⟨ULift.up (z₀ + 0), hmkF isGaussInt_zero⟩ : F)))
            =ᶠ[nhdsWithin z (ellProj.{u} ⁻¹' V)]
            (fun u : UnivC.{u} => (ellProj.{u} u, q₀)) := by
          have hclose := hsub.eventually (Metric.ball_mem_nhds w₀ one_pos)
          filter_upwards [self_mem_nhdsWithin, hclose] with u hu hcl
          have hu' : ellProj.{u} u ∈ V := hu
          rw [dif_pos hu']
          refine Prod.ext rfl (Subtype.ext (ULift.ext _ _ ?_))
          change z₀ + (u.down - ellLocalInv.{u} z₀ (ellProj.{u} u)) = z₀ + w₀
          rw [add_right_inj]
          have hcl' : ‖(u.down - ellLocalInv.{u} z₀ (ellProj.{u} u)) - w₀‖ < 1 := by
            simpa [dist_eq_norm] using Metric.mem_ball.mp hcl
          exact eq_of_sub_eq_zero
            (gaussInt_eq_zero_of_norm_lt_one
              (isGaussInt_sub (hdiff_gi u hu) (hdiff_gi z hz)) hcl')
        exact (h1.prodMk continuousWithinAt_const).congr_of_eventuallyEq hev
          (dif_pos (show ellProj.{u} z ∈ V from hz))
      continuousOn_invFun := by
        intro yq hyq
        refine univHomeo.symm.continuous.continuousAt.comp_continuousWithinAt ?_
        have hc1 : ContinuousWithinAt (fun p : EllCurve.{u} × F => ellLocalInv.{u} z₀ p.1)
            (V ×ˢ Set.univ) yq :=
          ((ellChart.{u} z₀).continuousOn yq.1 hyq.1).comp continuousWithinAt_fst
            (fun _ hp => hp.1)
        have hc2 : ContinuousWithinAt (fun p : EllCurve.{u} × F => p.2.1.down - z₀)
            (V ×ˢ Set.univ) yq :=
          ((univHomeo.continuous.comp (continuous_subtype_val.comp continuous_snd)).sub
            continuous_const).continuousAt.continuousWithinAt
        exact hc1.add hc2
      baseSet := V
      open_baseSet := hVopen
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun z hz =>
        congrArg Prod.fst (dif_pos (show ellProj.{u} z ∈ V from hz)) }) hxV

private lemma localSection_mdifferentiableOn (z₀ : ℂ) {r : ℝ} (hr : r ≤ chartRadius) :
    MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun x : EllCurve.{u} => univHomeo.{u}.symm (ellLocalInv.{u} z₀ x))
      (ellMk.{u} '' Metric.ball z₀ r) := by
  have hsub : Metric.ball z₀ r ⊆ Metric.ball z₀ chartRadius := Metric.ball_subset_ball hr
  have hsubV : ellMk.{u} '' Metric.ball z₀ r ⊆ ellMk.{u} '' Metric.ball z₀ chartRadius :=
    Set.image_mono hsub
  intro x hx
  have hcont : ContinuousWithinAt (fun y : EllCurve.{u} => ULift.up.{u} (ellLocalInv.{u} z₀ y))
      (ellMk.{u} '' Metric.ball z₀ r) x :=
    univHomeo.symm.continuous.continuousAt.comp_continuousWithinAt
      (((ellChart.{u} z₀).continuousOn x (hsubV hx)).mono hsubV)
  refine ⟨hcont, ?_⟩
  let z₁ : ℂ := (Quotient.out x).down
  have hmem_tr : chartAt ℂ x x ∈ ((ellChart.{u} z₁).symm ≫ₕ ellChart.{u} z₀).source :=
    ⟨(chartAt ℂ x).map_source (mem_chart_source ℂ x), by
      change ellMk.{u} (ellLocalInv.{u} z₁ x) ∈ ellMk.{u} '' Metric.ball z₀ chartRadius
      rw [(ellLocalInv_mem (mem_chart_source ℂ x)).2]
      exact hsubV hx⟩
  have hcd := chart_transition_contDiffOn.{u} z₁ z₀ (chartAt ℂ x x) hmem_tr
  have hda : DifferentiableAt ℂ
      (fun w : ℂ => ellLocalInv.{u} z₀ (ellMk.{u} w)) (chartAt ℂ x x) :=
    (hcd.contDiffAt (((ellChart.{u} z₁).symm ≫ₕ ellChart.{u} z₀).open_source.mem_nhds
      hmem_tr)).differentiableAt (by simp)
  exact hda.differentiableWithinAt

private lemma isUniversalHolomorphicCover_ellProj :
    IsUniversalHolomorphicCover ellProj.{u} := by
  refine ⟨inferInstance, inferInstance, isCoveringMap_ellProj.{u}, Quotient.mk_surjective,
    mdifferentiable_ellProj.{u}, ?_⟩
  intro z
  let U : Set UnivC.{u} := univHomeo.{u} ⁻¹' Metric.ball z.down chartRadius
  have hUopen : IsOpen U := Metric.isOpen_ball.preimage univHomeo.continuous
  have hzU : z ∈ U := Metric.mem_ball_self (by norm_num [chartRadius])
  have himg : ellProj.{u} '' U = ellMk.{u} '' Metric.ball z.down chartRadius := by
    ext x
    simp only [U, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.down, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨ULift.up w, hw, rfl⟩
  refine ⟨U, hUopen, hzU, isOpenMap_ellProj U hUopen,
    fun x => ULift.up (ellLocalInv.{u} z.down x), ?_, ?_, ?_⟩
  · intro w hw
    exact ULift.ext _ _ (ellLocalInv_ellMk hw)
  · intro x hx
    rw [himg] at hx
    exact ⟨(ellLocalInv_mem hx).2, (ellLocalInv_mem hx).1⟩
  · rw [himg]
    exact localSection_mdifferentiableOn.{u} z.down le_rfl

/-! ## Section 3. Deck group classification and the symmetric non-descending 1-cocycle -/

private noncomputable def deckShift (g : DeckTransform ellProj.{u}) : ℂ :=
  (g.toHomeomorph (ULift.up 0)).down

private lemma isGaussInt_deckShift (g : DeckTransform ellProj.{u}) :
    IsGaussInt (deckShift g) := by
  have h := g.proj_comp (ULift.up 0)
  have h2 : IsGaussInt ((g.toHomeomorph (ULift.up 0)).down - 0) := Quotient.exact h.symm
  simpa [deckShift] using h2

private lemma deckTransform_apply (g : DeckTransform ellProj.{u}) (z : ℂ) :
    (g.toHomeomorph (ULift.up z)).down = z + deckShift g := by
  let φ : ℂ → ℂ := fun w => (g.toHomeomorph (ULift.up w)).down - w
  have hφ_cont : Continuous φ :=
    (univHomeo.continuous.comp (g.toHomeomorph.continuous.comp univHomeo.symm.continuous)).sub
      continuous_id
  have hφ_gi : ∀ w : ℂ, IsGaussInt (φ w) := fun w =>
    Quotient.exact (g.proj_comp (ULift.up w)).symm
  have hlc : IsLocallyConstant φ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro w
    filter_upwards [hφ_cont.continuousAt.eventually (Metric.ball_mem_nhds (φ w) one_pos)]
      with w' hw'
    have hw'' : ‖φ w' - φ w‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw'
    exact eq_of_sub_eq_zero
      (gaussInt_eq_zero_of_norm_lt_one (isGaussInt_sub (hφ_gi w') (hφ_gi w)) hw'')
  have heq : φ z = φ 0 := hlc.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial
  simp only [φ, sub_zero] at heq
  exact eq_add_of_sub_eq' heq

private noncomputable def deckReInt (g : DeckTransform ellProj.{u}) : ℤ :=
  (isGaussInt_deckShift g).choose

private lemma deckReInt_spec (g : DeckTransform ellProj.{u}) :
    ∃ b : ℤ, deckShift g = (deckReInt g : ℂ) + (b : ℂ) * I :=
  (isGaussInt_deckShift g).choose_spec

private lemma deckShift_mul (g h : DeckTransform ellProj.{u}) :
    deckShift (g * h) = deckShift g + deckShift h := by
  change (g.toHomeomorph (h.toHomeomorph (ULift.up 0))).down = deckShift g + deckShift h
  have hh : h.toHomeomorph (ULift.up 0) = ULift.up (deckShift h) := rfl
  rw [hh, deckTransform_apply, add_comm]

private lemma deckReInt_mul (g h : DeckTransform ellProj.{u}) :
    deckReInt (g * h) = deckReInt g + deckReInt h := by
  obtain ⟨bg, hbg⟩ := deckReInt_spec g
  obtain ⟨bh, hbh⟩ := deckReInt_spec h
  obtain ⟨bm, hbm⟩ := deckReInt_spec (g * h)
  have heq : (deckReInt (g * h) : ℂ) + (bm : ℂ) * I =
      ((deckReInt g + deckReInt h : ℤ) : ℂ) + ((bg + bh : ℤ) : ℂ) * I := by
    rw [← hbm, deckShift_mul, hbg, hbh]; push_cast; ring
  exact (gaussInt_coords_unique heq).1

private lemma deckTransform_eq_one_of_shift_zero {g : DeckTransform ellProj.{u}}
    (hs : deckShift g = 0) : g = 1 := by
  have hhom : g.toHomeomorph = (1 : DeckTransform ellProj.{u}).toHomeomorph := by
    ext z
    apply univHomeo.injective
    change (g.toHomeomorph (ULift.up z.down)).down = z.down
    rw [deckTransform_apply, hs, add_zero]
  cases g
  change DeckTransform.mk _ _ _ _ = DeckTransform.mk _ _ _ _
  congr

private noncomputable def mkShiftDeck (w : ℂ) (hw : IsGaussInt w) :
    DeckTransform ellProj.{u} where
  toHomeomorph :=
    { toFun := fun z => ULift.up (z.down + w)
      invFun := fun z => ULift.up (z.down - w)
      left_inv := fun z => ULift.ext _ _ (add_sub_cancel_right z.down w)
      right_inv := fun z => ULift.ext _ _ (sub_add_cancel z.down w)
      continuous_toFun :=
        univHomeo.symm.continuous.comp (univHomeo.continuous.add continuous_const)
      continuous_invFun :=
        univHomeo.symm.continuous.comp (univHomeo.continuous.sub continuous_const) }
  holo_toFun := fun _ =>
    ⟨(univHomeo.symm.continuous.comp
        (univHomeo.continuous.add continuous_const)).continuousAt.continuousWithinAt,
      (differentiableAt_id.add (differentiableAt_const w)).differentiableWithinAt⟩
  holo_invFun := fun _ =>
    ⟨(univHomeo.symm.continuous.comp
        (univHomeo.continuous.sub continuous_const)).continuousAt.continuousWithinAt,
      (differentiableAt_id.sub (differentiableAt_const w)).differentiableWithinAt⟩
  proj_comp := fun z => ellMk_add_gaussInt z.down hw

private noncomputable def deckOne : DeckTransform ellProj.{u} :=
  mkShiftDeck 1 ⟨1, 0, by simp⟩

private noncomputable def deckI : DeckTransform ellProj.{u} :=
  mkShiftDeck I ⟨0, 1, by simp⟩

private lemma deckReInt_one_elem : deckReInt (1 : DeckTransform ellProj.{u}) = 0 := by
  obtain ⟨b, hb⟩ := deckReInt_spec (1 : DeckTransform ellProj.{u})
  have h0 : deckShift (1 : DeckTransform ellProj.{u}) = 0 := rfl
  have hrhs : (0 : ℂ) = ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * I := by simp
  exact (gaussInt_coords_unique (hb.symm.trans (h0.trans hrhs))).1

private lemma deckReInt_deckOne : deckReInt deckOne.{u} = 1 := by
  obtain ⟨b, hb⟩ := deckReInt_spec deckOne.{u}
  have h1 : deckShift deckOne.{u} = 1 := zero_add 1
  have hrhs : (1 : ℂ) = ((1 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * I := by simp
  exact (gaussInt_coords_unique (hb.symm.trans (h1.trans hrhs))).1

private lemma deckReInt_deckI : deckReInt deckI.{u} = 0 := by
  obtain ⟨b, hb⟩ := deckReInt_spec deckI.{u}
  have h1 : deckShift deckI.{u} = I := zero_add I
  have hrhs : (I : ℂ) = ((0 : ℤ) : ℂ) + ((1 : ℤ) : ℂ) * I := by simp
  exact (gaussInt_coords_unique (hb.symm.trans (h1.trans hrhs))).1

private noncomputable def parityChar (g : DeckTransform ellProj.{u}) : ℂˣ :=
  open Classical in
  if Even (deckReInt g) then 1 else -1

private lemma parityChar_mul (g h : DeckTransform ellProj.{u}) :
    parityChar (g * h) = parityChar g * parityChar h := by
  classical
  simp only [parityChar, deckReInt_mul, Int.even_add]
  by_cases hg : Even (deckReInt g) <;> by_cases hh : Even (deckReInt h) <;> simp [hg, hh]

private lemma parityChar_one : parityChar (1 : DeckTransform ellProj.{u}) = 1 := by
  classical
  simp [parityChar, deckReInt_one_elem]

private lemma parityChar_deckOne : parityChar deckOne.{u} = -1 := by
  classical
  have hne : ¬ Even (1 : ℤ) := Int.not_even_one
  simp [parityChar, deckReInt_deckOne, hne]

private lemma parityChar_deckI : parityChar deckI.{u} = 1 := by
  classical
  simp [parityChar, deckReInt_deckI]

private noncomputable def badCocycle
    (γ : Fin 2 → DeckTransform ellProj.{u}) (_ : Fin 2 → UnivC.{u}) : ℂˣ :=
  parityChar (γ 0)

private lemma isHolomorphicGroupCocycle_badCocycle :
    IsHolomorphicGroupCocycle ellProj.{u} 2 badCocycle.{u} := by
  refine ⟨?_, ?_⟩
  · intro γ z _
    exact differentiableAt_const ((parityChar (γ 0) : ℂˣ) : ℂ)
  · intro γ δ z
    exact parityChar_mul (γ 0) (δ 0)

private lemma isSymmetricCocycle_badCocycle :
    IsSymmetricCocycle ellProj.{u} 2 badCocycle.{u} :=
  fun _ _ _ => rfl

/-! ## Section 4. Fiber coordinates on `L_e` and global holomorphic swap ratio -/

private abbrev BadBundle : Type u :=
  CocycleLineBundle ellProj.{u} 2 badCocycle.{u} isHolomorphicGroupCocycle_badCocycle.{u}

private noncomputable abbrev badMk (z : Fin 2 → UnivC.{u}) (w : ℂ) : BadBundle.{u} :=
  cocycleBundleMk ellProj.{u} 2 badCocycle.{u} isHolomorphicGroupCocycle_badCocycle.{u} z w

private noncomputable abbrev badProj (q : BadBundle.{u}) : Fin 2 → EllCurve.{u} :=
  cocycleBundleProj ellProj.{u} 2 badCocycle.{u} isHolomorphicGroupCocycle_badCocycle.{u} q

private lemma badMk_inj {z : Fin 2 → UnivC.{u}} {w₁ w₂ : ℂ}
    (h : badMk.{u} z w₁ = badMk.{u} z w₂) : w₁ = w₂ := by
  obtain ⟨γ, hγz, hγw⟩ := Quotient.exact h
  have hγ1 : γ = 1 := by
    ext i
    apply deckTransform_eq_one_of_shift_zero
    have hi : ((γ i).toHomeomorph (ULift.up (z i).down)).down = (z i).down :=
      congrArg ULift.down (congrFun hγz i)
    rw [deckTransform_apply] at hi
    exact add_left_cancel (hi.trans (add_zero _).symm)
  subst hγ1
  have he1 : badCocycle.{u} 1 z = 1 := parityChar_one
  simpa [he1] using hγw

private lemma exists_fiberCoord (q : BadBundle.{u}) (z : Fin 2 → UnivC.{u})
    (hz : (fun i => ellProj.{u} (z i)) = badProj.{u} q) :
    ∃ w : ℂ, badMk.{u} z w = q := by
  obtain ⟨⟨z₀, w₀⟩, rfl⟩ := Quotient.exists_rep q
  have hgi : ∀ i : Fin 2, IsGaussInt ((z i).down - (z₀ i).down) := fun i =>
    Quotient.exact (congrFun hz i).symm
  let γ : Fin 2 → DeckTransform ellProj.{u} :=
    fun i => mkShiftDeck ((z i).down - (z₀ i).down) (hgi i)
  have hrel : (cocycleSetoid ellProj.{u} 2 badCocycle.{u}
      isHolomorphicGroupCocycle_badCocycle.{u}).r
      (z₀, w₀) (z, ((badCocycle.{u} γ z₀ : ℂˣ) : ℂ) * w₀) :=
    ⟨γ, funext (fun i => ULift.ext _ _ (add_sub_cancel (z₀ i).down (z i).down)), rfl⟩
  exact ⟨((badCocycle.{u} γ z₀ : ℂˣ) : ℂ) * w₀, (Quotient.sound hrel).symm⟩

private noncomputable def fiberCoord (q : BadBundle.{u}) (z : Fin 2 → UnivC.{u}) : ℂ :=
  open Classical in
  if hz : (fun i => ellProj.{u} (z i)) = badProj.{u} q then
    (exists_fiberCoord q z hz).choose
  else 0

private lemma fiberCoord_eq_of_badMk {q : BadBundle.{u}} {z : Fin 2 → UnivC.{u}} {w : ℂ}
    (h : badMk.{u} z w = q) : fiberCoord.{u} q z = w := by
  classical
  have hz : (fun i => ellProj.{u} (z i)) = badProj.{u} q := by rw [← h]; rfl
  simp only [fiberCoord, dif_pos hz]
  exact badMk_inj ((exists_fiberCoord q z hz).choose_spec.trans h.symm)

private lemma fiberCoord_deckProdAct (q : BadBundle.{u}) (z : Fin 2 → UnivC.{u})
    (γ : Fin 2 → DeckTransform ellProj.{u})
    (hz : (fun i => ellProj.{u} (z i)) = badProj.{u} q) :
    fiberCoord.{u} q (deckProdAct γ z) =
      ((badCocycle.{u} γ z : ℂˣ) : ℂ) * fiberCoord.{u} q z := by
  classical
  have hmk : badMk.{u} z (fiberCoord.{u} q z) = q := by
    simp only [fiberCoord, dif_pos hz]
    exact (exists_fiberCoord q z hz).choose_spec
  have hrel : (cocycleSetoid ellProj.{u} 2 badCocycle.{u}
      isHolomorphicGroupCocycle_badCocycle.{u}).r
      (z, fiberCoord.{u} q z)
      (deckProdAct γ z, ((badCocycle.{u} γ z : ℂˣ) : ℂ) * fiberCoord.{u} q z) :=
    ⟨γ, rfl, rfl⟩
  exact fiberCoord_eq_of_badMk ((Quotient.sound hrel).symm.trans hmk)

private def swapFin2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private def liftVec (z : Fin 2 → ℂ) : Fin 2 → UnivC.{u} :=
  fun i => ULift.up (z i)

private def projVec (z : Fin 2 → ℂ) : Fin 2 → EllCurve.{u} :=
  fun i => ellMk.{u} (z i)

private lemma symQuotMap_swap (x : Fin 2 → EllCurve.{u}) :
    symQuotMap (x ∘ swapFin2) = symQuotMap x := by
  have hrel : (permSetoid EllCurve.{u} 2).r x (x ∘ swapFin2) := ⟨swapFin2, rfl⟩
  exact (Quotient.sound hrel).symm

private lemma localProductSection_holo (z₀ : Fin 2 → ℂ) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ chartRadius) :
    let W : Set (Fin 2 → EllCurve.{u}) :=
      { x | ∀ i : Fin 2, x i ∈ ellMk.{u} '' Metric.ball (z₀ i) r }
    let s : (Fin 2 → EllCurve.{u}) → (Fin 2 → UnivC.{u}) :=
      fun x i => ULift.up (ellLocalInv.{u} (z₀ i) (x i))
    IsOpen W ∧ projVec.{u} z₀ ∈ W ∧ IsHolomorphicLocalSection ellProj.{u} 2 W s := by
  have hsub : ∀ i : Fin 2, ellMk.{u} '' Metric.ball (z₀ i) r ⊆
      ellMk.{u} '' Metric.ball (z₀ i) chartRadius :=
    fun i => Set.image_mono (Metric.ball_subset_ball hr)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hEq : { x : Fin 2 → EllCurve.{u} |
        ∀ i : Fin 2, x i ∈ ellMk.{u} '' Metric.ball (z₀ i) r } =
        Set.pi Set.univ (fun i => ellMk.{u} '' Metric.ball (z₀ i) r) := by
      ext x; simp
    rw [hEq]
    exact isOpen_set_pi Set.finite_univ (fun i _ => isOpenMap_ellMk _ Metric.isOpen_ball)
  · intro i
    exact ⟨z₀ i, Metric.mem_ball_self hr0, rfl⟩
  · refine continuousOn_pi.mpr (fun i x hx => ?_)
    have hproj_i : ContinuousWithinAt (fun y : Fin 2 → EllCurve.{u} => y i)
        { y | ∀ j : Fin 2, y j ∈ ellMk.{u} '' Metric.ball (z₀ j) r } x :=
      (continuous_apply i).continuousAt.continuousWithinAt
    have hinv_i : ContinuousWithinAt (ellLocalInv.{u} (z₀ i))
        (ellMk.{u} '' Metric.ball (z₀ i) chartRadius) (x i) :=
      (ellChart.{u} (z₀ i)).continuousOn (x i) (hsub i (hx i))
    exact univHomeo.symm.continuous.continuousAt.comp_continuousWithinAt
      (ContinuousWithinAt.comp (g := ellLocalInv.{u} (z₀ i)) hinv_i hproj_i
        (fun y hy => hsub i (hy i)))
  · intro x hx
    ext i
    exact (ellLocalInv_mem (hsub i (hx i))).2
  · intro x hx i
    change DifferentiableAt ℂ
      (fun w : Fin 2 → ℂ => ellLocalInv.{u} (z₀ i) (ellMk.{u} (w i)))
      (fun j => chartAt ℂ (x j) (x j))
    let z₁ : ℂ := (Quotient.out (x i)).down
    have hmem_src : chartAt ℂ (x i) (x i) ∈
        ((ellChart.{u} z₁).symm ≫ₕ ellChart.{u} (z₀ i)).source :=
      ⟨(chartAt ℂ (x i)).map_source (mem_chart_source ℂ (x i)), by
        change ellMk.{u} (ellLocalInv.{u} z₁ (x i)) ∈
          ellMk.{u} '' Metric.ball (z₀ i) chartRadius
        rw [(ellLocalInv_mem (mem_chart_source ℂ (x i))).2]
        exact hsub i (hx i)⟩
    have hda1 : DifferentiableAt ℂ (fun u : ℂ => ellLocalInv.{u} (z₀ i) (ellMk.{u} u))
        (chartAt ℂ (x i) (x i)) :=
      ((chart_transition_contDiffOn.{u} z₁ (z₀ i) _ hmem_src).contDiffAt
        (((ellChart.{u} z₁).symm ≫ₕ ellChart.{u} (z₀ i)).open_source.mem_nhds
          hmem_src)).differentiableAt (by simp)
    have hpi : DifferentiableAt ℂ (fun w : Fin 2 → ℂ => w i)
        (fun j => chartAt ℂ (x j) (x j)) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).differentiableAt
    exact hda1.comp (fun j => chartAt ℂ (x j) (x j)) hpi

private lemma differentiableAt_comp_projVec {f : (Fin 2 → EllCurve.{u}) → ℂ} {z : Fin 2 → ℂ}
    (hf : IsHolomorphicAtN f (projVec.{u} z)) :
    DifferentiableAt ℂ (fun w : Fin 2 → ℂ => f (projVec.{u} w)) z := by
  let x : Fin 2 → EllCurve.{u} := projVec.{u} z
  let c : Fin 2 → ℂ := fun i => chartAt ℂ (x i) (x i)
  have hshift : ∀ i : Fin 2, IsGaussInt (c i - z i) := fun i =>
    ellMk_eq_iff.mp (ellLocalInv_mem (mem_chart_source ℂ (x i))).2.symm
  let g : (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun w i => w i + (c i - z i)
  have hg_diff : DifferentiableAt ℂ g z :=
    differentiableAt_pi.mpr (fun i =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).differentiableAt).add
        (differentiableAt_const (c i - z i)))
  have hgz : g z = c := by ext i; simp [g]
  have hcomp : DifferentiableAt ℂ
      (fun w : Fin 2 → ℂ => f (fun i => (chartAt ℂ (x i)).symm (g w i))) z := by
    let F : (Fin 2 → ℂ) → ℂ := fun w => f (fun i => (chartAt ℂ (x i)).symm (w i))
    have hf' : DifferentiableAt ℂ F (g z) := by rw [hgz]; exact hf
    exact DifferentiableAt.comp (g := F) z hf' hg_diff
  have heq : (fun w : Fin 2 → ℂ => f (fun i => (chartAt ℂ (x i)).symm (g w i))) =
      (fun w : Fin 2 → ℂ => f (projVec.{u} w)) := by
    ext w
    congr 1; ext i
    exact ellMk_add_gaussInt (w i) (hshift i)
  rwa [heq] at hcomp

private lemma not_descends_badCocycle :
    ¬ DescendsToSymmetricProduct 2 badCocycle.{u} isHolomorphicGroupCocycle_badCocycle.{u} := by
  rintro ⟨M, iso, hisoProj, hisoLoc⟩
  have htriv_unit : ∀ (t : SymLineBundleTriv M.proj) (y : SymmetricProduct EllCurve.{u} 2)
      (hy : y ∈ t.baseSet),
      ∃ v : M.TotalSpace, M.proj v = y ∧
        ∀ hy' : M.proj v ∈ t.baseSet, (t.toFun ⟨v, hy'⟩).2 = 1 := by
    intro t y hy
    let v : M.TotalSpace := (t.toFun.symm (⟨y, hy⟩, 1)).1
    have hv_mem : M.proj v ∈ t.baseSet := (t.toFun.symm (⟨y, hy⟩, 1)).2
    have htv : t.toFun ⟨v, hv_mem⟩ = (⟨y, hy⟩, 1) := t.toFun.apply_symm_apply (⟨y, hy⟩, 1)
    have hproj : M.proj v = y := by
      have hp := t.proj_toFun ⟨v, hv_mem⟩
      rw [htv] at hp
      exact hp.symm
    refine ⟨v, hproj, fun hy' => ?_⟩
    have : (⟨v, hy'⟩ : M.proj ⁻¹' t.baseSet) = ⟨v, hv_mem⟩ := rfl
    rw [this, htv]
  let evalAt : ∀ (x : Fin 2 → EllCurve.{u}) (z : Fin 2 → UnivC.{u}) (v : M.TotalSpace),
      M.proj v = symQuotMap x → ℂ :=
    fun x z v hv => fiberCoord.{u} (iso ⟨(x, v), hv⟩) z
  let pickRatio : (Fin 2 → ℂ) → ℂ := fun z =>
    let x := projVec.{u} z
    let y := symQuotMap x
    let t := (M.covers y).choose
    let hy : y ∈ t.baseSet := (M.covers y).choose_spec.2
    let v := (htriv_unit t y hy).choose
    let hv : M.proj v = y := (htriv_unit t y hy).choose_spec.1
    let hvSwap : M.proj v = symQuotMap (x ∘ swapFin2) := hv.trans (symQuotMap_swap x).symm
    evalAt x (liftVec.{u} z) v hv / evalAt (x ∘ swapFin2) (liftVec.{u} (z ∘ swapFin2)) v hvSwap
  have hcont_qproj : Continuous (fun z : Fin 2 → ℂ => symQuotMap (projVec.{u} z)) :=
    continuous_quot_mk.comp (continuous_pi (fun i => continuous_ellMk.comp (continuous_apply i)))
  have hlocal : ∀ z₀ : Fin 2 → ℂ, ∃ (ε : ℝ) (φ₁ φ₂ : (Fin 2 → EllCurve.{u}) → ℂˣ),
      0 < ε ∧ ε ≤ chartRadius ∧
      (∀ z : Fin 2 → ℂ, (∀ i : Fin 2, dist (z i) (z₀ i) < ε) →
        IsHolomorphicAtN (fun x => ((φ₁ x : ℂˣ) : ℂ)) (projVec.{u} z) ∧
        IsHolomorphicAtN (fun x => ((φ₂ x : ℂˣ) : ℂ)) (projVec.{u} (z ∘ swapFin2)) ∧
        pickRatio z = ((φ₁ (projVec.{u} z) : ℂˣ) : ℂ) /
          ((φ₂ (projVec.{u} (z ∘ swapFin2)) : ℂˣ) : ℂ)) := by
    intro z₀
    obtain ⟨t, ht, hy₀⟩ := M.covers (symQuotMap (projVec.{u} z₀))
    have hopen_pre : IsOpen ((fun z : Fin 2 → ℂ => symQuotMap (projVec.{u} z)) ⁻¹' t.baseSet) :=
      t.isOpen_baseSet.preimage hcont_qproj
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_pre z₀ hy₀
    let ε : ℝ := min chartRadius (δ / 2)
    have hε : 0 < ε := lt_min (by norm_num [chartRadius]) (by linarith)
    have hε_le : ε ≤ chartRadius := min_le_left _ _
    let W₁ : Set (Fin 2 → EllCurve.{u}) :=
      { x | ∀ i : Fin 2, x i ∈ ellMk.{u} '' Metric.ball (z₀ i) ε }
    let s₁ : (Fin 2 → EllCurve.{u}) → (Fin 2 → UnivC.{u}) :=
      fun x i => ULift.up (ellLocalInv.{u} (z₀ i) (x i))
    let W₂ : Set (Fin 2 → EllCurve.{u}) :=
      { x | ∀ i : Fin 2, x i ∈ ellMk.{u} '' Metric.ball (z₀ (swapFin2 i)) ε }
    let s₂ : (Fin 2 → EllCurve.{u}) → (Fin 2 → UnivC.{u}) :=
      fun x i => ULift.up (ellLocalInv.{u} (z₀ (swapFin2 i)) (x i))
    have hW₁_sub : W₁ ⊆ symQuotMap ⁻¹' t.baseSet := by
      intro x hx
      choose w hw hwx using hx
      have hxeq : x = projVec.{u} w := funext (fun i => (hwx i).symm)
      rw [hxeq]
      apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i
      exact lt_of_lt_of_le (Metric.mem_ball.mp (hw i)) (le_trans (min_le_right _ _) (by linarith))
    have hW₂_sub : W₂ ⊆ symQuotMap ⁻¹' t.baseSet := by
      intro x hx
      change symQuotMap x ∈ t.baseSet
      rw [← symQuotMap_swap x]
      apply hW₁_sub
      intro i
      have hi := hx (swapFin2 i)
      have hss : swapFin2 (swapFin2 i) = i := Equiv.swap_apply_self 0 1 i
      simpa [hss] using hi
    obtain ⟨hW₁_open, _, hs₁⟩ := localProductSection_holo.{u} z₀ hε hε_le
    obtain ⟨hW₂_open, _, hs₂⟩ := localProductSection_holo.{u} (z₀ ∘ swapFin2) hε hε_le
    obtain ⟨φ₁, hφ₁_holo, hφ₁_eq⟩ := hisoLoc t ht W₁ s₁ hW₁_open hW₁_sub hs₁
    obtain ⟨φ₂, hφ₂_holo, hφ₂_eq⟩ := hisoLoc t ht W₂ s₂ hW₂_open hW₂_sub hs₂
    refine ⟨ε, φ₁, φ₂, hε, hε_le, ?_⟩
    intro z hz
    have hx₁ : projVec.{u} z ∈ W₁ := fun i => ⟨z i, Metric.mem_ball.mpr (hz i), rfl⟩
    have hx₂ : projVec.{u} (z ∘ swapFin2) ∈ W₂ :=
      fun i => ⟨z (swapFin2 i), Metric.mem_ball.mpr (hz (swapFin2 i)), rfl⟩
    refine ⟨hφ₁_holo _ hx₁, hφ₂_holo _ hx₂, ?_⟩
    let x := projVec.{u} z
    let y := symQuotMap x
    let tz := (M.covers y).choose
    have htz : tz ∈ M.trivAtlas := (M.covers y).choose_spec.1
    have hyz : y ∈ tz.baseSet := (M.covers y).choose_spec.2
    let vz := (htriv_unit tz y hyz).choose
    have hvz : M.proj vz = y := (htriv_unit tz y hyz).choose_spec.1
    have hvzz : M.proj vz ∈ tz.baseSet := by rw [hvz]; exact hyz
    have hvz1 : (tz.toFun ⟨vz, hvzz⟩).2 = 1 :=
      (htriv_unit tz y hyz).choose_spec.2 hvzz
    have hyt : y ∈ t.baseSet := hW₁_sub hx₁
    have hvzt : M.proj vz ∈ t.baseSet := by rw [hvz]; exact hyt
    have hcoord : (t.toFun ⟨vz, hvzt⟩).2 = ((M.transition tz htz t ht y : ℂˣ) : ℂ) := by
      have htr := M.transition_spec tz htz t ht vz hvzz hvzt
      rw [hvz1, mul_one, hvz] at htr
      exact htr
    have hs₁_eq : s₁ x = liftVec.{u} z :=
      funext (fun i => congrArg ULift.up
        (ellLocalInv_ellMk (Metric.ball_subset_ball hε_le (Metric.mem_ball.mpr (hz i)))))
    have hs₂_eq : s₂ (x ∘ swapFin2) = liftVec.{u} (z ∘ swapFin2) :=
      funext (fun i => congrArg ULift.up
        (ellLocalInv_ellMk
          (Metric.ball_subset_ball hε_le (Metric.mem_ball.mpr (hz (swapFin2 i))))))
    have hnum : evalAt x (liftVec.{u} z) vz hvz =
        ((φ₁ x : ℂˣ) : ℂ) * ((M.transition tz htz t ht y : ℂˣ) : ℂ) := by
      have hiso1 := hφ₁_eq x hx₁ vz hvz hvzt
      rw [hs₁_eq, hcoord] at hiso1
      exact fiberCoord_eq_of_badMk hiso1.symm
    have hvzSwap : M.proj vz = symQuotMap (x ∘ swapFin2) := hvz.trans (symQuotMap_swap x).symm
    have hden : evalAt (x ∘ swapFin2) (liftVec.{u} (z ∘ swapFin2)) vz hvzSwap =
        ((φ₂ (x ∘ swapFin2) : ℂˣ) : ℂ) * ((M.transition tz htz t ht y : ℂˣ) : ℂ) := by
      have hiso2 := hφ₂_eq (x ∘ swapFin2) hx₂ vz hvzSwap hvzt
      rw [hs₂_eq, hcoord] at hiso2
      exact fiberCoord_eq_of_badMk hiso2.symm
    have hc_ne : ((M.transition tz htz t ht y : ℂˣ) : ℂ) ≠ 0 := Units.ne_zero _
    change evalAt x (liftVec.{u} z) vz hvz /
        evalAt (x ∘ swapFin2) (liftVec.{u} (z ∘ swapFin2)) vz hvzSwap = _
    rw [hnum, hden, mul_div_mul_right _ _ hc_ne]
    rfl
  have hr_ne : ∀ z : Fin 2 → ℂ, pickRatio z ≠ 0 := by
    intro z
    obtain ⟨ε, φ₁, φ₂, hε, _, hspec⟩ := hlocal z
    rw [(hspec z (fun _ => by simpa using hε)).2.2]
    exact div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hr_diff : Differentiable ℂ pickRatio := by
    intro z₀
    obtain ⟨ε, φ₁, φ₂, hε, _, hspec⟩ := hlocal z₀
    have h0 := hspec z₀ (fun _ => by simpa using hε)
    have hd1 : DifferentiableAt ℂ (fun z : Fin 2 → ℂ => ((φ₁ (projVec.{u} z) : ℂˣ) : ℂ)) z₀ :=
      differentiableAt_comp_projVec h0.1
    have hswap_diff : DifferentiableAt ℂ (fun z : Fin 2 → ℂ => z ∘ swapFin2) z₀ :=
      differentiableAt_pi.mpr (fun i =>
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) (swapFin2 i)).differentiableAt)
    have hd2_base : DifferentiableAt ℂ
        (fun w : Fin 2 → ℂ => ((φ₂ (projVec.{u} w) : ℂˣ) : ℂ)) (z₀ ∘ swapFin2) :=
      differentiableAt_comp_projVec h0.2.1
    have hd2 : DifferentiableAt ℂ
        (fun z : Fin 2 → ℂ => ((φ₂ (projVec.{u} (z ∘ swapFin2)) : ℂˣ) : ℂ)) z₀ :=
      DifferentiableAt.comp (g := fun w : Fin 2 → ℂ => ((φ₂ (projVec.{u} w) : ℂˣ) : ℂ))
        z₀ hd2_base hswap_diff
    let f₁ : (Fin 2 → ℂ) → ℂ := fun z => ((φ₁ (projVec.{u} z) : ℂˣ) : ℂ)
    let f₂ : (Fin 2 → ℂ) → ℂ := fun z => ((φ₂ (projVec.{u} (z ∘ swapFin2)) : ℂˣ) : ℂ)
    have hq_diff : DifferentiableAt ℂ (fun z => f₁ z / f₂ z) z₀ :=
      (DifferentiableAt.mul (𝕜 := ℂ) (E := Fin 2 → ℂ) (a := f₁) (b := fun z => (f₂ z)⁻¹) hd1
        (hd2.inv (Units.ne_zero _))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall (fun z => (div_eq_mul_inv (f₁ z) (f₂ z)).symm))
    have hev : pickRatio =ᶠ[nhds z₀] fun z => f₁ z / f₂ z := by
      filter_upwards [Metric.ball_mem_nhds z₀ hε] with z hz
      exact (hspec z (fun i => (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp hz) i)).2.2
    exact hq_diff.congr_of_eventuallyEq hev
  have hr_deck : ∀ (γ : Fin 2 → DeckTransform ellProj.{u}) (z : Fin 2 → ℂ),
      pickRatio (fun i => z i + deckShift (γ i)) =
        (((badCocycle.{u} γ (liftVec.{u} z) : ℂˣ) : ℂ) /
          ((badCocycle.{u} (γ ∘ swapFin2) (liftVec.{u} (z ∘ swapFin2)) : ℂˣ) : ℂ)) *
          pickRatio z := by
    intro γ z
    let z' : Fin 2 → ℂ := fun i => z i + deckShift (γ i)
    have hproj_eq : projVec.{u} z' = projVec.{u} z :=
      funext (fun i => ellMk_add_gaussInt (z i) (isGaussInt_deckShift (γ i)))
    have hlift1 : liftVec.{u} z' = deckProdAct γ (liftVec.{u} z) :=
      funext (fun i => ULift.ext _ _ (deckTransform_apply (γ i) (z i)).symm)
    have hlift2 : liftVec.{u} (z' ∘ swapFin2) =
        deckProdAct (γ ∘ swapFin2) (liftVec.{u} (z ∘ swapFin2)) :=
      funext (fun i =>
        ULift.ext _ _ (deckTransform_apply (γ (swapFin2 i)) (z (swapFin2 i))).symm)
    have hnum_eq : ∀ (v : M.TotalSpace) (hv : M.proj v = symQuotMap (projVec.{u} z)),
        evalAt (projVec.{u} z) (liftVec.{u} z') v hv =
          ((badCocycle.{u} γ (liftVec.{u} z) : ℂˣ) : ℂ) *
            evalAt (projVec.{u} z) (liftVec.{u} z) v hv := by
      intro v hv
      rw [hlift1]
      exact fiberCoord_deckProdAct (iso ⟨(projVec.{u} z, v), hv⟩) (liftVec.{u} z) γ
        (hisoProj ⟨(projVec.{u} z, v), hv⟩).symm
    have hden_eq : ∀ (v : M.TotalSpace)
        (hvS : M.proj v = symQuotMap (projVec.{u} z ∘ swapFin2)),
        evalAt (projVec.{u} z ∘ swapFin2) (liftVec.{u} (z' ∘ swapFin2)) v hvS =
          ((badCocycle.{u} (γ ∘ swapFin2) (liftVec.{u} (z ∘ swapFin2)) : ℂˣ) : ℂ) *
            evalAt (projVec.{u} z ∘ swapFin2) (liftVec.{u} (z ∘ swapFin2)) v hvS := by
      intro v hvS
      rw [hlift2]
      exact fiberCoord_deckProdAct (iso ⟨(projVec.{u} z ∘ swapFin2, v), hvS⟩)
        (liftVec.{u} (z ∘ swapFin2)) (γ ∘ swapFin2)
        (hisoProj ⟨(projVec.{u} z ∘ swapFin2, v), hvS⟩).symm
    let ratioAux : (Fin 2 → EllCurve.{u}) → (Fin 2 → ℂ) → ℂ := fun x u =>
      let y := symQuotMap x
      let t := (M.covers y).choose
      let hy : y ∈ t.baseSet := (M.covers y).choose_spec.2
      let v := (htriv_unit t y hy).choose
      let hv : M.proj v = y := (htriv_unit t y hy).choose_spec.1
      let hvSwap : M.proj v = symQuotMap (x ∘ swapFin2) := hv.trans (symQuotMap_swap x).symm
      evalAt x (liftVec.{u} u) v hv / evalAt (x ∘ swapFin2) (liftVec.{u} (u ∘ swapFin2)) v hvSwap
    change ratioAux (projVec.{u} z') z' = _
    rw [hproj_eq]
    dsimp only [ratioAux]
    rw [hnum_eq, hden_eq, mul_div_mul_comm]
  -- Slice h(w) = pickRatio (w, 0) and derive a Liouville contradiction.
  let sliceVec : ℂ → (Fin 2 → ℂ) := fun w i => if i = 0 then w else 0
  let h : ℂ → ℂ := fun w => pickRatio (sliceVec w)
  have hh_diff : Differentiable ℂ h := by
    refine hr_diff.comp (differentiable_pi.mpr (fun i => ?_))
    by_cases hi : i = 0
    · simp only [sliceVec, hi, ↓reduceIte]; exact differentiable_id
    · simp only [sliceVec, hi, ↓reduceIte]; exact differentiable_const (0 : ℂ)
  have hh_add_one : ∀ w : ℂ, h (w + 1) = -h w := by
    intro w
    let γ : Fin 2 → DeckTransform ellProj.{u} := fun i => if i = 0 then deckOne.{u} else 1
    have hs1 : deckShift deckOne.{u} = 1 := zero_add 1
    have hs0 : deckShift (1 : DeckTransform ellProj.{u}) = 0 := rfl
    have hvec : sliceVec (w + 1) = fun i => sliceVec w i + deckShift (γ i) := by
      ext i; fin_cases i <;> simp [sliceVec, γ, hs1, hs0]
    have he1 : badCocycle.{u} γ (liftVec.{u} (sliceVec w)) = -1 := parityChar_deckOne
    have he2 : badCocycle.{u} (γ ∘ swapFin2) (liftVec.{u} (sliceVec w ∘ swapFin2)) = 1 := by
      change parityChar (γ (swapFin2 0)) = 1
      have hs : swapFin2 0 = 1 := rfl
      rw [hs]
      exact parityChar_one
    change pickRatio (sliceVec (w + 1)) = -pickRatio (sliceVec w)
    rw [hvec, hr_deck γ (sliceVec w), he1, he2]
    simp
  have hh_add_two : ∀ w : ℂ, h (w + 2) = h w := by
    intro w
    have h2 : w + 2 = (w + 1) + 1 := by ring
    rw [h2, hh_add_one, hh_add_one, neg_neg]
  have hh_add_I : ∀ w : ℂ, h (w + I) = h w := by
    intro w
    let γ : Fin 2 → DeckTransform ellProj.{u} := fun i => if i = 0 then deckI.{u} else 1
    have hsI : deckShift deckI.{u} = I := zero_add I
    have hs0 : deckShift (1 : DeckTransform ellProj.{u}) = 0 := rfl
    have hvec : sliceVec (w + I) = fun i => sliceVec w i + deckShift (γ i) := by
      ext i; fin_cases i <;> simp [sliceVec, γ, hsI, hs0]
    have he1 : badCocycle.{u} γ (liftVec.{u} (sliceVec w)) = 1 := parityChar_deckI
    have he2 : badCocycle.{u} (γ ∘ swapFin2) (liftVec.{u} (sliceVec w ∘ swapFin2)) = 1 := by
      change parityChar (γ (swapFin2 0)) = 1
      have hs : swapFin2 0 = 1 := rfl
      rw [hs]
      exact parityChar_one
    change pickRatio (sliceVec (w + I)) = pickRatio (sliceVec w)
    rw [hvec, hr_deck γ (sliceVec w), he1, he2]
    simp
  have hh_two_int : ∀ (k : ℤ) (w : ℂ), h (w + 2 * (k : ℂ)) = h w := by
    intro k
    induction k using Int.induction_on with
    | zero => intro w; simp
    | succ m ih =>
      intro w
      have hEq : w + 2 * ((((m : ℤ) + 1 : ℤ) : ℂ)) = (w + 2 * ((m : ℤ) : ℂ)) + 2 := by
        push_cast; ring
      rw [hEq, hh_add_two, ih]
    | pred m ih =>
      intro w
      have hEq : w + 2 * (((-(m : ℤ) - 1 : ℤ) : ℂ)) = (w + 2 * ((-(m : ℤ) : ℤ) : ℂ)) - 2 := by
        push_cast; ring
      rw [hEq, ← hh_add_two (w + 2 * ((-(m : ℤ) : ℤ) : ℂ) - 2), sub_add_cancel, ih]
  have hh_I_int : ∀ (k : ℤ) (w : ℂ), h (w + (k : ℂ) * I) = h w := by
    intro k
    induction k using Int.induction_on with
    | zero => intro w; simp
    | succ m ih =>
      intro w
      have hEq : w + ((((m : ℤ) + 1 : ℤ) : ℂ)) * I = (w + ((m : ℤ) : ℂ) * I) + I := by
        push_cast; ring
      rw [hEq, hh_add_I, ih]
    | pred m ih =>
      intro w
      have hEq : w + (((-(m : ℤ) - 1 : ℤ) : ℂ)) * I = (w + ((-(m : ℤ) : ℤ) : ℂ) * I) - I := by
        push_cast; ring
      rw [hEq, ← hh_add_I (w + ((-(m : ℤ) : ℤ) : ℂ) * I - I), sub_add_cancel, ih]
  let K : Set ℂ :=
    (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) '' (Set.Icc 0 2 ×ˢ Set.Icc 0 1)
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image
      ((continuous_ofReal.comp continuous_fst).add
        ((continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hK_bdd : BddAbove (Set.image norm (h '' K)) :=
    ((hK_compact.image hh_diff.continuous).image continuous_norm).bddAbove
  obtain ⟨B, hB⟩ := hK_bdd
  have hh_range_bdd : Bornology.IsBounded (Set.range h) := by
    rw [Metric.isBounded_range_iff]
    refine ⟨2 * max B 0, fun w₁ w₂ => ?_⟩
    have hnorm : ∀ w : ℂ, ‖h w‖ ≤ max B 0 := by
      intro w
      let a : ℤ := ⌊w.re / 2⌋
      let b : ℤ := ⌊w.im⌋
      let w₀ : ℂ := ((w.re - 2 * (a : ℝ) : ℝ) : ℂ) + ((w.im - (b : ℝ) : ℝ) : ℂ) * I
      have hw_eq : w = (w₀ + 2 * (a : ℂ)) + (b : ℂ) * I := by
        apply Complex.ext <;> simp [w₀]
      have hw₀_mem : w₀ ∈ K := by
        refine ⟨(w.re - 2 * (a : ℝ), w.im - (b : ℝ)), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
        · linarith [Int.floor_le (w.re / 2)]
        · linarith [Int.lt_floor_add_one (w.re / 2)]
        · linarith [Int.floor_le w.im]
        · linarith [Int.lt_floor_add_one w.im]
      have hheq : h w = h w₀ := by rw [hw_eq, hh_I_int, hh_two_int]
      rw [hheq]
      exact le_trans (hB ⟨h w₀, ⟨w₀, hw₀_mem, rfl⟩, rfl⟩) (le_max_left _ _)
    calc dist (h w₁) (h w₂) = ‖h w₁ - h w₂‖ := dist_eq_norm _ _
      _ ≤ ‖h w₁‖ + ‖h w₂‖ := norm_sub_le _ _
      _ ≤ max B 0 + max B 0 := add_le_add (hnorm w₁) (hnorm w₂)
      _ = 2 * max B 0 := by ring
  have h10 : h 1 = h 0 := hh_diff.apply_eq_apply_of_bounded hh_range_bdd 1 0
  have h10_neg : h 1 = -h 0 := by simpa using hh_add_one 0
  have hh0 : h 0 = 0 := by
    have hsum : h 0 + h 0 = 0 := by
      calc h 0 + h 0 = h 1 + h 0 := by rw [h10]
        _ = -h 0 + h 0 := by rw [h10_neg]
        _ = 0 := neg_add_cancel (h 0)
    exact (mul_eq_zero.mp (by simpa [two_mul] using hsum)).resolve_left two_ne_zero
  exact hr_ne (sliceVec 0) hh0

end MO450455Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450455.main) := fun h =>
  MO450455Disproof.not_descends_badCocycle
    (h MO450455Disproof.EllCurve MO450455Disproof.UnivC
      MO450455Disproof.ellProj MO450455Disproof.isUniversalHolomorphicCover_ellProj
      2 (by norm_num) MO450455Disproof.badCocycle
      MO450455Disproof.isHolomorphicGroupCocycle_badCocycle
      MO450455Disproof.isSymmetricCocycle_badCocycle)
