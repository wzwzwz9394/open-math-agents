import OMAReductions.R_mo_179573_R1

/-!
# Changing the frames of a projectivized bundle

Credit: @PythonProgrammer77, Codex (GPT-6).
For MathOverflow 179573, Matthias Wendt.

Construct the product atlas from the given homogeneous coordinates.
A biholomorphic identification gives a direct deformation via actual disk charts.
A continuous matrix field with invertible values acts by a homeomorphism
on the projective bundle. This is continuous even for discontinuous choices
of homogeneous representatives. Local coordinates normalize the vectors.
Holomorphic transition matrices in the two atlases give a biholomorphic
change of charts by an explicit ratio formula. In particular two independent
global holomorphic sections at every point give the desired deformation.
-/

namespace ProjectiveDeformation
open OMA.S_mo_179573 Set
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}

lemma disk_chart : ∃ d : OpenPartialHomeomorph Disk ℂ,
    (∀ t, t ∈ d.source) ∧ ∀ t : Disk, d t = (t : ℂ) := by
  have : Nonempty Disk := ⟨⟨0,by simp⟩⟩
  have he : Topology.IsOpenEmbedding (Subtype.val : Disk → ℂ) :=
    (isOpen_lt continuous_norm continuous_const).isOpenEmbedding_subtypeVal
  exact ⟨he.toOpenPartialHomeomorph _, fun _ => mem_univ _, fun _ => rfl⟩

lemma product_family (A : Atlas X) (hA : ComplexStructure A)
    (d : OpenPartialHomeomorph Disk ℂ) (hd : ∀ t, t ∈ d.source)
    (he : ∀ t : Disk, d t = (t : ℂ)) :
    DiskFamily (fun p => d.prod (A p.2)) := by
  constructor
  · intro a
    exact ⟨⟨hd _,hA.1 _⟩,fun p _ => he _⟩
  intro a b p ha hb
  have hp := d.map_source (hd p.1)
  have ht := hA.2 a.2 b.2 p.2 ha.2 hb.2
  let z := (d p.1,A a.2 p.2)
  have hv := (differentiableAt_fst (𝕜 := ℂ) (p := z)).prodMk
    (ht.comp z differentiableAt_snd)
  apply hv.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    (d.open_target.mem_nhds hp)] with w hw
  change (d (d.symm w.1), A b.2 ((A a.2).symm w.2)) = (w.1,_)
  rw [d.right_inv hw]
  rfl

theorem direct_of_change {A A' : Atlas X} (hA : ComplexStructure A)
    (hA' : ComplexStructure A') (e : X ≃ₜ X)
    (h : ∀ i a x, x ∈ (A' i).source → e x ∈ (A a).source →
      DifferentiableAt ℂ (fun z => A a (e ((A' i).symm z))) (A' i x) ∧
      DifferentiableAt ℂ (fun z => A' i (e.symm ((A a).symm z))) (A a (e x))) :
    Direct A A' := by
  obtain ⟨d,hd,he⟩ := disk_chart
  let s : Disk := ⟨0,by simp⟩
  refine ⟨fun a => d.prod (A a.2),s,s,product_family A hA d hd he,
    ⟨hA,Homeomorph.refl X,?_⟩,⟨hA',e,?_⟩⟩
  · intro i a x hi ha
    exact ⟨hA.2 i a.2 x hi ha.2,hA.2 a.2 i x ha.2 hi⟩
  intro i a x hi ha
  exact h i a.2 x hi ha.2

lemma normalize {n : ℕ} (u : Space (n+1)) (i : Fin (n+1)) (hi : u i ≠ 0) :
    (i.insertNth (α := fun _ => ℂ) 1 (ratios u i)) = (u i)⁻¹ • u := by
  funext a
  induction a using Fin.succAboveCases i with
  | x => simp [hi]
  | p j => simp [ratios,div_eq_inv_mul]

lemma scale_ratios {n : ℕ} (u : Space (n+1)) (i : Fin (n+1)) {t : ℂ} (ht : t ≠ 0) :
    ratios (t • u) i = ratios u i := by
  funext j
  simp [ratios,mul_div_mul_left _ _ ht]

lemma insert_diff {n : ℕ} (i : Fin (n+1)) (z : Space n) :
    DifferentiableAt ℂ (fun w : Space n =>
      (i.insertNth (α := fun _ => ℂ) 1 w : Space (n+1))) z := by
  apply differentiableAt_pi.mpr
  intro j
  induction j using Fin.succAboveCases i with
  | x => simp only [Fin.insertNth_apply_same]; exact differentiableAt_const _
  | p j => simp only [Fin.insertNth_apply_succAbove]; exact differentiableAt_apply _ _

lemma ratios_diff {n : ℕ} (v : Space (n+1)) (i : Fin (n+1)) (hi : v i ≠ 0) :
    DifferentiableAt ℂ (fun w : Space (n+1) => ratios w i) v := by
  apply differentiableAt_pi.mpr
  intro j
  simp only [ratios,div_eq_mul_inv]
  exact (differentiableAt_apply (i.succAbove j) v).mul ((differentiableAt_apply i v).inv hi)

lemma projective_change {n : ℕ} {v : X → Space (n+1)}
    {i j : Fin (n+1)} {e f : OpenPartialHomeomorph X (Space n)}
    (he : ∀ x ∈ e.source, v x i ≠ 0 ∧ e x = ratios (v x) i)
    (hf : ∀ x ∈ f.source, v x j ≠ 0 ∧ f x = ratios (v x) j)
    (x : X) (h : x ∈ e.source) (h' : x ∈ f.source) :
    DifferentiableAt ℂ (fun z => f (e.symm z)) (e x) := by
  let u := fun z : Space n => i.insertNth (α := fun _ => ℂ) 1 z
  have eu (a) (ha : a ∈ e.source) : u (e a) = (v a i)⁻¹ • v a := by
    rw [(he a ha).2]
    exact normalize _ _ (he a ha).1
  have hn : u (e x) j ≠ 0 := by
    rw [eu _ h, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (he _ h).1) (hf _ h').1
  have hd := (ratios_diff _ j hn).comp (e x) (insert_diff i (e x))
  apply hd.congr_of_eventuallyEq
  have ht := e.map_source h
  have hc := e.continuousAt_symm ht
  filter_upwards [e.open_target.mem_nhds ht, hc.preimage_mem_nhds
    (f.open_source.mem_nhds (show e.symm (e x) ∈ f.source by rwa [e.left_inv h]))] with z hz hz'
  change f (e.symm z) = ratios (u z) j
  rw [(hf _ hz').2,show u z = _ from
    (congrArg u (e.right_inv hz).symm).trans (eu _ (e.map_target hz))]
  exact (scale_ratios _ j (inv_ne_zero (he _ (e.map_target hz)).1)).symm

lemma choose_coordinates {n : ℕ} {v : X → Space (n+1)} (hv : Projective v) :
    ∃ L : X → OpenPartialHomeomorph X (Space n),
      (∀ x, x ∈ (L x).source) ∧
      ∀ a, ∃ j, ∀ x ∈ (L a).source, v x j ≠ 0 ∧ L a x = ratios (v x) j := by
  have h (x : X) : ∃ i, v x i ≠ 0 := by
    by_contra! hf
    exact hv.1 x (funext hf)
  choose i hi using h
  choose L hL _ hL' using hv.2
  refine ⟨fun x => L (i x),fun x => ?_,fun a => ⟨i a,fun x hx => ⟨?_,hL' _ x hx⟩⟩⟩
  · rw [hL]
    exact hi x
  rwa [hL] at hx

theorem product (u : B → Space 4) (v : F → Space 2) (hv : Projective v)
    (U : B → OpenPartialHomeomorph B (Space 3))
    (hU : ∀ x, x ∈ (U x).source)
    (hu : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j) :
    ∃ A : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A := by
  obtain ⟨L,hL,hl⟩ := choose_coordinates hv
  let A : Atlas (B × F) := fun a => (U a.1).prod (L a.2)
  refine ⟨A,⟨fun a => ⟨hU _,hL _⟩,?_⟩,hu,?_⟩
  · intro a b p ha hb
    obtain ⟨i,hi⟩ := hu a.1
    obtain ⟨j,hj⟩ := hu b.1
    obtain ⟨s,hs⟩ := hl a.2
    obtain ⟨t,ht⟩ := hl b.2
    have h := projective_change hi hj p.1 ha.1 hb.1
    have g := projective_change hs ht p.2 ha.2 hb.2
    let z : Space 3 × Space 1 := (U a.1 p.1, L a.2 p.2)
    have hg := (h.comp z (differentiableAt_fst (p := z) (𝕜 := ℂ))).prodMk
      (g.comp z (differentiableAt_snd (p := z) (𝕜 := ℂ)))
    exact hg
  intro a
  obtain ⟨i,hi⟩ := hl a.2
  refine ⟨a.1,i,fun p hp => ⟨hp.1,?_⟩⟩
  dsimp only
  rw [Matrix.one_mulVec]
  exact ⟨(hi p.2 hp.2).1,Prod.ext rfl (hi p.2 hp.2).2⟩

lemma represent {n : ℕ} {v : X → Space (n+1)} (hv : Projective v)
    (w : Space (n+1)) (hw : w ≠ 0) :
    ∃ x, ∃ t : ℂ, t ≠ 0 ∧ v x = t • w := by
  have h : ∃ j, w j ≠ 0 := by
    by_contra! e
    exact hw (funext e)
  obtain ⟨i,hi⟩ := h
  obtain ⟨f,hs,ht,hf⟩ := hv.2 i
  let x := f.symm (ratios w i)
  have he : ratios w i ∈ f.target := by rw [ht];trivial
  have hx : x ∈ f.source := f.map_target he
  have hx' : v x i ≠ 0 := by rwa [hs] at hx
  have eq : ratios (v x) i = ratios w i := (hf _ hx).symm.trans (f.right_inv he)
  have hh := normalize _ _ hx'
  rw [eq,normalize _ _ hi] at hh
  refine ⟨x,v x i * (w i)⁻¹,mul_ne_zero hx' (inv_ne_zero hi),?_⟩
  rw [mul_smul,hh,smul_inv_smul₀ hx']

lemma uniqueness {n : ℕ} {v : X → Space (n+1)} (hv : Projective v)
    (x y : X) {c : ℂ} (hc : c ≠ 0) (h : v x = c • v y) : x = y := by
  have he : ∃ i, v y i ≠ 0 := by
    by_contra! e
    exact hv.1 y (funext e)
  obtain ⟨i,hi⟩ := he
  obtain ⟨f,hs,_,hf⟩ := hv.2 i
  have hx : x ∈ f.source := by
    rw [hs]
    change v x i ≠ 0
    rw [h,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hc hi
  have hy : y ∈ f.source := by rwa [hs]
  apply f.injOn hx hy
  rw [hf _ hx,hf _ hy,h,scale_ratios _ _ hc]

lemma continuous_projectiveAt {n : ℕ} {v : X → Space (n+1)} (hv : Projective v)
    (a : B → X) (w : B → Space (n+1)) (b : B) (hw : ContinuousAt w b)
    (e : ∀ᶠ b in nhds b, ∃ t : ℂ, t ≠ 0 ∧ v (a b) = t • w b) :
    ContinuousAt a b := by
  have h : ∃ j, v (a b) j ≠ 0 := by
    by_contra! h
    exact hv.1 _ (funext h)
  obtain ⟨j,hj⟩ := h
  obtain ⟨f,hs,ht,hf⟩ := hv.2 j
  have hn : w b j ≠ 0 := by
    obtain ⟨c,_,hc⟩ := e.self_of_nhds
    intro h
    exact hj (by rw [hc,Pi.smul_apply,h,smul_zero])
  have hc : ContinuousAt (fun t => ratios (w t) j) b :=
    (ratios_diff _ j hn).continuousAt.comp hw
  have hr : ratios (w b) j ∈ f.target := by rw [ht];trivial
  apply ((f.continuousAt_symm hr).comp (f := fun t => ratios (w t) j) hc).congr
  filter_upwards [((continuous_apply j).continuousAt.comp hw).eventually_ne hn,e] with t he et
  obtain ⟨r,hr',er⟩ := et
  have ha : a t ∈ f.source := by
    rw [hs]
    change v (a t) j ≠ 0
    rw [er,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hr' he
  have hz := hf _ ha
  rw [er,scale_ratios _ _ hr'] at hz
  exact (congrArg f.symm hz.symm).trans (f.left_inv ha)

lemma relative_action {v : F → Space 2} (hv : Projective v)
    (M : B → Frame) (s : Set B) (hs : IsOpen s) (hm : ContinuousOn M s)
    (hn : ∀ b ∈ s, (M b).det ≠ 0) :
    ∃ a : B × F → F, ContinuousOn a (Prod.fst ⁻¹' s) ∧
      ∀ q : B × F, q.1 ∈ s → ∃ t : ℂ, t ≠ 0 ∧ v (a q) = t • (M q.1).mulVec (v q.2) := by
  classical
  have he (q : B × F) : ∃ r : F, q.1 ∈ s →
      ∃ t : ℂ, t ≠ 0 ∧ v r = t • (M q.1).mulVec (v q.2) := by
    by_cases h : q.1 ∈ s
    · have hu := (Matrix.isUnit_iff_isUnit_det (M q.1)).mpr (isUnit_iff_ne_zero.mpr (hn _ h))
      have hne : (M q.1).mulVec (v q.2) ≠ 0 := by
        intro e
        exact hv.1 _ (Matrix.mulVec_injective_of_isUnit hu
          (e.trans (Matrix.mulVec_zero _).symm))
      obtain ⟨y,hy⟩ := represent hv _ hne
      exact ⟨y,fun _ => hy⟩
    exact ⟨q.2,fun hh => (h hh).elim⟩
  choose a ha using he
  refine ⟨a,?_,ha⟩
  intro q hq
  apply ContinuousAt.continuousWithinAt
  obtain ⟨L,hL,hl⟩ := choose_coordinates hv
  obtain ⟨i,hi⟩ := hl q.2
  let w := fun y : F => i.insertNth (α := fun _ => ℂ) 1 (L q.2 y)
  have hw : ContinuousAt w q.2 :=
    (insert_diff i _).continuousAt.comp ((L q.2).continuousAt (hL _))
  let u : B × F → Space 2 := fun z => (M z.1).mulVec (w z.2)
  have hu : ContinuousAt u q := by
    have hu' : Continuous (fun t : Frame × Space 2 => t.1.mulVec t.2) :=
      continuous_fst.matrix_mulVec continuous_snd
    exact hu'.continuousAt.comp
      (((hm.continuousAt (hs.mem_nhds hq)).comp continuous_fst.continuousAt).prodMk_nhds
      (hw.comp continuous_snd.continuousAt))
  refine continuous_projectiveAt hv a u q hu ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hs.mem_nhds hq),
    continuous_snd.continuousAt.preimage_mem_nhds ((L q.2).open_source.mem_nhds (hL q.2))]
    with z hz hz'
  obtain ⟨r,hr,er⟩ := ha z hz
  obtain ⟨hd,hd'⟩ := hi z.2 hz'
  have hp : w z.2 = (v z.2 i)⁻¹ • v z.2 := by
    unfold w
    rw [hd',normalize _ _ hd]
  refine ⟨r * v z.2 i,mul_ne_zero hr hd,?_⟩
  unfold u
  rw [hp,Matrix.mulVec_smul,mul_smul,smul_inv_smul₀ hd,er]

lemma continuous_inversion (M : B → Frame) (s : Set B)
    (h : ContinuousOn M s) (hn : ∀ b ∈ s, (M b).det ≠ 0) :
    ContinuousOn (fun b => (M b)⁻¹) s := by
  intro b hb
  have ht : ContinuousAt Ring.inverse (M b).det := by
    simp only [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hn b hb)
  exact (continuousAt_matrix_inv _ ht).comp_continuousWithinAt (h b hb)

lemma action_cancel {v : F → Space 2} (hv : Projective v)
    (p q r : F) (M N : Frame) (h : N * M = 1)
    (hq : ∃ t : ℂ, t ≠ 0 ∧ v q = t • M.mulVec (v p))
    (hr : ∃ t : ℂ, t ≠ 0 ∧ v r = t • N.mulVec (v q)) : r = p := by
  obtain ⟨t,ht,et⟩ := hq
  obtain ⟨u,hu,eu⟩ := hr
  apply uniqueness hv r p (mul_ne_zero hu ht)
  rw [eu,et,Matrix.mulVec_smul,Matrix.mulVec_mulVec,h,Matrix.one_mulVec,mul_smul]

lemma bi_action {v : F → Space 2} (hv : Projective v)
    (M : B → Frame) (s : Set B) (hs : IsOpen s) (hm : ContinuousOn M s)
    (hn : ∀ b ∈ s, (M b).det ≠ 0) :
    ∃ a b : B × F → F, ContinuousOn a (Prod.fst ⁻¹' s) ∧ ContinuousOn b (Prod.fst ⁻¹' s) ∧
      ∀ q : B × F, q.1 ∈ s →
        b (q.1,a q) = q.2 ∧ a (q.1,b q) = q.2 ∧
        (∃ t : ℂ, t ≠ 0 ∧ v (a q) = t • (M q.1).mulVec (v q.2)) ∧
        (∃ t : ℂ, t ≠ 0 ∧ v (b q) = t • (M q.1)⁻¹.mulVec (v q.2)) := by
  obtain ⟨a,ha,ea⟩ := relative_action hv M s hs hm hn
  obtain ⟨b,hb,eb⟩ := relative_action hv _ s hs (continuous_inversion M s hm hn) (by
    intro x hx
    rw [Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero (hn x hx))
  refine ⟨a,b,ha,hb,fun q hq => ⟨?_,?_,ea q hq,eb q hq⟩⟩
  · exact action_cancel hv _ _ _ _ _ (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn _ hq)))
      (ea q hq) (eb (q.1,a q) hq)
  exact action_cancel hv _ _ _ _ _ (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn _ hq)))
    (eb q hq) (ea (q.1,b q) hq)

lemma action_homeomorph {v : F → Space 2} (hv : Projective v)
    (M : B → Frame) (hm : Continuous M) (hn : ∀ b, (M b).det ≠ 0) :
    ∃ e : B × F ≃ₜ B × F, ∀ q, (e q).1 = q.1 ∧ (e.symm q).1 = q.1 ∧
      (∃ t : ℂ, t ≠ 0 ∧ v (e q).2 = t • (M q.1).mulVec (v q.2)) ∧
      (∃ t : ℂ, t ≠ 0 ∧ v (e.symm q).2 = t • (M q.1)⁻¹.mulVec (v q.2)) := by
  obtain ⟨a,b,ha,hb,h⟩ := bi_action hv M univ isOpen_univ hm.continuousOn (fun x _ => hn x)
  let e : B × F ≃ₜ B × F :=
    { toFun := fun q => (q.1,a q)
      invFun := fun q => (q.1,b q)
      left_inv := fun q => Prod.ext rfl (h q trivial).1
      right_inv := fun q => Prod.ext rfl (h q trivial).2.1
      continuous_toFun := continuous_fst.prodMk (continuousOn_univ.mp ha)
      continuous_invFun := continuous_fst.prodMk (continuousOn_univ.mp hb) }
  exact ⟨e,fun q => ⟨rfl,rfl,(h q trivial).2.2⟩⟩

lemma matrix_diff {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (M : D → Frame) (u : D → Space 2) (z : D)
    (hm : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) z)
    (hu : DifferentiableAt ℂ u z) :
    DifferentiableAt ℂ (fun w => (M w).mulVec (u w)) z := by
  apply differentiableAt_pi.mpr
  intro i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  have ht := differentiableAt_pi.mp hu
  exact ((hm i 0).mul (ht 0)).add ((hm i 1).mul (ht 1))

lemma mobius_value (v w : Space 2) (i j : Fin 2) (hv : v i ≠ 0) (hw : w j ≠ 0)
    (M : Frame) (he : ∃ c : ℂ, c ≠ 0 ∧ w = c • M.mulVec v) :
    let r := M.mulVec (i.insertNth (α := fun _ => ℂ) 1 (ratios v i))
    r j ≠ 0 ∧ ratios w j = ratios r j := by
  dsimp only
  obtain ⟨c,hc,rfl⟩ := he
  rw [normalize _ _ hv,Matrix.mulVec_smul,scale_ratios _ _ hc,scale_ratios _ _ (inv_ne_zero hv)]
  rw [Pi.smul_apply,smul_eq_mul] at hw ⊢
  exact ⟨mul_ne_zero (inv_ne_zero hv) (right_ne_zero_of_mul hw),rfl⟩

lemma chart_change (A A' : OpenPartialHomeomorph X (D × Space 1))
    (e : X → X) (he : Continuous e) (p : X) (hp : p ∈ A.source) (hp' : e p ∈ A'.source)
    (i j : Fin 2) (g : D → D) (M : D → Frame)
    (hg : DifferentiableAt ℂ g (A p).1)
    (hm : ∀ a b, DifferentiableAt ℂ (fun z => M z a b) (A p).1)
    (ht : ∀ q ∈ A.source, e q ∈ A'.source →
      (A' (e q)).1 = g (A q).1 ∧ ∃ v w : Space 2, v i ≠ 0 ∧ w j ≠ 0 ∧
      (A q).2 = ratios v i ∧ (A' (e q)).2 = ratios w j ∧
      ∃ c : ℂ, c ≠ 0 ∧ w = c • (M (A q).1).mulVec v) :
    DifferentiableAt ℂ (fun z => A' (e (A.symm z))) (A p) := by
  let u : D × Space 1 → Space 2 := fun z => i.insertNth (α := fun _ => ℂ) 1 z.2
  let r : D × Space 1 → Space 2 := fun z => (M z.1).mulVec (u z)
  have hval (q : X) (hq : q ∈ A.source) (hq' : e q ∈ A'.source) :
      r (A q) j ≠ 0 ∧ A' (e q) = (g (A q).1,ratios (r (A q)) j) := by
    obtain ⟨h,v,w,hv,hw,ha,hb,hc⟩ := ht q hq hq'
    have hr := mobius_value v w i j hv hw (M (A q).1) hc
    refine ⟨?_,Prod.ext h (hb.trans ?_)⟩ <;> unfold r u <;> rw [ha]
    · exact hr.1
    exact hr.2
  have hu : DifferentiableAt ℂ u (A p) := (insert_diff i _).comp (A p) differentiableAt_snd
  have hr : DifferentiableAt ℂ r (A p) :=
    matrix_diff (fun z : D × Space 1 => M z.1) u (A p)
      (fun a b => (hm a b).comp (A p) differentiableAt_fst) hu
  have hd := (hg.comp (A p) differentiableAt_fst).prodMk
    ((ratios_diff _ j (hval p hp hp').1).comp (A p) hr)
  apply hd.congr_of_eventuallyEq
  have hy := A.map_source hp
  have hz := he.continuousAt.comp (A.continuousAt_symm hy)
  filter_upwards [A.open_target.mem_nhds hy,hz.preimage_mem_nhds
    (A'.open_source.mem_nhds (show e (A.symm (A p)) ∈ A'.source by rwa [A.left_inv hp]))]
    with z h h'
  have eq := (hval _ (A.map_target h) h').2
  rw [A.right_inv h] at eq
  exact eq

lemma gauge_chart (hA : Projectivizes u v T U A)
    (hA' : Projectivizes u v S U A') (ht : BundleFrames U T)
    (M : B → Frame) (e : B × F → B × F) (he : Continuous e)
    (ha : ∀ q, (e q).1 = q.1 ∧ ∃ c : ℂ, c ≠ 0 ∧
      v (e q).2 = c • (M q.1).mulVec (v q.2))
    (hm : ∀ i j x, x ∈ (U i).source → x ∈ (U j).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (S j y * M y * (T i y)⁻¹) a b) (U i x))
    (a b p : B × F) (hp : p ∈ (A a).source) (hp' : e p ∈ (A' b).source) :
    DifferentiableAt ℂ (fun z => A' b (e ((A a).symm z))) (A a p) := by
  obtain ⟨i,r,hi⟩ := hA.2.2 a
  obtain ⟨j,s,hj⟩ := hA'.2.2 b
  obtain ⟨hx,_,ha'⟩ := hi p hp
  have hy := (hj (e p) hp').1
  rw [(ha p).1] at hy
  let g := fun z => U j ((U i).symm z)
  let N := fun z => let y := (U i).symm z; S j y * M y * (T i y)⁻¹
  apply chart_change (A a) (A' b) e he p hp hp' r s g N
  · obtain ⟨_,h₁⟩ := hA.2.1 i
    obtain ⟨_,h₂⟩ := hA.2.1 j
    rw [ha']
    exact projective_change h₁ h₂ _ hx hy
  · rw [ha']
    exact hm i j _ hx hy
  intro q hq hq'
  obtain ⟨hq₁,hn₁,e₁⟩ := hi q hq
  obtain ⟨_,hn₂,e₂⟩ := hj (e q) hq'
  obtain ⟨heq,c,hc,ec⟩ := ha q
  refine ⟨?_,_,_,hn₁,hn₂,congrArg Prod.snd e₁,congrArg Prod.snd e₂,c,hc,?_⟩
  · unfold g
    rw [e₁,e₂,heq]
    exact congrArg (U j) ((U i).left_inv hq₁).symm
  have hT := isUnit_iff_ne_zero.mpr ((ht.1 i).2.2 _ hq₁)
  unfold N
  rw [heq,ec,Matrix.mulVec_smul,e₁]
  dsimp only
  rw [(U i).left_inv hq₁,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_assoc _ _ (T i q.1),Matrix.nonsing_inv_mul _ hT,mul_one]

theorem gauge (hv : Projective v)
    (hA : Projectivizes u v T U A) (hA' : Projectivizes u v S U A')
    (ht : BundleFrames U T) (hs : BundleFrames U S)
    (M : B → Frame) (hM : Continuous M) (hn : ∀ x, (M x).det ≠ 0)
    (hf : ∀ i j x, x ∈ (U i).source → x ∈ (U j).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (S j y * M y * (T i y)⁻¹) a b) (U i x))
    (hg : ∀ i j x, x ∈ (U i).source → x ∈ (U j).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (T j y * (M y)⁻¹ * (S i y)⁻¹) a b) (U i x)) :
    Direct A' A := by
  obtain ⟨e,he⟩ := action_homeomorph hv M hM hn
  apply direct_of_change hA'.1 hA.1 e
  intro i j p hp hq
  refine ⟨gauge_chart hA hA' ht M e e.continuous (fun q => ⟨(he q).1,(he q).2.2.1⟩)
    hf i j p hp hq,?_⟩
  exact gauge_chart hA' hA hs (fun x => (M x)⁻¹) e.symm e.symm.continuous
    (fun q => ⟨(he q).2.1,(he q).2.2.2⟩) hg j i (e p) hq (by rwa [e.symm_apply_apply])

theorem same_frames (hv : Projective v)
    (hA : Projectivizes u v T U A) (hA' : Projectivizes u v T U A')
    (ht : BundleFrames U T) : Direct A A' := by
  apply gauge hv hA' hA ht ht (fun _ => 1) continuous_const (by simp)
  · intro i j x hi hj a b
    simpa only [mul_one] using ht.2 i j x hi hj a b
  intro i j x hi hj a b
  simpa only [inv_one,mul_one] using ht.2 i j x hi hj a b

lemma inv_diff (M : D → Frame) (z : D)
    (h : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) z)
    (hn : (M z).det ≠ 0) (a b : Fin 2) :
    DifferentiableAt ℂ (fun w => (M w)⁻¹ a b) z := by
  have hd : DifferentiableAt ℂ (fun w => (M w).det) z := by
    simp only [Matrix.det_fin_two]
    exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
  apply (hd.inv hn).mul
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.adjugate_fin_two] <;> apply h

lemma matrix_entry_change
    (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (i j x : B) (hi : x ∈ (U i).source) (hj : x ∈ (U j).source)
    (f : B → ℂ) (hf : DifferentiableAt ℂ (fun z => f ((U j).symm z)) (U j x)) :
    DifferentiableAt ℂ (fun z => f ((U i).symm z)) (U i x) := by
  obtain ⟨_,h₁⟩ := hU i
  obtain ⟨_,h₂⟩ := hU j
  have hc := projective_change h₁ h₂ x hi hj
  have ht := (U i).map_source hi
  have he := (U i).left_inv hi
  have hd : DifferentiableAt ℂ (fun z => f ((U j).symm z))
      (U j ((U i).symm (U i x))) := by rwa [he]
  apply (hd.comp (U i x) hc).congr_of_eventuallyEq
  filter_upwards [((U i).continuousAt_symm ht).preimage_mem_nhds
    ((U j).open_source.mem_nhds (show (U i).symm (U i x) ∈ (U j).source by rwa [he]))] with z hz
  exact congrArg f ((U j).left_inv hz).symm

lemma one_frames (ht : BundleFrames U T) : BundleFrames U (fun _ _ => 1) := by
  refine ⟨fun i => ⟨(ht.1 i).1,continuousOn_const,fun _ _ => by simp⟩,?_⟩
  intro i j x hi hj a b
  exact differentiableAt_const _

theorem by_frame (hv : Projective v)
    (ht : BundleFrames U T) (hA : Projectivizes u v T U A)
    (M : B → Frame) (hc : Continuous M) (hn : ∀ x, (M x).det ≠ 0)
    (hd : ∀ i x, x ∈ (U i).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (T i y * M y) a b) (U i x)) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧ Direct A A₀ := by
  obtain ⟨A₀,h₀⟩ := product u v hv U (fun i => (ht.1 i).1) hA.2.1
  refine ⟨A₀,h₀,gauge hv h₀ hA (one_frames ht) ht M hc hn ?_ ?_⟩
  · intro i j x hi hj a b
    have h := matrix_entry_change hA.2.1 i j x hi hj (fun y => (T j y * M y) a b)
      (hd j x hj a b)
    simpa only [inv_one,mul_one] using h
  intro i j x hi hj a b
  let N := fun z => T i ((U i).symm z) * M ((U i).symm z)
  have hu : (N (U i x)).det ≠ 0 := by
    unfold N
    rw [(U i).left_inv hi,Matrix.det_mul]
    exact mul_ne_zero ((ht.1 i).2.2 _ hi) (hn x)
  have h := inv_diff N (U i x) (hd i x hi) hu a b
  simpa only [N,Matrix.mul_inv_rev,one_mul] using h

end ProjectiveDeformation

/-!
# Disk families of projective bundles

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Depends on ProjectiveFrames.

Given continuous matrices over time and base charts with jointly
holomorphic transition matrices, construct charts of a holomorphic
disk family. The fiber criterion allows an arbitrary continuous change
of global frame, smaller charts, and holomorphic local frame changes.
-/

namespace ProjectiveDisk
open OMA.S_mo_179573 Set ProjectiveDeformation
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

lemma slice (Z : OpenPartialHomeomorph (Disk × X) (ℂ × V))
    (hZ : ∀ p ∈ Z.source, (Z p).1 = (p.1 : ℂ)) (t : Disk) :
    ∃ E : OpenPartialHomeomorph X V, (∀ x, x ∈ E.source ↔ (t,x) ∈ Z.source) ∧
      (∀ x, E x = (Z (t,x)).2) ∧ ∀ z, E.symm z = (Z.symm ((t : ℂ),z)).2 := by
  have ht (z : V) (hz : ((t : ℂ),z) ∈ Z.target) : (Z.symm ((t : ℂ),z)).1 = t := by
    apply Subtype.ext
    rw [← hZ _ (Z.map_target hz),Z.right_inv hz]
  let E : OpenPartialHomeomorph X V :=
    { toFun := fun x => (Z (t,x)).2
      invFun := fun z => (Z.symm ((t : ℂ),z)).2
      source := (fun x => (t,x)) ⁻¹' Z.source
      target := (fun z => ((t : ℂ),z)) ⁻¹' Z.target
      map_source' := by
        intro x hx
        change ((t : ℂ),(Z (t,x)).2) ∈ Z.target
        convert Z.map_source hx using 1
        exact Prod.ext (hZ _ hx).symm rfl
      map_target' := by
        intro z hz
        change (t,(Z.symm ((t : ℂ),z)).2) ∈ Z.source
        convert Z.map_target hz using 1
        exact Prod.ext (ht z hz).symm rfl
      left_inv' := by
        intro x hx
        have he : ((t : ℂ),(Z (t,x)).2) = Z (t,x) := Prod.ext (hZ _ hx).symm rfl
        rw [he,Z.left_inv hx]
      right_inv' := by
        intro z hz
        have he : (t,(Z.symm ((t : ℂ),z)).2) = Z.symm ((t : ℂ),z) := Prod.ext (ht z hz).symm rfl
        change (Z (t,(Z.symm ((t : ℂ),z)).2)).2 = z
        rw [he,Z.right_inv hz]
      open_source := Z.open_source.preimage (continuous_const.prodMk continuous_id)
      open_target := Z.open_target.preimage (continuous_const.prodMk continuous_id)
      continuousOn_toFun := (Z.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)).snd
      continuousOn_invFun := (Z.symm.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)).snd }
  exact ⟨E,fun _ => Iff.rfl,fun _ => rfl,fun _ => rfl⟩

lemma between (hU : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (hU' : ∀ i, ∃ j, ∀ x ∈ (U' i).source, u x j ≠ 0 ∧ U' i x = ratios (u x) j)
    (ht : ∀ i x, x ∈ (U i).source → (T i x).det ≠ 0)
    (M : B → Frame) (e : B × F → B × F) (he : Continuous e)
    (ha : ∀ q, (e q).1 = q.1 ∧ ∃ c : ℂ, c ≠ 0 ∧
      v (e q).2 = c • (M q.1).mulVec (v q.2))
    (hm : ∀ i j x, x ∈ (U i).source → x ∈ (U' j).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (S j y * M y * (T i y)⁻¹) a b) (U i x))
    (C C' : OpenPartialHomeomorph (B × F) V)
    (hC : ∃ i j, ∀ p ∈ C.source, p.1 ∈ (U i).source ∧
      let w := (T i p.1).mulVec (v p.2)
      w j ≠ 0 ∧ C p = (U i p.1, ratios w j))
    (hC' : ∃ i j, ∀ p ∈ C'.source, p.1 ∈ (U' i).source ∧
      let w := (S i p.1).mulVec (v p.2)
      w j ≠ 0 ∧ C' p = (U' i p.1, ratios w j))
    (p : B × F) (hp : p ∈ C.source) (hp' : e p ∈ C'.source) :
    DifferentiableAt ℂ (fun z => C' (e (C.symm z))) (C p) := by
  obtain ⟨i,r,hi⟩ := hC
  obtain ⟨j,s,hj⟩ := hC'
  obtain ⟨hx,_,ha'⟩ := hi p hp
  have hy := (hj (e p) hp').1
  rw [(ha p).1] at hy
  let g := fun z => U' j ((U i).symm z)
  let N := fun z => let y := (U i).symm z; S j y * M y * (T i y)⁻¹
  apply chart_change C C' e he p hp hp' r s g N
  · obtain ⟨_,h₁⟩ := hU i
    obtain ⟨_,h₂⟩ := hU' j
    rw [ha']
    exact projective_change h₁ h₂ _ hx hy
  · rw [ha']
    exact hm i j _ hx hy
  intro q hq hq'
  obtain ⟨hq₁,hn₁,e₁⟩ := hi q hq
  obtain ⟨_,hn₂,e₂⟩ := hj (e q) hq'
  obtain ⟨heq,c,hc,ec⟩ := ha q
  refine ⟨?_,_,_,hn₁,hn₂,congrArg Prod.snd e₁,congrArg Prod.snd e₂,c,hc,?_⟩
  · unfold g
    rw [e₁,e₂,heq]
    exact congrArg (U' j) ((U i).left_inv hq₁).symm
  have hT := isUnit_iff_ne_zero.mpr (ht i _ hq₁)
  unfold N
  rw [heq,ec,Matrix.mulVec_smul,e₁]
  dsimp only
  rw [(U i).left_inv hq₁,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mul_assoc _ _ (T i q.1),Matrix.nonsing_inv_mul _ hT,mul_one]

theorem fiber (hv : Projective v) (hA : Projectivizes u v T U A)
    (ht : BundleFrames U T) (t : Disk) (hw : DiskFamily W)
    (hu : ∀ i, ∃ j, ∀ x ∈ (U' i).source, u x j ≠ 0 ∧ U' i x = ratios (u x) j)
    (hW : ∀ a, ∃ i j, ∀ p ∈ (W a).source, p.2.1 ∈ (U' i).source ∧
      let w := (M i p.1 p.2.1).mulVec (v p.2.2)
      w j ≠ 0 ∧ W a p = ((p.1 : ℂ), U' i p.2.1, ratios w j))
    (hm : ∀ i x, x ∈ (U' i).source → (M i t x).det ≠ 0)
    (P : B → Frame) (hP : Continuous P) (hn : ∀ x, (P x).det ≠ 0)
    (hf : ∀ i j x, x ∈ (U i).source → x ∈ (U' j).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (M j t y * P y * (T i y)⁻¹) a b) (U i x))
    (hg : ∀ i j x, x ∈ (U' i).source → x ∈ (U j).source → ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z =>
        let y := (U' i).symm z
        (T j y * (P y)⁻¹ * (M i t y)⁻¹) a b) (U' i x)) :
    IsFiber A W t := by
  obtain ⟨e,he⟩ := action_homeomorph hv P hP hn
  refine ⟨hA.1,e,?_⟩
  intro i a x hx hy
  obtain ⟨C,hC,ec,ed⟩ := slice (W a) (hw.1 a).2 t
  have hh : ∃ j k, ∀ p ∈ C.source, p.1 ∈ (U' j).source ∧
      let w := (M j t p.1).mulVec (v p.2)
      w k ≠ 0 ∧ C p = (U' j p.1, ratios w k) := by
    obtain ⟨j,k,hjk⟩ := hW a
    refine ⟨j,k,fun p hp => ?_⟩
    obtain ⟨h₁,h₂,h₃⟩ := hjk (t,p) ((hC p).mp hp)
    exact ⟨h₁,h₂,(ec p).trans (congrArg Prod.snd h₃)⟩
  have hc := (hC (e x)).mpr hy
  constructor
  · have h := between hA.2.1 hu (fun j => (ht.1 j).2.2) P e e.continuous
      (fun q => ⟨(he q).1,(he q).2.2.1⟩) hf (A i) C (hA.2.2 i) hh x hx hc
    simpa only [ec] using h
  have h := between hu hA.2.1 hm (fun x => (P x)⁻¹) e.symm e.symm.continuous
    (fun q => ⟨(he q).2.1,(he q).2.2.2⟩) hg C (A i) hh (hA.2.2 i) (e x) hc
    (by rwa [e.symm_apply_apply])
  simpa only [ec,ed] using h

lemma disk_action (hv : Projective v) (s : Set B) (hs : IsOpen s)
    (N : ℂ → B → Frame)
    (hc : ContinuousOn (fun q : ℂ × B => N q.1 q.2) (Prod.snd ⁻¹' s))
    (hn : ∀ t x, x ∈ s → (N t x).det ≠ 0) :
    ∃ E : OpenPartialHomeomorph (Disk × B × F) (Disk × B × F),
      (∀ p, p ∈ E.source ↔ p.2.1 ∈ s) ∧ ∀ p ∈ E.source,
        (E p).1 = p.1 ∧ (E p).2.1 = p.2.1 ∧ ∃ c : ℂ, c ≠ 0 ∧
          v (E p).2.2 = c • (N p.1 p.2.1).mulVec (v p.2.2) := by
  let r := fun p : Disk × B × F => ((p.1,p.2.1),p.2.2)
  let D := {p : Disk × B × F | p.2.1 ∈ s}
  have ho : IsOpen D := hs.preimage (continuous_fst.comp continuous_snd)
  obtain ⟨a,b,ha,hb,h⟩ := bi_action hv (fun q : Disk × B => N q.1 q.2)
    (Prod.snd ⁻¹' s) (hs.preimage continuous_snd)
    (hc.comp (((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd).continuousOn) (fun _ h => h)) (fun q h => hn _ _ h)
  have hr : Continuous r := by unfold r; fun_prop
  let E : OpenPartialHomeomorph (Disk × B × F) (Disk × B × F) :=
    { toFun := fun p => (p.1,p.2.1,a (r p))
      invFun := fun p => (p.1,p.2.1,b (r p))
      source := D
      target := D
      map_source' := fun _ hp => hp
      map_target' := fun _ hp => hp
      left_inv' := fun p hp => Prod.ext rfl (Prod.ext rfl (h (r p) hp).1)
      right_inv' := fun p hp => Prod.ext rfl (Prod.ext rfl (h (r p) hp).2.1)
      open_source := ho
      open_target := ho
      continuousOn_toFun := continuous_fst.continuousOn.prodMk
        ((continuous_fst.comp continuous_snd).continuousOn.prodMk
          (ha.comp hr.continuousOn (fun _ h => h)))
      continuousOn_invFun := continuous_fst.continuousOn.prodMk
        ((continuous_fst.comp continuous_snd).continuousOn.prodMk
          (hb.comp hr.continuousOn (fun _ h => h))) }
  exact ⟨E,fun _ => Iff.rfl,fun p hp => ⟨rfl,rfl,(h (r p) hp).2.2.1⟩⟩

lemma disk_coordinates (hv : Projective v) (hU : ∀ x, x ∈ (U' x).source)
    (hc : ∀ i, ContinuousOn (fun q : ℂ × B => M i q.1 q.2) (Prod.snd ⁻¹' (U' i).source))
    (hn : ∀ i t x, x ∈ (U' i).source → (M i t x).det ≠ 0)
    (r : Disk × B × F) :
    ∃ Z : OpenPartialHomeomorph (Disk × B × F) (ℂ × V), r ∈ Z.source ∧
      ∃ i j, ∀ p ∈ Z.source, p.2.1 ∈ (U' i).source ∧
        let w := (M i p.1 p.2.1).mulVec (v p.2.2)
        w j ≠ 0 ∧ Z p = ((p.1 : ℂ), U' i p.2.1, ratios w j) := by
  obtain ⟨d,hd,ed⟩ := disk_chart
  obtain ⟨L,hL,hj⟩ := choose_coordinates hv
  let i := r.2.1
  obtain ⟨E,hE,e⟩ := disk_action hv _ (U' i).open_source (M i) (hc i) (hn i)
  have hr := (hE r).mpr (hU i)
  let y := (E r).2.2
  let Z := E.trans (d.prod ((U' i).prod (L y)))
  obtain ⟨j,h⟩ := hj y
  refine ⟨Z,⟨hr,hd _,?_,hL y⟩,i,j,?_⟩
  · change (E r).2.1 ∈ (U' i).source
    rw [(e r hr).2.1]
    exact hU i
  intro p hp
  have hp' : p ∈ E.source := hp.1
  obtain ⟨ht,hx,c,hc',ec⟩ := e p hp'
  obtain ⟨hy,ey⟩ := h (E p).2.2 hp.2.2.2
  rw [ec,Pi.smul_apply,smul_eq_mul] at hy
  refine ⟨(hE p).mp hp',right_ne_zero_of_mul hy,?_⟩
  change (d (E p).1,U' i (E p).2.1,L y (E p).2.2) = _
  rw [ed,ht,hx,ey,ec,scale_ratios _ _ hc']

lemma time_change (C C' : OpenPartialHomeomorph X (ℂ × V))
    (p : X) (hp : p ∈ C.source) (hp' : p ∈ C'.source)
    (i j : Fin 2) (g : Space 3 → Space 3) (N : ℂ × Space 3 → Frame)
    (hg : DifferentiableAt ℂ g (C p).2.1)
    (hm : ∀ a b, DifferentiableAt ℂ (fun z => N z a b) ((C p).1,(C p).2.1))
    (ht : ∀ q ∈ C.source, q ∈ C'.source →
      (C' q).1 = (C q).1 ∧ (C' q).2.1 = g (C q).2.1 ∧
      ∃ v w : Space 2, v i ≠ 0 ∧ w j ≠ 0 ∧
      (C q).2.2 = ratios v i ∧ (C' q).2.2 = ratios w j ∧
      w = (N ((C q).1,(C q).2.1)).mulVec v) :
    DifferentiableAt ℂ (fun z => C' (C.symm z)) (C p) := by
  let r := (Homeomorph.prodAssoc ℂ (Space 3) (Space 1)).symm
  let Y := C.trans r.toOpenPartialHomeomorph
  let Y' := C'.trans r.toOpenPartialHomeomorph
  have h := chart_change Y Y' id continuous_id p ⟨hp,trivial⟩ ⟨hp',trivial⟩ i j
    (fun z => (z.1,g z.2)) N
    (differentiableAt_fst.prodMk (hg.comp ((C p).1,(C p).2.1) differentiableAt_snd)) hm
    (fun q hq hq' => by
      obtain ⟨h₁,h₂,v,w,hv,hw,h₃,h₄,h₅⟩ := ht q hq.1 hq'.1
      exact ⟨Prod.ext h₁ h₂,v,w,hv,hw,h₃,h₄,1,one_ne_zero,by rw [one_smul];exact h₅⟩)
  have hr : DifferentiableAt ℂ r (C p) := by
    change DifferentiableAt ℂ (fun z : ℂ × V => ((z.1,z.2.1),z.2.2)) _
    fun_prop
  have hr' : DifferentiableAt ℂ r.symm (Y' (Y.symm (Y p))) := by
    change DifferentiableAt ℂ (fun z : (ℂ × Space 3) × Space 1 => (z.1.1,z.1.2,z.2)) _
    fun_prop
  have hy := h.comp (C p) hr
  have hz := hr'.comp (C p) hy
  exact hz

theorem family (hv : Projective v) (hU : ∀ x, x ∈ (U' x).source)
    (hu : ∀ i, ∃ j, ∀ x ∈ (U' i).source, u x j ≠ 0 ∧ U' i x = ratios (u x) j)
    (hc : ∀ i, ContinuousOn (fun q : ℂ × B => M i q.1 q.2) (Prod.snd ⁻¹' (U' i).source))
    (hn : ∀ i t x, x ∈ (U' i).source → (M i t x).det ≠ 0)
    (hd : ∀ i j x, x ∈ (U' i).source → x ∈ (U' j).source → ∀ t : ℂ, ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z : ℂ × Space 3 =>
        let y := (U' i).symm z.2
        (M j z.1 y * (M i z.1 y)⁻¹) a b) (t,U' i x)) :
    ∃ W : FamilyCharts (B × F), DiskFamily W ∧
      ∀ a, ∃ i j, ∀ p ∈ (W a).source, p.2.1 ∈ (U' i).source ∧
        let w := (M i p.1 p.2.1).mulVec (v p.2.2)
        w j ≠ 0 ∧ W a p = ((p.1 : ℂ), U' i p.2.1, ratios w j) := by
  choose W hW h using disk_coordinates hv hU hc hn
  refine ⟨W,⟨fun a => ⟨hW a,?_⟩,?_⟩,h⟩
  · intro p hp
    obtain ⟨_,_,e⟩ := h a
    exact congrArg Prod.fst (e p hp).2.2
  intro a b p hp hp'
  obtain ⟨i,r,hi⟩ := h a
  obtain ⟨j,s,hj⟩ := h b
  obtain ⟨hx,_,he⟩ := hi p hp
  have hy := (hj p hp').1
  let g := fun z => U' j ((U' i).symm z)
  let N := fun z : ℂ × Space 3 =>
    let y := (U' i).symm z.2
    M j z.1 y * (M i z.1 y)⁻¹
  apply time_change (W a) (W b) p hp hp' r s g N
  · obtain ⟨_,h₁⟩ := hu i
    obtain ⟨_,h₂⟩ := hu j
    rw [he]
    exact projective_change h₁ h₂ _ hx hy
  · rw [he]
    exact hd i j _ hx hy p.1
  intro q hq hq'
  obtain ⟨hq₁,hn₁,e₁⟩ := hi q hq
  obtain ⟨_,hn₂,e₂⟩ := hj q hq'
  refine ⟨?_,?_,_,_,hn₁,hn₂,congrArg (fun z => z.2.2) e₁,congrArg (fun z => z.2.2) e₂,?_⟩
  · rw [e₂,e₁]
  · unfold g
    rw [e₁,e₂]
    exact congrArg (U' j) ((U' i).left_inv hq₁).symm
  unfold N
  rw [e₁]
  dsimp only
  rw [(U' i).left_inv hq₁,Matrix.mulVec_mulVec,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hn _ _ _ hq₁)),mul_one]

end ProjectiveDisk

/-!
# Deforming a projective bundle with triangular frames

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Depends on WikiProjectiveDisk and ProjectiveFrames.

Construct complex atlases from the bundle data and identify time slices.
When the frames are upper triangular, shrinking each coordinate patch
provides local logarithms of both diagonal entries. First deform the
off-diagonal entries to zero by scaling. Next deform the diagonal entries
to one by exponentiating scaled logarithms. On overlaps the differences of
the continuous logarithms are holomorphic because their exponentials are.
The proof requires neither splitting of additive cocycles nor Picard group
computations. Both paths give disk families in the specified sense.
-/

namespace ProjectiveFlag
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDisk
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

lemma chart_at (hv : Projective v) (ht : BundleFrames U T) (x : B × F) :
    ∃ C : OpenPartialHomeomorph (B × F) V, x ∈ C.source ∧
      ∃ i j, ∀ p ∈ C.source, p.1 ∈ (U i).source ∧
        let w := (T i p.1).mulVec (v p.2)
        w j ≠ 0 ∧ C p = (U i p.1, ratios w j) := by
  let t : Disk := ⟨0,by simp⟩
  obtain ⟨Z,hZ,h⟩ := disk_coordinates (M := fun i _ => T i) hv (fun i => (ht.1 i).1)
    (fun i => (ht.1 i).2.1.comp continuous_snd.continuousOn (fun _ h => h))
    (fun i _ => (ht.1 i).2.2) (t,x)
  obtain ⟨i,j,hj⟩ := h
  obtain ⟨C,hC,ec,_⟩ := slice Z (fun p hp => congrArg Prod.fst (hj p hp).2.2) t
  refine ⟨C,(hC x).mpr hZ,i,j,fun p hp => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hj (t,p) ((hC p).mp hp)
  exact ⟨h₁,h₂,(ec p).trans (congrArg Prod.snd h₃)⟩

theorem atlas (hv : Projective v)
    (hu : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (ht : BundleFrames U T) :
    ∃ A : Atlas (B × F), Projectivizes u v T U A := by
  choose A hA h using chart_at hv ht
  refine ⟨A,⟨hA,fun i j p hi hj => ?_⟩,hu,h⟩
  refine between hu hu (fun i => (ht.1 i).2.2) (fun _ => 1) id continuous_id
    (fun q => ⟨rfl,1,one_ne_zero,by simp⟩) ?_ _ _ (h i) (h j) p hi hj
  intro a b x ha hb r s
  simpa only [mul_one] using ht.2 a b x ha hb r s

lemma endpoint (hv : Projective v) (hA : Projectivizes u v T U A)
    (ht : BundleFrames U T) (t : Disk) (hw : DiskFamily W)
    (hW : ∀ a, ∃ i j, ∀ p ∈ (W a).source, p.2.1 ∈ (U i).source ∧
      let w := (M i p.1 p.2.1).mulVec (v p.2.2)
      w j ≠ 0 ∧ W a p = ((p.1 : ℂ), U i p.2.1, ratios w j))
    (he : ∀ i x, x ∈ (U i).source → M i t x = T i x) :
    IsFiber A W t := by
  have hm : ∀ i x, x ∈ (U i).source → (M i t x).det ≠ 0 := by
    intro i x hx
    rw [he i x hx]
    exact (ht.1 i).2.2 x hx
  refine fiber hv hA ht t hw hA.2.1 hW hm (fun _ => 1) continuous_const (by simp) ?_ ?_
  all_goals
    intro i j x hi hj a b
    have h := (U i).continuousAt_symm ((U i).map_source hi)
    apply (ht.2 i j x hi hj a b).congr_of_eventuallyEq
    have h₁ : (U i).symm (U i x) ∈ (U i).source := by rwa [(U i).left_inv hi]
    have h₂ : (U i).symm (U i x) ∈ (U j).source := by rwa [(U i).left_inv hi]
    filter_upwards [h.preimage_mem_nhds ((U i).open_source.mem_nhds h₁),
      h.preimage_mem_nhds ((U j).open_source.mem_nhds h₂)] with z hz hz'
    simp only [he i _ hz,he j _ hz',inv_one,mul_one]

theorem path (hv : Projective v) (ht : BundleFrames U T) (hs : BundleFrames U S)
    (hA : Projectivizes u v T U A) (hA' : Projectivizes u v S U A')
    (M : B → ℂ → B → Frame)
    (hc : ∀ i, ContinuousOn (fun q : ℂ × B => M i q.1 q.2) (Prod.snd ⁻¹' (U i).source))
    (hn : ∀ i t x, x ∈ (U i).source → (M i t x).det ≠ 0)
    (hd : ∀ i j x, x ∈ (U i).source → x ∈ (U j).source → ∀ t : ℂ, ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z : ℂ × Space 3 =>
        let y := (U i).symm z.2
        (M j z.1 y * (M i z.1 y)⁻¹) a b) (t,U i x))
    (he : ∀ i x, x ∈ (U i).source → M i (1/2) x = T i x)
    (he' : ∀ i x, x ∈ (U i).source → M i 0 x = S i x) :
    Direct A A' := by
  obtain ⟨W,hw,h⟩ := family hv (fun i => (ht.1 i).1) hA.2.1 hc hn hd
  let s : Disk := ⟨1/2,by norm_num [norm_div]⟩
  let t : Disk := ⟨0,by simp⟩
  exact ⟨W,s,t,hw,endpoint hv hA ht s hw h he,endpoint hv hA' hs t hw h he'⟩

lemma entry {f : X → Frame} {s : Set X} (h : ContinuousOn f s) (i j : Fin 2) :
    ContinuousOn (fun x => f x i j) s :=
  ((continuous_id (X := Frame)).matrix_elem i j).comp_continuousOn h

lemma continuous_frame {f : X → Frame} {s : Set X}
    (h : ∀ i j : Fin 2, ContinuousOn (fun x => f x i j) s) : ContinuousOn f s := by
  intro x hx
  change ContinuousWithinAt (fun x i j => f x i j) s x
  exact continuousWithinAt_pi.mpr fun i => continuousWithinAt_pi.mpr fun j => h i j _ hx

lemma tri_det (N : Frame) (h : N 1 0 = 0) (t : ℂ) :
    Matrix.det !![N 0 0,t * N 0 1;0,N 1 1] = N.det := by
  simp [Matrix.det_fin_two,h]

lemma tri_change (A B : Frame) (hA : A 1 0 = 0) (hB : B 1 0 = 0) (t : ℂ) :
    !![A 0 0,t * A 0 1;0,A 1 1] * (!![B 0 0,t * B 0 1;0,B 1 1] : Frame)⁻¹ =
      !![(A * B⁻¹) 0 0,t * (A * B⁻¹) 0 1;0,(A * B⁻¹) 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.inv_def,Matrix.det_fin_two,Matrix.adjugate_fin_two,
      Matrix.mul_apply,Fin.sum_univ_two,hA,hB]
  ring

lemma deform (hv : Projective v) (ht : BundleFrames U T)
    (hA : Projectivizes u v T U A) (M : B → ℂ → B → Frame)
    (hc : ∀ i, ContinuousOn (fun q : ℂ × B => M i q.1 q.2) (Prod.snd ⁻¹' (U i).source))
    (hn : ∀ i t x, x ∈ (U i).source → (M i t x).det ≠ 0)
    (hd : ∀ i j x, x ∈ (U i).source → x ∈ (U j).source → ∀ t : ℂ, ∀ a b : Fin 2,
      DifferentiableAt ℂ (fun z : ℂ × Space 3 =>
        let y := (U i).symm z.2
        (M j z.1 y * (M i z.1 y)⁻¹) a b) (t,U i x))
    (he : ∀ i x, x ∈ (U i).source → M i (1/2) x = T i x) :
    BundleFrames U (fun i => M i 0) ∧
      ∃ A' : Atlas (B × F), Projectivizes u v (fun i => M i 0) U A' ∧ Direct A A' := by
  have hs : BundleFrames U (fun i => M i 0) := by
    constructor
    · intro i
      exact ⟨(ht.1 i).1,(hc i).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ h => h),hn i 0⟩
    intro i j x hi hj a b
    let f : Space 3 → ℂ × Space 3 := fun z => (0,z)
    have hf : DifferentiableAt ℂ f (U i x) := by unfold f; fun_prop
    have h := (hd i j x hi hj 0 a b).comp (U i x) hf
    exact h
  obtain ⟨A',hA'⟩ := atlas hv hA.2.1 hs
  exact ⟨hs,A',hA',path hv ht hs hA hA' M hc hn hd he (fun _ _ _ => rfl)⟩

theorem diagonalize (hv : Projective v) (ht : BundleFrames U T)
    (hA : Projectivizes u v T U A)
    (hT : ∀ i x, x ∈ (U i).source → T i x 1 0 = 0) :
    ∃ (S : B → B → Frame) (A' : Atlas (B × F)),
      BundleFrames U S ∧ Projectivizes u v S U A' ∧ Direct A A' ∧
      ∀ i x, S i x = !![T i x 0 0,0;0,T i x 1 1] := by
  let M := fun (i : B) (t : ℂ) (x : B) =>
    !![T i x 0 0,2 * t * T i x 0 1;0,T i x 1 1]
  have hc (i : B) : ContinuousOn (fun q : ℂ × B => M i q.1 q.2) (Prod.snd ⁻¹' (U i).source) := by
    have h (a b : Fin 2) : ContinuousOn (fun q : ℂ × B => T i q.2 a b)
        (Prod.snd ⁻¹' (U i).source) :=
      (entry (ht.1 i).2.1 a b).comp continuous_snd.continuousOn (fun _ h => h)
    apply continuous_frame
    intro a b
    fin_cases a <;> fin_cases b
    · exact h _ _
    · exact (continuous_const.mul continuous_fst).continuousOn.mul (h _ _)
    · exact continuousOn_const
    · exact h _ _
  have hn (i : B) (t : ℂ) (x : B) (hx : x ∈ (U i).source) : (M i t x).det ≠ 0 :=
    (tri_det (T i x) (hT i x hx) (2*t)).symm ▸ (ht.1 i).2.2 x hx
  have he (i x : B) (hx : x ∈ (U i).source) : M i (1/2) x = T i x := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [M,hT i x hx]
  suffices hs : BundleFrames U (fun i => M i 0) ∧
      ∃ A' : Atlas (B × F), Projectivizes u v (fun i => M i 0) U A' ∧ Direct A A' by
    obtain ⟨h₁,A',h₂,h₃⟩ := hs
    exact ⟨_,A',h₁,h₂,h₃,fun i x => by simp [M]⟩
  refine deform hv ht hA M hc hn ?_ he
  intro i j x hi hj t a b
  let N := fun z : ℂ × Space 3 => T j ((U i).symm z.2) * (T i ((U i).symm z.2))⁻¹
  have h (r s : Fin 2) : DifferentiableAt ℂ (fun z => N z r s) (t,U i x) := by
    have hh := (ht.2 i j x hi hj r s).comp (f := Prod.snd) (t,U i x) differentiableAt_snd
    exact hh
  have hd : DifferentiableAt ℂ (fun z => !![N z 0 0,2*z.1*N z 0 1;0,N z 1 1] a b) (t,U i x) := by
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta,Fin.isValue,Fin.mk_one,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.of_apply]
    · exact h _ _
    · exact ((differentiableAt_const _).mul differentiableAt_fst).mul (h _ _)
    · exact differentiableAt_const _
    · exact h _ _
  apply hd.congr_of_eventuallyEq
  have h' := ((U i).continuousAt_symm ((U i).map_source hi)).comp (f := Prod.snd) (x := (t,U i x))
    (continuous_snd.continuousAt (x := (t,U i x)))
  have h₁ : (U i).symm (U i x) ∈ (U i).source := by rwa [(U i).left_inv hi]
  have h₂ : (U i).symm (U i x) ∈ (U j).source := by rwa [(U i).left_inv hi]
  filter_upwards [h'.preimage_mem_nhds ((U i).open_source.mem_nhds h₁),
    h'.preimage_mem_nhds ((U j).open_source.mem_nhds h₂)] with z hz hz'
  exact congrArg (fun K : Frame => K a b)
    (tri_change (T j _) (T i _) (hT j _ hz') (hT i _ hz) (2*z.1))

open Complex

lemma logarithm {s : Set B} (ho : IsOpen s) {f : B → ℂ}
    (hf : ContinuousOn f s) {x : B} (hx : x ∈ s) (hn : f x ≠ 0) :
    ∃ (w : Set B) (l : B → ℂ), IsOpen w ∧ x ∈ w ∧ w ⊆ s ∧
      ContinuousOn l w ∧ ∀ y ∈ w, exp (l y) = f y := by
  let g := fun y => f y / f x
  have hc : ContinuousOn g s := hf.div_const _
  let w := s ∩ g ⁻¹' slitPlane
  refine ⟨w,fun y => log (g y) + log (f x),hc.isOpen_inter_preimage ho isOpen_slitPlane,
    ⟨hx,?_⟩,inter_subset_left,?_,?_⟩
  · change f x / f x ∈ slitPlane
    rw [div_self hn]
    exact one_mem_slitPlane
  · intro y hy
    exact ((differentiableAt_log hy.2).continuousAt.comp_continuousWithinAt
      ((hc.mono (show w ⊆ s from inter_subset_left)) y hy)).add continuousWithinAt_const
  intro y hy
  rw [exp_add,exp_log (slitPlane_ne_zero hy.2),exp_log hn]
  exact div_mul_cancel₀ _ hn

lemma diff_log {f : Space 3 → ℂ} {z : Space 3} (h : ContinuousAt f z)
    (he : DifferentiableAt ℂ (fun y => exp (f y)) z) :
    DifferentiableAt ℂ f z := by
  let g := fun y => exp (f y) / exp (f z)
  have hg : DifferentiableAt ℂ g z := by
    simp only [g,div_eq_mul_inv]
    exact he.mul (differentiableAt_const _)
  have hz : g z ∈ slitPlane := by
    unfold g
    rw [div_self (exp_ne_zero _)]
    exact one_mem_slitPlane
  have hh : ContinuousAt (fun y => (f y - f z).im) z :=
    continuous_im.continuousAt.comp (h.sub continuousAt_const)
  have ha : (f z - f z).im ∈ Ioo (-Real.pi) Real.pi := by simp [Real.pi_pos]
  apply (((differentiableAt_log hz).comp z hg).add (differentiableAt_const (f z))).congr_of_eventuallyEq
  filter_upwards [hh.preimage_mem_nhds (isOpen_Ioo.mem_nhds ha)] with y hy
  change f y = log (exp (f y) / exp (f z)) + f z
  rw [← exp_sub,log_exp hy.1 hy.2.le,sub_add_cancel]

open Complex

lemma diagonal_exp (f g : Fin 2 → ℂ) (t : ℂ) :
    Matrix.diagonal (fun a => exp (t * f a)) * (Matrix.diagonal (fun a => exp (t * g a)))⁻¹ =
      Matrix.diagonal (fun a => exp (t * (f a - g a))) := by
  have h : (Matrix.diagonal (fun a => exp (t * g a)))⁻¹ =
      Matrix.diagonal (fun a => exp (-(t * g a))) := by
    apply Matrix.inv_eq_right_inv
    simp only [Matrix.diagonal_mul_diagonal,← exp_add,add_neg_cancel,exp_zero,Matrix.diagonal_one]
  simp only [h,Matrix.diagonal_mul_diagonal,← exp_add,mul_add,mul_neg,sub_eq_add_neg]

lemma overlap_log (ht : BundleFrames U T)
    (L : B → B → Fin 2 → ℂ)
    (hc : ∀ i a, ContinuousOn (fun x => L i x a) (U i).source)
    (he : ∀ i x, x ∈ (U i).source → T i x = Matrix.diagonal (fun a => exp (L i x a)))
    (i j x : B) (hi : x ∈ (U i).source) (hj : x ∈ (U j).source) (a : Fin 2) :
    DifferentiableAt ℂ (fun z => L j ((U i).symm z) a - L i ((U i).symm z) a) (U i x) := by
  have h := (U i).continuousAt_symm ((U i).map_source hi)
  have h₁ : (U i).symm (U i x) ∈ (U i).source := by rwa [(U i).left_inv hi]
  have h₂ : (U i).symm (U i x) ∈ (U j).source := by rwa [(U i).left_inv hi]
  apply diff_log
  · exact (((hc j a).continuousAt ((U j).open_source.mem_nhds h₂)).comp h).sub
      (((hc i a).continuousAt ((U i).open_source.mem_nhds h₁)).comp h)
  apply (ht.2 i j x hi hj a a).congr_of_eventuallyEq
  filter_upwards [h.preimage_mem_nhds ((U i).open_source.mem_nhds h₁),
    h.preimage_mem_nhds ((U j).open_source.mem_nhds h₂)] with z hz hz'
  have ee := diagonal_exp (L j ((U i).symm z)) (L i ((U i).symm z)) 1
  simp only [one_mul] at ee
  simp only [he j _ hz',he i _ hz,ee,Matrix.diagonal_apply_eq]

open Complex

theorem contract (hv : Projective v) (ht : BundleFrames U T)
    (hA : Projectivizes u v T U A) (L : B → B → Fin 2 → ℂ)
    (hc : ∀ i a, ContinuousOn (fun x => L i x a) (U i).source)
    (he : ∀ i x, x ∈ (U i).source → T i x = Matrix.diagonal (fun a => exp (L i x a))) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧ Direct A A₀ := by
  obtain ⟨A₀,h₀⟩ := product u v hv U (fun i => (ht.1 i).1) hA.2.1
  let M := fun (i : B) (t : ℂ) (x : B) => Matrix.diagonal (fun a => exp (2*t * L i x a))
  refine ⟨A₀,h₀,path hv ht (one_frames ht) hA h₀ M ?_ ?_ ?_ ?_ ?_⟩
  · intro i
    apply continuous_frame
    intro a b
    by_cases h : a = b
    · subst b
      simp only [M,Matrix.diagonal_apply_eq]
      exact ((continuous_const.mul continuous_fst).continuousOn.mul
        ((hc i a).comp continuous_snd.continuousOn (fun _ h => h))).cexp
    · simp only [M,Matrix.diagonal_apply_ne _ h]
      exact continuousOn_const
  · intro i t x hx
    unfold M
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => exp_ne_zero _
  · intro i j x hi hj t a b
    simp only [M,diagonal_exp]
    by_cases h : a = b
    · subst b
      simp only [Matrix.diagonal_apply_eq]
      have h := (overlap_log ht L hc he i j x hi hj a).comp (f := Prod.snd)
        (t,U i x) differentiableAt_snd
      exact (((differentiableAt_const _).mul differentiableAt_fst).mul h).cexp
    · simp only [Matrix.diagonal_apply_ne _ h]
      exact differentiableAt_const _
  · intro i x hx
    rw [he i x hx]
    norm_num [M]
  · intro i x _
    simp [M]

lemma shrink (ht : BundleFrames U T)
    (hu : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (w : B → Set B) (hw : ∀ i, IsOpen (w i)) (hx : ∀ i, i ∈ w i) :
    ∃ U' : B → OpenPartialHomeomorph B (Space 3), BundleFrames U' T ∧
      (∀ i, ∃ j, ∀ x ∈ (U' i).source, u x j ≠ 0 ∧ U' i x = ratios (u x) j) ∧
      (∀ i x, x ∈ (U' i).source ↔ x ∈ (U i).source ∧ x ∈ w i) ∧
      (∀ i x, U' i x = U i x) ∧ (∀ i z, (U' i).symm z = (U i).symm z) := by
  let U' := fun i => (U i).restrOpen (w i) (hw i)
  have h (i x : B) : x ∈ (U' i).source ↔ x ∈ (U i).source ∧ x ∈ w i := by
    unfold U'
    rw [OpenPartialHomeomorph.restrOpen_source]
    rfl
  refine ⟨U',⟨?_,?_⟩,?_,h,fun _ _ => rfl,fun _ _ => rfl⟩
  · intro i
    exact ⟨(h i i).mpr ⟨(ht.1 i).1,hx i⟩,(ht.1 i).2.1.mono (fun y hy => ((h i y).mp hy).1),
      fun x hy => (ht.1 i).2.2 _ ((h i x).mp hy).1⟩
  · intro i j x hi hj
    exact ht.2 i j x ((h i x).mp hi).1 ((h j x).mp hj).1
  intro i
  obtain ⟨j,hj⟩ := hu i
  exact ⟨j,fun x hy => hj x ((h i x).mp hy).1⟩

lemma enlarge {N : B → B → Frame}
    (hu : ∀ i, ∃ j, ∀ x ∈ (U i).source, u x j ≠ 0 ∧ U i x = ratios (u x) j)
    (hs : ∀ i, (U' i).source ⊆ (U i).source) (he : ∀ i x, U' i x = U i x)
    (h : Projectivizes u v N U' A) : Projectivizes u v N U A := by
  refine ⟨h.1,hu,fun a => ?_⟩
  obtain ⟨i,j,hj⟩ := h.2.2 a
  refine ⟨i,j,fun p hp => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hj p hp
  exact ⟨hs i h₁,h₂,by rwa [he] at h₃⟩

open Complex

lemma log_entries (ht : BundleFrames U T)
    (hT : ∀ i x, x ∈ (U i).source → T i x 1 0 = 0) (i : B) :
    ∃ (w : Set B) (L : B → Fin 2 → ℂ), IsOpen w ∧ i ∈ w ∧
      (∀ a, ContinuousOn (fun x => L x a) w) ∧
      ∀ x ∈ w, ∀ a, exp (L x a) = T i x a a := by
  have h := (ht.1 i).1
  have hn := (ht.1 i).2.2 i h
  rw [Matrix.det_fin_two,hT i i h,mul_zero,sub_zero] at hn
  obtain ⟨s,f,hs,his,_,hf,ef⟩ := logarithm (U i).open_source
    (entry (ht.1 i).2.1 0 0) h (left_ne_zero_of_mul hn)
  obtain ⟨t,g,hg,hit,_,hh,eg⟩ := logarithm (U i).open_source
    (entry (ht.1 i).2.1 1 1) h (right_ne_zero_of_mul hn)
  refine ⟨s ∩ t,fun x => ![f x,g x],hs.inter hg,⟨his,hit⟩,?_,?_⟩
  · intro a
    fin_cases a
    · exact hf.mono inter_subset_left
    · exact hh.mono inter_subset_right
  intro x hx a
  fin_cases a
  · exact ef x hx.1
  · exact eg x hx.2

theorem triangular (hv : Projective v) (ht : BundleFrames U T)
    (hA : Projectivizes u v T U A)
    (hT : ∀ i x, x ∈ (U i).source → T i x 1 0 = 0) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  choose w L hw hx hc he using log_entries ht hT
  obtain ⟨U',ht',hu,hs,ec,_⟩ := shrink ht hA.2.1 w hw hx
  have hh (i : B) : (U' i).source ⊆ (U i).source := fun x h => ((hs i x).mp h).1
  obtain ⟨A',hA'⟩ := atlas hv hu ht'
  have ha := same_frames hv hA (enlarge hA.2.1 hh ec hA') ht
  obtain ⟨S,A'',hS,hA'',hb,hD⟩ := diagonalize hv ht' hA'
    (fun i x h => hT i x (hh i h))
  have hl (i : B) (a : Fin 2) : ContinuousOn (fun x => L i x a) (U' i).source :=
    (hc i a).mono (fun x h => ((hs i x).mp h).2)
  have hd (i x : B) (h : x ∈ (U' i).source) :
      S i x = Matrix.diagonal (fun a => exp (L i x a)) := by
    ext a b
    rw [hD,Matrix.diagonal_apply,he i x ((hs i x).mp h).2]
    fin_cases a <;> fin_cases b <;> simp
  obtain ⟨A₀,h₀,hc'⟩ := contract hv hS hA'' L hl hd
  exact ⟨A₀,enlarge hA.2.1 hh ec h₀,.trans _ _ _ (.rel _ _ ha)
    (.trans _ _ _ (.rel _ _ hb) (.rel _ _ hc'))⟩

end ProjectiveFlag

/-!
# One projective direction suffices

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.
Depends on WikiProjectiveFlag.

Suppose there is a continuous nowhere-zero field of vectors in the
topological frame which projectivizes to a holomorphic section. Complete
it to a continuous frame using the conjugate perpendicular vector.
A holomorphic elimination on small neighborhoods triangularizes these
frames. Then apply the two disk deformations of ProjectiveFlag.triangular.
Only the projective ratios need to be holomorphic.
-/

namespace ProjectiveDirection
open OMA.S_mo_179573 Set ProjectiveDeformation ProjectiveDisk ProjectiveFlag
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
variable {u : B → Space 4} {v : F → Space 2}
  {T S : B → B → Frame} {U U' : B → OpenPartialHomeomorph B (Space 3)}
  {A A' : Atlas (B × F)}
  {M : B → ℂ → B → Frame} {W : FamilyCharts (B × F)}

lemma prod_diff (M N : Space 3 → Frame) (z : Space 3)
    (hM : ∀ a b, DifferentiableAt ℂ (fun w => M w a b) z)
    (hN : ∀ a b, DifferentiableAt ℂ (fun w => N w a b) z) (a b : Fin 2) :
    DifferentiableAt ℂ (fun w => (M w * N w) a b) z := by
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hM a 0).mul (hN 0 b)).add ((hM a 1).mul (hN 1 b))

theorem reframe (hv : Projective v) (ht : BundleFrames U T)
    (hA : Projectivizes u v T U A) (P : B → Frame)
    (hc : Continuous P) (hn : ∀ x, (P x).det ≠ 0) (H : B → B → Frame)
    (hh : ∀ i, ContinuousOn (H i) (U i).source)
    (he : ∀ i x, x ∈ (U i).source → (H i x).det ≠ 0)
    (hd : ∀ i x, x ∈ (U i).source → ∀ a b,
      DifferentiableAt ℂ (fun z => H i ((U i).symm z) a b) (U i x)) :
    let S := fun i x => H i x * T i x * P x
    BundleFrames U S ∧
      ∃ A' : Atlas (B × F), Projectivizes u v S U A' ∧ Direct A A' := by
  let S := fun i x => H i x * T i x * P x
  have hp (x : B) := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hn x))
  have hg (i j x : B) (hi : x ∈ (U i).source) (hj : x ∈ (U j).source) (a b : Fin 2) :
      DifferentiableAt ℂ (fun z => let y := (U i).symm z
        (S j y * (P y)⁻¹ * (T i y)⁻¹) a b) (U i x) := by
    have hj' (r s : Fin 2) := matrix_entry_change hA.2.1 i j x hi hj
      (fun y => H j y r s) (hd j x hj r s)
    simp only [S,Matrix.mul_assoc,hp,one_mul]
    exact prod_diff (fun z => H j ((U i).symm z))
      (fun z => T j ((U i).symm z) * (T i ((U i).symm z))⁻¹)
      _ hj' (ht.2 i j x hi hj) a b
  have hd' (i x : B) (hi : x ∈ (U i).source) :=
    inv_diff (fun z => H i ((U i).symm z)) _ (hd i x hi)
      (by rw [(U i).left_inv hi];exact he i x hi)
  have hs : BundleFrames U S := by
    constructor
    · intro i
      refine ⟨(ht.1 i).1,((hh i).mul (ht.1 i).2.1).mul hc.continuousOn,fun x hx => ?_⟩
      simp only [S,Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero (he i x hx) ((ht.1 i).2.2 x hx)) (hn x)
    intro i j x hi hj a b
    have h := prod_diff (fun z => let y := (U i).symm z
        S j y * (P y)⁻¹ * (T i y)⁻¹) (fun z => (H i ((U i).symm z))⁻¹)
      _ (hg i j x hi hj) (hd' i x hi) a b
    simpa only [S,Matrix.mul_inv_rev,Matrix.mul_assoc] using h
  obtain ⟨A',hA'⟩ := atlas hv hA.2.1 hs
  refine ⟨hs,A',hA',gauge hv hA' hA hs ht P hc hn ?_ hg⟩
  intro i j x hi hj a b
  have h := prod_diff (fun z => T j ((U i).symm z) * (T i ((U i).symm z))⁻¹)
    (fun z => (H i ((U i).symm z))⁻¹) _ (ht.2 i j x hi hj) (hd' i x hi) a b
  simpa only [S,Matrix.mul_inv_rev,Matrix.mul_assoc,← Matrix.mul_assoc (P _) _ _,hp,one_mul] using h

open Complex

lemma complete_column (s : B → Space 2) (hs : Continuous s) (hn : ∀ x, s x ≠ 0) :
    ∃ P : B → Frame, Continuous P ∧ (∀ x, (P x).det ≠ 0) ∧
      ∀ x (N : Frame) a, (N * P x) a 0 = N.mulVec (s x) a := by
  let P := fun x => !![s x 0,-starRingEnd ℂ (s x 1);s x 1,starRingEnd ℂ (s x 0)]
  refine ⟨P,?_,?_,?_⟩
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact (continuous_apply (0 : Fin 2)).comp (f := s) hs
    · exact (continuous_conj.comp ((continuous_apply _).comp hs)).neg
    · exact (continuous_apply (1 : Fin 2)).comp (f := s) hs
    · exact continuous_conj.comp ((continuous_apply _).comp hs)
  · intro x
    have he : (P x).det = ((normSq (s x 0) + normSq (s x 1) : ℝ) : ℂ) := by
      simp [P,Matrix.det_fin_two,neg_mul,mul_comm (starRingEnd ℂ (s x 1)),mul_conj]
    rw [he,ofReal_ne_zero]
    intro h
    have h₀ := normSq_nonneg (s x 0)
    have h₁ := normSq_nonneg (s x 1)
    apply hn x
    ext i
    fin_cases i
    · exact normSq_eq_zero.mp (by linarith : normSq (s x 0) = 0)
    · exact normSq_eq_zero.mp (by linarith : normSq (s x 1) = 0)
  intro x N a
  simp [P,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

lemma eliminate (U : OpenPartialHomeomorph B (Space 3))
    (N : B → Frame) (x : B) (hx : x ∈ U.source)
    (hc : ContinuousOn N U.source) (hn : (N x).det ≠ 0)
    (hd : ∀ y ∈ U.source, ∀ a b : Fin 2, N y b 0 ≠ 0 →
      DifferentiableAt ℂ (fun z => N (U.symm z) a 0 / N (U.symm z) b 0) (U y)) :
    ∃ (w : Set B) (H : B → Frame), IsOpen w ∧ x ∈ w ∧ ContinuousOn H w ∧
      ∀ y ∈ w, (H y).det ≠ 0 ∧ (H y * N y) 1 0 = 0 ∧ ∀ a b,
        DifferentiableAt ℂ (fun z => H (U.symm z) a b) (U y) := by
  have hne : ∃ j, N x j 0 ≠ 0 := by
    by_contra! hf
    exact hn (by simp [Matrix.det_fin_two,hf])
  obtain ⟨j,hj⟩ := hne
  let w := U.source ∩ (fun y => N y j 0) ⁻¹' ({0}ᶜ : Set ℂ)
  let f := fun y => N y j.rev 0 / N y j 0
  let H := fun y => if j = 0 then (!![1,0;-f y,1] : Frame) else !![0,1;1,-f y]
  have hs : w ⊆ U.source := inter_subset_left
  have hf : ContinuousOn f w :=
    ((entry hc _ _).mono hs).div ((entry hc _ _).mono hs) (fun _ h => h.2)
  refine ⟨w,H,(entry hc j 0).isOpen_inter_preimage U.open_source isOpen_compl_singleton,
    ⟨hx,hj⟩,?_,?_⟩
  · apply continuous_frame
    intro a b
    by_cases hj' : j = 0 <;> fin_cases a <;> fin_cases b <;> simp [H,hj'] <;>
      first | exact hf.neg | exact continuousOn_const
  intro y hy
  have hy' : N y j 0 ≠ 0 := hy.2
  refine ⟨?_,?_,?_⟩
  · by_cases h : j = 0 <;> simp [H,h,Matrix.det_fin_two]
  · unfold H f
    fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Fin.rev,neg_mul] at hy' ⊢ <;>
      rw [div_mul_cancel₀ _ hy'] <;> simp
  intro a b
  have h : DifferentiableAt ℂ (fun z => f (U.symm z)) (U y) := hd y hy.1 _ _ hy'
  by_cases hj' : j = 0 <;> fin_cases a <;> fin_cases b <;> simp [H,hj'] <;>
    exact h

theorem direction (hv : Projective v) (ht : BundleFrames U T)
    (hA : Projectivizes u v T U A) (s : B → Space 2) (hs : Continuous s) (hn : ∀ x, s x ≠ 0)
    (hd : ∀ i x, x ∈ (U i).source → ∀ a b : Fin 2, (T i x).mulVec (s x) b ≠ 0 →
      DifferentiableAt ℂ (fun z =>
        let y := (U i).symm z
        (T i y).mulVec (s y) a / (T i y).mulVec (s y) b) (U i x)) :
    ∃ A₀ : Atlas (B × F), Projectivizes u v (fun _ _ => 1) U A₀ ∧
        Relation.EqvGen Direct A A₀ := by
  obtain ⟨P,hc,hp,ep⟩ := complete_column s hs hn
  let N := fun i x => T i x * P x
  have h (i : B) : ∃ (w : Set B) (H : B → Frame), IsOpen w ∧ i ∈ w ∧ ContinuousOn H w ∧
      ∀ y ∈ w, (H y).det ≠ 0 ∧ (H y * N i y) 1 0 = 0 ∧ ∀ a b,
        DifferentiableAt ℂ (fun z => H ((U i).symm z) a b) (U i y) := by
    refine eliminate (U i) (N i) i (ht.1 i).1 ((ht.1 i).2.1.mul hc.continuousOn) ?_ ?_
    · unfold N
      rw [Matrix.det_mul]
      exact mul_ne_zero ((ht.1 i).2.2 i (ht.1 i).1) (hp i)
    simp only [N,ep]
    exact hd i
  choose w H hw hx hH he using h
  obtain ⟨U',ht',hu,hU,ec,ed⟩ := shrink ht hA.2.1 w hw hx
  have hh (i : B) : (U' i).source ⊆ (U i).source := fun x h => ((hU i x).mp h).1
  have hh' (i : B) : (U' i).source ⊆ w i := fun x h => ((hU i x).mp h).2
  obtain ⟨A',hA'⟩ := atlas hv hu ht'
  have ha := same_frames hv hA (enlarge hA.2.1 hh ec hA') ht
  obtain ⟨hS,A'',hA'',hb⟩ := reframe hv ht' hA' P hc hp H
    (fun i => (hH i).mono (hh' i)) (fun i x h => (he i x (hh' i h)).1) (by
      intro i x h a b
      simp only [ec,ed]
      exact (he i x (hh' i h)).2.2 a b)
  obtain ⟨A₀,h₀,h₁⟩ := triangular hv hS hA'' (by
    intro i x h
    rw [Matrix.mul_assoc]
    exact (he i x (hh' i h)).2.1)
  exact ⟨A₀,enlarge hA.2.1 hh ec h₀,.trans _ _ _ (.rel _ _ ha)
    (.trans _ _ _ (.rel _ _ hb) h₁)⟩

end ProjectiveDirection

theorem OMA.solution : OMA.R_mo_179573_R1.H3 := by
  intro B F _ _ u v hv U T A ht hA
  exact ProjectiveDirection.direction hv ht hA
