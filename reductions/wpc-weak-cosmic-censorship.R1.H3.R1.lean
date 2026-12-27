import OMAReductions.R_wpc_weak_cosmic_censorship_R1

-- Reduction wpc-weak-cosmic-censorship.R1.H3.R1 of step wpc-weak-cosmic-censorship.R1.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_wpc_weak_cosmic_censorship_R1_H3_R1

open OMA.S_wpc_weak_cosmic_censorship
open Set Filter MeasureTheory Topology

/-- A compact set of crossing labels over the initial boundary. At each
label the incoming ray continues for the prescribed additional affine
length. Neither uniqueness nor a continuous choice of labels is required. -/
def H1 : Prop :=
  ∀ M : SmoothManifold3,
    let AF := {d : VacuumInitialData M | IsAsymptoticallyFlat d}
    ∀ (R : ℝ), 0 < R → ∀ U : Set AF, IsOpen U → U.Nonempty →
      ∃ V : Set AF, V ⊆ U ∧ IsOpen V ∧ V.Nonempty ∧
        ∀ d ∈ V, ∀ D : GloballyHyperbolicVacuumDev d.1, IsMaximalGHD D →
          ∀ B₀ : InitialDomain M,
            let S := outgoingBoundary D B₀
            IsGeneratedBoundary D B₀ true S →
            (∀ p I γ, IsNullGenerator D B₀ true S p I γ → ¬ BddAbove I) →
            ∃ B : InitialDomain M, closure B₀.region ⊆ B.region ∧
              let T := incomingBoundary D B
              IsGeneratedBoundary D B false T ∧
              ∃ K : Set ((frontier B.region) × ℝ), IsCompact K ∧
                (∀ p, ∃ t, (p,t) ∈ K) ∧
                ∀ (p : frontier B.region) t, (p,t) ∈ K →
                  ∀ I γ, IsNullGenerator D B false T p.val I γ →
                    t ∈ I ∧ γ t ∈ S ∧ t+R ∈ I

/-- An incoming generator from the outer domain cannot meet the
complete outgoing boundary at two distinct interior times. -/
def H2 : Prop :=
  ∀ (M : SmoothManifold3) (d : VacuumInitialData M), IsAsymptoticallyFlat d →
    ∀ D : GloballyHyperbolicVacuumDev d, IsMaximalGHD D →
    ∀ B₀ B : InitialDomain M, closure B₀.region ⊆ B.region →
      let S := outgoingBoundary D B₀
      let T := incomingBoundary D B
      IsGeneratedBoundary D B₀ true S →
      (∀ p I γ, IsNullGenerator D B₀ true S p I γ → ¬ BddAbove I) →
      IsGeneratedBoundary D B false T →
      ∀ p I γ, IsNullGenerator D B false T p I γ →
        ∀ t ∈ I, γ t ∈ S → (∃ t' ∈ I, t < t') →
        ∀ u ∈ I, γ u ∈ S → (∃ u' ∈ I, u < u') → t = u

/-- A compact collar lying strictly before the incoming cut times.
Its parametrization is one-to-one, and the portion before its far
edge is relatively open in the incoming boundary. -/
def H3 : Prop :=
  ∀ (M : SmoothManifold3) (d : VacuumInitialData M), IsAsymptoticallyFlat d →
    ∀ D : GloballyHyperbolicVacuumDev d, IsMaximalGHD D →
    ∀ B : InitialDomain M,
      let T := incomingBoundary D B
      IsGeneratedBoundary D B false T →
      ∀ a : (frontier B.region) → ℝ, Continuous a → (∀ p, 0 < a p) →
        (∀ (p : frontier B.region) I γ, IsNullGenerator D B false T p.val I γ → a p + 1 ∈ I) →
        ∃ F : (frontier B.region) × Icc (0 : ℝ) 1 → T, Continuous F ∧
          Function.Injective F ∧ IsOpen (F '' {z | z.2.val < 1}) ∧
          ∀ (p : frontier B.region) I γ, IsNullGenerator D B false T p.val I γ →
            ∀ u : Icc (0 : ℝ) 1, (F (p,u)).val = γ (u.val * a p)

/-- The arctangent transition has cost independent of the time h at which
the generator hits its cut. The derivative is nonnegative, so integrating
the pointwise bound only costs the total increase of the profile. -/
lemma transition (n h L : ℝ) (hn : 0 ≤ n) (hh : 0 ≤ h) (hl : 16*n+1 ≤ L)
    (g : ℝ → ℝ)
    (agree : ∀ x ∈ Icc 0 (h+L), g x = 2 * Real.arctan ((x-h)/L)) :
    g 0 ≤ 0 ∧ 1 ≤ g (h+L) ∧ ∃ v : ℝ → ℝ,
      (∀ x ∈ Ioo 0 (h+L), HasDerivAt g (v x) x) ∧
      IntervalIntegrable v volume 0 (h+L) ∧
      IntervalIntegrable (fun x => v x ^ 2) volume 0 (h+L) ∧
      n * (∫ x in (0 : ℝ)..(h+L), v x ^ 2) ≤ 1 := by
  have pos : 0 < L := by linarith
  have endpos : 0 ≤ h+L := by linarith
  let u := fun x : ℝ => (x-h)/L
  let G := fun x : ℝ => 2 * Real.arctan (u x)
  let v := fun x : ℝ => 2 * (1/(1+(u x)^2) * (1/L))
  have diff (x : ℝ) : HasDerivAt G (v x) x :=
    ((((hasDerivAt_id' x).sub_const h).div_const L).arctan).const_mul 2
  have vc : Continuous v := by
    have d (x : ℝ) : 1+(u x)^2 ≠ 0 := by positivity
    have uc : Continuous u := (continuous_id.sub continuous_const).div_const L
    exact continuous_const.mul ((continuous_const.div
      (continuous_const.add (uc.pow 2)) d).mul continuous_const)
  have vi := vc.intervalIntegrable (μ := volume) 0 (h+L)
  have sqi := (vc.pow 2).intervalIntegrable (μ := volume) 0 (h+L)
  have endval : G (h+L) = Real.pi / 2 := by
    dsimp [G,u]
    rw [add_sub_cancel_left,div_self pos.ne',Real.arctan_one]
    ring
  refine ⟨?_,?_,v,?_,vi,sqi,?_⟩
  · rw [agree 0 ⟨le_rfl,endpos⟩]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.arctan_le_zero.mpr
      (div_nonpos_of_nonpos_of_nonneg (by linarith) pos.le))
  · rw [agree _ ⟨endpos,le_rfl⟩]
    change 1 ≤ G (h+L)
    rw [endval]
    linarith [Real.pi_gt_three]
  · intro x hx
    apply (diff x).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact agree y ⟨hy.1.le,hy.2.le⟩
  · have point (x : ℝ) : n * v x ^ 2 ≤ (1/8) * v x := by
      have u0 : 0 < 1 + (u x)^2 := by positivity
      have d : 1 / (1+(u x)^2) ≤ 1 := (div_le_iff₀ u0).mpr (by nlinarith [sq_nonneg (u x)])
      have m : v x ≤ 2/L := by
        dsimp [v]
        calc
          _ ≤ 2 * (1 * (1/L)) := by gcongr
          _ = 2/L := by ring
      have v0 : 0 ≤ v x := by dsimp [v]; positivity
      rw [sq,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ v0
      apply (mul_le_mul_of_nonneg_left m hn).trans
      rw [← mul_div_assoc]
      exact (div_le_iff₀ pos).mpr (by linarith)
    have mono := intervalIntegral.integral_mono_on endpos (sqi.const_mul n)
      (vi.const_mul (1/8:ℝ)) (fun x _ => point x)
    have cont : Continuous G := continuous_iff_continuousAt.mpr fun x => (diff x).continuousAt
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le endpos cont.continuousOn
        (fun x _ => diff x) vi,endval] at mono
    have low : -Real.pi < G 0 := by
      dsimp [G]
      linarith [Real.neg_pi_div_two_lt_arctan (u 0)]
    apply mono.trans
    linarith [Real.pi_lt_four]

/-- A compact, single-valued relation on a Hausdorff parameter space
with a point over every parameter is the graph of a continuous map. -/
lemma compact_section {P : Type} [TopologicalSpace P] [T2Space P]
    (K : Set (P × ℝ)) (ck : IsCompact K)
    (cover : ∀ p : P, ∃ t, (p,t) ∈ K)
    (uniq : ∀ p t u, (p,t) ∈ K → (p,u) ∈ K → t = u) :
    ∃ h : P → ℝ, Continuous h ∧ ∀ p, (p,h p) ∈ K := by
  choose h hh using cover
  refine ⟨h,continuous_iff_isClosed.mpr ?_,hh⟩
  intro Z cl
  have eq : h ⁻¹' Z = Prod.fst '' (K ∩ Prod.snd ⁻¹' Z) := by
    ext p
    constructor
    · intro hp
      exact ⟨(p,h p),⟨hh p,hp⟩,rfl⟩
    · rintro ⟨⟨q,t⟩,⟨k,z⟩,rfl⟩
      change h q ∈ Z
      rw [uniq q _ _ (hh q) k]
      exact z
  rw [eq]
  exact ((ck.inter_right (cl.preimage continuous_snd)).image continuous_fst).isClosed

/-- A continuous profile on a compact collar descends through its
parametrization. The far edge has one common value, used everywhere else. -/
lemma glue {Z X : Type} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace X] [T2Space X]
    (F : Z → X) (cf : Continuous F) (inj : Function.Injective F)
    (inside : Set Z) (op : IsOpen (F '' inside))
    (v : Z → ℝ) (cv : Continuous v) (c : ℝ) (edge : ∀ z ∉ inside, v z = c) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ z, f (F z) = v z) ∧
      ∀ x ∉ range F, f x = c := by
  classical
  let f : X → ℝ := fun x => if h : x ∈ range F then v h.choose else c
  have val (z : Z) : f (F z) = v z := by
    dsimp [f]
    rw [dif_pos (mem_range_self z)]
    congr 1
    exact inj (Exists.choose_spec (mem_range_self z))
  have off (x : X) (hx : x ∉ range F) : f x = c := by unfold f; rw [dif_neg hx]
  have outside (x : X) (hx : x ∉ F '' inside) : f x = c := by
    by_cases mem : x ∈ range F
    · obtain ⟨z,rfl⟩ := mem
      rw [val]
      exact edge z (fun h => hx ⟨z,h,rfl⟩)
    · exact off x mem
  refine ⟨f,continuous_iff_isClosed.mpr ?_,val,off⟩
  intro s hs
  have cl := ((hs.preimage cv).isCompact.image cf).isClosed
  have sub : F '' (v ⁻¹' s) ⊆ f ⁻¹' s := by
    rintro _ ⟨z,hz,rfl⟩
    exact mem_preimage.mpr ((val z).symm ▸ (show v z ∈ s from hz))
  have on (x : X) (h : x ∈ f ⁻¹' s) (r : x ∈ range F) : x ∈ F '' (v ⁻¹' s) := by
    obtain ⟨z,rfl⟩ := r
    exact ⟨z,mem_preimage.mpr ((val z) ▸ (show f (F z) ∈ s from h)),rfl⟩
  by_cases hc : c ∈ s
  · have eq : f ⁻¹' s = F '' (v ⁻¹' s) ∪ (F '' inside)ᶜ := by
      apply Subset.antisymm
      · intro x hx
        by_cases h : x ∈ F '' inside
        · obtain ⟨z,_,rfl⟩ := h
          exact .inl (on _ hx (mem_range_self z))
        · exact .inr h
      · apply union_subset sub
        intro x h
        change f x ∈ s
        rw [outside x h]
        exact hc
    rw [eq]
    exact cl.union op.isClosed_compl
  · have eq : f ⁻¹' s = F '' (v ⁻¹' s) := by
      refine Subset.antisymm (fun x h => on x h ?_) sub
      by_contra hx
      exact hc (off x hx ▸ (show f x ∈ s from h))
    rwa [eq]

/-- Glue the signed affine profiles intrinsically on a collar, extending
by their shared terminal level. No choice of time coordinate off the collar
is needed. -/
lemma collar_profile {P X : Type} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [T2Space X] (T S : Set X)
    (h : P → ℝ) (hc : Continuous h) (L : ℝ) (lp : 0 < L)
    (F : P × Icc (0 : ℝ) 1 → T) (cf : Continuous F) (inj : Function.Injective F)
    (op : IsOpen (F '' {z | z.2.val < 1}))
    (cuts : ∀ p (u : Icc (0 : ℝ) 1), u.val * (h p + L) = h p → (F (p,u)).val ∈ S) :
    ∃ f : X → ℝ, ContinuousOn f T ∧ (∀ q ∈ T, f q = 0 → q ∈ S) ∧
      ∀ (p : P) (u : Icc (0 : ℝ) 1),
        f (F (p,u)).val = 2 * Real.arctan ((u.val * (h p + L) - h p)/L) := by
  classical
  let v := fun z : P × Icc (0 : ℝ) 1 =>
    2 * Real.arctan ((z.2.val * (h z.1 + L) - h z.1)/L)
  have cv : Continuous v := by
    have ch : Continuous (fun z : P × Icc (0 : ℝ) 1 => h z.1) := hc.comp continuous_fst
    have cu : Continuous (fun z : P × Icc (0 : ℝ) 1 => z.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact continuous_const.mul (Real.continuous_arctan.comp
      (((cu.mul (ch.add continuous_const)).sub ch).div_const L))
  have edge (z : P × Icc (0 : ℝ) 1) (hz : ¬z.2.val < 1) : v z = Real.pi / 2 := by
    have e := le_antisymm z.2.property.2 (le_of_not_gt hz)
    dsimp [v]
    rw [e,one_mul,add_sub_cancel_left,div_self lp.ne',Real.arctan_one]
    ring
  obtain ⟨a,ca,val,off⟩ := glue F cf inj {z | z.2.val < 1} op v cv (Real.pi/2) edge
  let f := fun x : X => if mem : x ∈ T then a ⟨x,mem⟩ else 0
  have fa (x : T) : f x.val = a x := by unfold f; rw [dif_pos x.property]
  have eq : T.domRestrict f = a := funext fa
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr (eq.symm ▸ ca),?_,?_⟩
  · intro q mem zero
    have z : a ⟨q,mem⟩ = 0 := (fa ⟨q,mem⟩).symm.trans zero
    suffices ∀ y : T, a y = 0 → y.val ∈ S from this ⟨q,mem⟩ z
    intro y hy
    by_cases hyf : y ∈ range F
    · obtain ⟨⟨p,u⟩,rfl⟩ := hyf
      rw [val] at hy
      apply cuts p u
      dsimp [v] at hy
      have hz := Real.arctan_eq_zero_iff.mp (mul_eq_zero.mp hy |>.resolve_left (by norm_num))
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right lp.ne')
    · rw [off y hyf] at hy
      linarith [Real.pi_pos]
  · intro p u
    rw [fa,val]


theorem main : H1 → H2 → H3 → OMA.R_wpc_weak_cosmic_censorship_R1.H3 := by
  intro cuts unique flow M AF n U op nonempty
  let L : ℝ := 16*(n : ℝ)+1
  have lp : 0 < L := by unfold L; positivity
  have rp : 0 < L+1 := by linarith
  obtain ⟨V,sub,vo,vne,hV⟩ := cuts M (L+1) rp U op nonempty
  refine ⟨V,sub,vo,vne,?_⟩
  intro d mem D maximal B₀ S out complete
  obtain ⟨B,inc,gen,K,ck,cover,label⟩ := hV d mem D maximal B₀ out complete
  let T := incomingBoundary D B
  let P := frontier B.region
  have compact : IsCompact P :=
    B.compactClosure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  letI : CompactSpace P := isCompact_iff_compactSpace.mp compact
  have same (p : P) (t u : ℝ) (ht : (p,t) ∈ K) (hu : (p,u) ∈ K) : t = u := by
    obtain ⟨I,γ,ray⟩ := gen.1 p.val p.property
    obtain ⟨it,st,et⟩ := label p t ht I γ ray
    obtain ⟨iu,su,eu⟩ := label p u hu I γ ray
    exact unique M d.val d.property D maximal B₀ B inc out complete gen p.val I γ ray
      t it st ⟨_,et,by linarith⟩ u iu su ⟨_,eu,by linarith⟩
  obtain ⟨h,hc,sectionK⟩ := compact_section K ck cover same
  have nonneg (p : P) : 0 ≤ h p := by
    obtain ⟨I,γ,ray⟩ := gen.1 p.val p.property
    exact ray.2.2.1.2.1 (label p (h p) (sectionK p) I γ ray).1
  let a := fun p : P => h p + L
  have ac : Continuous a := hc.add continuous_const
  have ap (p : P) : 0 < a p := add_pos_of_nonneg_of_pos (nonneg p) lp
  have room (p : P) (I : Set ℝ) (γ : ℝ → D.spacetime.carrier)
      (ray : IsNullGenerator D B false T p.val I γ) : a p + 1 ∈ I := by
    change h p + L + 1 ∈ I
    rw [add_assoc]
    exact (label p (h p) (sectionK p) I γ ray).2.2
  obtain ⟨F,cf,inj,opens,evalF⟩ := flow M d.val d.property D maximal B gen a ac ap room
  have zero (p : P) (u : Icc (0 : ℝ) 1) (e : u.val * (h p + L) = h p) :
      (F (p,u)).val ∈ S := by
    obtain ⟨I,γ,ray⟩ := gen.1 p.val p.property
    change u.val * a p = h p at e
    rw [evalF p I γ ray u,e]
    exact (label p (h p) (sectionK p) I γ ray).2.1
  obtain ⟨f,continuous,zeros,values⟩ := collar_profile T S h hc L lp F cf inj opens zero
  refine ⟨B,inc,gen,f,continuous,zeros,?_⟩
  intro p I γ ray
  let q : P := ⟨p,ray.1⟩
  have positive := ap q
  have member : a q ∈ I := ray.2.2.1.2.2.1.out ray.2.2.1.1 (room q I γ ray)
    ⟨positive.le,by linarith⟩
  have agree (x : ℝ) (hx : x ∈ Icc 0 (h q+L)) :
      (f ∘ γ) x = 2 * Real.arctan ((x-h q)/L) := by
    let u : Icc (0 : ℝ) 1 := ⟨x / a q, div_nonneg hx.1 positive.le,
      (div_le_one positive).mpr hx.2⟩
    have e : u.val * a q = x := div_mul_cancel₀ x positive.ne'
    have val := values q u
    change f (F (q,u)).val = 2 * Real.arctan ((u.val * a q - h q)/L) at val
    rw [evalF q I γ ray u,e] at val
    exact val
  obtain ⟨lo,hi,cost⟩ :=
    transition (n:ℝ) (h q) L (by positivity) (nonneg q) le_rfl (f ∘ γ) agree
  exact ⟨lo,a q,member,hi,cost⟩

end OMA.R_wpc_weak_cosmic_censorship_R1_H3_R1
