import OMAReductions.R_mo_362411_R1

-- Credit: @zebramaster
-- Source: https://mathoverflow.net/questions/362411
-- See also https://villesalo.com/article/WaGSoFT.pdf for the stronger virtually polycyclic result.

/-! We work with images of arbitrary subgroups. This lets us induct through
quotients and subgroups without assuming finite generation in the ambient group. -/

namespace VS25

def Virt (G : Type) [Group G] : Prop := ∃ S : Subgroup G, S.FiniteIndex ∧ Group.IsSolvable S

def MaxG (G : Type) [Group G] : Prop := ∀ K : Subgroup G, K.FG

def Good (G : Type) [Group G] : Prop :=
  ∀ (H : Subgroup G) (K : Type) [Group K] (f : H →* K), Function.Surjective f → MaxG K → Virt K

/-- Stabilizing a finite quotient map makes the intersection with N
central modulo its kernel. -/
theorem centralPart {G : Type} [Group G] (N : Subgroup G) [N.Normal] [Group.FG N]
    {F : Type} [Group F] [Finite F] (f : N →* F) :
    ∃ U : Subgroup G, U.FiniteIndex ∧ ∀ a b : N, (a : G) ∈ U → f a * f b = f b * f a := by
  have : Finite (N →* F) := by
    obtain ⟨T, hT, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG N)
    have := hfin.to_subtype
    refine Finite.of_injective (fun g : N →* F => fun t : T => g t) ?_
    intro g h e
    exact MonoidHom.eq_of_eqOn_dense hT (fun x hx => congrFun e ⟨x, hx⟩)
  let act : MulAction G (N →* F) := {
    smul g u := u.comp (MulAut.conjNormal g⁻¹ : MulAut N).toMonoidHom
    one_smul u := by
      change u.comp (MulAut.conjNormal (1 : G)⁻¹ : MulAut N).toMonoidHom = u
      rw [inv_one, map_one]
      rfl
    mul_smul g h u := by
      change u.comp (MulAut.conjNormal (g*h)⁻¹ : MulAut N).toMonoidHom =
        (u.comp (MulAut.conjNormal h⁻¹ : MulAut N).toMonoidHom).comp
          (MulAut.conjNormal g⁻¹ : MulAut N).toMonoidHom
      rw [mul_inv_rev, map_mul]
      rfl
  }
  let U := MulAction.stabilizer G f
  have := Finite.of_equiv (MulAction.orbit G f) (MulAction.orbitEquivQuotientStabilizer G f)
  refine ⟨U, U.finiteIndex_of_finite_quotient, ?_⟩
  intro a b ha
  have h := DFunLike.congr_fun (MulAction.mem_stabilizer_iff.mp (U.inv_mem ha)) b
  change f ((MulAut.conjNormal (a : G)⁻¹⁻¹ : MulAut N) b) = f b at h
  rw [inv_inv, MulAut.conjNormal_val, MulAut.conj_apply, map_mul, map_mul, map_inv] at h
  exact mul_inv_eq_iff_eq_mul.mp h

/-- Pass to a finite-index subgroup of the extension on which the kernel
maps into an abelian subgroup of a finite quotient. -/
theorem extVirt {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (hn : MaxG G) (a : Virt N) (b : Virt (G ⧸ N)) : Virt G := by
  obtain ⟨S, hiS, hsS⟩ := a
  obtain ⟨T, hiT, hsT⟩ := b
  let : Group.FG N := (Group.fg_iff_subgroup_fg N).mpr (hn N)
  let f := QuotientGroup.mk' S.normalCore
  obtain ⟨U, hiU, hU⟩ := centralPart N f
  let q := QuotientGroup.mk' N
  have hi : (T.comap q).FiniteIndex := by
    constructor
    rw [T.index_comap_of_surjective (QuotientGroup.mk'_surjective N)]
    exact hiT.index_ne_zero
  let W := U ⊓ T.comap q
  refine ⟨W, inferInstance, ?_⟩
  let p : W →* T := (q.comp W.subtype).codRestrict T (fun w => w.property.2)
  let g : p.ker →* N := (W.subtype.comp p.ker.subtype).codRestrict N (by
    intro x
    exact (QuotientGroup.eq_one_iff _).mp
      (congrArg (fun y : T => (y : G ⧸ N)) (show p x.val = 1 from x.property)))
  let r := f.comp g
  have hr : Group.IsSolvable r.range := by
    apply Group.isSolvable_of_comm
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    exact Subtype.ext (hU (g x) (g y) x.val.property.1)
  have hk : Group.IsSolvable r.ker := by
    let j : r.ker →* S := (g.comp r.ker.subtype).codRestrict S (by
      intro x
      exact S.normalCore_le ((QuotientGroup.eq_one_iff _).mp x.property))
    apply Group.isSolvable_of_isSolvable_injective (f := j)
    intro x y e
    exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun u : S => (u.val : G)) e)))
  have hp : Group.IsSolvable p.ker :=
    Group.isSolvable_of_ker_le_range r.ker.subtype r.rangeRestrict (by simp)
  exact Group.isSolvable_of_ker_le_range p.ker.subtype p (by simp)

theorem extGood {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    (a : Good N) (b : Good (G ⧸ N)) : Good G := by
  intro H K _ f hf hm
  let q := (QuotientGroup.mk' N).subgroupMap H
  let T := q.ker.map f
  have : T.Normal := Subgroup.Normal.map (inferInstance : q.ker.Normal) f hf
  apply extVirt T hm
  · -- The kernel of q is a subgroup of N, and it surjects onto T.
    let i : q.ker →* N :=
      { toFun := fun x => ⟨x.val.val,
          (QuotientGroup.eq_one_iff (N := N) x.val.val).mp
            (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hi : Function.Injective i := by
      intro x y e
      exact Subtype.ext (Subtype.ext (congrArg (fun t : N => t.val) e))
    let e := MonoidHom.ofInjective hi
    apply a i.range T ((f.subgroupMap q.ker).comp e.symm.toMonoidHom)
      ((f.subgroupMap_surjective q.ker).comp e.symm.surjective)
    intro L
    let u := L.equivMapOfInjective T.subtype T.subtype_injective
    have : Group.FG (L.map T.subtype) := (Group.fg_iff_subgroup_fg _).mpr (hm _)
    exact (Group.fg_iff_subgroup_fg L).mp
      (Group.fg_of_surjective (f := u.symm.toMonoidHom) u.symm.surjective)
  · -- The map onto K/T factors through the image of H in G/N.
    let g := (QuotientGroup.mk' T).comp f
    have hg : Function.Surjective g := (QuotientGroup.mk'_surjective T).comp hf
    have hq : Function.Surjective q := (QuotientGroup.mk' N).subgroupMap_surjective H
    have hle : q.ker ≤ g.ker := by
      intro x hx
      exact MonoidHom.mem_ker.mpr ((QuotientGroup.eq_one_iff (N := T) (f x)).mpr
        ⟨x, hx, rfl⟩)
    apply b (H.map (QuotientGroup.mk' N)) (K ⧸ T)
      (q.liftOfSurjective hq ⟨g, hle⟩)
    · intro y
      obtain ⟨x, rfl⟩ := hg y
      exact ⟨q x, q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hq)
        ⟨g, hle⟩ x⟩
    · intro L
      have : Group.FG (L.comap (QuotientGroup.mk' T)) :=
        (Group.fg_iff_subgroup_fg _).mpr (hm _)
      exact (Group.fg_iff_subgroup_fg L).mp
        (Group.fg_of_surjective ((QuotientGroup.mk' T).subgroupComap_surjective_of_surjective
          L (QuotientGroup.mk'_surjective T)))

/-- Lift a finite generating set of the quotient into a single stage. -/
theorem unionGood {G : Type} [Group G] {ι : Type} [Nonempty ι] (H : ι → Subgroup G)
    (hdir : Directed (· ≤ ·) H) (hunion : ⨆ i, H i = ⊤) (a : ∀ i, Good (H i)) : Good G := by
  classical
  intro L K _ f hf hK
  have lifts (s : Finset K) : ∃ i, ∀ y ∈ s, ∃ x : L, (x : G) ∈ H i ∧ f x = y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary ι, by simp⟩
    | @insert y s _ ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨x, hx⟩ := hf y
      have hx' : (x : G) ∈ ⨆ j, H j := by rw [hunion]; exact Subgroup.mem_top _
      obtain ⟨j, hj⟩ := (Subgroup.mem_iSup_of_directed hdir).mp hx'
      obtain ⟨k, hik, hjk⟩ := hdir i j
      refine ⟨k, fun z hz => ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hs
      · exact ⟨x, hjk hj, hx⟩
      obtain ⟨t, ht, he⟩ := hi z hs
      exact ⟨t, hik ht, he⟩
  obtain ⟨s, hs⟩ := hK ⊤
  obtain ⟨i, hi⟩ := lifts s
  let D := L.comap (H i).subtype
  let g : D →* L :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine a i D K (f.comp g) (MonoidHom.range_eq_top.mp ?_) hK
  apply top_unique
  rw [← hs]
  apply (Subgroup.closure_le _).mpr
  intro y hy
  obtain ⟨x, hx, he⟩ := hi y hy
  exact MonoidHom.mem_range.mpr ⟨⟨⟨x.val, hx⟩, x.property⟩, he⟩

theorem goodImage {G L : Type} [Group G] [Group L] (e : G →* L)
    (he : Function.Surjective e) (a : Good G) : Good L := by
  intro H K _ f hf hm
  exact a (H.comap e) K (f.comp (e.subgroupComap H))
    (hf.comp (e.subgroupComap_surjective_of_surjective H he)) hm

open OMA.S_mo_362411

theorem allGood (G : Type) [Group G] (h : IsElementaryAmenable G) : Good G := by
  induction h with
  | of_finite G =>
    intro H K _ f hf _
    have : Finite K := Finite.of_surjective f hf
    exact ⟨⊥, inferInstance, inferInstance⟩
  | of_comm G h =>
    intro H K _ f hf _
    have : Group.IsSolvable H :=
      Group.isSolvable_of_comm fun x y => Subtype.ext (h x y)
    have : Group.IsSolvable K := Group.isSolvable_of_surjective hf
    exact ⟨⊤, inferInstance, inferInstance⟩
  | of_mulEquiv G L e _ a => exact goodImage e.toMonoidHom e.surjective a
  | subgroup G L _ a =>
    intro H K _ f hf hm
    let e := H.equivMapOfInjective L.subtype L.subtype_injective
    exact a (H.map L.subtype) K (f.comp e.symm.toMonoidHom) (hf.comp e.symm.surjective) hm
  | quotient G N _ a =>
    exact goodImage (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) a
  | extension G N _ _ a b => exact extGood N a b
  | directedUnion G ι H hd hu _ a => exact unionGood H hd hu a

end VS25

theorem OMA.solution : OMA.R_mo_362411_R1.H2 := by
  intro G _ h hn
  exact VS25.allGood G h ⊤ G (⊤ : Subgroup G).subtype (fun x => ⟨⟨x, by simp⟩, rfl⟩) hn
