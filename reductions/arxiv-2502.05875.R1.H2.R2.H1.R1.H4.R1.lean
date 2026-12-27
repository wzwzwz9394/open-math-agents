import OMAReductions.R_arxiv_2502_05875_R1_H2_R2_H1_R1

/-!
# Indefinite interpolation via minimal extensions at a simple root

H1 builds the lattice from strict finite linear tests in rank three.
H2 reduces failure of these tests to a normalized quadrangle with
nonpositive simple pairings away from its simple vertices.

H3 gives an arbitrary finite-rank obstruction to interpolation.
Two distinct minimal extensions of one lower set by a simple root
can be chosen with infinite complements. Each difference spans at
least three dimensions. In that span a finite set of signed roots
on the secants forces every compatible linear form to vanish.
H4 asks for uniqueness only under those restrictions. In rank three,
the quadrangle in H2 must also be present. It can involve different
roots and a different biclosed set from the two extensions.

An ultrafilter through finite enlargements transfers the global
interpolation conclusion back to the finite test of the parent.

Joint work of the theoretical and independent researchers, building
on the earlier rank-three development with the computational researcher.
For mathematical context see arXiv 2502.05875 and arXiv 2610.38849.
-/

namespace OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1
open OMA.S_arxiv_2502_05875

open Filter

private theorem limits {T J : Type} {D : CoxeterMatrix T}
    (p : Ultrafilter J) (A : J → Set (RootSpace T))
    (sub : ∀ j, A j ⊆ positiveRoots D)
    (all : ∀ t ∈ positiveRoots D, ∀ᶠ j in p.toFilter, t ∈ A j)
    (f : ∀ j, {W : Set (RootSpace T) // W ⊆ A j ∧
        ClosedInRoots (A j) W ∧ ClosedInRoots (A j) (A j \ W)}) :
    ∃ B : Biclosed D, ∀ t, t ∈ B.val ↔ ∀ᶠ j in p.toFilter, t ∈ (f j).val := by
  let Z := {a | ∀ᶠ j in p.toFilter, a ∈ (f j).val}
  refine ⟨⟨Z,?_,?_,?_⟩,fun _ => Iff.rfl⟩
  · intro a ha
    obtain ⟨j,m⟩ := (show ∀ᶠ j in p.toFilter, a ∈ (f j).val from ha).exists
    exact sub j ((f j).2.1 m)
  · intro a b ha hb r s hr hs g
    change ∀ᶠ j in p.toFilter, _ at ha hb ⊢
    filter_upwards [ha,hb,all _ g] with j aj bj m
    exact (f j).2.2.1 _ _ aj bj r s hr hs m
  have out (a) (m : a ∈ positiveRoots D \ Z) :
      ∀ᶠ j in p.toFilter, a ∈ A j \ (f j).val :=
    (all a m.1).and (Ultrafilter.eventually_not.mpr m.2)
  intro a b ha hb r s hr hs g
  refine ⟨g,Ultrafilter.eventually_not.mp ?_⟩
  filter_upwards [out a ha,out b hb,all _ g] with j aj bj m
  exact ((f j).2.2.2 _ _ aj bj r s hr hs m).2

private theorem on_axis {T : Type} {D : CoxeterMatrix T} (i : T) (u v : Biclosed D)
    (iu : simpleRoot i ∈ u.val) (iv : simpleRoot i ∈ v.val)
    (b : RootSpace T) (mb : b ∈ positiveRoots D) (nb : b ∉ u.val) :
    ∃ y : Biclosed D, simpleRoot i ∈ y.val ∧ y.val ⊆ u.val ∧ y.val ⊆ v.val := by
  classical
  have nz : (0 : RootSpace T) ∉ positiveRoots D := by
    intro m
    have z : (0:ℝ) • simpleRoot i + (0:ℝ) • simpleRoot i ∈ u.val :=
      u.2.2.1 _ _ iu iu _ _ le_rfl le_rfl (by simpa using m)
    have k := u.2.2.2 b b ⟨mb,nb⟩ ⟨mb,nb⟩ 0 0 le_rfl le_rfl (by simpa using m)
    exact k.2 (by simpa using z)
  let Y := {r ∈ positiveRoots D | ∀ j, i ≠ j → r j = 0}
  have yc : ClosedInRoots (positiveRoots D) Y := by
    rintro r s ⟨_,hr⟩ ⟨_,hs⟩ a d _ _ h
    refine ⟨h,fun j ij => ?_⟩
    simp [hr j ij,hs j ij]
  have cy : ClosedInRoots (positiveRoots D) (positiveRoots D \ Y) := by
    rintro r s ⟨hr,nr⟩ ⟨hs,ns⟩ a d ha hd h
    refine ⟨h,fun k => ?_⟩
    have sum (j) (ij : i ≠ j) : a * r j + d * s j = 0 := by
      simpa using k.2 j ij
    have az : a = 0 := by
      by_contra e
      apply nr
      refine ⟨hr,fun j ij => ?_⟩
      exact (mul_eq_zero.mp
        ((add_eq_zero_iff_of_nonneg (mul_nonneg ha (hr.1 j))
          (mul_nonneg hd (hs.1 j))).mp (sum j ij)).1).resolve_left e
    have dz : d = 0 := by
      by_contra e
      apply ns
      refine ⟨hs,fun j ij => ?_⟩
      exact (mul_eq_zero.mp
        ((add_eq_zero_iff_of_nonneg (mul_nonneg ha (hr.1 j))
          (mul_nonneg hd (hs.1 j))).mp (sum j ij)).2).resolve_left e
    exact nz (by simpa [az,dz] using h)
  have incl (w : Biclosed D) (hit : simpleRoot i ∈ w.val) : Y ⊆ w.val := by
    rintro a ⟨m,hh⟩
    have eq : a i • simpleRoot i + (0:ℝ) • simpleRoot i = a := by
      ext j
      by_cases h : i = j
      · subst j
        simp [simpleRoot]
      simp [simpleRoot,h,hh j h]
    rw [← eq]
    exact w.2.2.1 _ _ hit hit _ _ (m.1 i) le_rfl (by rwa [eq])
  exact ⟨⟨Y,fun _ t => t.1,yc,cy⟩,
    ⟨u.2.1 iu,fun j ij => by simp [simpleRoot,ij]⟩,incl u iu,incl v iv⟩

def H1 : Prop :=
  ∀ (T : Type) [Finite T], Nat.card T = 3 → ∀ D : CoxeterMatrix T,
    (∀ X : Biclosed D, ∀ G : Set (RootSpace T), G.Finite → G ⊆ positiveRoots D →
      ∃ f : RootSpace T →ₗ[ℝ] ℝ,
        (∀ a ∈ G, a ∈ X.val → 0 < f a) ∧ ∀ a ∈ G, a ∉ X.val → f a < 0) →
    ∃ L : CompleteLattice (Biclosed D), ∀ X Y : Biclosed D, L.le X Y ↔ X.val ⊆ Y.val

def H2 : Prop :=
  ∀ (T : Type) [Finite T], Nat.card T = 3 → ∀ D : CoxeterMatrix T,
    ¬ (∀ X : Biclosed D, ∀ G : Set (RootSpace T), G.Finite → G ⊆ positiveRoots D →
      ∃ f : RootSpace T →ₗ[ℝ] ℝ,
        (∀ a ∈ G, a ∈ X.val → 0 < f a) ∧ ∀ a ∈ G, a ∉ X.val → f a < 0) →
    ∃ (Y : Biclosed D) (a b c d : RootSpace T) (ca cb cc cd : ℝ),
      a ∈ Y.val ∧ b ∈ Y.val ∧ a ≠ b ∧
      c ∈ positiveRoots D \ Y.val ∧ d ∈ positiveRoots D \ Y.val ∧ c ≠ d ∧
      0 < ca ∧ 0 < cb ∧ 0 < cc ∧ 0 < cd ∧
      ca • a + cb • b = cc • c + cd • d ∧
      (ca • a + cb • b).sum (fun _ z => z) = 1 ∧
      (∀ g : RootSpace T →ₗ[ℝ] ℝ, g a = 0 → g b = 0 → g c = 0 → g d = 0 → g = 0) ∧
      ∀ i : T,
        simpleRoot i = a ∨ simpleRoot i = b ∨ simpleRoot i = c ∨ simpleRoot i = d ∨
        ((ca • a + cb • b).sum fun j z => z * cartan D j i) ≤ 0

def H3 : Prop :=
  ∀ (T : Type) [Finite T] (D : CoxeterMatrix T),
    ¬ (∀ x y u v : Biclosed D, x.val ⊆ u.val → y.val ⊆ u.val →
      x.val ⊆ v.val → y.val ⊆ v.val →
      ∃ z : Biclosed D, x.val ⊆ z.val ∧ y.val ⊆ z.val ∧ z.val ⊆ u.val ∧ z.val ⊆ v.val) →
    ∃ (i : T) (x u v : Biclosed D), u ≠ v ∧
      x.val.Infinite ∧ simpleRoot i ∉ x.val ∧
      ∀ w : Biclosed D, w = u ∨ w = v →
        x.val ⊆ w.val ∧ simpleRoot i ∈ w.val ∧ (positiveRoots D \ w.val).Infinite ∧
        (∀ y : Biclosed D, x.val ⊆ y.val → y.val ⊆ w.val →
          simpleRoot i ∈ y.val → w.val ⊆ y.val) ∧
        3 ≤ Module.finrank ℝ (Submodule.span ℝ (w.val \ x.val)) ∧
        ∃ F : Set (RootSpace T), F.Finite ∧
          (∀ a ∈ F, (a ∈ x.val ∨ a = simpleRoot i ∨ -a ∈ positiveRoots D \ u.val ∨
            -a ∈ positiveRoots D \ v.val) ∧
            ∃ b ∈ w.val \ x.val, ∃ c ∈ w.val \ x.val,
              a ∈ Submodule.span ℝ ({b,c} : Set (RootSpace T))) ∧
          ∀ g : RootSpace T →ₗ[ℝ] ℝ, (∀ a ∈ F, 0 ≤ g a) →
            ∀ z ∈ w.val \ x.val, g z = 0

def H4 : Prop :=
  ∀ (T : Type) [Finite T], 3 ≤ Nat.card T → ∀ D : CoxeterMatrix T,
    (∀ i j : T, Relation.ReflTransGen (fun a b => D a b ≠ 2) i j) →
    (∃ (J : Finset T) (t : ↥J → ℝ), ∑ i : ↥J, t i * ∑ j : ↥J, cartan D i.val j.val * t j < 0) →
    (Nat.card T = 3 →
      ∃ (Y : Biclosed D) (a b c d : RootSpace T) (ca cb cc cd : ℝ),
      a ∈ Y.val ∧ b ∈ Y.val ∧ a ≠ b ∧
      c ∈ positiveRoots D \ Y.val ∧ d ∈ positiveRoots D \ Y.val ∧ c ≠ d ∧
      0 < ca ∧ 0 < cb ∧ 0 < cc ∧ 0 < cd ∧
      ca • a + cb • b = cc • c + cd • d ∧
      (ca • a + cb • b).sum (fun _ z => z) = 1 ∧
      (∀ g : RootSpace T →ₗ[ℝ] ℝ, g a = 0 → g b = 0 → g c = 0 → g d = 0 → g = 0) ∧
      ∀ i : T,
        simpleRoot i = a ∨ simpleRoot i = b ∨ simpleRoot i = c ∨ simpleRoot i = d ∨
        ((ca • a + cb • b).sum fun j z => z * cartan D j i) ≤ 0) →
    ∀ (i : T) (x u v : Biclosed D),
    (x.val.Infinite ∧ simpleRoot i ∉ x.val ∧
      ∀ w : Biclosed D, w = u ∨ w = v →
        x.val ⊆ w.val ∧ simpleRoot i ∈ w.val ∧ (positiveRoots D \ w.val).Infinite ∧
        (∀ y : Biclosed D, x.val ⊆ y.val → y.val ⊆ w.val →
          simpleRoot i ∈ y.val → w.val ⊆ y.val) ∧
        3 ≤ Module.finrank ℝ (Submodule.span ℝ (w.val \ x.val)) ∧
        ∃ F : Set (RootSpace T), F.Finite ∧
          (∀ a ∈ F, (a ∈ x.val ∨ a = simpleRoot i ∨ -a ∈ positiveRoots D \ u.val ∨
            -a ∈ positiveRoots D \ v.val) ∧
            ∃ b ∈ w.val \ x.val, ∃ c ∈ w.val \ x.val,
              a ∈ Submodule.span ℝ ({b,c} : Set (RootSpace T))) ∧
          ∀ g : RootSpace T →ₗ[ℝ] ℝ, (∀ a ∈ F, 0 ≤ g a) →
            ∀ z ∈ w.val \ x.val, g z = 0) → u = v

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1.H4 := by
  classical
  intro h1 h2 h3 h4 T _ size D cn neg i K fin sub ik a b c ma mb mc
  have ip : ∀ x y u v : Biclosed D, x.val ⊆ u.val → y.val ⊆ u.val →
      x.val ⊆ v.val → y.val ⊆ v.val →
      ∃ z : Biclosed D, x.val ⊆ z.val ∧ y.val ⊆ z.val ∧ z.val ⊆ u.val ∧ z.val ⊆ v.val := by
    by_contra fail
    obtain ⟨j,x,u,v,ne,obs⟩ := h3 T D fail
    refine ne (h4 T size D cn neg ?_ j x u v obs)
    intro rank
    apply h2 T rank D
    intro strict
    obtain ⟨L,ord⟩ := h1 T rank D strict
    let _ := L
    apply fail
    intro r s t w rt st rw' sw
    refine ⟨r ⊔ s,(ord _ _).mp le_sup_left,(ord _ _).mp le_sup_right,?_,?_⟩
    · exact (ord _ _).mp (sup_le ((ord _ _).mpr rt) ((ord _ _).mpr st))
    exact (ord _ _).mp (sup_le ((ord _ _).mpr rw') ((ord _ _).mpr sw))
  by_contra no
  let J := Finset (RootSpace T)
  let p : Ultrafilter J := Ultrafilter.of atTop
  let A (j : J) := insert a (insert b (insert c (K ∪ ((j : Set _) ∩ positiveRoots D))))
  have small (j : J) : K ⊆ A j := fun r h => by simp [A,h]
  have subA (j : J) : A j ⊆ positiveRoots D :=
    Set.insert_subset ma.1 (Set.insert_subset mb.1 (Set.insert_subset mc.1
      (Set.union_subset sub Set.inter_subset_right)))
  have exhaust (r : RootSpace T) (hr : r ∈ positiveRoots D) :
      ∀ᶠ j in p.toFilter, r ∈ A j := by
    have d : ∀ᶠ j in p.toFilter, ({r} : Finset _) ⊆ j :=
      (eventually_ge_atTop ({r} : Finset _)).filter_mono (Ultrafilter.of_le _)
    exact d.mono fun j k => by
      have g : r ∈ (j : Set _) := k (Finset.mem_singleton_self _)
      simp [A,g,hr]
  have step (j : J) :
      ∃ x u v : {W : Set (RootSpace T) // W ⊆ A j ∧
        ClosedInRoots (A j) W ∧ ClosedInRoots (A j) (A j \ W)},
        x.val ⊆ u.val ∧ x.val ⊆ v.val ∧ a ∈ x.val ∧ b ∉ u.val ∧ c ∉ v.val ∧
        simpleRoot i ∉ x.val ∧ simpleRoot i ∈ u.val ∧ simpleRoot i ∈ v.val ∧
        ¬ ∃ z : Set (RootSpace T), z ⊆ K ∧ ClosedInRoots K z ∧ ClosedInRoots K (K \ z) ∧
          x.val ∩ K ⊆ z ∧ simpleRoot i ∈ z ∧ z ⊆ u.val ∧ z ⊆ v.val := by
    by_contra n
    apply no
    have jfin := fin.union (j.finite_toSet.inter_of_left (positiveRoots D))
    refine ⟨A j,((jfin.insert c).insert b).insert a,subA j,small j,
      by simp [A],by simp [A],by simp [A],?_⟩
    intro x u v xu xv ax bu cv ix iu iv
    exact Classical.byContradiction fun k => n ⟨x,u,v,xu,xv,ax,bu,cv,ix,iu,iv,k⟩
  choose x u v xu xv _ bu _ _ iu iv bad using step
  obtain ⟨X,hx⟩ := limits p A subA exhaust x
  obtain ⟨U,hu⟩ := limits p A subA exhaust u
  obtain ⟨V,hv⟩ := limits p A subA exhaust v
  have XU : X.val ⊆ U.val :=
    fun r h => (hu r).mpr (((hx r).mp h).mono fun j m => xu j m)
  have XV : X.val ⊆ V.val :=
    fun r h => (hv r).mpr (((hx r).mp h).mono fun j m => xv j m)
  have nb : b ∉ U.val := by
    intro q
    obtain ⟨j,m⟩ := ((hu b).mp q).exists
    exact bu j m
  obtain ⟨Y,iy,yu,yv⟩ := on_axis i U V
    ((hu _).mpr (Eventually.of_forall iu)) ((hv _).mpr (Eventually.of_forall iv)) b mb.1 nb
  obtain ⟨Z,xz,yz,zu,zv⟩ := ip X Y U V XU yu XV yv
  have ab : ∀ᶠ j in p.toFilter, ∀ t ∈ K,
      (t ∈ (x j).val → t ∈ X.val) ∧ (t ∈ U.val → t ∈ (u j).val) ∧
        (t ∈ V.val → t ∈ (v j).val) := by
    apply fin.eventually_all.mpr
    intro r _
    have f : ∀ᶠ j in p.toFilter, r ∈ (x j).val → r ∈ X.val := by
      by_cases h : r ∈ X.val
      · exact Eventually.of_forall (fun _ _ => h)
      exact (Ultrafilter.eventually_not.mpr (mt (hx r).mpr h)).mono fun _ d a => (d a).elim
    have g : ∀ᶠ j in p.toFilter, r ∈ U.val → r ∈ (u j).val := by
      by_cases h : r ∈ U.val
      · exact ((hu r).mp h).mono fun _ m _ => m
      exact Eventually.of_forall (fun _ t => (h t).elim)
    refine f.and (g.and ?_)
    by_cases h : r ∈ V.val
    · exact ((hv r).mp h).mono fun _ m _ => m
    exact Eventually.of_forall (fun _ t => (h t).elim)
  obtain ⟨j,w⟩ := ab.exists
  apply bad j
  refine ⟨Z.val ∩ K,Set.inter_subset_right,?_,?_,
    fun r h => ⟨xz ((w r h.2).1 h.1),h.2⟩,⟨yz iy,ik⟩,
    fun r h => (w r h.2).2.1 (zu h.1),fun r h => (w r h.2).2.2 (zv h.1)⟩
  · intro l r ml mr s t hs ht h
    exact ⟨Z.2.2.1 l r ml.1 mr.1 s t hs ht (sub h),h⟩
  rintro l r ⟨ml,nl⟩ ⟨mr,nr⟩ s t hs ht h
  exact ⟨h,fun k => (Z.2.2.2 l r ⟨sub ml,fun m => nl ⟨m,ml⟩⟩
    ⟨sub mr,fun m => nr ⟨m,mr⟩⟩ s t hs ht (sub h)).2 k.1⟩

end OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1
