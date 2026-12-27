import OMAReductions.R_arxiv_2502_05875_R1

/-!
# One countable Coxeter system suffices

There is a choice of one spacing parameter d. For each d the same explicit
rule in H1 and H2 prescribes every matrix entry, including the diagonal.
There is one spine, and a row for each natural number. The spine and
rows are rays with consecutive bonds of order three. Spokes and other
transverse bonds form a matching. The rows encode finite tables of labels.

H1 constructs the diagram for every spacing. It is connected, bipartite,
has degree at most three and has only finite bonds. There are no cycles
shorter than 2d+2. Its biclosed order contains that of every finite-rank
system as an interval. In arbitrary rank H1 also supplies the projections
onto such intervals, with the two adjoints needed for a limit argument.

H2 asks for the original lattice and finite quotient properties on just
one such explicitly specified system. The unrestricted conjecture implies
H2 for every spacing. The converse uses inheritance by closed intervals
and the directed union of finite supports.

Joint work of the theoretical and independent researchers. The limit
argument uses our earlier R1.H2.R2 reduction. For background see
arXiv 2502.05875.
-/

namespace OMA.R_arxiv_2502_05875_R1_H2_R3
open OMA.S_arxiv_2502_05875

section
open scoped Classical

private lemma hom_map_sup {α β : Type} (L : CompleteLattice α) (F : CompleteLattice β)
    (f : @CompleteLatticeHom α β L F) (u v : α) :
    f (L.sup u v) = F.sup (f u) (f v) := by
  have h1 : L.sup u v = L.sSup {u, v} := (@sSup_pair α L u v).symm
  have h2 : F.sup (f u) (f v) = F.sSup {f u, f v} := (@sSup_pair β F (f u) (f v)).symm
  rw [h1, h2]
  have h3 := f.map_sSup' {u, v}
  change f (L.sSup {u, v}) = F.sSup (f '' {u, v}) at h3
  rwa [Set.image_pair] at h3

private lemma hom_map_inf {α β : Type} (L : CompleteLattice α) (F : CompleteLattice β)
    (f : @CompleteLatticeHom α β L F) (u v : α) :
    f (L.inf u v) = F.inf (f u) (f v) := by
  have h1 : L.inf u v = L.sInf {u, v} := (@sInf_pair α L u v).symm
  have h2 : F.inf (f u) (f v) = F.sInf {f u, f v} := (@sInf_pair β F (f u) (f v)).symm
  rw [h1, h2]
  have h3 := f.map_sInf' {u, v}
  change f (L.sInf {u, v}) = F.sInf (f '' {u, v}) at h3
  rwa [Set.image_pair] at h3

private lemma hom_mono {α β : Type} (L : CompleteLattice α) (F : CompleteLattice β)
    (f : @CompleteLatticeHom α β L F) {u v : α} (h : L.le u v) :
    F.le (f u) (f v) := by
  have h1 : L.sup u v = v := (@sup_eq_right α L.toSemilatticeSup u v).mpr h
  have h2 : F.sup (f u) (f v) = f v := by
    rw [← hom_map_sup L F f u v, h1]
  exact (@sup_eq_right β F.toSemilatticeSup (f u) (f v)).mp h2

private theorem interval_inherit {P Q : Type} [PartialOrder P] [PartialOrder Q]
    (a b : Q) (e : P ≃o Set.Icc a b) (ab : a ≤ b) (L : CompleteLattice Q)
    (coh : ∀ x y, L.le x y ↔ x ≤ y) (sd : @IsSemidistributive _ L.toLattice)
    (sep : @HasSeparatingFiniteQuotients _ L) :
    ∃ K : CompleteLattice P, (∀ x y, K.le x y ↔ x ≤ y) ∧
      @IsSemidistributive _ K.toLattice ∧ @HasSeparatingFiniteQuotients _ K := by
  let iccCL : ∀ {R : Type} (M : CompleteLattice R) (u v : R), M.le u v →
      CompleteLattice (@Set.Icc R M.toPreorder u v) :=
    fun {R} M u v huv =>
      letI : CompleteLattice R := M
      { le := fun x y => M.le x.1 y.1
        lt := fun x y => M.lt x.1 y.1
        le_refl := fun x => le_refl x.1
        le_trans := fun x y z h1 h2 => le_trans h1 h2
        lt_iff_le_not_ge := fun x y => lt_iff_le_not_ge
        le_antisymm := fun x y h1 h2 => Subtype.ext (le_antisymm h1 h2)
        sup := fun x y => ⟨M.sup x.1 y.1, le_trans x.2.1 le_sup_left, sup_le x.2.2 y.2.2⟩
        inf := fun x y => ⟨M.inf x.1 y.1, le_inf x.2.1 y.2.1, le_trans inf_le_left x.2.2⟩
        top := ⟨v, huv, le_rfl⟩
        bot := ⟨u, le_rfl, huv⟩
        sSup := fun S => ⟨M.sup u (M.sSup (Subtype.val '' S)), le_sup_left,
          sup_le huv (sSup_le fun z hz => by rcases hz with ⟨w, _, rfl⟩; exact w.2.2)⟩
        sInf := fun S => ⟨M.inf v (M.sInf (Subtype.val '' S)),
          le_inf huv (le_sInf fun z hz => by rcases hz with ⟨w, _, rfl⟩; exact w.2.1),
          inf_le_left⟩
        le_sup_left := fun x y => le_sup_left (a := x.1) (b := y.1)
        le_sup_right := fun x y => le_sup_right (a := x.1) (b := y.1)
        sup_le := fun x y z hx hy => sup_le hx hy
        inf_le_left := fun x y => inf_le_left (a := x.1) (b := y.1)
        inf_le_right := fun x y => inf_le_right (a := x.1) (b := y.1)
        le_inf := fun x y z hx hy => le_inf hx hy
        le_top := fun x => x.2.2
        bot_le := fun x => x.2.1
        isLUB_sSup := fun S => ⟨fun z hz =>
            show M.le z.1 (M.sup u (M.sSup (Subtype.val '' S))) from
              le_trans (le_sSup (s := Subtype.val '' S) ⟨z, hz, rfl⟩) le_sup_right,
          fun c hc => sup_le c.2.1 (sSup_le fun z hz => by
            rcases hz with ⟨w, hw, rfl⟩; exact hc hw)⟩
        isGLB_sInf := fun S => ⟨fun z hz =>
            show M.le (M.inf v (M.sInf (Subtype.val '' S))) z.1 from
              le_trans inf_le_right (sInf_le (s := Subtype.val '' S) ⟨z, hz, rfl⟩),
          fun l hl => le_inf l.2.2 (le_sInf fun z hz => by
            rcases hz with ⟨w, hw, rfl⟩; exact hl hw)⟩ }
  let eqvCL : ∀ {α β : Type} (eq : α ≃ β), CompleteLattice α → CompleteLattice β :=
    fun {α β} eq M =>
      letI : CompleteLattice α := M
      { le := fun x y => M.le (eq.symm x) (eq.symm y)
        lt := fun x y => M.lt (eq.symm x) (eq.symm y)
        le_refl := fun _ => le_refl _
        le_trans := fun _ _ _ h1 h2 => le_trans h1 h2
        lt_iff_le_not_ge := fun _ _ => lt_iff_le_not_ge
        le_antisymm := fun _ _ h1 h2 => eq.symm.injective (le_antisymm h1 h2)
        sup := fun x y => eq (M.sup (eq.symm x) (eq.symm y))
        inf := fun x y => eq (M.inf (eq.symm x) (eq.symm y))
        top := eq M.top
        bot := eq M.bot
        sSup := fun S => eq (M.sSup (eq.symm '' S))
        sInf := fun S => eq (M.sInf (eq.symm '' S))
        le_sup_left := fun x y => by
          show M.le (eq.symm x) (eq.symm (eq (M.sup (eq.symm x) (eq.symm y))))
          rw [eq.symm_apply_apply]; exact le_sup_left
        le_sup_right := fun x y => by
          show M.le (eq.symm y) (eq.symm (eq (M.sup (eq.symm x) (eq.symm y))))
          rw [eq.symm_apply_apply]; exact le_sup_right
        sup_le := fun x y z hx hy => by
          show M.le (eq.symm (eq (M.sup (eq.symm x) (eq.symm y)))) (eq.symm z)
          rw [eq.symm_apply_apply]; exact sup_le hx hy
        inf_le_left := fun x y => by
          show M.le (eq.symm (eq (M.inf (eq.symm x) (eq.symm y)))) (eq.symm x)
          rw [eq.symm_apply_apply]; exact inf_le_left
        inf_le_right := fun x y => by
          show M.le (eq.symm (eq (M.inf (eq.symm x) (eq.symm y)))) (eq.symm y)
          rw [eq.symm_apply_apply]; exact inf_le_right
        le_inf := fun x y z hx hy => by
          show M.le (eq.symm x) (eq.symm (eq (M.inf (eq.symm y) (eq.symm z))))
          rw [eq.symm_apply_apply]; exact le_inf hx hy
        le_top := fun x => by
          show M.le (eq.symm x) (eq.symm (eq M.top))
          rw [eq.symm_apply_apply]; exact le_top
        bot_le := fun x => by
          show M.le (eq.symm (eq M.bot)) (eq.symm x)
          rw [eq.symm_apply_apply]; exact bot_le
        isLUB_sSup := fun S => ⟨fun z hz => by
            show M.le (eq.symm z) (eq.symm (eq (M.sSup (eq.symm '' S))))
            rw [eq.symm_apply_apply]; exact le_sSup ⟨z, hz, rfl⟩,
          fun u hu => by
            show M.le (eq.symm (eq (M.sSup (eq.symm '' S)))) (eq.symm u)
            rw [eq.symm_apply_apply]
            exact sSup_le fun w hw => by rcases hw with ⟨z, hz, rfl⟩; exact hu hz⟩
        isGLB_sInf := fun S => ⟨fun z hz => by
            show M.le (eq.symm (eq (M.sInf (eq.symm '' S)))) (eq.symm z)
            rw [eq.symm_apply_apply]; exact sInf_le ⟨z, hz, rfl⟩,
          fun l hl => by
            show M.le (eq.symm l) (eq.symm (eq (M.sInf (eq.symm '' S))))
            rw [eq.symm_apply_apply]
            exact le_sInf fun w hw => by rcases hw with ⟨z, hz, rfl⟩; exact hl hz⟩ }
  have hab : L.le a b := (coh a b).mpr ab
  let eIcc : Set.Icc a b ≃ @Set.Icc Q L.toPreorder a b :=
    { toFun := fun z => ⟨z.1, (coh a z.1).mpr z.2.1, (coh z.1 b).mpr z.2.2⟩
      invFun := fun z => ⟨z.1, (coh a z.1).mp z.2.1, (coh z.1 b).mp z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eqv : P ≃ @Set.Icc Q L.toPreorder a b := e.toEquiv.trans eIcc
  let Licc : CompleteLattice (@Set.Icc Q L.toPreorder a b) := iccCL L a b hab
  let K : CompleteLattice P := eqvCL eqv.symm Licc
  refine ⟨K, ?_, ?_, ?_⟩
  · intro x y
    change L.le (e x).1 (e y).1 ↔ x ≤ y
    rw [coh]
    exact e.le_iff_le
  · constructor
    · intro x y z h
      have h1 := congrArg eqv h
      change eqv (eqv.symm (Licc.sup (eqv x) (eqv y))) =
        eqv (eqv.symm (Licc.sup (eqv x) (eqv z))) at h1
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
      have hv : L.sup (eqv x).1 (eqv y).1 = L.sup (eqv x).1 (eqv z).1 := congrArg Subtype.val h1
      have h2 : Licc.sup (eqv x) (Licc.inf (eqv y) (eqv z)) = Licc.sup (eqv x) (eqv y) :=
        Subtype.ext (sd.1 (eqv x).1 (eqv y).1 (eqv z).1 hv)
      change eqv.symm (Licc.sup (eqv x) (eqv (eqv.symm (Licc.inf (eqv y) (eqv z))))) =
        eqv.symm (Licc.sup (eqv x) (eqv y))
      rw [Equiv.apply_symm_apply]
      exact congrArg eqv.symm h2
    · intro x y z h
      have h1 := congrArg eqv h
      change eqv (eqv.symm (Licc.inf (eqv x) (eqv y))) =
        eqv (eqv.symm (Licc.inf (eqv x) (eqv z))) at h1
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
      have hv : L.inf (eqv x).1 (eqv y).1 = L.inf (eqv x).1 (eqv z).1 := congrArg Subtype.val h1
      have h2 : Licc.inf (eqv x) (Licc.sup (eqv y) (eqv z)) = Licc.inf (eqv x) (eqv y) :=
        Subtype.ext (sd.2 (eqv x).1 (eqv y).1 (eqv z).1 hv)
      change eqv.symm (Licc.inf (eqv x) (eqv (eqv.symm (Licc.sup (eqv y) (eqv z))))) =
        eqv.symm (Licc.inf (eqv x) (eqv y))
      rw [Equiv.apply_symm_apply]
      exact congrArg eqv.symm h2
  · intro x y hxy
    have hxy' : (eqv x).1 ≠ (eqv y).1 := fun h => hxy (eqv.injective (Subtype.ext h))
    obtain ⟨k, F, f, hsurj, hfxy⟩ := sep (eqv x).1 (eqv y).1 hxy'
    have hfab : F.le (f a) (f b) := hom_mono L F f hab
    let LF : CompleteLattice (@Set.Icc (Fin k) F.toPreorder (f a) (f b)) :=
      iccCL F (f a) (f b) hfab
    let eF : (@Set.Icc (Fin k) F.toPreorder (f a) (f b)) ≃
        Fin (Fintype.card (@Set.Icc (Fin k) F.toPreorder (f a) (f b))) :=
      Fintype.equivFin _
    let Fm : CompleteLattice (Fin (Fintype.card (@Set.Icc (Fin k) F.toPreorder (f a) (f b)))) :=
      eqvCL eF LF
    let gFun : @Set.Icc Q L.toPreorder a b → @Set.Icc (Fin k) F.toPreorder (f a) (f b) :=
      fun z => ⟨f z.1, hom_mono L F f z.2.1, hom_mono L F f z.2.2⟩
    let hhom : @CompleteLatticeHom P
        (Fin (Fintype.card (@Set.Icc (Fin k) F.toPreorder (f a) (f b)))) K Fm :=
        { toFun := fun p => eF (gFun (eqv p))
          map_sInf' := fun S => by
            apply eF.symm.injective
            rw [eF.symm_apply_apply]
            change gFun (eqv (eqv.symm (Licc.sInf (eqv '' S)))) =
              eF.symm (eF (LF.sInf (eF.symm '' ((fun p => eF (gFun (eqv p))) '' S))))
            rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
            apply Subtype.ext
            change f (L.inf b (L.sInf (Subtype.val '' (eqv '' S)))) =
              F.inf (f b) (F.sInf (Subtype.val '' (eF.symm '' ((fun p => eF (gFun (eqv p))) '' S))))
            have hi := f.map_sInf' (Subtype.val '' (eqv '' S))
            change f (L.sInf (Subtype.val '' (eqv '' S))) =
              F.sInf (f '' (Subtype.val '' (eqv '' S))) at hi
            rw [hom_map_inf L F f, hi]
            congr 2
            simp only [Set.image_image,Equiv.symm_apply_apply,gFun]
          map_sSup' := fun S => by
            apply eF.symm.injective
            rw [eF.symm_apply_apply]
            change gFun (eqv (eqv.symm (Licc.sSup (eqv '' S)))) =
              eF.symm (eF (LF.sSup (eF.symm '' ((fun p => eF (gFun (eqv p))) '' S))))
            rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
            apply Subtype.ext
            change f (L.sup a (L.sSup (Subtype.val '' (eqv '' S)))) =
              F.sup (f a) (F.sSup (Subtype.val '' (eF.symm '' ((fun p => eF (gFun (eqv p))) '' S))))
            have hs := f.map_sSup' (Subtype.val '' (eqv '' S))
            change f (L.sSup (Subtype.val '' (eqv '' S))) =
              F.sSup (f '' (Subtype.val '' (eqv '' S))) at hs
            rw [hom_map_sup L F f, hs]
            congr 2
            simp only [Set.image_image,Equiv.symm_apply_apply,gFun] }
    have hg_surj : Function.Surjective gFun := by
      intro w
      obtain ⟨q, hq⟩ := hsurj w.1
      let z : @Set.Icc Q L.toPreorder a b := ⟨L.inf (L.sup a q) b,
        @le_inf Q L.toSemilatticeInf _ _ _ (@le_sup_left Q L.toSemilatticeSup a q) hab,
        @inf_le_right Q L.toSemilatticeInf (L.sup a q) b⟩
      refine ⟨z, Subtype.ext ?_⟩
      change f (L.inf (L.sup a q) b) = w.1
      rw [hom_map_inf L F f, hom_map_sup L F f, hq]
      have h1 : F.sup (f a) w.1 = w.1 :=
        (@sup_eq_right (Fin k) F.toSemilatticeSup (f a) w.1).mpr w.2.1
      rw [h1]
      exact (@inf_eq_left (Fin k) F.toSemilatticeInf w.1 (f b)).mpr w.2.2
    refine ⟨Fintype.card (@Set.Icc (Fin k) F.toPreorder (f a) (f b)), Fm, hhom,
      eF.surjective.comp (hg_surj.comp eqv.surjective), ?_⟩
    intro heq
    have h1 : gFun (eqv x) = gFun (eqv y) := eF.injective heq
    exact hfxy (congrArg Subtype.val h1)

end

section

open OMA.S_arxiv_2502_05875

section

variable {A J : Type} [PartialOrder A] [Preorder J]
  {B : J → Type} [∀ j, CompleteLattice (B j)]

private theorem localSup (r : ∀ j, A → B j) (e : ∀ j, B j → A)
    (lo : ∀ j, GaloisConnection (e j) (r j))
    (inc : ∀ x : A, Monotone fun j => e j (r j x))
    (sep : ∀ x y : A, (∀ j, r j x ≤ r j y) → x ≤ y)
    (dc : ∀ f : J → A, Monotone f → ∃ z, IsLUB (Set.range f) z)
    (s : Set A) : ∃ z, IsLUB s z := by
  let F : J → A := fun j => e j (⨆ x : s, r j x.val)
  have ex (j : J) (y : A) : F j ≤ y ↔ ∀ x : s, e j (r j x.val) ≤ y := by
    change e j (⨆ x : s, r j x.val) ≤ y ↔ _
    rw [lo j, iSup_le_iff]
    exact forall_congr' fun x => (lo j _ _).symm
  have fm : Monotone F := by
    intro i j ij
    apply (ex i _).mpr
    intro x
    exact (inc x.val ij).trans ((ex j (F j)).mp le_rfl x)
  obtain ⟨z,u,h⟩ := dc F fm
  refine ⟨z, ?_, ?_⟩
  · intro x hx
    apply sep
    intro j
    apply (lo j _ _).mp
    exact (ex j z).mp (u (Set.mem_range_self j)) ⟨x,hx⟩
  · intro y hy
    apply h
    rintro _ ⟨j,rfl⟩
    exact (ex j y).mpr fun x => (lo j _ _).mpr ((lo j).monotone_u (hy x.property))

private theorem transfer (r : ∀ j, A → B j) (e g : ∀ j, B j → A)
    (lo : ∀ j, GaloisConnection (e j) (r j))
    (hi : ∀ j, GaloisConnection (r j) (g j))
    (sur : ∀ j, Function.Surjective (r j))
    (inc : ∀ x : A, Monotone fun j => e j (r j x))
    (sep : ∀ x y : A, (∀ j, r j x ≤ r j y) → x ≤ y)
    (dc : ∀ f : J → A, Monotone f → ∃ z, IsLUB (Set.range f) z)
    (sd : ∀ j, IsSemidistributive (B j))
    (fin : ∀ j, HasSeparatingFiniteQuotients (B j)) :
    ∃ L : CompleteLattice A, (∀ x y, L.le x y ↔ x ≤ y) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  choose z hz using localSup r e lo inc sep dc
  let : SupSet A := ⟨z⟩
  let L : CompleteLattice A := completeLatticeOfSup A hz
  let R (j : J) : CompleteLatticeHom A (B j) :=
    { toFun := r j
      map_sInf' := by
        intro s
        change r j (sInf s) = sInf (r j '' s)
        rw [(lo j).u_sInf,sInf_image]
      map_sSup' := by
        intro s
        change r j (sSup s) = sSup (r j '' s)
        rw [(hi j).l_sSup,sSup_image] }
  have eq (x y : A) (h : ∀ j, R j x = R j y) : x=y :=
    le_antisymm (sep x y fun j => (h j).le) (sep y x fun j => (h j).ge)
  refine ⟨L,fun _ _ => Iff.rfl,⟨?_,?_⟩,?_⟩
  · intro a b c h
    apply eq
    intro j
    have hh := congrArg (R j) h
    rw [map_sup,map_sup] at hh
    rw [map_sup,map_inf,map_sup]
    exact (sd j).1 _ _ _ hh
  · intro a b c h
    apply eq
    intro j
    have hh := congrArg (R j) h
    rw [map_inf,map_inf] at hh
    rw [map_inf,map_sup,map_inf]
    exact (sd j).2 _ _ _ hh
  · intro a b h
    obtain ⟨j,ne⟩ : ∃ j, R j a ≠ R j b := by
      by_contra! h'
      exact h (eq a b h')
    obtain ⟨k,F,f,hf,hs⟩ := fin j _ _ ne
    let := F
    exact ⟨k,F,f.comp (R j),hf.comp (sur j),hs⟩

end

section

variable {I : Type} {M : CoxeterMatrix I}

private theorem union_dc (f : Finset I → Biclosed M) (h : Monotone f) :
    ∃ z, IsLUB (Set.range f) z := by
  classical
  let D := {x | ∃ j, x ∈ (f j).val}
  have sub : D ⊆ positiveRoots M := by
    rintro x ⟨j,hx⟩
    exact (f j).property.1 hx
  have cl : ClosedInRoots (positiveRoots M) D := by
    rintro x y ⟨i,hx⟩ ⟨j,hy⟩ a b ha hb hr
    refine ⟨i ∪ j,(f (i ∪ j)).property.2.1 _ _ ?_ ?_ a b ha hb hr⟩
    · exact (show (f i).val ⊆ (f (i ∪ j)).val from h Finset.subset_union_left) hx
    · exact (show (f j).val ⊆ (f (i ∪ j)).val from h Finset.subset_union_right) hy
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ D) := by
    rintro x y ⟨ux,hx⟩ ⟨uy,hy⟩ a b ha hb hr
    refine ⟨hr,?_⟩
    rintro ⟨j,hj⟩
    exact ((f j).property.2.2 x y ⟨ux,fun h => hx ⟨j,h⟩⟩
      ⟨uy,fun h => hy ⟨j,h⟩⟩ a b ha hb hr).2 hj
  refine ⟨⟨D,sub,cl,co⟩,?_,?_⟩
  · rintro _ ⟨i,rfl⟩ x hx
    exact ⟨i,hx⟩
  · intro y hy
    rintro x ⟨i,hi⟩
    exact (show (f i).val ⊆ y.val from hy (Set.mem_range_self i)) hi

end

end

def H1 : Prop :=
  ∀ d : ℕ,
    let port := fun i : ℕ => 2 * ((d+1)*(i+1))
    let tag := fun i j : ℕ =>
      let p := Nat.unpair i
      let q := Nat.unpair j
      let rows : List (List ℕ) := (Encodable.decode p.1).getD []
      (rows.getD p.2 []).getD q.2 2
    let along := fun x y : ℕ =>
      if x=y then 1 else if x+1=y ∨ y+1=x then 3 else 2
    let spoke := fun i x y : ℕ => if x=port i ∧ y=0 then 3 else 2
    let link := fun i j x y : ℕ =>
      if x=port j ∧ y=port i+1 then max 2 (tag i j) else 2
    let entry := fun u v : Option ℕ × ℕ =>
      let x := u.2
      let y := v.2
      u.1.elim (v.1.elim (along x y) (fun j => spoke j x y))
        (fun i => v.1.elim (spoke i y x) (fun j =>
          if i=j then along x y else if i<j then link i j x y else link j i y x))
    ∃ M : CoxeterMatrix (Option ℕ × ℕ),
      (∀ a b, M a b = entry a b) ∧
      (∀ a b, M a b ≠ 0) ∧
      (∀ a b, Relation.ReflTransGen (fun u v => M u v ≠ 2) a b) ∧
      (∃ f : Option ℕ × ℕ → Bool, ∀ a b, a ≠ b → f a = f b → M a b = 2) ∧
      (∀ u, ∃ b c w, ∀ v, u ≠ v → M u v ≠ 2 → v=b ∨ v=c ∨ v=w) ∧
      (∀ S : Finset (Option ℕ × ℕ), S.Nonempty →
        (∀ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ (u ≠ v ∧ M u v ≠ 2) ∧ (u ≠ w ∧ M u w ≠ 2)) →
        2*d+2 ≤ S.card) ∧
      (∀ (T : Type) [Finite T] (D : CoxeterMatrix T),
        ∃ a b : Biclosed M, a ≤ b ∧ Nonempty (Biclosed D ≃o Set.Icc a b)) ∧
      ∀ (I : Type) (D : CoxeterMatrix I) (J : Finset I),
        ∃ a b : Biclosed M, a ≤ b ∧
        ∃ (r : Biclosed D → Set.Icc a b) (e g : Set.Icc a b → Biclosed D),
          GaloisConnection e r ∧ GaloisConnection r g ∧ Function.Surjective r ∧
          ∀ C x, x ∈ (e (r C)).val ↔ x ∈ C.val ∧ ∀ i ∉ J, x i=0

def H2 : Prop :=
  ∃ d : ℕ,
    let port := fun i : ℕ => 2 * ((d+1)*(i+1))
    let tag := fun i j : ℕ =>
      let p := Nat.unpair i
      let q := Nat.unpair j
      let rows : List (List ℕ) := (Encodable.decode p.1).getD []
      (rows.getD p.2 []).getD q.2 2
    let along := fun x y : ℕ =>
      if x=y then 1 else if x+1=y ∨ y+1=x then 3 else 2
    let spoke := fun i x y : ℕ => if x=port i ∧ y=0 then 3 else 2
    let link := fun i j x y : ℕ =>
      if x=port j ∧ y=port i+1 then max 2 (tag i j) else 2
    let entry := fun u v : Option ℕ × ℕ =>
      let x := u.2
      let y := v.2
      u.1.elim (v.1.elim (along x y) (fun j => spoke j x y))
        (fun i => v.1.elim (spoke i y x) (fun j =>
          if i=j then along x y else if i<j then link i j x y else link j i y x))
    ∀ M : CoxeterMatrix (Option ℕ × ℕ), (∀ a b, M a b = entry a b) →
      ∃ L : CompleteLattice (Biclosed M),
        (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
          @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L

theorem main : H1 → H2 → OMA.R_arxiv_2502_05875_R1.H2 := by
  rintro h1 ⟨d,h2⟩ I D _ _
  obtain ⟨M,rule,_,_,_,_,_,_,project⟩ := h1 d
  obtain ⟨L,coh,sd,sep⟩ := h2 M rule
  have data (J : Finset I) :
      ∃ (a b : Biclosed M) (r : Biclosed D → Set.Icc a b) (e g : Set.Icc a b → Biclosed D),
        GaloisConnection e r ∧ GaloisConnection r g ∧ Function.Surjective r ∧
        (∀ C x, x ∈ (e (r C)).val ↔ x ∈ C.val ∧ ∀ i ∉ J, x i=0) ∧
        ∃ K : CompleteLattice (Set.Icc a b), (∀ x y, K.le x y ↔ x ≤ y) ∧
          @IsSemidistributive _ K.toLattice ∧ @HasSeparatingFiniteQuotients _ K := by
    obtain ⟨a,b,ab,r,e,g,lo,hi,sur,k⟩ := project I D J
    exact ⟨a,b,r,e,g,lo,hi,sur,k,
      interval_inherit a b (OrderIso.refl _) ab L coh sd sep⟩
  choose a b r e g hr hg hs he K ord semi fin using data
  have lo : ∀ J, @GaloisConnection _ _ (K J).toPreorder _ (e J) (r J) := by
    intro J B C
    exact (hr J B C).trans (ord J B (r J C)).symm
  have hi : ∀ J, @GaloisConnection _ _ _ (K J).toPreorder (r J) (g J) := by
    intro J C B
    exact (ord J (r J C) B).trans (hg J C B)
  have inc : ∀ x, Monotone fun J => e J (r J x) := by
    intro x J A hj y hy
    obtain ⟨hx,hw⟩ := (he J x y).mp hy
    exact (he A x y).mpr ⟨hx,fun i h => hw i (fun z => h (hj z))⟩
  have det : ∀ x y, (∀ J, (K J).le (r J x) (r J y)) → x ≤ y := by
    intro x y le v hv
    let J := v.support
    have hu : v ∈ (e J (r J x)).val :=
      (he _ _ _).mpr ⟨hv,fun i h => Finsupp.notMem_support_iff.mp h⟩
    exact (show (e J (r J x)).val ⊆ y.val from (lo J _ _).mpr (le J)) hu
  exact @transfer _ _ _ _ (fun J => Set.Icc (a J) (b J)) K r e g lo hi hs inc det union_dc semi fin

end OMA.R_arxiv_2502_05875_R1_H2_R3
