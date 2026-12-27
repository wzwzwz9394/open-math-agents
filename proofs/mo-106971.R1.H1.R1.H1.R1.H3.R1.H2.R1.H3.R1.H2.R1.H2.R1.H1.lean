import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

-- Credit: @bigdegenenergy

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial Opposite
open scoped MonoidalCategory

noncomputable section

namespace OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

private def comparisonData {X Y : SSet.{0}} (f : X ⟶ Y)
    (_ : ∀ m, Function.Surjective (f.app m)) :
    Arrow SSet.{0} :=
  Arrow.mk f

/-- The cocycle comparison, recovered from the parent proposition. -/
private def comparisonArrow : Arrow SSet.{0} :=
  comparisonData _ OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.comparison_surjective

private abbrev comparison := comparisonArrow.hom

private def ends (X : SSet.{0}) : (X ⊗ Δ[1]).Subcomplex where
  obj m := {z | ∀ i, SSet.stdSimplex.asOrderHom z.2 i =
    SSet.stdSimplex.asOrderHom z.2 0}
  map f z hz i := by
    change SSet.stdSimplex.asOrderHom z.2 (f.unop.toOrderHom i) =
      SSet.stdSimplex.asOrderHom z.2 (f.unop.toOrderHom 0)
    exact (hz _).trans (hz _).symm

private def endMap {X : SSet.{0}} (g h : X ⟶ X) : (ends X).toSSet ⟶ X where
  app m := TypeCat.ofHom fun z =>
    if SSet.stdSimplex.asOrderHom z.val.2 0 = 0 then g.app m z.val.1 else h.app m z.val.1
  naturality m n f := by
    ext z
    have he : SSet.stdSimplex.asOrderHom ((X ⊗ Δ[1]).map f z.val).2 0 =
        SSet.stdSimplex.asOrderHom z.val.2 0 := z.property _
    change (if SSet.stdSimplex.asOrderHom ((X ⊗ Δ[1]).map f z.val).2 0 = 0 then
        g.app n (X.map f z.val.1) else h.app n (X.map f z.val.1)) =
      X.map f (if SSet.stdSimplex.asOrderHom z.val.2 0 = 0 then
        g.app m z.val.1 else h.app m z.val.1)
    rw [he]
    split_ifs
    · exact ConcreteCategory.congr_hom (g.naturality f) _
    · exact ConcreteCategory.congr_hom (h.naturality f) _

-- Boundary lifts give a section and a simplicial homotopy.
private theorem rlpIso {X Y : SSet.{0}} (p : X ⟶ Y)
    (hp : ∀ n : ℕ, HasLiftingProperty (SSet.boundary n).ι p) (k : ℕ) :
    IsIso (SSet.homologyMap p (AddCommGrpCat.of ℤ) k) := by
  have hr : (MorphismProperty.monomorphisms SSet.{0}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hp n
  let B : Y.Subcomplex := ⊥
  letI : HasLiftingProperty B.ι p := hr _ (MorphismProperty.monomorphisms.infer_property _)
  let s0 : B.toSSet ⟶ X := (SSet.Subcomplex.isInitialBot (X := Y)).to X
  have sq0 : CommSq s0 B.ι p (𝟙 Y) :=
    ⟨(SSet.Subcomplex.isInitialBot (X := Y)).hom_ext _ _⟩
  let s := sq0.lift
  have hs : s ≫ p = 𝟙 Y := sq0.fac_right
  let B' := ends X
  letI : HasLiftingProperty B'.ι p := hr _ (MorphismProperty.monomorphisms.infer_property _)
  let q : X ⊗ Δ[1] ⟶ Y := CartesianMonoidalCategory.fst _ _ ≫ p
  have sq : CommSq (endMap (p ≫ s) (𝟙 X)) B'.ι p q := by
    constructor
    ext m z
    change p.app m (if SSet.stdSimplex.asOrderHom z.val.2 0 = 0 then
      s.app m (p.app m z.val.1) else z.val.1) = p.app m z.val.1
    split_ifs
    · exact ConcreteCategory.congr_hom (congr_app hs m) _
    · rfl
  have lifts (e : X ⟶ X ⊗ Δ[1])
      (he : ∀ (m : SimplexCategoryᵒᵖ) (x : X.obj m), e.app m x ∈ B'.obj m) :
      e ≫ sq.lift = SSet.Subcomplex.lift (B := B') e (by rintro m _ ⟨x, rfl⟩; exact he m x) ≫
        endMap (p ≫ s) (𝟙 X) := by
    let e' := SSet.Subcomplex.lift (B := B') e (by rintro m _ ⟨x, rfl⟩; exact he m x)
    calc
      e ≫ sq.lift = (e' ≫ B'.ι) ≫ sq.lift := rfl
      _ = e' ≫ (B'.ι ≫ sq.lift) := Category.assoc _ _ _
      _ = e' ≫ endMap (p ≫ s) (𝟙 X) := congrArg (fun f => e' ≫ f) sq.fac_left
  have hsim : SSet.Homotopy (p ≫ s) (𝟙 X) := by
    refine { h := sq.lift, h₀ := ?_, h₁ := ?_, rel := ?_ }
    · let he (m : SimplexCategoryᵒᵖ) (x : X.obj m) : SSet.ι₀.app m x ∈ B'.obj m :=
        fun _ => rfl
      rw [lifts SSet.ι₀ he]
      ext m x
      change (if (0 : Fin 2) = 0 then s.app m (p.app m x) else x) = s.app m (p.app m x)
      simp
    · let he (m : SimplexCategoryᵒᵖ) (x : X.obj m) : SSet.ι₁.app m x ∈ B'.obj m :=
        fun _ => rfl
      rw [lifts SSet.ι₁ he]
      ext m x
      change (if (1 : Fin 2) = 0 then s.app m (p.app m x) else x) = x
      simp
    · ext m x
      exact (x.1.property : x.1.val ∈ (⊥ : X.Subcomplex).obj m).elim
  let Z := AddCommGrpCat.of ℤ
  let f := SSet.homologyMap p Z k
  let g := SSet.homologyMap s Z k
  have hfg : f ≫ g = 𝟙 _ := by
    simpa only [f, g, SSet.homologyMap_comp, SSet.homologyMap_id] using hsim.congr_homologyMap Z k
  have hgf : g ≫ f = 𝟙 _ := by
    simpa only [f, g, SSet.homologyMap_comp, SSet.homologyMap_id] using
      congrArg (fun a : Y ⟶ Y => SSet.homologyMap a Z k) hs
  exact ⟨⟨g, hfg, hgf⟩⟩

private theorem fillLow {X Y : SSet.{0}} (p : X ⟶ Y)
    (honto : ∀ m, Function.Surjective (p.app m))
    (hvertex : Subsingleton (X _⦋0⦌)) (n : ℕ) (hn : n ≤ 1) :
    HasLiftingProperty (SSet.boundary n).ι p := by
  constructor
  intro f g sq
  obtain ⟨a, ha⟩ := honto _ (SSet.yonedaEquiv g)
  let l : Δ[n] ⟶ X := SSet.yonedaEquiv.symm a
  have hl : l ≫ p = g := by
    rw [SSet.yonedaEquiv_symm_comp, ha, Equiv.symm_apply_apply]
  have hf : (SSet.boundary n).ι ≫ l = f := by
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · apply SSet.boundary.hom_ext₀
    · apply SSet.boundary.hom_ext
      intro j
      apply SSet.yonedaEquiv.injective
      exact hvertex.elim _ _
  exact ⟨⟨l, hf, hl⟩⟩

private theorem lowComparison (n : ℕ) (hn : n ≤ 1) :
    HasLiftingProperty (SSet.boundary n).ι comparison := by
  apply fillLow comparison _ _ n hn
  · exact OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.comparison_surjective
  · constructor
    intro a b
    apply Subtype.ext
    funext i j k
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, a.property.1, b.property.1]

private abbrev Cube (n : ℕ) :=
  { a : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℤ //
    (∀ j k, a 0 j k = 0) ∧ (∀ i k, a i 0 k = 0) ∧ (∀ i j, a i j 0 = 0) }

private def rect {V : Type} (a : V → V → V → ℤ) (b i c j d k : V) : ℤ :=
  a i j k - a b j k - a i c k - a i j d + a b c k + a b j d + a i c d - a b c d

private theorem transportRect {n m : ℕ} (a : Cube n) (f : ⦋m⦌ ⟶ ⦋n⦌)
    (b i c j d k : Fin (m + 1)) :
    rect (show Cube m from comparisonArrow.left.map f.op a).val b i c j d k =
    rect a.val (f.toOrderHom b) (f.toOrderHom i) (f.toOrderHom c)
      (f.toOrderHom j) (f.toOrderHom d) (f.toOrderHom k) :=
  OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.box_pull a _ _ _ _ _ _ _ _ _

private abbrev X := comparisonArrow.left
private abbrev Y := comparisonArrow.right

private def chart {n : ℕ} (b : (SSet.boundary (n + 1)).toSSet ⟶ X)
    (u : Fin (n + 2)) : Cube n :=
  SSet.yonedaEquiv (SSet.boundary.ι u ≫ b)

private theorem chart_restrict {n m : ℕ} (b : (SSet.boundary (n + 1)).toSSet ⟶ X)
    {u v : Fin (n + 2)} (f g : ⦋m⦌ ⟶ ⦋n⦌)
    (h : f ≫ SimplexCategory.δ u = g ≫ SimplexCategory.δ v) :
    X.map f.op (chart b u) = X.map g.op (chart b v) := by
  have h' : SSet.stdSimplex.map f ≫ SSet.boundary.ι u =
      SSet.stdSimplex.map g ≫ SSet.boundary.ι v := by
    rw [← cancel_mono (SSet.boundary (n + 1)).ι, Category.assoc, Category.assoc,
      SSet.boundary.ι_ι, SSet.boundary.ι_ι]
    exact congrArg SSet.stdSimplex.map h
  have aux (q : ⦋m⦌ ⟶ ⦋n⦌) (u : Fin (n + 2)) :
      SSet.yonedaEquiv (SSet.stdSimplex.map q ≫ SSet.boundary.ι u ≫ b) =
        X.map q.op (chart b u) := by
    rw [← Equiv.symm_apply_apply SSet.yonedaEquiv (SSet.boundary.ι u ≫ b)]
    rfl
  rw [← aux, ← aux, ← Category.assoc, ← Category.assoc, h']

private def del {n : ℕ} (u x : Fin (n + 2)) : Fin (n + 1) :=
  if h : x ≠ u then (finSuccAboveOrderIso u).symm ⟨x, h⟩ else 0

private theorem del_right {n : ℕ} {u x : Fin (n + 2)} (h : x ≠ u) :
    u.succAbove (del u x) = x := by
  simp only [del, dif_pos h]
  exact congrArg Subtype.val ((finSuccAboveOrderIso u).apply_symm_apply ⟨x, h⟩)

private theorem del_left {n : ℕ} (u : Fin (n + 2)) (x : Fin (n + 1)) :
    del u (u.succAbove x) = x :=
  (Fin.succAbove_right_injective (p := u)) (del_right (Fin.succAbove_ne _ _))

private def chartRect {n : ℕ} (b : (SSet.boundary (n + 1)).toSSet ⟶ X)
    (u : Fin (n + 2)) (i₀ i₁ j₀ j₁ k₀ k₁ : Fin (n + 2)) : ℤ :=
  rect (chart b u).val (del u i₀) (del u i₁) (del u j₀) (del u j₁)
    (del u k₀) (del u k₁)

private theorem agreeCharts {n : ℕ} (b : (SSet.boundary (n + 2)).toSSet ⟶ X)
    {u v i₀ i₁ j₀ j₁ k₀ k₁ : Fin (n + 3)}
    (hu : ∀ x ∈ ({i₀, i₁, j₀, j₁, k₀, k₁} : Finset _), x ≠ u)
    (hv : ∀ x ∈ ({i₀, i₁, j₀, j₁, k₀, k₁} : Finset _), x ≠ v) :
    chartRect b u i₀ i₁ j₀ j₁ k₀ k₁ = chartRect b v i₀ i₁ j₀ j₁ k₀ k₁ := by
  by_cases huv : u = v
  · subst v
    rfl
  let w := del u v
  let f : ⦋n⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.δ w
  have he : ∀ t, (f ≫ SimplexCategory.δ u).toOrderHom t ≠ v := by
    intro t ht
    have ht' : u.succAbove (w.succAbove t) = u.succAbove w :=
      ht.trans (del_right (Ne.symm huv)).symm
    exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective ht')
  obtain ⟨g, hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective'
    (f ≫ SimplexCategory.δ u) v he
  have hg' : ∀ t, g.toOrderHom t = del v (u.succAbove (w.succAbove t)) := by
    intro t
    have e := congrArg (fun a : ⦋n⦌ ⟶ ⦋n + 2⦌ => a.toOrderHom t) hg
    change u.succAbove (w.succAbove t) = v.succAbove (g.toOrderHom t) at e
    rw [e, del_left]
  have lift (t : Fin (n + 3)) (htu : t ≠ u) (htv : t ≠ v) :
      f.toOrderHom (del w (del u t)) = del u t ∧
      g.toOrderHom (del w (del u t)) = del v t := by
    have h : del u t ≠ w := by
      intro e
      exact htv ((del_right htu).symm.trans (e ▸ del_right (Ne.symm huv)))
    refine ⟨del_right h, ?_⟩
    rw [hg', del_right h, del_right htu]
  have h0 := lift i₀ (hu _ (by simp)) (hv _ (by simp))
  have h1 := lift i₁ (hu _ (by simp)) (hv _ (by simp))
  have h2 := lift j₀ (hu _ (by simp)) (hv _ (by simp))
  have h3 := lift j₁ (hu _ (by simp)) (hv _ (by simp))
  have h4 := lift k₀ (hu _ (by simp)) (hv _ (by simp))
  have h5 := lift k₁ (hu _ (by simp)) (hv _ (by simp))
  have eq := congrArg (fun (a : Cube n) => rect a.val (del w (del u i₀))
    (del w (del u i₁)) (del w (del u j₀)) (del w (del u j₁))
    (del w (del u k₀)) (del w (del u k₁))) (chart_restrict b f g hg)
  simpa only [transportRect, h0.1, h1.1, h2.1, h3.1, h4.1, h5.1,
    h0.2, h1.2, h2.2, h3.2, h4.2, h5.2, chartRect] using eq

private theorem missing {N : ℕ} (s : Finset (Fin N)) (h : s.card < N) :
    ∃ u : Fin N, u ∉ s := by
  by_contra! hn
  have he : s = Finset.univ := Finset.eq_univ_of_forall hn
  simp [he] at h

-- Read each anchored coordinate in a face that contains its four vertices.
private def globalValue {n : ℕ} (hn : 5 ≤ n + 2)
    (b : (SSet.boundary (n + 2)).toSSet ⟶ X) (i j k : Fin (n + 3)) : ℤ :=
  let u := (missing ({0, i, j, k} : Finset _) (by
    have h := Finset.card_le_four (a := (0 : Fin (n + 3))) (b := i) (c := j) (d := k)
    omega)).choose
  chartRect b u 0 i 0 j 0 k

private theorem globalValue_eq {n : ℕ} (hn : 5 ≤ n + 2)
    (b : (SSet.boundary (n + 2)).toSSet ⟶ X) (u i j k : Fin (n + 3))
    (hu : u ∉ ({0, i, j, k} : Finset _)) :
    globalValue hn b i j k = chartRect b u 0 i 0 j 0 k := by
  unfold globalValue
  apply agreeCharts
  · intro x hx he
    exact (Exists.choose_spec (missing ({0, i, j, k} : Finset _) (by
      have h := Finset.card_le_four (a := (0 : Fin (n + 3))) (b := i) (c := j) (d := k)
      omega)))
      (he ▸ (show x ∈ ({0, i, j, k} : Finset _) from by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))
  · intro x hx he
    exact hu (he ▸ (show x ∈ ({0, i, j, k} : Finset _) from by simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))

private def glue {n : ℕ} (hn : 5 ≤ n + 2)
    (b : (SSet.boundary (n + 2)).toSSet ⟶ X) : Cube (n + 2) :=
  ⟨globalValue hn b, fun _ _ => by unfold globalValue chartRect rect; ring,
    fun _ _ => by unfold globalValue chartRect rect; ring,
    fun _ _ => by unfold globalValue chartRect rect; ring⟩

private theorem glue_face {n : ℕ} (hn : 5 ≤ n + 2)
    (b : (SSet.boundary (n + 2)).toSSet ⟶ X) (u : Fin (n + 3)) :
    X.map (SimplexCategory.δ u).op (glue hn b) = chart b u := by
  apply Subtype.ext
  funext i j k
  let r := u.succAbove 0
  let s := u.succAbove i
  let t := u.succAbove j
  let v := u.succAbove k
  obtain ⟨w, hw⟩ := missing ({0, r, s, t, v} : Finset _) (by
    have h := Finset.card_le_five (a := (0 : Fin (n + 3))) (b := r) (c := s) (d := t) (e := v)
    omega)
  change rect (globalValue hn b) r s r t r v = (chart b u).val i j k
  calc
    _ = chartRect b w r s r t r v := by
      unfold rect at ⊢
      repeat rw [globalValue_eq hn b w _ _ _ (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw ⊢
        tauto)]
      unfold chartRect rect
      ring
    _ = chartRect b u r s r t r v := by
      apply agreeCharts
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact Ne.symm (by tauto)
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact Fin.succAbove_ne _ _
    _ = _ := by
      simp [chartRect, rect, r, s, t, v, del_left, (chart b u).property.1,
        (chart b u).property.2.1, (chart b u).property.2.2]

private theorem yoneda_restrict {W : SSet.{0}} {m n : ℕ}
    (f : ⦋m⦌ ⟶ ⦋n⦌) (g : Δ[n] ⟶ W) :
    SSet.yonedaEquiv (SSet.stdSimplex.map f ≫ g) = W.map f.op (SSet.yonedaEquiv g) := by
  obtain ⟨x, rfl⟩ := (SSet.yonedaEquiv (X := W) (n := ⦋n⦌)).symm.surjective g
  rw [Equiv.apply_symm_apply]
  apply (SSet.yonedaEquiv (X := W) (n := ⦋m⦌)).symm.injective
  rw [Equiv.symm_apply_apply]
  ext d y
  obtain ⟨q, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective y
  change W.map (q ≫ f).op x = W.map q.op (W.map f.op x)
  exact ConcreteCategory.congr_hom (W.map_comp f.op q.op) x

private theorem highComparison (N : ℕ) (hN : 5 ≤ N) :
    HasLiftingProperty (SSet.boundary N).ι comparison := by
  cases N with
  | zero => omega
  | succ N =>
    cases N with
    | zero => omega
    | succ n =>
      constructor
      intro b g sq
      let a := glue hN b
      let l : Δ[n + 2] ⟶ X := SSet.yonedaEquiv.symm a
      have hleft : (SSet.boundary (n + 2)).ι ≫ l = b := by
        apply SSet.boundary.hom_ext
        intro u
        apply SSet.yonedaEquiv.injective
        rw [← Category.assoc, SSet.boundary.ι_ι]
        change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ u) ≫ l) = _
        rw [yoneda_restrict]
        have e : SSet.yonedaEquiv l = a := Equiv.apply_symm_apply _ _
        exact (congrArg (fun x : Cube (n + 2) => X.map (SimplexCategory.δ u).op x) e).trans
          (glue_face hN b u)
      have hf (u : Fin (n + 3)) : SSet.stdSimplex.δ u ≫ (l ≫ comparison) =
          SSet.stdSimplex.δ u ≫ g := by
        rw [← SSet.boundary.ι_ι, Category.assoc, Category.assoc, ← Category.assoc (SSet.boundary (n + 2)).ι,
          hleft, sq.w]
      have hr : l ≫ comparison = g := by
        apply SSet.yonedaEquiv.injective
        apply Subtype.ext
        funext v
        have hv : ¬ Function.Surjective v.toOrderHom := by
          intro hs
          have hh := Fintype.card_le_of_surjective _ hs
          simp only [Fintype.card_fin] at hh
          omega
        obtain ⟨u, w, hw⟩ := SimplexCategory.eq_comp_δ_of_not_surjective v hv
        have e := congrArg (SSet.yonedaEquiv (X := Y) (n := ⦋n + 1⦌)) (hf u)
        change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ u) ≫ (l ≫ comparison)) =
          SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ u) ≫ g) at e
        rw [yoneda_restrict, yoneda_restrict] at e
        rw [hw]
        exact congrArg (fun (c : Y _⦋n + 1⦌) => c.val w) e
      exact ⟨⟨l, hleft, hr⟩⟩
private def extend {n : ℕ} (a : Fin n → Fin n → Fin n → ℤ)
    (i j k : Fin (n + 1)) : ℤ :=
  Fin.cases 0 (fun i => Fin.cases 0 (fun j => Fin.cases 0 (a i j) k) j) i

private theorem extZero₁ {n : ℕ} (a : Fin n → Fin n → Fin n → ℤ) (j k : Fin (n + 1)) :
    extend a 0 j k = 0 := rfl

private theorem extZero₂ {n : ℕ} (a : Fin n → Fin n → Fin n → ℤ) (i k : Fin (n + 1)) :
    extend a i 0 k = 0 := Fin.cases rfl (fun _ => rfl) i

private theorem extZero₃ {n : ℕ} (a : Fin n → Fin n → Fin n → ℤ) (i j : Fin (n + 1)) :
    extend a i j 0 = 0 := Fin.cases rfl (fun _ => Fin.cases rfl (fun _ => rfl) j) i

private theorem rectZero₁ {V : Type} (a : V → V → V → ℤ) (i c j d k : V) :
    rect a i i c j d k = 0 := by unfold rect; ring

private theorem rectZero₂ {V : Type} (a : V → V → V → ℤ) (b i j d k : V) :
    rect a b i j j d k = 0 := by unfold rect; ring

private theorem rectZero₃ {V : Type} (a : V → V → V → ℤ) (b i c j k : V) :
    rect a b i c j k k = 0 := by unfold rect; ring

private def expand {n : ℕ} (a : Fin n → Fin n → Fin n → ℤ) : Cube n :=
  ⟨extend a, extZero₁ a, extZero₂ a, extZero₃ a⟩

private def rawChart {n : ℕ} (b : (SSet.boundary (n + 1)).toSSet ⟶ X)
    (u : Fin (n + 2)) (i j k : Fin n) : ℤ :=
  (chart b u).val i.succ j.succ k.succ

private theorem expand_rawChart {n : ℕ} (b : (SSet.boundary (n + 1)).toSSet ⟶ X)
    (u : Fin (n + 2)) : extend (rawChart b u) = (chart b u).val := by
  funext i j k
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [extZero₁, (chart b u).property.1]
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [extZero₂, (chart b u).property.2.1]
  refine Fin.cases ?_ (fun _ => rfl) k
  rw [extZero₃, (chart b u).property.2.2]

private theorem rawCompatible {n : ℕ} (b : (SSet.boundary (n + 2)).toSSet ⟶ X)
    (s t : Fin (n + 2)) (hst : s ≤ t) (i j k : Fin (n + 1)) :
    rect (extend (rawChart b t.succ)) (s.succAbove 0) (s.succAbove i)
      (s.succAbove 0) (s.succAbove j) (s.succAbove 0) (s.succAbove k) =
    rect (extend (rawChart b s.castSucc)) (t.succAbove 0) (t.succAbove i)
      (t.succAbove 0) (t.succAbove j) (t.succAbove 0) (t.succAbove k) := by
  rw [expand_rawChart, expand_rawChart]
  have e := chart_restrict b (SimplexCategory.δ s) (SimplexCategory.δ t)
    (SimplexCategory.δ_comp_δ hst)
  have ee := congrArg (fun a : Cube n => rect a.val 0 i 0 j 0 k) e
  rw [transportRect, transportRect] at ee
  exact ee

private theorem rawFaces {n : ℕ} (b : (SSet.boundary (n + 1)).toSSet ⟶ X)
    {a : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℤ}
    (ha : ∀ (u : Fin (n + 2)) (i j k : Fin (n + 1)),
      rect (extend a) (u.succAbove 0) (u.succAbove i)
        (u.succAbove 0) (u.succAbove j) (u.succAbove 0) (u.succAbove k) =
      extend (rawChart b u) i j k) (u : Fin (n + 2)) :
    X.map (SimplexCategory.δ u).op (expand a) = chart b u := by
  apply Subtype.ext
  funext i j k
  change rect (extend a) (u.succAbove 0) (u.succAbove i) (u.succAbove 0) (u.succAbove j)
    (u.succAbove 0) (u.succAbove k) = (chart b u).val i j k
  simpa only [expand_rawChart] using ha u i j k

set_option maxHeartbeats 1500000 in
private theorem liftWithFaces {n : ℕ} (b : (SSet.boundary (n + 1)).toSSet ⟶ X)
    (g : Δ[n + 1] ⟶ Y) (sq : CommSq b (SSet.boundary (n + 1)).ι comparison g)
    (a : Cube (n + 1)) (hface : ∀ u : Fin (n + 2),
      X.map (SimplexCategory.δ u).op a = chart b u)
    (hc : ∀ (v : ⦋3⦌ ⟶ ⦋n + 1⦌), Function.Surjective v.toOrderHom →
      (comparison.app (op ⦋n + 1⦌) a).val v = (SSet.yonedaEquiv g).val v) : sq.HasLift := by
  let l : Δ[n + 1] ⟶ X := SSet.yonedaEquiv.symm a
  have hl : (SSet.boundary (n + 1)).ι ≫ l = b := by
    apply SSet.boundary.hom_ext
    intro u
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.boundary.ι_ι]
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ u) ≫ l) = _
    rw [yoneda_restrict]
    have e : SSet.yonedaEquiv l = a := Equiv.apply_symm_apply _ _
    exact (congrArg (fun x : Cube (n + 1) => X.map (SimplexCategory.δ u).op x) e).trans
      (hface u)
  refine ⟨⟨l, hl, ?_⟩⟩
  apply SSet.yonedaEquiv.injective
  apply Subtype.ext
  funext v
  by_cases hv : Function.Surjective v.toOrderHom
  · have e₀ : SSet.yonedaEquiv l = a := Equiv.apply_symm_apply _ _
    have e₁ : SSet.yonedaEquiv (l ≫ comparison) = comparison.app (op ⦋n + 1⦌) (SSet.yonedaEquiv l) := rfl
    rw [e₀] at e₁
    exact (congrArg (fun (c : Y _⦋n + 1⦌) => c.val v) e₁).trans (hc v hv)
  · obtain ⟨u, w, hw⟩ := SimplexCategory.eq_comp_δ_of_not_surjective v hv
    have hf : SSet.stdSimplex.δ u ≫ (l ≫ comparison) = SSet.stdSimplex.δ u ≫ g := by
      rw [← SSet.boundary.ι_ι, Category.assoc, Category.assoc, ← Category.assoc (SSet.boundary (n + 1)).ι,
        hl, sq.w]
    have e := congrArg (SSet.yonedaEquiv (X := Y) (n := ⦋n⦌)) hf
    change SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ u) ≫ (l ≫ comparison)) =
      SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ u) ≫ g) at e
    rw [yoneda_restrict, yoneda_restrict] at e
    rw [hw]
    exact congrArg (fun (c : Y _⦋n⦌) => c.val w) e
-- These lifts use integer row elimination on the face equations.
-- The degree four equation also uses the cocycle identity.
set_option maxHeartbeats 5000000 in
private theorem extend2 (b : Fin 3 → Fin 1 → Fin 1 → Fin 1 → ℤ)
    : ∃ (a : Fin 2 → Fin 2 → Fin 2 → ℤ), (∀ (u : Fin 3) (i j k : Fin 2),
        rect (extend a) (u.succAbove 0) (u.succAbove i)
          (u.succAbove 0) (u.succAbove j) (u.succAbove 0) (u.succAbove k) =
        extend (b u) i j k) := by
  let a : Fin 2 → Fin 2 → Fin 2 → ℤ := ![![![b 2 0 0 0, b 2 0 0 0 + b 0 0 0 0 - b 1 0 0 0], ![0, 0]], ![![0, 0], ![0, b 1 0 0 0]]]
  refine ⟨a, ?_⟩
  intro u i j k
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [rectZero₁, extZero₁]
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [rectZero₂, extZero₂]
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [rectZero₃, extZero₃]
  fin_cases u <;> fin_cases i <;> fin_cases j <;> fin_cases k
  ·
    change (b 1 0 0 0) - (0) - (0) - (0) + (b 2 0 0 0 + b 0 0 0 0 - b 1 0 0 0) + (0) + (0) - (b 2 0 0 0) = b 0 0 0 0
    ring
  ·
    change (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 0 0
    ring
  ·
    change (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 0 0
    ring

set_option maxHeartbeats 5000000 in
private theorem extend3 (b : Fin 4 → Fin 2 → Fin 2 → Fin 2 → ℤ)
    (c : ℤ)
    (h : ∀ (s t : Fin 3) (_ : s ≤ t) (i j k : Fin 2),
      rect (extend (b t.succ)) (s.succAbove 0) (s.succAbove i)
        (s.succAbove 0) (s.succAbove j) (s.succAbove 0) (s.succAbove k) =
      rect (extend (b s.castSucc)) (t.succAbove 0) (t.succAbove i)
        (t.succAbove 0) (t.succAbove j) (t.succAbove 0) (t.succAbove k))
    : ∃ (a : Fin 3 → Fin 3 → Fin 3 → ℤ), (∀ (u : Fin 4) (i j k : Fin 3),
        rect (extend a) (u.succAbove 0) (u.succAbove i)
          (u.succAbove 0) (u.succAbove j) (u.succAbove 0) (u.succAbove k) =
        extend (b u) i j k) ∧
      rect (extend a) 0 1 1 2 2 3 = c := by
  let a : Fin 3 → Fin 3 → Fin 3 → ℤ := ![![![b 2 0 0 0, b 3 0 0 1, b 2 0 0 1], ![b 3 0 1 0, b 3 0 1 1, b 2 0 0 1 + c + b 3 0 1 1 - b 3 0 0 1], ![b 2 0 1 0, b 3 0 0 1 + b 2 0 1 1 - b 2 0 0 1 - b 1 0 1 1 + b 1 0 1 0 + b 1 0 0 1 - b 1 0 0 0 + b 0 0 1 1 - b 0 0 0 1 - b 0 0 1 0 + b 0 0 0 0 - c, b 2 0 1 1]], ![![b 3 1 0 0, b 3 1 0 1, b 3 1 0 1 + b 1 0 0 1 - b 1 0 0 0 - b 0 0 0 1 + b 0 0 0 0 - c], ![-(b 3 1 0 1) - b 0 0 0 0 + b 3 1 0 0 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 0 - b 2 0 0 0 + b 1 0 0 0, b 1 0 0 0, b 1 0 0 1], ![-(b 3 1 0 1) - b 1 0 0 1 + b 1 0 0 0 + b 0 0 0 1 - b 0 0 0 0 - b 2 0 0 0 + b 3 1 0 0 - b 2 0 1 1 + b 2 0 1 0 + b 2 0 0 1 + b 1 0 1 1 - b 0 0 1 1 + c, b 1 0 1 0, b 1 0 1 1]], ![![b 2 1 0 0, b 1 1 0 0 - b 0 1 0 0 + c + b 2 1 0 1 - b 1 1 0 1 + b 0 1 0 1, b 2 1 0 1], ![-c - b 2 1 0 1 + b 1 1 0 1 - b 0 1 0 1 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 0 + b 2 1 0 0 - b 2 0 0 0, b 1 1 0 0, b 1 1 0 1], ![-(b 2 1 0 1) + b 2 1 0 0 - b 2 0 1 1 + b 2 0 1 0 + b 2 0 0 1 - b 2 0 0 0 + b 1 1 1 0 + b 1 1 0 1 - b 1 1 0 0 + b 1 0 1 1 - b 1 0 1 0 - b 1 0 0 1 + b 1 0 0 0 - b 0 0 1 1 - b 0 1 0 1 + b 0 0 0 1 - b 0 1 1 0 + b 0 0 1 0 + b 0 1 0 0 - b 0 0 0 0, b 1 1 1 0, b 1 1 1 0 + b 1 1 0 1 - b 1 1 0 0 + b 1 0 1 1 - b 1 0 1 0 - b 1 0 0 1 + b 1 0 0 0 + b 0 1 1 1 - b 0 0 1 1 - b 0 1 0 1 + b 0 0 0 1 - b 0 1 1 0 + b 0 0 1 0 + b 0 1 0 0 - b 0 0 0 0]]]
  refine ⟨a, ?_, ?_⟩
  ·
    intro u i j k
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [rectZero₁, extZero₁]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [rectZero₂, extZero₂]
    refine Fin.cases ?_ (fun k => ?_) k
    · rw [rectZero₃, extZero₃]
    fin_cases u <;> fin_cases i <;> fin_cases j <;> fin_cases k
    ·
      change (b 1 0 0 0) - (b 3 0 1 1) - (b 3 1 0 1) - (-(b 3 1 0 1) - b 0 0 0 0 + b 3 1 0 0 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 0 - b 2 0 0 0 + b 1 0 0 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 0 0
      ring
    ·
      change (b 1 0 0 1) - (b 2 0 0 1 + c + b 3 0 1 1 - b 3 0 0 1) - (b 3 1 0 1 + b 1 0 0 1 - b 1 0 0 0 - b 0 0 0 1 + b 0 0 0 0 - c) - (-(b 3 1 0 1) - b 0 0 0 0 + b 3 1 0 0 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 0 - b 2 0 0 0 + b 1 0 0 0) + (b 2 0 0 1) + (b 3 0 1 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 0 1
      ring
    ·
      change (b 1 0 1 0) - (b 3 0 0 1 + b 2 0 1 1 - b 2 0 0 1 - b 1 0 1 1 + b 1 0 1 0 + b 1 0 0 1 - b 1 0 0 0 + b 0 0 1 1 - b 0 0 0 1 - b 0 0 1 0 + b 0 0 0 0 - c) - (b 3 1 0 1) - (-(b 3 1 0 1) - b 1 0 0 1 + b 1 0 0 0 + b 0 0 0 1 - b 0 0 0 0 - b 2 0 0 0 + b 3 1 0 0 - b 2 0 1 1 + b 2 0 1 0 + b 2 0 0 1 + b 1 0 1 1 - b 0 0 1 1 + c) + (b 3 0 0 1) + (b 2 0 1 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 1 0
      ring
    ·
      change (b 1 0 1 1) - (b 2 0 1 1) - (b 3 1 0 1 + b 1 0 0 1 - b 1 0 0 0 - b 0 0 0 1 + b 0 0 0 0 - c) - (-(b 3 1 0 1) - b 1 0 0 1 + b 1 0 0 0 + b 0 0 0 1 - b 0 0 0 0 - b 2 0 0 0 + b 3 1 0 0 - b 2 0 1 1 + b 2 0 1 0 + b 2 0 0 1 + b 1 0 1 1 - b 0 0 1 1 + c) + (b 2 0 0 1) + (b 2 0 1 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 1 1
      ring
    ·
      change (b 1 1 0 0) - (b 3 0 1 1) - (b 1 1 0 0 - b 0 1 0 0 + c + b 2 1 0 1 - b 1 1 0 1 + b 0 1 0 1) - (-c - b 2 1 0 1 + b 1 1 0 1 - b 0 1 0 1 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 0 + b 2 1 0 0 - b 2 0 0 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 0 0
      ring
    ·
      change (b 1 1 0 1) - (b 2 0 0 1 + c + b 3 0 1 1 - b 3 0 0 1) - (b 2 1 0 1) - (-c - b 2 1 0 1 + b 1 1 0 1 - b 0 1 0 1 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 0 + b 2 1 0 0 - b 2 0 0 0) + (b 2 0 0 1) + (b 3 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 0 1
      ring
    ·
      change (b 1 1 1 0) - (b 3 0 0 1 + b 2 0 1 1 - b 2 0 0 1 - b 1 0 1 1 + b 1 0 1 0 + b 1 0 0 1 - b 1 0 0 0 + b 0 0 1 1 - b 0 0 0 1 - b 0 0 1 0 + b 0 0 0 0 - c) - (b 1 1 0 0 - b 0 1 0 0 + c + b 2 1 0 1 - b 1 1 0 1 + b 0 1 0 1) - (-(b 2 1 0 1) + b 2 1 0 0 - b 2 0 1 1 + b 2 0 1 0 + b 2 0 0 1 - b 2 0 0 0 + b 1 1 1 0 + b 1 1 0 1 - b 1 1 0 0 + b 1 0 1 1 - b 1 0 1 0 - b 1 0 0 1 + b 1 0 0 0 - b 0 0 1 1 - b 0 1 0 1 + b 0 0 0 1 - b 0 1 1 0 + b 0 0 1 0 + b 0 1 0 0 - b 0 0 0 0) + (b 3 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 1 0
      ring
    ·
      change (b 1 1 1 0 + b 1 1 0 1 - b 1 1 0 0 + b 1 0 1 1 - b 1 0 1 0 - b 1 0 0 1 + b 1 0 0 0 + b 0 1 1 1 - b 0 0 1 1 - b 0 1 0 1 + b 0 0 0 1 - b 0 1 1 0 + b 0 0 1 0 + b 0 1 0 0 - b 0 0 0 0) - (b 2 0 1 1) - (b 2 1 0 1) - (-(b 2 1 0 1) + b 2 1 0 0 - b 2 0 1 1 + b 2 0 1 0 + b 2 0 0 1 - b 2 0 0 0 + b 1 1 1 0 + b 1 1 0 1 - b 1 1 0 0 + b 1 0 1 1 - b 1 0 1 0 - b 1 0 0 1 + b 1 0 0 0 - b 0 0 1 1 - b 0 1 0 1 + b 0 0 0 1 - b 0 1 1 0 + b 0 0 1 0 + b 0 1 0 0 - b 0 0 0 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 1 1
      ring
    ·
      change (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 0 0
      ring
    ·
      change (b 1 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 0 1
      ring
    ·
      change (b 1 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 1 0
      ring
    ·
      change (b 1 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 1 1
      ring
    ·
      change (b 1 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 0 0
      ring
    ·
      change (b 1 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 0 1
      ring
    ·
      change (b 1 1 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 1 0
      ring
    ·
      change (b 1 1 1 0 + b 1 1 0 1 - b 1 1 0 0 + b 1 0 1 1 - b 1 0 1 0 - b 1 0 0 1 + b 1 0 0 0 + b 0 1 1 1 - b 0 0 1 1 - b 0 1 0 1 + b 0 0 0 1 - b 0 1 1 0 + b 0 0 1 0 + b 0 1 0 0 - b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 1 1
      have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
      linear_combination -h00111
    ·
      change (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 0 0
      ring
    ·
      change (b 2 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 0 1
      ring
    ·
      change (b 2 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 1 0
      ring
    ·
      change (b 2 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 1 1
      ring
    ·
      change (b 2 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 0 0
      ring
    ·
      change (b 2 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 0 1
      ring
    ·
      change (-(b 2 1 0 1) + b 2 1 0 0 - b 2 0 1 1 + b 2 0 1 0 + b 2 0 0 1 - b 2 0 0 0 + b 1 1 1 0 + b 1 1 0 1 - b 1 1 0 0 + b 1 0 1 1 - b 1 0 1 0 - b 1 0 0 1 + b 1 0 0 0 - b 0 0 1 1 - b 0 1 0 1 + b 0 0 0 1 - b 0 1 1 0 + b 0 0 1 0 + b 0 1 0 0 - b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 1 0
      have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
      have h01111 : (b 2 1 1 1) - (b 2 0 1 1) - (b 2 1 0 1) - (b 2 1 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 1
      have h11111 : (b 2 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 1
      linear_combination -h00111 + h01111 - h11111
    ·
      change (b 1 1 1 0 + b 1 1 0 1 - b 1 1 0 0 + b 1 0 1 1 - b 1 0 1 0 - b 1 0 0 1 + b 1 0 0 0 + b 0 1 1 1 - b 0 0 1 1 - b 0 1 0 1 + b 0 0 0 1 - b 0 1 1 0 + b 0 0 1 0 + b 0 1 0 0 - b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 1 1
      have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
      have h11111 : (b 2 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 1
      linear_combination -h00111 - h11111
    ·
      change (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 0 0
      have h22111 : (b 3 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 1
      linear_combination -h22111
    ·
      change (b 3 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 0 1
      ring
    ·
      change (b 3 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 1 0
      ring
    ·
      change (b 3 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 1 1
      ring
    ·
      change (b 3 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 0 0
      ring
    ·
      change (b 3 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 0 1
      ring
    ·
      change (-(b 3 1 0 1) - b 0 0 0 0 + b 3 1 0 0 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 0 - b 2 0 0 0 + b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 1 0
      have h02111 : (b 3 1 1 1) - (b 3 0 1 1) - (b 3 1 0 1) - (b 3 1 1 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 1 1
      have h12111 : (b 3 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 1
      have h22111 : (b 3 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 1
      linear_combination h02111 - h12111 + h22111
    ·
      change (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 1 1
      have h12111 : (b 3 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 1
      linear_combination -h12111
  ·
    change (b 2 0 0 1 + c + b 3 0 1 1 - b 3 0 0 1) - (0) - (b 2 0 0 1) - (b 3 0 1 1) + (0) + (0) + (b 3 0 0 1) - (0) = c
    ring

set_option maxHeartbeats 5000000 in
private theorem extend4 (b : Fin 5 → Fin 3 → Fin 3 → Fin 3 → ℤ)
    (h : ∀ (s t : Fin 4) (_ : s ≤ t) (i j k : Fin 3),
      rect (extend (b t.succ)) (s.succAbove 0) (s.succAbove i)
        (s.succAbove 0) (s.succAbove j) (s.succAbove 0) (s.succAbove k) =
      rect (extend (b s.castSucc)) (t.succAbove 0) (t.succAbove i)
        (t.succAbove 0) (t.succAbove j) (t.succAbove 0) (t.succAbove k))
    (closed : ((b 0 0 1 2) - (0) - (b 0 0 0 2) - (b 0 0 1 1) + (0) + (0) + (b 0 0 0 1) - (0)) + - ((b 1 0 1 2) - (0) - (b 1 0 0 2) - (b 1 0 1 1) + (0) + (0) + (b 1 0 0 1) - (0)) + ((b 2 0 1 2) - (0) - (b 2 0 0 2) - (b 2 0 1 1) + (0) + (0) + (b 2 0 0 1) - (0)) + - ((b 3 0 1 2) - (0) - (b 3 0 0 2) - (b 3 0 1 1) + (0) + (0) + (b 3 0 0 1) - (0)) + ((b 4 0 1 2) - (0) - (b 4 0 0 2) - (b 4 0 1 1) + (0) + (0) + (b 4 0 0 1) - (0)) = 0)
    : ∃ (a : Fin 4 → Fin 4 → Fin 4 → ℤ), (∀ (u : Fin 5) (i j k : Fin 4),
        rect (extend a) (u.succAbove 0) (u.succAbove i)
          (u.succAbove 0) (u.succAbove j) (u.succAbove 0) (u.succAbove k) =
        extend (b u) i j k) := by
  let a : Fin 4 → Fin 4 → Fin 4 → ℤ := ![![![b 2 0 0 0, b 3 0 0 1, b 2 0 0 1, b 2 0 0 2], ![b 3 0 1 0, b 3 0 1 1, -(b 0 0 1 2) + b 0 0 0 2 + b 0 0 1 1 - b 0 0 0 1 - b 2 0 1 2 + b 1 0 1 2 + b 3 0 1 2 - b 1 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 1 0 0 1, b 3 0 1 2], ![b 2 0 1 0, -(b 0 0 1 0) - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 1 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 + b 1 0 1 0, b 2 0 1 1, b 2 0 1 2], ![b 2 0 2 0, -(b 1 0 0 0) + b 0 0 0 0 + b 2 0 2 1 - b 1 0 2 1 + b 0 0 2 1 + b 1 0 2 0 - b 0 0 2 0 + b 3 0 1 1 - b 3 0 1 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1, b 2 0 2 1, b 1 0 2 2 - b 0 0 2 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 2 0 2 1 - b 1 0 2 1 + b 0 0 2 1 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1]], ![![b 3 1 0 0, b 3 1 0 1, b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 0 1 + b 3 1 0 1 - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 0 1 - b 3 0 1 2 - b 0 0 0 2, b 2 0 0 2 + b 3 1 0 1 - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 0 1 - b 3 0 1 2 + b 1 0 0 2 - b 0 0 0 2], ![-(b 3 1 0 1) - b 3 0 1 1 + b 3 0 0 1 + b 3 1 0 0 - b 0 0 0 0 + b 3 0 1 0 - b 2 0 0 0 + b 1 0 0 0, b 1 0 0 0, b 1 0 0 1, b 1 0 0 2], ![-(b 3 1 0 1) - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 3 1 0 0 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 + b 2 0 1 0 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0, b 1 0 1 0, b 1 0 1 1, b 1 0 1 2], ![-(b 3 1 0 1) + b 1 0 0 0 - b 0 0 0 0 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 3 1 0 0 - b 2 0 0 0 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 0 2 0, b 1 0 2 0, b 1 0 2 1, b 1 0 2 2]], ![![b 2 1 0 0, b 0 1 0 1 - b 0 1 0 0 + b 2 1 0 1 - b 1 1 0 1 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 - b 2 0 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 1 1 0 0, b 2 1 0 1, b 1 1 0 2 - b 0 1 0 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 + b 2 0 0 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 1 0 1 - b 1 1 0 1 + b 0 1 0 1 - b 2 0 0 1 + b 1 0 0 1 - b 0 0 0 1], ![-(b 2 1 0 1) + b 1 1 0 1 - b 0 1 0 1 + b 2 1 0 0 - b 3 0 1 2 + b 3 0 1 0 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 2 0 0 0, b 1 1 0 0, b 1 1 0 1, b 1 1 0 2], ![-(b 0 1 1 0) - b 2 1 0 1 + b 1 1 0 1 - b 0 1 0 1 + b 2 1 0 0 - b 1 1 0 0 + b 0 1 0 0 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 1 0 - b 1 0 1 0 + b 0 0 1 0 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 1 1 1 0, b 1 1 1 0, b 0 1 1 1 + b 1 1 1 0 - b 0 1 1 0 + b 1 1 0 1 - b 0 1 0 1 - b 1 1 0 0 + b 0 1 0 0 + b 1 0 1 1 - b 0 0 1 1 - b 1 0 1 0 + b 0 0 1 0 - b 1 0 0 1 + b 0 0 0 1 + b 1 0 0 0 - b 0 0 0 0, b 1 1 1 0 - b 0 1 1 0 + b 0 1 1 2 - b 1 0 1 0 + b 0 0 1 0 + b 1 0 1 2 - b 0 0 1 2 - b 1 1 0 0 + b 0 1 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 1 1 0 2 - b 0 1 0 2 - b 1 0 0 2 + b 0 0 0 2], ![-(b 2 1 0 1) + b 1 1 0 1 - b 0 1 0 1 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 + b 2 1 0 0 + b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 2 0 - b 1 0 2 0 + b 0 0 2 0, b 1 1 2 0, b 1 1 0 1 - b 0 1 0 1 + b 0 1 2 1 - b 1 0 0 1 + b 0 0 0 1 + b 1 0 2 1 - b 0 0 2 1 + b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 + b 1 0 0 0 - b 0 0 0 0 - b 1 0 2 0 + b 0 0 2 0, b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 + b 1 0 0 0 - b 0 0 0 0 - b 1 0 2 0 + b 0 0 2 0 + b 1 1 0 2 - b 0 1 0 2 + b 0 1 2 2 - b 1 0 0 2 + b 0 0 0 2 + b 1 0 2 2 - b 0 0 2 2]], ![![b 2 2 0 0, -(b 3 0 1 1) + b 3 0 0 1 + b 1 2 0 0 - b 0 2 0 0 + b 3 0 1 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 2 0 1 - b 2 0 0 1 - b 1 2 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 0 2 0 1, b 2 2 0 1, -(b 2 0 1 2) + b 1 0 1 2 - b 0 0 1 2 + b 2 0 0 2 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 2 0 1 - b 2 0 0 1 - b 1 2 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 0 2 0 1], ![-(b 3 0 1 2) + b 3 0 1 0 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 - b 2 2 0 1 + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0, b 1 2 0 0, b 1 2 0 1, b 1 2 0 2], ![-(b 2 0 1 1) + b 1 0 1 1 - b 0 0 1 1 + b 2 0 1 0 + b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 - b 2 2 0 1 + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0, b 1 2 1 0, b 1 0 1 1 - b 0 0 1 1 + b 0 2 1 1 + b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0, b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 + b 1 0 1 2 - b 0 0 1 2 + b 0 2 1 2 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2], ![-(b 2 2 0 1) + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 2 0 + b 1 2 2 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0, b 1 2 2 0, b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 1 0 2 1 - b 0 0 2 1 + b 0 2 2 1 + b 1 2 2 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0, b 1 2 2 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2 + b 1 0 2 2 - b 0 0 2 2 + b 0 2 2 2]]]
  refine ⟨a, ?_⟩
  intro u i j k
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [rectZero₁, extZero₁]
  refine Fin.cases ?_ (fun j => ?_) j
  · rw [rectZero₂, extZero₂]
  refine Fin.cases ?_ (fun k => ?_) k
  · rw [rectZero₃, extZero₃]
  fin_cases u <;> fin_cases i <;> fin_cases j <;> fin_cases k
  ·
    change (b 1 0 0 0) - (b 3 0 1 1) - (b 3 1 0 1) - (-(b 3 1 0 1) - b 3 0 1 1 + b 3 0 0 1 + b 3 1 0 0 - b 0 0 0 0 + b 3 0 1 0 - b 2 0 0 0 + b 1 0 0 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 0 0
    ring
  ·
    change (b 1 0 0 1) - (-(b 0 0 1 2) + b 0 0 0 2 + b 0 0 1 1 - b 0 0 0 1 - b 2 0 1 2 + b 1 0 1 2 + b 3 0 1 2 - b 1 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 1 0 0 1) - (b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 0 1 + b 3 1 0 1 - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 0 1 - b 3 0 1 2 - b 0 0 0 2) - (-(b 3 1 0 1) - b 3 0 1 1 + b 3 0 0 1 + b 3 1 0 0 - b 0 0 0 0 + b 3 0 1 0 - b 2 0 0 0 + b 1 0 0 0) + (b 2 0 0 1) + (b 3 0 1 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 0 1
    ring
  ·
    change (b 1 0 0 2) - (b 3 0 1 2) - (b 2 0 0 2 + b 3 1 0 1 - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 0 1 - b 3 0 1 2 + b 1 0 0 2 - b 0 0 0 2) - (-(b 3 1 0 1) - b 3 0 1 1 + b 3 0 0 1 + b 3 1 0 0 - b 0 0 0 0 + b 3 0 1 0 - b 2 0 0 0 + b 1 0 0 0) + (b 2 0 0 2) + (b 3 0 1 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 0 2
    ring
  ·
    change (b 1 0 1 0) - (-(b 0 0 1 0) - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 1 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 + b 1 0 1 0) - (b 3 1 0 1) - (-(b 3 1 0 1) - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 3 1 0 0 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 + b 2 0 1 0 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0) + (b 3 0 0 1) + (b 2 0 1 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 1 0
    ring
  ·
    change (b 1 0 1 1) - (b 2 0 1 1) - (b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 0 1 + b 3 1 0 1 - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 0 1 - b 3 0 1 2 - b 0 0 0 2) - (-(b 3 1 0 1) - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 3 1 0 0 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 + b 2 0 1 0 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 1 1
    ring
  ·
    change (b 1 0 1 2) - (b 2 0 1 2) - (b 2 0 0 2 + b 3 1 0 1 - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 0 1 - b 3 0 1 2 + b 1 0 0 2 - b 0 0 0 2) - (-(b 3 1 0 1) - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 3 1 0 0 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 + b 2 0 1 0 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 1 2
    ring
  ·
    change (b 1 0 2 0) - (-(b 1 0 0 0) + b 0 0 0 0 + b 2 0 2 1 - b 1 0 2 1 + b 0 0 2 1 + b 1 0 2 0 - b 0 0 2 0 + b 3 0 1 1 - b 3 0 1 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1) - (b 3 1 0 1) - (-(b 3 1 0 1) + b 1 0 0 0 - b 0 0 0 0 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 3 1 0 0 - b 2 0 0 0 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 0 2 0) + (b 3 0 0 1) + (b 2 0 2 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 2 0
    ring
  ·
    change (b 1 0 2 1) - (b 2 0 2 1) - (b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 0 1 + b 3 1 0 1 - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 0 1 - b 3 0 1 2 - b 0 0 0 2) - (-(b 3 1 0 1) + b 1 0 0 0 - b 0 0 0 0 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 3 1 0 0 - b 2 0 0 0 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 0 2 0) + (b 2 0 0 1) + (b 2 0 2 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 2 1
    ring
  ·
    change (b 1 0 2 2) - (b 1 0 2 2 - b 0 0 2 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 2 0 2 1 - b 1 0 2 1 + b 0 0 2 1 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1) - (b 2 0 0 2 + b 3 1 0 1 - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 0 1 - b 3 0 1 2 + b 1 0 0 2 - b 0 0 0 2) - (-(b 3 1 0 1) + b 1 0 0 0 - b 0 0 0 0 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 3 1 0 0 - b 2 0 0 0 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 0 2 0) + (b 2 0 0 2) + (b 2 0 2 0) + (b 3 1 0 0) - (b 2 0 0 0) = b 0 0 2 2
    ring
  ·
    change (b 1 1 0 0) - (b 3 0 1 1) - (b 0 1 0 1 - b 0 1 0 0 + b 2 1 0 1 - b 1 1 0 1 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 - b 2 0 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 1 1 0 0) - (-(b 2 1 0 1) + b 1 1 0 1 - b 0 1 0 1 + b 2 1 0 0 - b 3 0 1 2 + b 3 0 1 0 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 2 0 0 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 0 0
    ring
  ·
    change (b 1 1 0 1) - (-(b 0 0 1 2) + b 0 0 0 2 + b 0 0 1 1 - b 0 0 0 1 - b 2 0 1 2 + b 1 0 1 2 + b 3 0 1 2 - b 1 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 1 0 0 1) - (b 2 1 0 1) - (-(b 2 1 0 1) + b 1 1 0 1 - b 0 1 0 1 + b 2 1 0 0 - b 3 0 1 2 + b 3 0 1 0 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 2 0 0 0) + (b 2 0 0 1) + (b 3 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 0 1
    ring
  ·
    change (b 1 1 0 2) - (b 3 0 1 2) - (b 1 1 0 2 - b 0 1 0 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 + b 2 0 0 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 1 0 1 - b 1 1 0 1 + b 0 1 0 1 - b 2 0 0 1 + b 1 0 0 1 - b 0 0 0 1) - (-(b 2 1 0 1) + b 1 1 0 1 - b 0 1 0 1 + b 2 1 0 0 - b 3 0 1 2 + b 3 0 1 0 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 2 0 0 0) + (b 2 0 0 2) + (b 3 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 0 2
    ring
  ·
    change (b 1 1 1 0) - (-(b 0 0 1 0) - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 1 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 + b 1 0 1 0) - (b 0 1 0 1 - b 0 1 0 0 + b 2 1 0 1 - b 1 1 0 1 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 - b 2 0 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 1 1 0 0) - (-(b 0 1 1 0) - b 2 1 0 1 + b 1 1 0 1 - b 0 1 0 1 + b 2 1 0 0 - b 1 1 0 0 + b 0 1 0 0 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 1 0 - b 1 0 1 0 + b 0 0 1 0 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 1 1 1 0) + (b 3 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 1 0
    ring
  ·
    change (b 0 1 1 1 + b 1 1 1 0 - b 0 1 1 0 + b 1 1 0 1 - b 0 1 0 1 - b 1 1 0 0 + b 0 1 0 0 + b 1 0 1 1 - b 0 0 1 1 - b 1 0 1 0 + b 0 0 1 0 - b 1 0 0 1 + b 0 0 0 1 + b 1 0 0 0 - b 0 0 0 0) - (b 2 0 1 1) - (b 2 1 0 1) - (-(b 0 1 1 0) - b 2 1 0 1 + b 1 1 0 1 - b 0 1 0 1 + b 2 1 0 0 - b 1 1 0 0 + b 0 1 0 0 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 1 0 - b 1 0 1 0 + b 0 0 1 0 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 1 1 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 1 1
    ring
  ·
    change (b 1 1 1 0 - b 0 1 1 0 + b 0 1 1 2 - b 1 0 1 0 + b 0 0 1 0 + b 1 0 1 2 - b 0 0 1 2 - b 1 1 0 0 + b 0 1 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 1 1 0 2 - b 0 1 0 2 - b 1 0 0 2 + b 0 0 0 2) - (b 2 0 1 2) - (b 1 1 0 2 - b 0 1 0 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 + b 2 0 0 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 1 0 1 - b 1 1 0 1 + b 0 1 0 1 - b 2 0 0 1 + b 1 0 0 1 - b 0 0 0 1) - (-(b 0 1 1 0) - b 2 1 0 1 + b 1 1 0 1 - b 0 1 0 1 + b 2 1 0 0 - b 1 1 0 0 + b 0 1 0 0 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 1 0 - b 1 0 1 0 + b 0 0 1 0 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 1 1 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 1 2
    ring
  ·
    change (b 1 1 2 0) - (-(b 1 0 0 0) + b 0 0 0 0 + b 2 0 2 1 - b 1 0 2 1 + b 0 0 2 1 + b 1 0 2 0 - b 0 0 2 0 + b 3 0 1 1 - b 3 0 1 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1) - (b 0 1 0 1 - b 0 1 0 0 + b 2 1 0 1 - b 1 1 0 1 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 - b 2 0 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 1 1 0 0) - (-(b 2 1 0 1) + b 1 1 0 1 - b 0 1 0 1 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 + b 2 1 0 0 + b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 2 0 - b 1 0 2 0 + b 0 0 2 0) + (b 3 0 0 1) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 2 0
    ring
  ·
    change (b 1 1 0 1 - b 0 1 0 1 + b 0 1 2 1 - b 1 0 0 1 + b 0 0 0 1 + b 1 0 2 1 - b 0 0 2 1 + b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 + b 1 0 0 0 - b 0 0 0 0 - b 1 0 2 0 + b 0 0 2 0) - (b 2 0 2 1) - (b 2 1 0 1) - (-(b 2 1 0 1) + b 1 1 0 1 - b 0 1 0 1 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 + b 2 1 0 0 + b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 2 0 - b 1 0 2 0 + b 0 0 2 0) + (b 2 0 0 1) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 2 1
    ring
  ·
    change (b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 + b 1 0 0 0 - b 0 0 0 0 - b 1 0 2 0 + b 0 0 2 0 + b 1 1 0 2 - b 0 1 0 2 + b 0 1 2 2 - b 1 0 0 2 + b 0 0 0 2 + b 1 0 2 2 - b 0 0 2 2) - (b 1 0 2 2 - b 0 0 2 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 2 0 2 1 - b 1 0 2 1 + b 0 0 2 1 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1) - (b 1 1 0 2 - b 0 1 0 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 + b 2 0 0 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 1 0 1 - b 1 1 0 1 + b 0 1 0 1 - b 2 0 0 1 + b 1 0 0 1 - b 0 0 0 1) - (-(b 2 1 0 1) + b 1 1 0 1 - b 0 1 0 1 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 + b 2 1 0 0 + b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 2 0 - b 1 0 2 0 + b 0 0 2 0) + (b 2 0 0 2) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = b 0 1 2 2
    ring
  ·
    change (b 1 2 0 0) - (b 3 0 1 1) - (-(b 3 0 1 1) + b 3 0 0 1 + b 1 2 0 0 - b 0 2 0 0 + b 3 0 1 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 2 0 1 - b 2 0 0 1 - b 1 2 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 0 2 0 1) - (-(b 3 0 1 2) + b 3 0 1 0 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 - b 2 2 0 1 + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = b 0 2 0 0
    ring
  ·
    change (b 1 2 0 1) - (-(b 0 0 1 2) + b 0 0 0 2 + b 0 0 1 1 - b 0 0 0 1 - b 2 0 1 2 + b 1 0 1 2 + b 3 0 1 2 - b 1 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 1 0 0 1) - (b 2 2 0 1) - (-(b 3 0 1 2) + b 3 0 1 0 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 - b 2 2 0 1 + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0) + (b 2 0 0 1) + (b 3 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = b 0 2 0 1
    ring
  ·
    change (b 1 2 0 2) - (b 3 0 1 2) - (-(b 2 0 1 2) + b 1 0 1 2 - b 0 0 1 2 + b 2 0 0 2 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 2 0 1 - b 2 0 0 1 - b 1 2 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 0 2 0 1) - (-(b 3 0 1 2) + b 3 0 1 0 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 - b 2 2 0 1 + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0) + (b 2 0 0 2) + (b 3 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = b 0 2 0 2
    ring
  ·
    change (b 1 2 1 0) - (-(b 0 0 1 0) - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 1 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 + b 1 0 1 0) - (-(b 3 0 1 1) + b 3 0 0 1 + b 1 2 0 0 - b 0 2 0 0 + b 3 0 1 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 2 0 1 - b 2 0 0 1 - b 1 2 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 0 2 0 1) - (-(b 2 0 1 1) + b 1 0 1 1 - b 0 0 1 1 + b 2 0 1 0 + b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 - b 2 2 0 1 + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0) + (b 3 0 0 1) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = b 0 2 1 0
    ring
  ·
    change (b 1 0 1 1 - b 0 0 1 1 + b 0 2 1 1 + b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0) - (b 2 0 1 1) - (b 2 2 0 1) - (-(b 2 0 1 1) + b 1 0 1 1 - b 0 0 1 1 + b 2 0 1 0 + b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 - b 2 2 0 1 + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = b 0 2 1 1
    ring
  ·
    change (b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 + b 1 0 1 2 - b 0 0 1 2 + b 0 2 1 2 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2) - (b 2 0 1 2) - (-(b 2 0 1 2) + b 1 0 1 2 - b 0 0 1 2 + b 2 0 0 2 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 2 0 1 - b 2 0 0 1 - b 1 2 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 0 2 0 1) - (-(b 2 0 1 1) + b 1 0 1 1 - b 0 0 1 1 + b 2 0 1 0 + b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 - b 2 2 0 1 + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = b 0 2 1 2
    ring
  ·
    change (b 1 2 2 0) - (-(b 1 0 0 0) + b 0 0 0 0 + b 2 0 2 1 - b 1 0 2 1 + b 0 0 2 1 + b 1 0 2 0 - b 0 0 2 0 + b 3 0 1 1 - b 3 0 1 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1) - (-(b 3 0 1 1) + b 3 0 0 1 + b 1 2 0 0 - b 0 2 0 0 + b 3 0 1 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 2 0 1 - b 2 0 0 1 - b 1 2 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 0 2 0 1) - (-(b 2 2 0 1) + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 2 0 + b 1 2 2 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0) + (b 3 0 0 1) + (b 2 0 2 0) + (b 2 2 0 0) - (b 2 0 0 0) = b 0 2 2 0
    ring
  ·
    change (b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 1 0 2 1 - b 0 0 2 1 + b 0 2 2 1 + b 1 2 2 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0) - (b 2 0 2 1) - (b 2 2 0 1) - (-(b 2 2 0 1) + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 2 0 + b 1 2 2 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0) + (b 2 0 0 1) + (b 2 0 2 0) + (b 2 2 0 0) - (b 2 0 0 0) = b 0 2 2 1
    ring
  ·
    change (b 1 2 2 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2 + b 1 0 2 2 - b 0 0 2 2 + b 0 2 2 2) - (b 1 0 2 2 - b 0 0 2 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 2 0 2 1 - b 1 0 2 1 + b 0 0 2 1 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1) - (-(b 2 0 1 2) + b 1 0 1 2 - b 0 0 1 2 + b 2 0 0 2 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 2 0 1 - b 2 0 0 1 - b 1 2 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 0 2 0 1) - (-(b 2 2 0 1) + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 2 0 + b 1 2 2 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0) + (b 2 0 0 2) + (b 2 0 2 0) + (b 2 2 0 0) - (b 2 0 0 0) = b 0 2 2 2
    ring
  ·
    change (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 0 0
    ring
  ·
    change (b 1 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 0 1
    ring
  ·
    change (b 1 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 0 2
    ring
  ·
    change (b 1 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 1 0
    ring
  ·
    change (b 1 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 1 1
    ring
  ·
    change (b 1 0 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 1 2
    ring
  ·
    change (b 1 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 2 0
    ring
  ·
    change (b 1 0 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 2 1
    ring
  ·
    change (b 1 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 0 2 2
    ring
  ·
    change (b 1 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 0 0
    ring
  ·
    change (b 1 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 0 1
    ring
  ·
    change (b 1 1 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 0 2
    ring
  ·
    change (b 1 1 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 1 0
    ring
  ·
    change (b 0 1 1 1 + b 1 1 1 0 - b 0 1 1 0 + b 1 1 0 1 - b 0 1 0 1 - b 1 1 0 0 + b 0 1 0 0 + b 1 0 1 1 - b 0 0 1 1 - b 1 0 1 0 + b 0 0 1 0 - b 1 0 0 1 + b 0 0 0 1 + b 1 0 0 0 - b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 1 1
    have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
    linear_combination -h00111
  ·
    change (b 1 1 1 0 - b 0 1 1 0 + b 0 1 1 2 - b 1 0 1 0 + b 0 0 1 0 + b 1 0 1 2 - b 0 0 1 2 - b 1 1 0 0 + b 0 1 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 1 1 0 2 - b 0 1 0 2 - b 1 0 0 2 + b 0 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 1 2
    have h00112 : (b 1 1 1 2) - (b 1 0 1 2) - (b 1 1 0 2) - (b 1 1 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 2) - (b 0 0 1 2) - (b 0 1 0 2) - (b 0 1 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 2
    linear_combination -h00112
  ·
    change (b 1 1 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 2 0
    ring
  ·
    change (b 1 1 0 1 - b 0 1 0 1 + b 0 1 2 1 - b 1 0 0 1 + b 0 0 0 1 + b 1 0 2 1 - b 0 0 2 1 + b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 + b 1 0 0 0 - b 0 0 0 0 - b 1 0 2 0 + b 0 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 2 1
    have h00121 : (b 1 1 2 1) - (b 1 0 2 1) - (b 1 1 0 1) - (b 1 1 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 1) - (b 0 0 2 1) - (b 0 1 0 1) - (b 0 1 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 1
    linear_combination -h00121
  ·
    change (b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 + b 1 0 0 0 - b 0 0 0 0 - b 1 0 2 0 + b 0 0 2 0 + b 1 1 0 2 - b 0 1 0 2 + b 0 1 2 2 - b 1 0 0 2 + b 0 0 0 2 + b 1 0 2 2 - b 0 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 1 2 2
    have h00122 : (b 1 1 2 2) - (b 1 0 2 2) - (b 1 1 0 2) - (b 1 1 2 0) + (b 1 0 0 2) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 2) - (b 0 0 2 2) - (b 0 1 0 2) - (b 0 1 2 0) + (b 0 0 0 2) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 2
    linear_combination -h00122
  ·
    change (b 1 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 2 0 0
    ring
  ·
    change (b 1 2 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 2 0 1
    ring
  ·
    change (b 1 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 2 0 2
    ring
  ·
    change (b 1 2 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 2 1 0
    ring
  ·
    change (b 1 0 1 1 - b 0 0 1 1 + b 0 2 1 1 + b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 2 1 1
    have h00211 : (b 1 2 1 1) - (b 1 0 1 1) - (b 1 2 0 1) - (b 1 2 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 1) - (b 0 0 1 1) - (b 0 2 0 1) - (b 0 2 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 1
    linear_combination -h00211
  ·
    change (b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 + b 1 0 1 2 - b 0 0 1 2 + b 0 2 1 2 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 2 1 2
    have h00212 : (b 1 2 1 2) - (b 1 0 1 2) - (b 1 2 0 2) - (b 1 2 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 2) - (b 0 0 1 2) - (b 0 2 0 2) - (b 0 2 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 2
    linear_combination -h00212
  ·
    change (b 1 2 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 2 2 0
    ring
  ·
    change (b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 1 0 2 1 - b 0 0 2 1 + b 0 2 2 1 + b 1 2 2 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 2 2 1
    have h00221 : (b 1 2 2 1) - (b 1 0 2 1) - (b 1 2 0 1) - (b 1 2 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 2 1) - (b 0 0 2 1) - (b 0 2 0 1) - (b 0 2 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 2 1
    linear_combination -h00221
  ·
    change (b 1 2 2 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2 + b 1 0 2 2 - b 0 0 2 2 + b 0 2 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 1 2 2 2
    have h00222 : (b 1 2 2 2) - (b 1 0 2 2) - (b 1 2 0 2) - (b 1 2 2 0) + (b 1 0 0 2) + (b 1 0 2 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 2 2) - (b 0 0 2 2) - (b 0 2 0 2) - (b 0 2 2 0) + (b 0 0 0 2) + (b 0 0 2 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 2 2
    linear_combination -h00222
  ·
    change (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 0 0
    ring
  ·
    change (b 2 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 0 1
    ring
  ·
    change (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 0 2
    ring
  ·
    change (b 2 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 1 0
    ring
  ·
    change (b 2 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 1 1
    ring
  ·
    change (b 2 0 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 1 2
    ring
  ·
    change (b 2 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 2 0
    ring
  ·
    change (b 2 0 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 2 1
    ring
  ·
    change (b 1 0 2 2 - b 0 0 2 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 2 0 2 1 - b 1 0 2 1 + b 0 0 2 1 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 0 2 2
    have h11122 : (b 2 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 2
    have h11121 : (b 2 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 1
    have h11112 : (b 2 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 2
    have h11111 : (b 2 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 1
    have h01122 : (b 2 1 2 2) - (b 2 0 2 2) - (b 2 1 0 2) - (b 2 1 2 0) + (b 2 0 0 2) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 2
    have h01121 : (b 2 1 2 1) - (b 2 0 2 1) - (b 2 1 0 1) - (b 2 1 2 0) + (b 2 0 0 1) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 1
    have h01112 : (b 2 1 1 2) - (b 2 0 1 2) - (b 2 1 0 2) - (b 2 1 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 2
    have h01111 : (b 2 1 1 1) - (b 2 0 1 1) - (b 2 1 0 1) - (b 2 1 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 1
    have h00122 : (b 1 1 2 2) - (b 1 0 2 2) - (b 1 1 0 2) - (b 1 1 2 0) + (b 1 0 0 2) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 2) - (b 0 0 2 2) - (b 0 1 0 2) - (b 0 1 2 0) + (b 0 0 0 2) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 2
    have h00112 : (b 1 1 1 2) - (b 1 0 1 2) - (b 1 1 0 2) - (b 1 1 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 2) - (b 0 0 1 2) - (b 0 1 0 2) - (b 0 1 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 2
    have h00121 : (b 1 1 2 1) - (b 1 0 2 1) - (b 1 1 0 1) - (b 1 1 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 1) - (b 0 0 2 1) - (b 0 1 0 1) - (b 0 1 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 1
    have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
    linear_combination -h11122 + h11121 + h11112 - h11111 + h01122 - h01121 - h01112 + h01111 - h00122 + h00112 + h00121 - h00111
  ·
    change (b 2 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 0 0
    ring
  ·
    change (b 2 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 0 1
    ring
  ·
    change (b 1 1 0 2 - b 0 1 0 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 + b 2 0 0 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 1 0 1 - b 1 1 0 1 + b 0 1 0 1 - b 2 0 0 1 + b 1 0 0 1 - b 0 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 0 2
    have h11112 : (b 2 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 2
    have h11111 : (b 2 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 1
    have h01112 : (b 2 1 1 2) - (b 2 0 1 2) - (b 2 1 0 2) - (b 2 1 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 2
    have h01111 : (b 2 1 1 1) - (b 2 0 1 1) - (b 2 1 0 1) - (b 2 1 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 1
    have h00112 : (b 1 1 1 2) - (b 1 0 1 2) - (b 1 1 0 2) - (b 1 1 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 2) - (b 0 0 1 2) - (b 0 1 0 2) - (b 0 1 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 2
    have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
    linear_combination -h11112 + h11111 + h01112 - h01111 - h00112 + h00111
  ·
    change (-(b 0 1 1 0) - b 2 1 0 1 + b 1 1 0 1 - b 0 1 0 1 + b 2 1 0 0 - b 1 1 0 0 + b 0 1 0 0 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 1 0 - b 1 0 1 0 + b 0 0 1 0 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 1 1 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 1 0
    have h11111 : (b 2 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 1
    have h01111 : (b 2 1 1 1) - (b 2 0 1 1) - (b 2 1 0 1) - (b 2 1 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 1
    have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
    linear_combination -h11111 + h01111 - h00111
  ·
    change (b 0 1 1 1 + b 1 1 1 0 - b 0 1 1 0 + b 1 1 0 1 - b 0 1 0 1 - b 1 1 0 0 + b 0 1 0 0 + b 1 0 1 1 - b 0 0 1 1 - b 1 0 1 0 + b 0 0 1 0 - b 1 0 0 1 + b 0 0 0 1 + b 1 0 0 0 - b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 1 1
    have h11111 : (b 2 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 1
    have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
    linear_combination -h11111 - h00111
  ·
    change (b 1 1 1 0 - b 0 1 1 0 + b 0 1 1 2 - b 1 0 1 0 + b 0 0 1 0 + b 1 0 1 2 - b 0 0 1 2 - b 1 1 0 0 + b 0 1 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 1 1 0 2 - b 0 1 0 2 - b 1 0 0 2 + b 0 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 1 2
    have h11112 : (b 2 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 2
    have h00112 : (b 1 1 1 2) - (b 1 0 1 2) - (b 1 1 0 2) - (b 1 1 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 2) - (b 0 0 1 2) - (b 0 1 0 2) - (b 0 1 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 2
    linear_combination -h11112 - h00112
  ·
    change (-(b 2 1 0 1) + b 1 1 0 1 - b 0 1 0 1 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 + b 2 1 0 0 + b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 2 0 - b 1 0 2 0 + b 0 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 2 0
    have h11121 : (b 2 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 1
    have h01121 : (b 2 1 2 1) - (b 2 0 2 1) - (b 2 1 0 1) - (b 2 1 2 0) + (b 2 0 0 1) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 1
    have h00121 : (b 1 1 2 1) - (b 1 0 2 1) - (b 1 1 0 1) - (b 1 1 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 1) - (b 0 0 2 1) - (b 0 1 0 1) - (b 0 1 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 1
    linear_combination -h11121 + h01121 - h00121
  ·
    change (b 1 1 0 1 - b 0 1 0 1 + b 0 1 2 1 - b 1 0 0 1 + b 0 0 0 1 + b 1 0 2 1 - b 0 0 2 1 + b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 + b 1 0 0 0 - b 0 0 0 0 - b 1 0 2 0 + b 0 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 2 1
    have h11121 : (b 2 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 1
    have h00121 : (b 1 1 2 1) - (b 1 0 2 1) - (b 1 1 0 1) - (b 1 1 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 1) - (b 0 0 2 1) - (b 0 1 0 1) - (b 0 1 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 1
    linear_combination -h11121 - h00121
  ·
    change (b 1 1 2 0 - b 1 1 0 0 + b 0 1 0 0 - b 0 1 2 0 + b 1 0 0 0 - b 0 0 0 0 - b 1 0 2 0 + b 0 0 2 0 + b 1 1 0 2 - b 0 1 0 2 + b 0 1 2 2 - b 1 0 0 2 + b 0 0 0 2 + b 1 0 2 2 - b 0 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 1 2 2
    have h11122 : (b 2 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 2
    have h00122 : (b 1 1 2 2) - (b 1 0 2 2) - (b 1 1 0 2) - (b 1 1 2 0) + (b 1 0 0 2) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 2) - (b 0 0 2 2) - (b 0 1 0 2) - (b 0 1 2 0) + (b 0 0 0 2) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 2
    linear_combination -h11122 - h00122
  ·
    change (b 2 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 2 0 0
    ring
  ·
    change (b 2 2 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 2 0 1
    ring
  ·
    change (-(b 2 0 1 2) + b 1 0 1 2 - b 0 0 1 2 + b 2 0 0 2 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 2 0 1 - b 2 0 0 1 - b 1 2 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 0 2 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 2 0 2
    have h11212 : (b 2 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 2
    have h11211 : (b 2 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 1
    have h01212 : (b 2 2 1 2) - (b 2 0 1 2) - (b 2 2 0 2) - (b 2 2 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 2
    have h01211 : (b 2 2 1 1) - (b 2 0 1 1) - (b 2 2 0 1) - (b 2 2 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 1
    have h00212 : (b 1 2 1 2) - (b 1 0 1 2) - (b 1 2 0 2) - (b 1 2 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 2) - (b 0 0 1 2) - (b 0 2 0 2) - (b 0 2 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 2
    have h00211 : (b 1 2 1 1) - (b 1 0 1 1) - (b 1 2 0 1) - (b 1 2 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 1) - (b 0 0 1 1) - (b 0 2 0 1) - (b 0 2 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 1
    linear_combination -h11212 + h11211 + h01212 - h01211 - h00212 + h00211
  ·
    change (-(b 2 0 1 1) + b 1 0 1 1 - b 0 0 1 1 + b 2 0 1 0 + b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 - b 2 2 0 1 + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 2 1 0
    have h11211 : (b 2 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 1
    have h01211 : (b 2 2 1 1) - (b 2 0 1 1) - (b 2 2 0 1) - (b 2 2 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 1
    have h00211 : (b 1 2 1 1) - (b 1 0 1 1) - (b 1 2 0 1) - (b 1 2 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 1) - (b 0 0 1 1) - (b 0 2 0 1) - (b 0 2 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 1
    linear_combination -h11211 + h01211 - h00211
  ·
    change (b 1 0 1 1 - b 0 0 1 1 + b 0 2 1 1 + b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 2 1 1
    have h11211 : (b 2 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 1
    have h00211 : (b 1 2 1 1) - (b 1 0 1 1) - (b 1 2 0 1) - (b 1 2 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 1) - (b 0 0 1 1) - (b 0 2 0 1) - (b 0 2 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 1
    linear_combination -h11211 - h00211
  ·
    change (b 1 2 1 0 - b 1 0 1 0 + b 0 0 1 0 - b 0 2 1 0 + b 1 0 1 2 - b 0 0 1 2 + b 0 2 1 2 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 2 1 2
    have h11212 : (b 2 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 2
    have h00212 : (b 1 2 1 2) - (b 1 0 1 2) - (b 1 2 0 2) - (b 1 2 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 2) - (b 0 0 1 2) - (b 0 2 0 2) - (b 0 2 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 2
    linear_combination -h11212 - h00212
  ·
    change (-(b 2 2 0 1) + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 2 0 + b 1 2 2 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 2 2 0
    have h11221 : (b 2 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 2 1
    have h01221 : (b 2 2 2 1) - (b 2 0 2 1) - (b 2 2 0 1) - (b 2 2 2 0) + (b 2 0 0 1) + (b 2 0 2 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 2 1
    have h00221 : (b 1 2 2 1) - (b 1 0 2 1) - (b 1 2 0 1) - (b 1 2 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 2 1) - (b 0 0 2 1) - (b 0 2 0 1) - (b 0 2 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 2 1
    linear_combination -h11221 + h01221 - h00221
  ·
    change (b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 1 0 2 1 - b 0 0 2 1 + b 0 2 2 1 + b 1 2 2 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 2 2 1
    have h11221 : (b 2 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 2 1
    have h00221 : (b 1 2 2 1) - (b 1 0 2 1) - (b 1 2 0 1) - (b 1 2 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 2 1) - (b 0 0 2 1) - (b 0 2 0 1) - (b 0 2 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 2 1
    linear_combination -h11221 - h00221
  ·
    change (b 1 2 2 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2 + b 1 0 2 2 - b 0 0 2 2 + b 0 2 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 2 2 2 2
    have h11221 : (b 2 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 2 1
    have h11212 : (b 2 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 2
    have h11211 : (b 2 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 1
    have h11122 : (b 2 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 2
    have h11121 : (b 2 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 1
    have h11112 : (b 2 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 2
    have h11111 : (b 2 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 1
    have h01222 : (b 2 2 2 2) - (b 2 0 2 2) - (b 2 2 0 2) - (b 2 2 2 0) + (b 2 0 0 2) + (b 2 0 2 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 2 2
    have h01221 : (b 2 2 2 1) - (b 2 0 2 1) - (b 2 2 0 1) - (b 2 2 2 0) + (b 2 0 0 1) + (b 2 0 2 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 2 1
    have h01212 : (b 2 2 1 2) - (b 2 0 1 2) - (b 2 2 0 2) - (b 2 2 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 2
    have h01211 : (b 2 2 1 1) - (b 2 0 1 1) - (b 2 2 0 1) - (b 2 2 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 1
    have h01122 : (b 2 1 2 2) - (b 2 0 2 2) - (b 2 1 0 2) - (b 2 1 2 0) + (b 2 0 0 2) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 2
    have h01121 : (b 2 1 2 1) - (b 2 0 2 1) - (b 2 1 0 1) - (b 2 1 2 0) + (b 2 0 0 1) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 1
    have h01112 : (b 2 1 1 2) - (b 2 0 1 2) - (b 2 1 0 2) - (b 2 1 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 2
    have h01111 : (b 2 1 1 1) - (b 2 0 1 1) - (b 2 1 0 1) - (b 2 1 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 1
    have h00122 : (b 1 1 2 2) - (b 1 0 2 2) - (b 1 1 0 2) - (b 1 1 2 0) + (b 1 0 0 2) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 2) - (b 0 0 2 2) - (b 0 1 0 2) - (b 0 1 2 0) + (b 0 0 0 2) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 2
    have h00212 : (b 1 2 1 2) - (b 1 0 1 2) - (b 1 2 0 2) - (b 1 2 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 2) - (b 0 0 1 2) - (b 0 2 0 2) - (b 0 2 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 2
    have h00112 : (b 1 1 1 2) - (b 1 0 1 2) - (b 1 1 0 2) - (b 1 1 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 2) - (b 0 0 1 2) - (b 0 1 0 2) - (b 0 1 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 2
    have h00221 : (b 1 2 2 1) - (b 1 0 2 1) - (b 1 2 0 1) - (b 1 2 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 2 1) - (b 0 0 2 1) - (b 0 2 0 1) - (b 0 2 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 2 1
    have h00121 : (b 1 1 2 1) - (b 1 0 2 1) - (b 1 1 0 1) - (b 1 1 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 1) - (b 0 0 2 1) - (b 0 1 0 1) - (b 0 1 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 1
    have h00211 : (b 1 2 1 1) - (b 1 0 1 1) - (b 1 2 0 1) - (b 1 2 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 1) - (b 0 0 1 1) - (b 0 2 0 1) - (b 0 2 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 1
    have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
    linear_combination -h11221 - h11212 + h11211 - h11122 + h11121 + h11112 - h11111 - h01222 + h01221 + h01212 - h01211 + h01122 - h01121 - h01112 + h01111 - h00122 - h00212 + h00112 - h00221 + h00121 + h00211 - h00111
  ·
    change (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 0 0
    have h22111 : (b 3 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 1
    linear_combination -h22111
  ·
    change (b 3 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 0 1
    ring
  ·
    change (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 0 2
    have h22112 : (b 3 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 2
    linear_combination -h22112
  ·
    change (b 3 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 1 0
    ring
  ·
    change (b 3 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 1 1
    ring
  ·
    change (b 3 0 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 1 2
    ring
  ·
    change (b 2 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 2 0
    have h22121 : (b 3 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 2 1
    linear_combination -h22121
  ·
    change (-(b 1 0 0 0) + b 0 0 0 0 + b 2 0 2 1 - b 1 0 2 1 + b 0 0 2 1 + b 1 0 2 0 - b 0 0 2 0 + b 3 0 1 1 - b 3 0 1 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 2 1
    have h22122 : (b 3 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 2 2
    have h12122 : (b 3 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 2 2
    have h12121 : (b 3 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 2 1
    have h12112 : (b 3 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 2
    have h12111 : (b 3 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 1
    have h02122 : (b 3 1 2 2) - (b 3 0 2 2) - (b 3 1 0 2) - (b 3 1 2 0) + (b 3 0 0 2) + (b 3 0 2 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 2 2
    have h02121 : (b 3 1 2 1) - (b 3 0 2 1) - (b 3 1 0 1) - (b 3 1 2 0) + (b 3 0 0 1) + (b 3 0 2 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 2 1
    have h02112 : (b 3 1 1 2) - (b 3 0 1 2) - (b 3 1 0 2) - (b 3 1 1 0) + (b 3 0 0 2) + (b 3 0 1 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 1 2
    have h02111 : (b 3 1 1 1) - (b 3 0 1 1) - (b 3 1 0 1) - (b 3 1 1 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 1 1
    have h11122 : (b 2 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 2
    have h11121 : (b 2 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 1
    have h11112 : (b 2 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 2
    have h11111 : (b 2 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 1
    have h01122 : (b 2 1 2 2) - (b 2 0 2 2) - (b 2 1 0 2) - (b 2 1 2 0) + (b 2 0 0 2) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 2
    have h01121 : (b 2 1 2 1) - (b 2 0 2 1) - (b 2 1 0 1) - (b 2 1 2 0) + (b 2 0 0 1) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 1
    have h01112 : (b 2 1 1 2) - (b 2 0 1 2) - (b 2 1 0 2) - (b 2 1 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 2
    have h01111 : (b 2 1 1 1) - (b 2 0 1 1) - (b 2 1 0 1) - (b 2 1 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 1
    have h00122 : (b 1 1 2 2) - (b 1 0 2 2) - (b 1 1 0 2) - (b 1 1 2 0) + (b 1 0 0 2) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 2) - (b 0 0 2 2) - (b 0 1 0 2) - (b 0 1 2 0) + (b 0 0 0 2) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 2
    have h00112 : (b 1 1 1 2) - (b 1 0 1 2) - (b 1 1 0 2) - (b 1 1 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 2) - (b 0 0 1 2) - (b 0 1 0 2) - (b 0 1 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 2
    have h00121 : (b 1 1 2 1) - (b 1 0 2 1) - (b 1 1 0 1) - (b 1 1 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 1) - (b 0 0 2 1) - (b 0 1 0 1) - (b 0 1 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 1
    have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
    linear_combination -h22122 + h12122 - h12121 - h12112 + h12111 - h02122 + h02121 + h02112 - h02111 - h11122 + h11121 + h11112 - h11111 + h01122 - h01121 - h01112 + h01111 - h00122 + h00112 + h00121 - h00111
  ·
    change (b 1 0 2 2 - b 0 0 2 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 2 0 2 1 - b 1 0 2 1 + b 0 0 2 1 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 0 2 2
    have h22122 : (b 3 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 2 2
    have h11122 : (b 2 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 2
    have h11121 : (b 2 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 1
    have h11112 : (b 2 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 2
    have h11111 : (b 2 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 1
    have h01122 : (b 2 1 2 2) - (b 2 0 2 2) - (b 2 1 0 2) - (b 2 1 2 0) + (b 2 0 0 2) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 2
    have h01121 : (b 2 1 2 1) - (b 2 0 2 1) - (b 2 1 0 1) - (b 2 1 2 0) + (b 2 0 0 1) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 1
    have h01112 : (b 2 1 1 2) - (b 2 0 1 2) - (b 2 1 0 2) - (b 2 1 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 2
    have h01111 : (b 2 1 1 1) - (b 2 0 1 1) - (b 2 1 0 1) - (b 2 1 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 1
    have h00122 : (b 1 1 2 2) - (b 1 0 2 2) - (b 1 1 0 2) - (b 1 1 2 0) + (b 1 0 0 2) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 2) - (b 0 0 2 2) - (b 0 1 0 2) - (b 0 1 2 0) + (b 0 0 0 2) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 2
    have h00112 : (b 1 1 1 2) - (b 1 0 1 2) - (b 1 1 0 2) - (b 1 1 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 2) - (b 0 0 1 2) - (b 0 1 0 2) - (b 0 1 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 2
    have h00121 : (b 1 1 2 1) - (b 1 0 2 1) - (b 1 1 0 1) - (b 1 1 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 1) - (b 0 0 2 1) - (b 0 1 0 1) - (b 0 1 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 1
    have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
    linear_combination -h22122 - h11122 + h11121 + h11112 - h11111 + h01122 - h01121 - h01112 + h01111 - h00122 + h00112 + h00121 - h00111
  ·
    change (b 3 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 0 0
    ring
  ·
    change (b 3 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 0 1
    ring
  ·
    change (b 2 0 0 2 + b 3 1 0 1 - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 0 1 - b 3 0 1 2 + b 1 0 0 2 - b 0 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 0 2
    have h12112 : (b 3 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 2
    have h12111 : (b 3 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 1
    have h02112 : (b 3 1 1 2) - (b 3 0 1 2) - (b 3 1 0 2) - (b 3 1 1 0) + (b 3 0 0 2) + (b 3 0 1 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 1 2
    have h02111 : (b 3 1 1 1) - (b 3 0 1 1) - (b 3 1 0 1) - (b 3 1 1 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 1 1
    have h22112 : (b 3 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 2
    linear_combination -h12112 + h12111 + h02112 - h02111 - h22112
  ·
    change (-(b 3 1 0 1) - b 3 0 1 1 + b 3 0 0 1 + b 3 1 0 0 - b 0 0 0 0 + b 3 0 1 0 - b 2 0 0 0 + b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 1 0
    have h22111 : (b 3 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 1
    have h12111 : (b 3 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 1
    have h02111 : (b 3 1 1 1) - (b 3 0 1 1) - (b 3 1 0 1) - (b 3 1 1 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 1 1
    linear_combination h22111 - h12111 + h02111
  ·
    change (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 1 1
    have h12111 : (b 3 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 1
    linear_combination -h12111
  ·
    change (b 1 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 1 2
    have h12112 : (b 3 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 2
    linear_combination -h12112
  ·
    change (-(b 3 1 0 1) + b 1 0 0 0 - b 0 0 0 0 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 3 1 0 0 - b 2 0 0 0 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 2 0
    have h22122 : (b 3 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 2 2
    have h22121 : (b 3 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 2 1
    have h22111 : (b 3 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 1
    have h12122 : (b 3 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 2 2
    have h12112 : (b 3 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 2
    have h12111 : (b 3 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 1
    have h02122 : (b 3 1 2 2) - (b 3 0 2 2) - (b 3 1 0 2) - (b 3 1 2 0) + (b 3 0 0 2) + (b 3 0 2 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 2 2
    have h02112 : (b 3 1 1 2) - (b 3 0 1 2) - (b 3 1 0 2) - (b 3 1 1 0) + (b 3 0 0 2) + (b 3 0 1 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 1 2
    have h02111 : (b 3 1 1 1) - (b 3 0 1 1) - (b 3 1 0 1) - (b 3 1 1 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 1 1
    have h11122 : (b 2 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 2
    have h11121 : (b 2 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 1
    have h11112 : (b 2 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 2
    have h11111 : (b 2 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 1
    have h01122 : (b 2 1 2 2) - (b 2 0 2 2) - (b 2 1 0 2) - (b 2 1 2 0) + (b 2 0 0 2) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 2
    have h01121 : (b 2 1 2 1) - (b 2 0 2 1) - (b 2 1 0 1) - (b 2 1 2 0) + (b 2 0 0 1) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 1
    have h01112 : (b 2 1 1 2) - (b 2 0 1 2) - (b 2 1 0 2) - (b 2 1 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 2
    have h01111 : (b 2 1 1 1) - (b 2 0 1 1) - (b 2 1 0 1) - (b 2 1 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 1
    have h00122 : (b 1 1 2 2) - (b 1 0 2 2) - (b 1 1 0 2) - (b 1 1 2 0) + (b 1 0 0 2) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 2) - (b 0 0 2 2) - (b 0 1 0 2) - (b 0 1 2 0) + (b 0 0 0 2) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 2
    have h00112 : (b 1 1 1 2) - (b 1 0 1 2) - (b 1 1 0 2) - (b 1 1 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 2) - (b 0 0 1 2) - (b 0 1 0 2) - (b 0 1 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 2
    have h00121 : (b 1 1 2 1) - (b 1 0 2 1) - (b 1 1 0 1) - (b 1 1 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 1) - (b 0 0 2 1) - (b 0 1 0 1) - (b 0 1 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 1
    have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
    linear_combination h22122 - h22121 + h22111 - h12122 + h12112 - h12111 + h02122 - h02112 + h02111 + h11122 - h11121 - h11112 + h11111 - h01122 + h01121 + h01112 - h01111 + h00122 - h00112 - h00121 + h00111
  ·
    change (b 1 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 2 1
    have h12121 : (b 3 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 2 1
    linear_combination -h12121
  ·
    change (b 1 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 1 2 2
    have h12122 : (b 3 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 2 2
    linear_combination -h12122
  ·
    change (b 2 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 2 0 0
    have h22211 : (b 3 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 2 1 1
    linear_combination -h22211
  ·
    change (-(b 3 0 1 1) + b 3 0 0 1 + b 1 2 0 0 - b 0 2 0 0 + b 3 0 1 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 2 0 1 - b 2 0 0 1 - b 1 2 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 0 2 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 2 0 1
    have h22212 : (b 3 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 2 1 2
    have h22112 : (b 3 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 2
    have h12212 : (b 3 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 2 1 2
    have h12211 : (b 3 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 2 1 1
    have h02212 : (b 3 2 1 2) - (b 3 0 1 2) - (b 3 2 0 2) - (b 3 2 1 0) + (b 3 0 0 2) + (b 3 0 1 0) + (b 3 2 0 0) - (b 3 0 0 0) = (b 0 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 2 1 2
    have h02211 : (b 3 2 1 1) - (b 3 0 1 1) - (b 3 2 0 1) - (b 3 2 1 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 3 2 0 0) - (b 3 0 0 0) = (b 0 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 2 1 1
    have h11212 : (b 2 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 2
    have h11211 : (b 2 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 1
    have h01212 : (b 2 2 1 2) - (b 2 0 1 2) - (b 2 2 0 2) - (b 2 2 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 2
    have h01211 : (b 2 2 1 1) - (b 2 0 1 1) - (b 2 2 0 1) - (b 2 2 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 1
    have h00212 : (b 1 2 1 2) - (b 1 0 1 2) - (b 1 2 0 2) - (b 1 2 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 2) - (b 0 0 1 2) - (b 0 2 0 2) - (b 0 2 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 2
    have h00211 : (b 1 2 1 1) - (b 1 0 1 1) - (b 1 2 0 1) - (b 1 2 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 1) - (b 0 0 1 1) - (b 0 2 0 1) - (b 0 2 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 1
    linear_combination -h22212 + h22112 + h12212 - h12211 - h02212 + h02211 - h11212 + h11211 + h01212 - h01211 - h00212 + h00211
  ·
    change (-(b 2 0 1 2) + b 1 0 1 2 - b 0 0 1 2 + b 2 0 0 2 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 + b 2 2 0 1 - b 2 0 0 1 - b 1 2 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 0 2 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 2 0 2
    have h22212 : (b 3 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 2 1 2
    have h11212 : (b 2 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 2
    have h11211 : (b 2 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 1
    have h01212 : (b 2 2 1 2) - (b 2 0 1 2) - (b 2 2 0 2) - (b 2 2 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 2
    have h01211 : (b 2 2 1 1) - (b 2 0 1 1) - (b 2 2 0 1) - (b 2 2 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 1
    have h00212 : (b 1 2 1 2) - (b 1 0 1 2) - (b 1 2 0 2) - (b 1 2 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 2) - (b 0 0 1 2) - (b 0 2 0 2) - (b 0 2 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 2
    have h00211 : (b 1 2 1 1) - (b 1 0 1 1) - (b 1 2 0 1) - (b 1 2 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 1) - (b 0 0 1 1) - (b 0 2 0 1) - (b 0 2 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 1
    linear_combination -h22212 - h11212 + h11211 + h01212 - h01211 - h00212 + h00211
  ·
    change (-(b 3 0 1 2) + b 3 0 1 0 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 - b 2 2 0 1 + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 2 1 0
    have h22212 : (b 3 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 2 1 2
    have h22211 : (b 3 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 2 1 1
    have h22112 : (b 3 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 2
    have h22111 : (b 3 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 1
    have h12212 : (b 3 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 2 1 2
    have h02212 : (b 3 2 1 2) - (b 3 0 1 2) - (b 3 2 0 2) - (b 3 2 1 0) + (b 3 0 0 2) + (b 3 0 1 0) + (b 3 2 0 0) - (b 3 0 0 0) = (b 0 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 2 1 2
    have h11212 : (b 2 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 2
    have h11211 : (b 2 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 1
    have h01212 : (b 2 2 1 2) - (b 2 0 1 2) - (b 2 2 0 2) - (b 2 2 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 2
    have h01211 : (b 2 2 1 1) - (b 2 0 1 1) - (b 2 2 0 1) - (b 2 2 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 1
    have h00212 : (b 1 2 1 2) - (b 1 0 1 2) - (b 1 2 0 2) - (b 1 2 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 2) - (b 0 0 1 2) - (b 0 2 0 2) - (b 0 2 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 2
    have h00211 : (b 1 2 1 1) - (b 1 0 1 1) - (b 1 2 0 1) - (b 1 2 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 1) - (b 0 0 1 1) - (b 0 2 0 1) - (b 0 2 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 1
    linear_combination h22212 - h22211 - h22112 + h22111 - h12212 + h02212 + h11212 - h11211 - h01212 + h01211 + h00212 - h00211
  ·
    change (b 1 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 2 1 1
    have h12211 : (b 3 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 2 1 1
    linear_combination -h12211
  ·
    change (b 1 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 2 1 2
    have h12212 : (b 3 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 2 1 2
    linear_combination -h12212
  ·
    change (-(b 2 2 0 1) + b 2 0 0 1 + b 1 2 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 0 2 0 1 + b 2 2 0 0 - b 2 0 0 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 2 0 2 1 + b 1 0 2 1 - b 0 0 2 1 + b 2 0 2 0 + b 1 2 2 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 2 2 0
    have h22212 : (b 3 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 2 1 2
    have h22211 : (b 3 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 2 1 1
    have h22122 : (b 3 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 2 2
    have h22121 : (b 3 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 2 1
    have h22112 : (b 3 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 2
    have h22111 : (b 3 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 1
    have h12221 : (b 3 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 2 2 1
    have h12212 : (b 3 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 2 1 2
    have h12211 : (b 3 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 2 1 1
    have h12122 : (b 3 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 2 2
    have h12121 : (b 3 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 2 1
    have h12112 : (b 3 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 2
    have h12111 : (b 3 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 1
    have h02221 : (b 3 2 2 1) - (b 3 0 2 1) - (b 3 2 0 1) - (b 3 2 2 0) + (b 3 0 0 1) + (b 3 0 2 0) + (b 3 2 0 0) - (b 3 0 0 0) = (b 0 2 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 2 2 1
    have h02212 : (b 3 2 1 2) - (b 3 0 1 2) - (b 3 2 0 2) - (b 3 2 1 0) + (b 3 0 0 2) + (b 3 0 1 0) + (b 3 2 0 0) - (b 3 0 0 0) = (b 0 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 2 1 2
    have h02211 : (b 3 2 1 1) - (b 3 0 1 1) - (b 3 2 0 1) - (b 3 2 1 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 3 2 0 0) - (b 3 0 0 0) = (b 0 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 2 1 1
    have h02122 : (b 3 1 2 2) - (b 3 0 2 2) - (b 3 1 0 2) - (b 3 1 2 0) + (b 3 0 0 2) + (b 3 0 2 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 2 2
    have h02121 : (b 3 1 2 1) - (b 3 0 2 1) - (b 3 1 0 1) - (b 3 1 2 0) + (b 3 0 0 1) + (b 3 0 2 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 2 1
    have h02112 : (b 3 1 1 2) - (b 3 0 1 2) - (b 3 1 0 2) - (b 3 1 1 0) + (b 3 0 0 2) + (b 3 0 1 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 1 2
    have h02111 : (b 3 1 1 1) - (b 3 0 1 1) - (b 3 1 0 1) - (b 3 1 1 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 1 1
    have h11212 : (b 2 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 2
    have h11211 : (b 2 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 2 1 1
    have h11122 : (b 2 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 2
    have h11121 : (b 2 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 2 1
    have h11112 : (b 2 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 2
    have h11111 : (b 2 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 1 (by decide +kernel) 1 1 1
    have h01212 : (b 2 2 1 2) - (b 2 0 1 2) - (b 2 2 0 2) - (b 2 2 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 2
    have h01211 : (b 2 2 1 1) - (b 2 0 1 1) - (b 2 2 0 1) - (b 2 2 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 2 0 0) - (b 2 0 0 0) = (b 0 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 2 1 1
    have h01122 : (b 2 1 2 2) - (b 2 0 2 2) - (b 2 1 0 2) - (b 2 1 2 0) + (b 2 0 0 2) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 2
    have h01121 : (b 2 1 2 1) - (b 2 0 2 1) - (b 2 1 0 1) - (b 2 1 2 0) + (b 2 0 0 1) + (b 2 0 2 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 2 1
    have h01112 : (b 2 1 1 2) - (b 2 0 1 2) - (b 2 1 0 2) - (b 2 1 1 0) + (b 2 0 0 2) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 2
    have h01111 : (b 2 1 1 1) - (b 2 0 1 1) - (b 2 1 0 1) - (b 2 1 1 0) + (b 2 0 0 1) + (b 2 0 1 0) + (b 2 1 0 0) - (b 2 0 0 0) = (b 0 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 1 (by decide +kernel) 1 1 1
    have h00122 : (b 1 1 2 2) - (b 1 0 2 2) - (b 1 1 0 2) - (b 1 1 2 0) + (b 1 0 0 2) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 2) - (b 0 0 2 2) - (b 0 1 0 2) - (b 0 1 2 0) + (b 0 0 0 2) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 2
    have h00212 : (b 1 2 1 2) - (b 1 0 1 2) - (b 1 2 0 2) - (b 1 2 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 2) - (b 0 0 1 2) - (b 0 2 0 2) - (b 0 2 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 2
    have h00112 : (b 1 1 1 2) - (b 1 0 1 2) - (b 1 1 0 2) - (b 1 1 1 0) + (b 1 0 0 2) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 2) - (b 0 0 1 2) - (b 0 1 0 2) - (b 0 1 1 0) + (b 0 0 0 2) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 2
    have h00121 : (b 1 1 2 1) - (b 1 0 2 1) - (b 1 1 0 1) - (b 1 1 2 0) + (b 1 0 0 1) + (b 1 0 2 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 2 1) - (b 0 0 2 1) - (b 0 1 0 1) - (b 0 1 2 0) + (b 0 0 0 1) + (b 0 0 2 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 2 1
    have h00211 : (b 1 2 1 1) - (b 1 0 1 1) - (b 1 2 0 1) - (b 1 2 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 2 0 0) - (b 1 0 0 0) = (b 0 2 1 1) - (b 0 0 1 1) - (b 0 2 0 1) - (b 0 2 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 2 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 2 1 1
    have h00111 : (b 1 1 1 1) - (b 1 0 1 1) - (b 1 1 0 1) - (b 1 1 1 0) + (b 1 0 0 1) + (b 1 0 1 0) + (b 1 1 0 0) - (b 1 0 0 0) = (b 0 1 1 1) - (b 0 0 1 1) - (b 0 1 0 1) - (b 0 1 1 0) + (b 0 0 0 1) + (b 0 0 1 0) + (b 0 1 0 0) - (b 0 0 0 0) := h 0 0 (by decide +kernel) 1 1 1
    linear_combination h22212 - h22211 + h22122 - h22121 - h22112 + h22111 - h12221 - h12212 + h12211 - h12122 + h12121 + h12112 - h12111 + h02221 + h02212 - h02211 + h02122 - h02121 - h02112 + h02111 + h11212 - h11211 + h11122 - h11121 - h11112 + h11111 - h01212 + h01211 - h01122 + h01121 + h01112 - h01111 + h00122 + h00212 - h00112 - h00121 - h00211 + h00111
  ·
    change (b 1 2 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 2 2 1
    have h12221 : (b 3 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 2 2 1
    linear_combination -h12221
  ·
    change (b 1 2 2 0 - b 1 2 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 0 2 0 0 - b 1 0 2 0 + b 0 0 2 0 - b 0 2 2 0 + b 1 2 0 2 - b 1 0 0 2 + b 0 0 0 2 - b 0 2 0 2 + b 1 0 2 2 - b 0 0 2 2 + b 0 2 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 3 2 2 2
    have h12221 : (b 3 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 2 2 1
    have h12212 : (b 3 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 2 1 2
    have h12211 : (b 3 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 2 1 1
    have h12122 : (b 3 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 2 2
    have h12121 : (b 3 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 2 1
    have h12112 : (b 3 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 2
    have h12111 : (b 3 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 2 (by decide +kernel) 1 1 1
    have h02221 : (b 3 2 2 1) - (b 3 0 2 1) - (b 3 2 0 1) - (b 3 2 2 0) + (b 3 0 0 1) + (b 3 0 2 0) + (b 3 2 0 0) - (b 3 0 0 0) = (b 0 2 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 2 2 1
    have h02212 : (b 3 2 1 2) - (b 3 0 1 2) - (b 3 2 0 2) - (b 3 2 1 0) + (b 3 0 0 2) + (b 3 0 1 0) + (b 3 2 0 0) - (b 3 0 0 0) = (b 0 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 2 1 2
    have h02211 : (b 3 2 1 1) - (b 3 0 1 1) - (b 3 2 0 1) - (b 3 2 1 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 3 2 0 0) - (b 3 0 0 0) = (b 0 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 2 1 1
    have h02122 : (b 3 1 2 2) - (b 3 0 2 2) - (b 3 1 0 2) - (b 3 1 2 0) + (b 3 0 0 2) + (b 3 0 2 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 2 2
    have h02121 : (b 3 1 2 1) - (b 3 0 2 1) - (b 3 1 0 1) - (b 3 1 2 0) + (b 3 0 0 1) + (b 3 0 2 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 2 1
    have h02112 : (b 3 1 1 2) - (b 3 0 1 2) - (b 3 1 0 2) - (b 3 1 1 0) + (b 3 0 0 2) + (b 3 0 1 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 1 2
    have h02111 : (b 3 1 1 1) - (b 3 0 1 1) - (b 3 1 0 1) - (b 3 1 1 0) + (b 3 0 0 1) + (b 3 0 1 0) + (b 3 1 0 0) - (b 3 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 1 1 1
    have h02222 : (b 3 2 2 2) - (b 3 0 2 2) - (b 3 2 0 2) - (b 3 2 2 0) + (b 3 0 0 2) + (b 3 0 2 0) + (b 3 2 0 0) - (b 3 0 0 0) = (b 0 2 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 2 (by decide +kernel) 2 2 2
    linear_combination -h12221 - h12212 + h12211 - h12122 + h12121 + h12112 - h12111 + h02221 + h02212 - h02211 + h02122 - h02121 - h02112 + h02111 - h02222
  ·
    change (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 0 0 0
    have h23111 : (b 4 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 1 1
    linear_combination -h23111
  ·
    change (b 3 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 0 0 1
    have h33112 : (b 4 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 1 1 2
    linear_combination -h33112
  ·
    change (b 2 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 0 0 2
    have h23112 : (b 4 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 1 2
    linear_combination -h23112
  ·
    change (b 3 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 0 1 0
    have h33121 : (b 4 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 1 2 1
    linear_combination -h33121
  ·
    change (b 3 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 0 1 1
    have h33122 : (b 4 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 1 2 2
    linear_combination -h33122
  ·
    change (-(b 0 0 1 2) + b 0 0 0 2 + b 0 0 1 1 - b 0 0 0 1 - b 2 0 1 2 + b 1 0 1 2 + b 3 0 1 2 - b 1 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 1 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 0 1 2
    have h22112 : (b 3 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 2
    have h33122 : (b 4 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 1 2 2
    have h33112 : (b 4 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 1 1 2
    have h23112 : (b 4 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 1 2
    linear_combination h22112 - h33122 + h33112 - closed - h23112
  ·
    change (b 2 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 0 2 0
    have h23121 : (b 4 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 2 1
    linear_combination -h23121
  ·
    change (-(b 0 0 1 0) - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 1 2 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 + b 1 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 0 2 1
    have h22112 : (b 3 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 2
    have h33112 : (b 4 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 1 1 2
    have h23122 : (b 4 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 2 2
    have h23112 : (b 4 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 1 2
    have h13122 : (b 4 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 2 2
    have h13121 : (b 4 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 2 1
    have h13112 : (b 4 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 2
    have h03122 : (b 4 1 2 2) - (b 4 0 2 2) - (b 4 1 0 2) - (b 4 1 2 0) + (b 4 0 0 2) + (b 4 0 2 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 2 2
    have h03112 : (b 4 1 1 2) - (b 4 0 1 2) - (b 4 1 0 2) - (b 4 1 1 0) + (b 4 0 0 2) + (b 4 0 1 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 1 2
    have h03121 : (b 4 1 2 1) - (b 4 0 2 1) - (b 4 1 0 1) - (b 4 1 2 0) + (b 4 0 0 1) + (b 4 0 2 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 2 1
    have h03111 : (b 4 1 1 1) - (b 4 0 1 1) - (b 4 1 0 1) - (b 4 1 1 0) + (b 4 0 0 1) + (b 4 0 1 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 1 1
    have h13111 : (b 4 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 1
    linear_combination -h22112 - h33112 + closed - h23122 + h23112 + h13122 - h13121 - h13112 - h03122 + h03112 + h03121 - h03111 + h13111
  ·
    change (b 2 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 0 2 2
    have h23122 : (b 4 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 2 2
    linear_combination -h23122
  ·
    change (b 3 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 1 0 0
    have h33211 : (b 4 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 2 1 1
    linear_combination -h33211
  ·
    change (b 3 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 1 0 1
    have h33212 : (b 4 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 2 1 2
    linear_combination -h33212
  ·
    change (b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 0 1 + b 3 1 0 1 - b 1 0 0 0 + b 0 0 0 0 + b 3 0 1 1 - b 3 0 0 1 - b 3 0 1 2 - b 0 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 1 0 2
    have h22112 : (b 3 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 2
    have h33212 : (b 4 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 2 1 2
    have h13112 : (b 4 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 2
    have h03112 : (b 4 1 1 2) - (b 4 0 1 2) - (b 4 1 0 2) - (b 4 1 1 0) + (b 4 0 0 2) + (b 4 0 1 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 1 2
    have h03111 : (b 4 1 1 1) - (b 4 0 1 1) - (b 4 1 0 1) - (b 4 1 1 0) + (b 4 0 0 1) + (b 4 0 1 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 1 1
    have h13111 : (b 4 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 1
    linear_combination -h22112 - h33212 + closed - h13112 + h03112 - h03111 + h13111
  ·
    change (-(b 3 1 0 1) - b 3 0 1 1 + b 3 0 0 1 + b 3 1 0 0 - b 0 0 0 0 + b 3 0 1 0 - b 2 0 0 0 + b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 1 1 0
    have h33212 : (b 4 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 2 1 2
    have h33211 : (b 4 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 2 1 1
    have h33122 : (b 4 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 1 2 2
    have h33121 : (b 4 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 1 2 1
    have h33112 : (b 4 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 1 1 2
    have h23111 : (b 4 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 1 1
    have h03111 : (b 4 1 1 1) - (b 4 0 1 1) - (b 4 1 0 1) - (b 4 1 1 0) + (b 4 0 0 1) + (b 4 0 1 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 1 1
    have h13111 : (b 4 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 1
    linear_combination h33212 - h33211 + h33122 - h33121 - h33112 + h23111 + h03111 - h13111
  ·
    change (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 1 1 1
    have h13111 : (b 4 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 1
    linear_combination -h13111
  ·
    change (b 1 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 1 1 2
    have h13112 : (b 4 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 2
    linear_combination -h13112
  ·
    change (-(b 3 1 0 1) - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 3 1 0 0 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 + b 2 0 1 0 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 1 2 0
    have h22112 : (b 3 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 2
    have h33212 : (b 4 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 2 1 2
    have h33211 : (b 4 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 2 1 1
    have h23122 : (b 4 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 2 2
    have h23121 : (b 4 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 2 1
    have h23112 : (b 4 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 1 2
    have h13122 : (b 4 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 2 2
    have h13112 : (b 4 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 2
    have h03122 : (b 4 1 2 2) - (b 4 0 2 2) - (b 4 1 0 2) - (b 4 1 2 0) + (b 4 0 0 2) + (b 4 0 2 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 2 2
    have h03112 : (b 4 1 1 2) - (b 4 0 1 2) - (b 4 1 0 2) - (b 4 1 1 0) + (b 4 0 0 2) + (b 4 0 1 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 1 2
    have h23111 : (b 4 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 1 1
    have h03111 : (b 4 1 1 1) - (b 4 0 1 1) - (b 4 1 0 1) - (b 4 1 1 0) + (b 4 0 0 1) + (b 4 0 1 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 1 1
    have h13111 : (b 4 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 1
    linear_combination h22112 + h33212 - h33211 - closed + h23122 - h23121 - h23112 - h13122 + h13112 + h03122 - h03112 + h23111 + h03111 - h13111
  ·
    change (b 1 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 1 2 1
    have h13121 : (b 4 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 2 1
    linear_combination -h13121
  ·
    change (b 1 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 1 2 2
    have h13122 : (b 4 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 2 2
    linear_combination -h13122
  ·
    change (b 2 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 2 0 0
    have h23211 : (b 4 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 2 1 1
    linear_combination -h23211
  ·
    change (b 0 1 0 1 - b 0 1 0 0 + b 2 1 0 1 - b 1 1 0 1 - b 3 0 1 1 + b 3 0 0 1 + b 3 0 1 2 - b 2 0 1 2 + b 1 0 1 2 - b 0 0 1 2 - b 1 0 0 2 + b 0 0 0 2 + b 2 0 1 1 - b 1 0 1 1 + b 0 0 1 1 - b 2 0 0 1 + b 1 0 0 1 - b 0 0 0 1 + b 1 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 2 0 1
    have h22112 : (b 3 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 2
    have h23212 : (b 4 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 2 1 2
    have h13212 : (b 4 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 2 1 2
    have h13211 : (b 4 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 2 1 1
    have h03212 : (b 4 2 1 2) - (b 4 0 1 2) - (b 4 2 0 2) - (b 4 2 1 0) + (b 4 0 0 2) + (b 4 0 1 0) + (b 4 2 0 0) - (b 4 0 0 0) = (b 0 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 2 1 2
    have h03211 : (b 4 2 1 1) - (b 4 0 1 1) - (b 4 2 0 1) - (b 4 2 1 0) + (b 4 0 0 1) + (b 4 0 1 0) + (b 4 2 0 0) - (b 4 0 0 0) = (b 0 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 2 1 1
    linear_combination h22112 - h23212 + h13212 - h13211 - h03212 + h03211 - closed
  ·
    change (b 2 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 2 0 2
    have h23212 : (b 4 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 2 1 2
    linear_combination -h23212
  ·
    change (-(b 2 1 0 1) + b 1 1 0 1 - b 0 1 0 1 + b 2 1 0 0 - b 3 0 1 2 + b 3 0 1 0 + b 2 0 1 2 - b 1 0 1 2 + b 0 0 1 2 + b 1 0 0 2 - b 0 0 0 2 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 2 1 0
    have h22112 : (b 3 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 2 (by decide +kernel) 1 1 2
    have h23212 : (b 4 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 2 1 2
    have h23211 : (b 4 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 2 1 1
    have h13212 : (b 4 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 2 1 2
    have h03212 : (b 4 2 1 2) - (b 4 0 1 2) - (b 4 2 0 2) - (b 4 2 1 0) + (b 4 0 0 2) + (b 4 0 1 0) + (b 4 2 0 0) - (b 4 0 0 0) = (b 0 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 2 1 2
    have h23111 : (b 4 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 1 1
    have h33122 : (b 4 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 1 2 2
    have h33121 : (b 4 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 1 2 1
    have h33112 : (b 4 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 3 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 3 3 (by decide +kernel) 1 1 2
    linear_combination -h22112 + h23212 - h23211 - h13212 + h03212 + h23111 + h33122 - h33121 - h33112 + closed
  ·
    change (b 1 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 2 1 1
    have h13211 : (b 4 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 2 1 1
    linear_combination -h13211
  ·
    change (b 1 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 2 1 2
    have h13212 : (b 4 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 2 1 2
    linear_combination -h13212
  ·
    change (-(b 0 1 1 0) - b 2 1 0 1 + b 1 1 0 1 - b 0 1 0 1 + b 2 1 0 0 - b 1 1 0 0 + b 0 1 0 0 - b 2 0 1 1 + b 1 0 1 1 - b 0 0 1 1 + b 2 0 1 0 - b 1 0 1 0 + b 0 0 1 0 + b 2 0 0 1 - b 1 0 0 1 + b 0 0 0 1 - b 2 0 0 0 + b 1 0 0 0 - b 0 0 0 0 + b 1 1 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 2 2 0
    have h23212 : (b 4 2 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 2 1 2
    have h23211 : (b 4 2 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 2 1 1
    have h23122 : (b 4 0 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 2 2
    have h23121 : (b 4 0 2 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 2 1
    have h23112 : (b 4 0 0 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 1 2
    have h13221 : (b 4 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 2 2 1
    have h13212 : (b 4 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 2 1 2
    have h13211 : (b 4 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 2 1 1
    have h13122 : (b 4 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 2 2
    have h13121 : (b 4 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 2 1
    have h13112 : (b 4 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 2
    have h03221 : (b 4 2 2 1) - (b 4 0 2 1) - (b 4 2 0 1) - (b 4 2 2 0) + (b 4 0 0 1) + (b 4 0 2 0) + (b 4 2 0 0) - (b 4 0 0 0) = (b 0 1 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 2 2 1
    have h03212 : (b 4 2 1 2) - (b 4 0 1 2) - (b 4 2 0 2) - (b 4 2 1 0) + (b 4 0 0 2) + (b 4 0 1 0) + (b 4 2 0 0) - (b 4 0 0 0) = (b 0 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 2 1 2
    have h03122 : (b 4 1 2 2) - (b 4 0 2 2) - (b 4 1 0 2) - (b 4 1 2 0) + (b 4 0 0 2) + (b 4 0 2 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 2 2
    have h03112 : (b 4 1 1 2) - (b 4 0 1 2) - (b 4 1 0 2) - (b 4 1 1 0) + (b 4 0 0 2) + (b 4 0 1 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 1 2
    have h03121 : (b 4 1 2 1) - (b 4 0 2 1) - (b 4 1 0 1) - (b 4 1 2 0) + (b 4 0 0 1) + (b 4 0 2 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 2 1
    have h03211 : (b 4 2 1 1) - (b 4 0 1 1) - (b 4 2 0 1) - (b 4 2 1 0) + (b 4 0 0 1) + (b 4 0 1 0) + (b 4 2 0 0) - (b 4 0 0 0) = (b 0 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 2 1 1
    have h23111 : (b 4 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 2 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 2 3 (by decide +kernel) 1 1 1
    have h03111 : (b 4 1 1 1) - (b 4 0 1 1) - (b 4 1 0 1) - (b 4 1 1 0) + (b 4 0 0 1) + (b 4 0 1 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 1 1
    have h13111 : (b 4 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 1
    linear_combination h23212 - h23211 + h23122 - h23121 - h23112 - h13221 - h13212 + h13211 - h13122 + h13121 + h13112 + h03221 + h03212 + h03122 - h03112 - h03121 - h03211 + h23111 + h03111 - h13111
  ·
    change (b 1 1 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 2 2 1
    have h13221 : (b 4 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 2 2 1
    linear_combination -h13221
  ·
    change (b 0 1 1 1 + b 1 1 1 0 - b 0 1 1 0 + b 1 1 0 1 - b 0 1 0 1 - b 1 1 0 0 + b 0 1 0 0 + b 1 0 1 1 - b 0 0 1 1 - b 1 0 1 0 + b 0 0 1 0 - b 1 0 0 1 + b 0 0 0 1 + b 1 0 0 0 - b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = b 4 2 2 2
    have h13221 : (b 4 2 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 2 2 1
    have h13212 : (b 4 2 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 2 1 2
    have h13211 : (b 4 2 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 2 1 1
    have h13122 : (b 4 1 2 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 2 2
    have h13121 : (b 4 1 2 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 2 1
    have h13112 : (b 4 1 1 2) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 2
    have h03221 : (b 4 2 2 1) - (b 4 0 2 1) - (b 4 2 0 1) - (b 4 2 2 0) + (b 4 0 0 1) + (b 4 0 2 0) + (b 4 2 0 0) - (b 4 0 0 0) = (b 0 1 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 2 2 1
    have h03212 : (b 4 2 1 2) - (b 4 0 1 2) - (b 4 2 0 2) - (b 4 2 1 0) + (b 4 0 0 2) + (b 4 0 1 0) + (b 4 2 0 0) - (b 4 0 0 0) = (b 0 1 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 2 1 2
    have h03122 : (b 4 1 2 2) - (b 4 0 2 2) - (b 4 1 0 2) - (b 4 1 2 0) + (b 4 0 0 2) + (b 4 0 2 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 2 2
    have h03112 : (b 4 1 1 2) - (b 4 0 1 2) - (b 4 1 0 2) - (b 4 1 1 0) + (b 4 0 0 2) + (b 4 0 1 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 0 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 1 2
    have h03121 : (b 4 1 2 1) - (b 4 0 2 1) - (b 4 1 0 1) - (b 4 1 2 0) + (b 4 0 0 1) + (b 4 0 2 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 1 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 2 1
    have h03211 : (b 4 2 1 1) - (b 4 0 1 1) - (b 4 2 0 1) - (b 4 2 1 0) + (b 4 0 0 1) + (b 4 0 1 0) + (b 4 2 0 0) - (b 4 0 0 0) = (b 0 1 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 2 1 1
    have h03222 : (b 4 2 2 2) - (b 4 0 2 2) - (b 4 2 0 2) - (b 4 2 2 0) + (b 4 0 0 2) + (b 4 0 2 0) + (b 4 2 0 0) - (b 4 0 0 0) = (b 0 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 2 2 2
    have h03111 : (b 4 1 1 1) - (b 4 0 1 1) - (b 4 1 0 1) - (b 4 1 1 0) + (b 4 0 0 1) + (b 4 0 1 0) + (b 4 1 0 0) - (b 4 0 0 0) = (b 0 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 0 3 (by decide +kernel) 1 1 1
    have h13111 : (b 4 1 1 1) - (0) - (0) - (0) + (0) + (0) + (0) - (0) = (b 1 0 0 0) - (0) - (0) - (0) + (0) + (0) + (0) - (0) := h 1 3 (by decide +kernel) 1 1 1
    linear_combination -h13221 - h13212 + h13211 - h13122 + h13121 + h13112 + h03221 + h03212 + h03122 - h03112 - h03121 - h03211 - h03222 + h03111 - h13111
private theorem degreeTwo : HasLiftingProperty (SSet.boundary 2).ι comparison := by
  constructor
  intro b g sq
  obtain ⟨a, ha⟩ := extend2 (rawChart b)
  refine liftWithFaces b g sq (expand a) (rawFaces b ha) ?_
  intro v _
  have hni : ¬ Function.Injective v.toOrderHom := by
    intro hi
    have hh : 4 ≤ 3 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi
    omega
  exact ((comparison.app (op ⦋2⦌) (expand a)).property.1 v hni).trans
    (((SSet.yonedaEquiv g).property.1 v hni).symm)

private theorem degreeThree : HasLiftingProperty (SSet.boundary 3).ι comparison := by
  constructor
  intro b g sq
  obtain ⟨a, ha, hc⟩ :=
    extend3 (rawChart b) ((SSet.yonedaEquiv g).val (𝟙 _)) (rawCompatible b)
  refine liftWithFaces b g sq (expand a) (rawFaces b ha) ?_
  intro v hs
  letI : Epi v := SimplexCategory.epi_iff_surjective.mpr hs
  rw [SimplexCategory.eq_id_of_epi v]
  exact hc

private theorem degreeFour : HasLiftingProperty (SSet.boundary 4).ι comparison := by
  constructor
  intro b g sq
  have evalFace (u : Fin 5) :
      rect (extend (rawChart b u)) 0 1 1 2 2 3 =
        (SSet.yonedaEquiv g).val (SimplexCategory.δ u) := by
    have eq : SSet.boundary.ι u ≫ b ≫ comparison = SSet.stdSimplex.δ u ≫ g := by
      rw [sq.w, ← Category.assoc, SSet.boundary.ι_ι]
    have e := congrArg (SSet.yonedaEquiv (X := Y) (n := ⦋3⦌)) eq
    rw [← Category.assoc] at e
    change SSet.yonedaEquiv ((SSet.boundary.ι u ≫ b) ≫ comparison) =
      SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ u) ≫ g) at e
    rw [yoneda_restrict] at e
    rw [expand_rawChart]
    exact congrArg (fun (c : Y _⦋3⦌) => c.val (𝟙 _)) e
  have closed : ∑ u : Fin 5, (-1 : ℤ) ^ u.val *
      rect (extend (rawChart b u)) 0 1 1 2 2 3 = 0 := by
    simp_rw [evalFace]
    simpa only [Category.comp_id] using (SSet.yonedaEquiv g).property.2 (𝟙 _)
  have closeExplicit :
      rect (extend (rawChart b 0)) 0 1 1 2 2 3 -
      rect (extend (rawChart b 1)) 0 1 1 2 2 3 +
      rect (extend (rawChart b 2)) 0 1 1 2 2 3 -
      rect (extend (rawChart b 3)) 0 1 1 2 2 3 +
      rect (extend (rawChart b 4)) 0 1 1 2 2 3 = 0 := by
    norm_num [Fin.sum_univ_succ] at closed
    change (_ + (_ + (_ + (-rect (extend (rawChart b 3)) 0 1 1 2 2 3 +
      rect (extend (rawChart b 4)) 0 1 1 2 2 3)))) = 0 at closed
    linear_combination closed
  obtain ⟨a, ha⟩ := extend4 (rawChart b) (rawCompatible b) (by
    change rect (extend (rawChart b 0)) 0 1 1 2 2 3 +
      -rect (extend (rawChart b 1)) 0 1 1 2 2 3 +
      rect (extend (rawChart b 2)) 0 1 1 2 2 3 +
      -rect (extend (rawChart b 3)) 0 1 1 2 2 3 +
      rect (extend (rawChart b 4)) 0 1 1 2 2 3 = 0
    linear_combination closeExplicit)
  refine liftWithFaces b g sq (expand a) (rawFaces b ha) ?_
  intro v hs
  have hh := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin] at hh
  omega

theorem solve : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n _
  exact rlpIso comparison (fun j => by
    by_cases hj : j ≤ 1
    · exact lowComparison j hj
    by_cases h₂ : j = 2
    · subst j
      exact degreeTwo
    by_cases h₃ : j = 3
    · subst j
      exact degreeThree
    by_cases h₄ : j = 4
    · subst j
      exact degreeFour
    exact highComparison j (by omega)) (n + 1)

end OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1.solve
