import OMAStatements.S_mo_485246
import Mathlib

namespace S485246

open CategoryTheory Limits Simplicial MonoidalCategory OMA.S_mo_485246

noncomputable section

abbrev Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

/-- differences of labels: a small model of the classifying space of the integers, used as the circle -/
def BZ : SSet.{0} where
  obj n := { c : Fin (n.unop.len + 1) → Fin (n.unop.len + 1) → ℤ //
    ∀ i j k, c i j + c j k = c i k }
  map f := ↾fun c => ⟨fun i j => c.1 (f.unop.toOrderHom i) (f.unop.toOrderHom j),
    fun i j k => c.2 _ _ _⟩

def torus (m : ℕ) : SSet.{0} :=
  match m with
  | 0 => Δ[0]
  | k + 1 => torus k ⊗ BZ

/-- the interval wound once around `BZ` -/
def BZ1 : (Δ[1] : SSet.{0}) ⟶ BZ where
  app n := ↾fun s => ⟨fun i j => (((SSet.stdSimplex.objEquiv s).toOrderHom j).val : ℤ) -
    ((SSet.stdSimplex.objEquiv s).toOrderHom i).val, fun i j k => by ring⟩

/-- the top cup product cocycle on the torus -/
def tcup (m : ℕ) : (torus m) _⦋m⦌ → ℤ :=
  match m with
  | 0 => fun _ => 1
  | m + 1 => fun x =>
    tcup m ((torus m).δ (Fin.last (m + 1)) (show (torus m ⊗ BZ) _⦋m + 1⦌ from x).1) *
      (show (torus m ⊗ BZ) _⦋m + 1⦌ from x).2.1 (Fin.last m).castSucc (Fin.last (m + 1))

lemma tcup_succ (m : ℕ) (y : (torus m) _⦋m + 1⦌) (s : BZ _⦋m + 1⦌) :
    tcup (m + 1) (show (torus m ⊗ BZ) _⦋m + 1⦌ from (y, s)) =
      tcup m ((torus m).δ (Fin.last (m + 1)) y) * s.1 (Fin.last m).castSucc (Fin.last (m + 1)) := rfl

/-- the functional on chains given by a function on simplices -/
def cof {X : SSet.{0}} {n : ℕ} (φ : X _⦋n⦌ → ℤ) : (X.chainComplex Z).X n ⟶ Z :=
  (X.isColimitChainComplexXCofan Z n).desc (Cofan.mk _ (fun x => φ x • 𝟙 Z))

lemma ι_cof {X : SSet.{0}} {n : ℕ} (φ : X _⦋n⦌ → ℤ) (x : X _⦋n⦌) :
    X.ιChainComplex (R := Z) x ≫ cof φ = φ x • 𝟙 Z :=
  (X.isColimitChainComplexXCofan Z n).fac _ ⟨x⟩

lemma d_cof {X : SSet.{0}} {n : ℕ} (φ : X _⦋n⦌ → ℤ)
    (h : ∀ x : X _⦋n + 1⦌, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) * φ (X.δ i x) = 0) :
    (X.chainComplex Z).d (n + 1) n ≫ cof φ = 0 := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, comp_zero]
  simp only [Preadditive.zsmul_comp, ι_cof, smul_smul]
  rw [← Finset.sum_smul, h, zero_smul]

/-- the homotopy of the inclusion of the torus with itself which winds around the circle -/
def wind (X : SSet.{0}) : SSet.Homotopy (SSet.ι₀ ≫ (X ◁ BZ1)) (SSet.ι₀ ≫ (X ◁ BZ1)) where
  h := X ◁ BZ1
  h₀ := rfl
  h₁ := by
    refine NatTrans.ext (funext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact Prod.ext rfl (Subtype.ext (funext₂ fun _ _ => rfl))
  rel := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact False.elim x.1.2

lemma wind_h (X : SSet.{0}) {n : ℕ} (i : Fin (n + 1)) (x : X _⦋n⦌) :
    (wind X).toSimplicialObjectHomotopy.h i x =
      (show (X ⊗ BZ) _⦋n + 1⦌ from
        (X.σ i x, BZ1.app _ (SSet.stdSimplex.objMk₁ i.succ.castSucc))) := by
  refine Prod.ext ?_ rfl
  exact SSet.yonedaEquiv_symm_app_objEquiv_symm x (SimplexCategory.σ i)

lemma lab_q {k : ℕ} (s : (Δ[1] : SSet.{0}) _⦋k⦌) (i j : Fin (k + 1)) :
    (BZ1.app _ s).1 i j = ((s j).val : ℤ) - (s i).val := rfl

lemma tcup_wind (m : ℕ) (i : Fin (m + 1)) (x : (torus m) _⦋m⦌) :
    tcup (m + 1) ((wind (torus m)).toSimplicialObjectHomotopy.h i x) =
      if i = Fin.last m then tcup m x else 0 := by
  rw [wind_h]
  refine (tcup_succ m _ _).trans ?_
  rw [lab_q]
  split_ifs with h
  · subst h
    have e : (torus m).δ (Fin.last (m + 1)) ((torus m).σ (Fin.last m) x) = x :=
      ConcreteCategory.congr_hom ((torus m).δ_comp_σ_succ (i := Fin.last m)) x
    rw [e, SSet.stdSimplex.objMk₁_of_le_castSucc, SSet.stdSimplex.objMk₁_of_castSucc_lt] <;>
      simp [Fin.lt_def]
  · have hi : i.val < m := Fin.lt_last_iff_ne_last.2 h
    rw [SSet.stdSimplex.objMk₁_of_le_castSucc, SSet.stdSimplex.objMk₁_of_le_castSucc]
    · simp
    · simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega
    · simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega

lemma wind_hom_cof (m : ℕ) :
    ((wind (torus m)).chainComplexMap Z).hom m (m + 1) ≫ cof (X := torus m ⊗ BZ) (tcup (m + 1)) =
      -((-1 : ℤ) ^ m • cof (tcup m)) := by
  have e : ((wind (torus m)).chainComplexMap Z).hom m (m + 1) =
    -∑ k : Fin (m + 1), ((-1 : ℤ) ^ (k : ℕ)) •
      ((wind (torus m)).toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z)).h k :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ m
  rw [e]
  apply SSet.chainComplex_hom_ext
  intro x
  have h1 : ∀ k : Fin (m + 1), (torus m).ιChainComplex (R := Z) x ≫
      (((wind (torus m)).toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z)).h k ≫
        cof (X := torus m ⊗ BZ) (tcup (m + 1))) =
      (if k = Fin.last m then tcup m x else 0) • 𝟙 Z := by
    intro k
    have h2 : (torus m).ιChainComplex (R := Z) x ≫
      ((wind (torus m)).toSimplicialObjectHomotopy.whiskerRight (sigmaConst.obj Z)).h k =
      (torus m ⊗ BZ).ιChainComplex (R := Z)
        ((wind (torus m)).toSimplicialObjectHomotopy.h k x) := by
      exact (Limits.Sigma.ι_comp_map' _ _ _).trans (Category.id_comp _)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans
      ((ι_cof _ _).trans ?_))
    rw [tcup_wind]
  rw [Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.comp_neg, Preadditive.sum_comp,
    Preadditive.comp_sum, Preadditive.comp_zsmul, ι_cof]
  congr 1
  rw [Finset.sum_eq_single (Fin.last m)]
  · rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, h1, if_pos rfl]
    rfl
  · intro k _ hk
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, h1, if_neg hk, zero_smul, smul_zero]
  · simp

/-- the fundamental class of the torus -/
lemma fund (m : ℕ) : ∃ z : Z ⟶ ((torus m).chainComplex Z).X m,
    (∀ j, z ≫ ((torus m).chainComplex Z).d m j = 0) ∧
    (z ≫ cof (tcup m) = 𝟙 Z ∨ z ≫ cof (tcup m) = -𝟙 Z) := by
  induction m with
  | zero =>
    let x : (torus 0) _⦋0⦌ := (SSet.stdSimplex.objEquiv.symm (𝟙 _) : (Δ[0] : SSet.{0}) _⦋0⦌)
    refine ⟨(torus 0).ιChainComplex x, fun j => ?_, Or.inl ?_⟩
    · rw [((torus 0).chainComplex Z).shape _ _ (by simp), comp_zero]
    · rw [ι_cof]
      exact one_smul _ _
  | succ m ih =>
    obtain ⟨z, hz, h⟩ := ih
    let H := (wind (torus m)).chainComplexMap Z
    refine ⟨z ≫ H.hom m (m + 1), fun j => ?_, ?_⟩
    · by_cases hj : j = m
      · subst hj
        have hc := H.comm j
        rw [prevD_eq H.hom (show (ComplexShape.down ℕ).Rel (j + 1) j by simp)] at hc
        have hc2 : dNext j H.hom + H.hom j (j + 1) ≫
          ((torus j ⊗ BZ).chainComplex Z).d (j + 1) j = 0 := by
          exact add_eq_right.1 hc.symm
        have hn : z ≫ dNext j H.hom = 0 := by
          change z ≫ (((torus j).chainComplex Z).d j _ ≫ H.hom _ j) = 0
          rw [← Category.assoc, hz, zero_comp]
        have h3 := z ≫= hc2
        rw [Preadditive.comp_add, hn, zero_add, comp_zero] at h3
        exact (Category.assoc _ _ _).trans h3
      · rw [((torus (m + 1)).chainComplex Z).shape _ _ (by
          simp only [ComplexShape.down_Rel]; omega), comp_zero]
    · have e : (z ≫ H.hom m (m + 1)) ≫ cof (X := torus (m + 1)) (tcup (m + 1)) =
          -((-1 : ℤ) ^ m • (z ≫ cof (tcup m))) := by
        refine (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) (wind_hom_cof m)).trans ?_)
        rw [Preadditive.comp_neg, Preadditive.comp_zsmul]
      rcases neg_one_pow_eq_or ℤ m with hs | hs <;> rcases h with h | h <;> rw [hs, h] at e <;>
        simp at e
      exacts [.inr e, .inl e, .inl e, .inr e]

/-- the cup product of two labels -/
def two {n : SimplexCategoryᵒᵖ} (a b : BZ.obj n) : cocycles 2 n.unop.len :=
  ⟨fun t => a.1 (t 0) (t 1) * b.1 (t 1) (t 2), fun t => by
    rw [Fin.sum_univ_four]
    change (-1 : ℤ) ^ 0 * (a.1 (t 1) (t 2) * b.1 (t 2) (t 3)) +
      (-1) ^ 1 * (a.1 (t 0) (t 2) * b.1 (t 2) (t 3)) +
      (-1) ^ 2 * (a.1 (t 0) (t 1) * b.1 (t 1) (t 3)) +
      (-1) ^ 3 * (a.1 (t 0) (t 1) * b.1 (t 1) (t 2)) = 0
    rw [← a.2 (t 0) (t 1) (t 2), ← b.2 (t 1) (t 2) (t 3)]
    ring⟩

/-- the map from the four-torus to `X` -/
def Tm : torus 4 ⟶ U.obj X where
  app n := ↾fun x : ((((Δ[0] ⊗ BZ) ⊗ BZ) ⊗ BZ) ⊗ BZ : SSet.{0}).obj n =>
    (two x.1.1.1.2 x.1.1.2, two x.1.2 x.2, 0)
  naturality _ _ _ := rfl

/-- evaluation of the last component on the fundamental simplex -/
def ev (x : (U.obj X) _⦋4⦌) : ℤ :=
  (show cocycles 2 4 × cocycles 2 4 × cocycles 4 4 from x).2.2.1 id

/-- evaluation of the cup product of the first two components -/
def kap (x : (U.obj X) _⦋4⦌) : ℤ :=
  (cup (show cocycles 2 4 × cocycles 2 4 × cocycles 4 4 from x).1
    (show cocycles 2 4 × cocycles 2 4 × cocycles 4 4 from x).2.1).1 id

lemma ev_cocycle (x : (U.obj X) _⦋4 + 1⦌) :
    ∑ i : Fin (4 + 2), (-1 : ℤ) ^ (i : ℕ) * ev ((U.obj X).δ i x) = 0 :=
  (show cocycles 2 5 × cocycles 2 5 × cocycles 4 5 from x).2.2.2 id

/-- `kap = ev ∘ twist - ev` is a cocycle because `twist` is simplicial -/
lemma kap_cocycle (x : (U.obj X) _⦋4 + 1⦌) :
    ∑ i : Fin (4 + 2), (-1 : ℤ) ^ (i : ℕ) * kap ((U.obj X).δ i x) = 0 := by
  have h (i) : ev ((U.obj X).δ i (twist.app _ x)) = ev ((U.obj X).δ i x) + kap ((U.obj X).δ i x) :=
    congrArg ev (ConcreteCategory.congr_hom (twist.naturality (SimplexCategory.δ i).op) x).symm
  simpa only [h, mul_add, Finset.sum_add_distrib, ev_cocycle x, zero_add] using
    ev_cocycle (twist.app _ x)

lemma kap_T (x : (torus 4) _⦋4⦌) : kap (Tm.app _ x) = tcup 4 x := by
  obtain ⟨⟨⟨⟨x0, a⟩, b⟩, c⟩, d⟩ : ((((Δ[0] ⊗ BZ) ⊗ BZ) ⊗ BZ) ⊗ BZ : SSet.{0}) _⦋4⦌ := x
  change a.1 0 1 * b.1 1 2 * (c.1 2 3 * d.1 3 4) = 1 * a.1 0 1 * b.1 1 2 * c.1 2 3 * d.1 3 4
  ring

lemma cof_add {Y : SSet.{0}} {n : ℕ} (f g : Y _⦋n⦌ → ℤ) :
    cof (fun x => f x + g x) = cof f + cof g := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [Preadditive.comp_add, ι_cof, ι_cof, ι_cof, add_smul]

lemma cof_mul {Y : SSet.{0}} {n : ℕ} (k : ℤ) (f : Y _⦋n⦌ → ℤ) :
    cof (fun x => k * f x) = k • cof f := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [Preadditive.comp_zsmul, ι_cof, ι_cof, mul_smul]

lemma map_cof {Y W : SSet.{0}} (g : Y ⟶ W) {n : ℕ} (f : W _⦋n⦌ → ℤ) :
    (SSet.chainComplexMap g Z).f n ≫ cof f = cof (fun x => f (g.app _ x)) := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [SSet.ι_chainComplexMap_f_assoc, ι_cof, ι_cof]

/-- homotopic maps have the same value on cycles -/
lemma homotopic_eval {Y W : SSet.{0}} {g h : Y ⟶ W} (H : SSet.Homotopy g h) {n : ℕ}
    (z : Z ⟶ (Y.chainComplex Z).X n) (hz : ∀ j, z ≫ (Y.chainComplex Z).d n j = 0)
    (f : W _⦋n⦌ → ℤ)
    (hf : ∀ x : W _⦋n + 1⦌, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) * f (W.δ i x) = 0) :
    z ≫ cof (fun x => f (g.app _ x)) = z ≫ cof (fun x => f (h.app _ x)) := by
  have hc := (H.chainComplexMap Z).comm n
  rw [prevD_eq _ (show (ComplexShape.down ℕ).Rel (n + 1) n by simp)] at hc
  have hn : z ≫ dNext n (H.chainComplexMap Z).hom = 0 := by
    change z ≫ ((Y.chainComplex Z).d n _ ≫ (H.chainComplexMap Z).hom _ n) = 0
    rw [← Category.assoc, hz, zero_comp]
  rw [← map_cof, ← map_cof, hc, Preadditive.add_comp, Preadditive.add_comp, Preadditive.comp_add,
    Preadditive.comp_add, ← Category.assoc z, hn, zero_comp, zero_add, Category.assoc, d_cof f hf,
    comp_zero, comp_zero, zero_add]

lemma map_cycle {Y W : SSet.{0}} (g : Y ⟶ W) {n : ℕ}
    (z : Z ⟶ (Y.chainComplex Z).X n) (hz : ∀ j, z ≫ (Y.chainComplex Z).d n j = 0) (j : ℕ) :
    (z ≫ (SSet.chainComplexMap g Z).f n) ≫ (W.chainComplex Z).d n j = 0 := by
  rw [Category.assoc, (SSet.chainComplexMap g Z).comm, ← Category.assoc, hz, zero_comp]

/-- doubling -/
abbrev dbl (A : SimplicialObject AddCommGrpCat.{0}) : U.obj A ⟶ U.obj A := U.map (𝟙 A + 𝟙 A)

lemma map_dbl {A B : SimplicialObject AddCommGrpCat.{0}} (w : A ⟶ B) (a : (U.obj A) _⦋4⦌) :
    (U.map w).app _ ((dbl A).app _ a) = (dbl B).app _ ((U.map w).app _ a) :=
  map_add (w.app _).hom (show A.obj _ from a) a


lemma ev_dbl (x : (U.obj X) _⦋4⦌) : ev ((dbl X).app _ x) = 2 * ev x := (two_mul (ev x)).symm

lemma kap_dbl (x : (U.obj X) _⦋4⦌) : kap ((dbl X).app _ x) = 4 * kap x := by
  let y : cocycles 2 4 × cocycles 2 4 × cocycles 4 4 := x
  change (y.1.1 _ + y.1.1 _) * (y.2.1.1 _ + y.2.1.1 _) = 4 * (y.1.1 _ * y.2.1.1 _)
  ring

theorem no_fraction (A : SimplicialObject AddCommGrpCat.{0}) (w φ : A ⟶ X) (s : U.obj X ⟶ U.obj A)
    (H1 : SSet.Homotopy (s ≫ U.map w) (𝟙 (U.obj X)))
    (H2 : SSet.Homotopy (U.map w ≫ twist) (U.map φ)) : False := by
  obtain ⟨z, hz, h⟩ := fund 4
  let y := z ≫ (SSet.chainComplexMap Tm Z).f 4
  have hy : ∀ j, y ≫ ((U.obj X).chainComplex Z).d 4 j = 0 := map_cycle Tm z hz
  obtain ⟨ζ, hζe⟩ : ∃ ζ, ζ = y ≫ (SSet.chainComplexMap s Z).f 4 := ⟨_, rfl⟩
  have hζ : ∀ j, ζ ≫ ((U.obj A).chainComplex Z).d 4 j = 0 := by
    rw [hζe]
    exact map_cycle s y hy
  have hζ2 : ∀ j, (ζ ≫ (SSet.chainComplexMap (dbl A) Z).f 4) ≫ ((U.obj A).chainComplex Z).d 4 j = 0 :=
    map_cycle _ ζ hζ
  have r1 := homotopic_eval H2 ζ hζ ev ev_cocycle
  have r2 := homotopic_eval H2 _ hζ2 ev ev_cocycle
  rw [Category.assoc, Category.assoc, map_cof, map_cof] at r2
  have a1 : cof (fun x : (U.obj A) _⦋4⦌ => ev ((U.map w ≫ twist).app _ x)) =
      cof (fun x => ev ((U.map w).app _ x)) + cof (fun x => kap ((U.map w).app _ x)) :=
    cof_add _ _
  have a2 : cof (fun x : (U.obj A) _⦋4⦌ => ev ((U.map w ≫ twist).app _ ((dbl A).app _ x))) =
      (2 : ℤ) • cof (fun x => ev ((U.map w).app _ x)) +
        (4 : ℤ) • cof (fun x => kap ((U.map w).app _ x)) := by
    rw [← cof_mul, ← cof_mul, ← cof_add]
    congr 1
    funext x
    change ev ((U.map w).app _ ((dbl A).app _ x)) + kap ((U.map w).app _ ((dbl A).app _ x)) = _
    rw [map_dbl, ev_dbl, kap_dbl]
  have a3 : cof (fun x : (U.obj A) _⦋4⦌ => ev ((U.map φ).app _ ((dbl A).app _ x))) =
      (2 : ℤ) • cof (fun x => ev ((U.map φ).app _ x)) := by
    rw [← cof_mul]
    congr 1
    funext x
    rw [map_dbl, ev_dbl]
  have r3 := homotopic_eval H1 y hy kap kap_cocycle
  have a4 : ζ ≫ cof (fun x => kap ((U.map w).app _ x)) = z ≫ cof (tcup 4) := by
    have b1 : ζ ≫ cof (fun x => kap ((U.map w).app _ x)) =
        y ≫ cof (fun x => kap ((s ≫ U.map w).app _ x)) := by
      rw [hζe]
      exact (Category.assoc _ _ _).trans (congrArg (y ≫ ·) (map_cof s _))
    have b2 : y ≫ cof (fun x => kap (NatTrans.app (𝟙 (U.obj X)) _ x)) = z ≫ cof (tcup 4) := by
      refine (Category.assoc _ _ _).trans (congrArg (z ≫ ·) ((map_cof Tm _).trans ?_))
      congr 1
      funext x
      exact kap_T x
    exact b1.trans (r3.trans b2)
  rw [a1, Preadditive.comp_add, a4] at r1
  rw [a2, a3, Preadditive.comp_add, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul, a4, ← r1, smul_add, add_right_inj] at r2
  rcases h with h | h <;> simp only [h, smul_neg, neg_inj] at r2 <;>
    exact absurd (ConcreteCategory.congr_hom r2 (1 : ℤ) : (4 : ℤ) * 1 = 2 * 1) (by norm_num)

/-- `twist` is invertible in each degree, with inverse `(p, q, r) ↦ (p, q, r - p ∪ q)` -/
lemma twist_iso : IsIso twist := by
  have h (n) : IsIso (twist.app n) := (isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
    ⟨fun x : cocycles 2 _ × cocycles 2 _ × cocycles 4 _ => (x.1, x.2.1, x.2.2 - cup x.1 x.2.1),
      fun x => Prod.ext rfl (Prod.ext rfl (add_sub_cancel_right _ _)),
      fun x => Prod.ext rfl (Prod.ext rfl (sub_add_cancel _ _))⟩)
  exact NatIso.isIso_of_isIso_app _

end

end S485246

theorem OMA.solution : type_of% @OMA.S_mo_485246.main :=
  ⟨S485246.twist_iso, fun A w φ s ⟨H1⟩ ⟨H2⟩ => S485246.no_fraction A w φ s H1 H2⟩
