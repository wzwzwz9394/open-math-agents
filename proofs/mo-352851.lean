import OMAStatements.S_mo_352851

open CategoryTheory CategoryTheory.Abelian DerivedCategory OMA.S_mo_352851
open CategoryTheory.Pretriangulated Opposite

namespace EtaleDescent

variable {C : Type 1} [Category.{1} C] [Abelian C]
  [HasDerivedCategory.{1} C] [HasExt.{0} C]

/-- 把总移位 n + q 分解成系数层的移位 q 和上同调次数 n。 -/
private noncomputable def splitShift (Z A : C) (n q : ℕ) :
    Ext.{0} Z A (n + q) ≃+
      ShiftedHom ((singleFunctor C 0).obj Z) (((singleFunctor C 0).obj A)⟦(q : ℤ)⟧) (n : ℤ) :=
  Ext.homAddEquiv.trans
    { toEquiv := ((shiftFunctorAdd' (DerivedCategory C) (q : ℤ) (n : ℤ)
        ((n + q : ℕ) : ℤ) (by omega)).app _).homToEquiv
      map_add' := by intro f g; apply Preadditive.add_comp }

private theorem splitShift_comp {Z B A : C} {n q : ℕ}
    (x : Ext.{0} Z B n) (κ : Ext.{0} B A q) :
    splitShift Z A n q (x.comp κ rfl) = x.hom ≫ κ.hom⟦(n : ℤ)⟧' := by
  change (x.comp κ rfl).hom ≫ (shiftFunctorAdd' (DerivedCategory C) (q : ℤ) (n : ℤ)
    ((n + q : ℕ) : ℤ) (by omega)).hom.app _ = _
  rw [Ext.comp_hom, ShiftedHom.comp, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  exact congrArg (fun f => x.hom ≫ f) (Category.comp_id (κ.hom⟦(n : ℤ)⟧'))

private theorem edge_hom {Z B : C} {K : DerivedCategory C}
    (p : K ⟶ (singleFunctor C 0).obj B) (n : ℕ)
    (x : ShiftedHom ((singleFunctor C 0).obj Z) K (n : ℤ)) :
    (edge Z p n x).hom = x ≫ p⟦(n : ℤ)⟧' :=
  Ext.homAddEquiv.apply_symm_apply _

/-- 把长正合列中相邻两步的正合性转为滤过子群的描述。 -/
private theorem cokernelIso {U V W T : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup T] {d : U →+ V} {c : V →+ W} {e : W →+ T}
    (hd : Function.Exact d c) (hc : Function.Exact c e) :
    Nonempty ((V ⧸ d.range) ≃+ e.ker) := by
  rw [← AddMonoidHom.exact_iff.mp hd, AddMonoidHom.exact_iff.mp hc]
  exact ⟨QuotientAddGroup.quotientKerEquivRange c⟩

private theorem twoLayer (Z : C) {A B : C} {q : ℕ} (κ : Ext.{0} B A q)
    {K : DerivedCategory C} (p : K ⟶ (singleFunctor C 0).obj B)
    (δ : ((singleFunctor C 0).obj A)⟦(q : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧)
    (hT : Triangle.mk p κ.hom δ ∈ distTriang _) (n : ℕ) :
    let d : Ext.{0} Z B n →+ Ext.{0} Z A (n + q) := κ.postcomp Z rfl
    (edge Z p n).range = d.ker ∧
      Nonempty ((Ext.{0} Z A (n + q) ⧸ d.range) ≃+ (edge Z p (n + 1)).ker) := by
  intro d
  let T := Triangle.mk p κ.hom δ
  let F := preadditiveCoyoneda.obj (op ((singleFunctor C 0).obj Z))
  have hn : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
  let c : Ext.{0} Z A (n + q) →+
      ShiftedHom ((singleFunctor C 0).obj Z) K ((n + 1 : ℕ) : ℤ) :=
    (F.homologySequenceδ T _ _ hn).hom.comp (splitShift Z A n q).toAddMonoidHom
  -- 经移位同构识别后，三角形的第二个态射正是与 κ 的 Yoneda 乘积。
  have exB : Function.Exact (edge Z p n) d := by
    have h := F.homologySequence_exact₂ T hT n
    rw [ShortComplex.ab_exact_iff_function_exact] at h
    apply Function.Exact.of_ladder_addEquiv_of_exact' (e₁ := AddEquiv.refl _)
      (e₂ := Ext.homAddEquiv) (e₃ := splitShift Z A n q) (H := h)
    · exact AddMonoidHom.ext fun x => (edge_hom p n x).symm
    · exact AddMonoidHom.ext fun x => (splitShift_comp x κ).symm
  have exA : Function.Exact d c := by
    have h := F.homologySequence_exact₃ T hT _ _ hn
    rw [ShortComplex.ab_exact_iff_function_exact] at h
    apply Function.Exact.of_ladder_addEquiv_of_exact' (e₁ := Ext.homAddEquiv)
      (e₂ := splitShift Z A n q) (e₃ := AddEquiv.refl _) (H := h)
    · exact AddMonoidHom.ext fun x => (splitShift_comp x κ).symm
    · rfl
  have exK : Function.Exact c (edge Z p (n + 1)) := by
    have h := F.homologySequence_exact₁ T hT _ _ hn
    rw [ShortComplex.ab_exact_iff_function_exact] at h
    apply Function.Exact.of_ladder_addEquiv_of_exact' (e₁ := splitShift Z A n q)
      (e₂ := AddEquiv.refl _) (e₃ := Ext.homAddEquiv) (H := h)
    · rfl
    · exact AddMonoidHom.ext fun x => (edge_hom p (n + 1) x).symm
  exact ⟨(AddMonoidHom.exact_iff.mp exB).symm, cokernelIso exA exK⟩

end EtaleDescent

theorem OMA.solution : type_of% @OMA.S_mo_352851.main := by
  intro X _ A B r κ K p δ hT d n
  exact EtaleDescent.twoLayer (etaleZ X) κ p δ hT n
