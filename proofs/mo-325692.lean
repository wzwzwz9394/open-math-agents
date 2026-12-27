import OMAStatements.S_mo_325692
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.Topology.CompactOpen

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open scoped Topology unitInterval

namespace Mo325692Proof

private lemma spectrumBondSSet_app_of_not_isCircleCell (X : OMA.S_mo_325692.GammaSpace) (n : ℕ)
    (k : SimplexCategoryᵒᵖ)
    (pair : ((Δ[1] : SSet.{0}) ⊗ (OMA.S_mo_325692.evalSphere X n).carrier).obj k)
    (hnc : ¬ OMA.S_mo_325692.IsCircleCell (SSet.stdSimplex.objEquiv pair.1)) :
    (OMA.S_mo_325692.spectrumBondSSet X n).app k pair =
      (OMA.S_mo_325692.evalSphere X (n + 1)).ptSimplex k := by
  let α : ⦋k.unop.len⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv pair.1
  let SF := OMA.S_mo_325692.sphereFunctor (n + 1)
  let rhs : (OMA.S_mo_325692.evalSphere X (n + 1)).carrier.obj k :=
    if hα : OMA.S_mo_325692.IsCircleCell α then
      (X.toFunctor.map (OMA.S_mo_325692.sphereSlice n k ⟨α, hα⟩)).1.app k pair.2
    else (X.toFunctor.obj (SF.obj k)).ptSimplex k
  have hl : ((OMA.S_mo_325692.spectrumBondSSet X n).app k) pair = rhs := rfl
  rw [hl]; dsimp only [rhs]; split_ifs with hα
  · exact absurd hα hnc
  · let θ := (SimplexCategory.const k.unop ⦋0⦌ 0).op
    let g := X.toFunctor.map (SF.map θ)
    have hnat := congrArg (fun f : (X.toFunctor.obj (SF.obj (op ⦋0⦌))).carrier.obj (op ⦋0⦌) ⟶
          (X.toFunctor.obj (SF.obj k)).carrier.obj k =>
        (ConcreteCategory.hom f) (X.toFunctor.obj (SF.obj (op ⦋0⦌))).basepoint)
      (g.1.naturality θ)
    exact (congrArg ((X.toFunctor.obj (SF.obj k)).carrier.map θ) g.2.symm).trans hnat.symm

/-! ## Section 1A: Homotopy equivalences, HEP, gluing lemma, and `π_m` invariance -/

def IsTopHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : Prop :=
  ∃ g : C(Y, X), Nonempty ((g.comp f).Homotopy (.id X)) ∧
    Nonempty ((f.comp g).Homotopy (.id Y))

def homotopyHcomp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f₀ f₁ : C(X, Y)} {g₀ g₁ : C(Y, Z)}
    (Hg : g₀.Homotopy g₁) (Hf : f₀.Homotopy f₁) :
    (g₀.comp f₀).Homotopy (g₁.comp f₁) where
  toFun p := Hg (p.1, Hf (p.1, p.2))
  continuous_toFun := Hg.continuous.comp (continuous_fst.prodMk Hf.continuous)
  map_zero_left x := by simp
  map_one_left x := by simp

lemma IsTopHomotopyEquiv.id (X : Type) [TopologicalSpace X] :
    IsTopHomotopyEquiv (.id X) :=
  ⟨.id X, ⟨.refl _⟩, ⟨.refl _⟩⟩

lemma IsTopHomotopyEquiv.comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)}
    (hf : IsTopHomotopyEquiv f) (hg : IsTopHomotopyEquiv g) :
    IsTopHomotopyEquiv (g.comp f) := by
  rcases hf with ⟨f', ⟨hf1⟩, ⟨hf2⟩⟩
  rcases hg with ⟨g', ⟨hg1⟩, ⟨hg2⟩⟩
  refine ⟨f'.comp g', ?_, ?_⟩
  · have h1 : ((f'.comp g').comp (g.comp f)).Homotopy (f'.comp f) :=
      homotopyHcomp (.refl f') (homotopyHcomp hg1 (.refl f))
    exact ⟨h1.trans hf1⟩
  · have h1 : ((g.comp f).comp (f'.comp g')).Homotopy (g.comp g') :=
      homotopyHcomp (.refl g) (homotopyHcomp hf2 (.refl g'))
    exact ⟨h1.trans hg2⟩

lemma IsTopHomotopyEquiv.of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f f' : C(X, Y)} (hf : IsTopHomotopyEquiv f) (H : f.Homotopy f') :
    IsTopHomotopyEquiv f' := by
  rcases hf with ⟨g, ⟨hgf⟩, ⟨hfg⟩⟩
  exact ⟨g, ⟨(homotopyHcomp (.refl g) H.symm).trans hgf⟩,
    ⟨(homotopyHcomp H.symm (.refl g)).trans hfg⟩⟩

lemma IsTopHomotopyEquiv.of_left_and_right_inv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)} {g₁ g₂ : C(Y, X)}
    (h₁ : (g₁.comp f).Homotopy (.id X)) (h₂ : (f.comp g₂).Homotopy (.id Y)) :
    IsTopHomotopyEquiv f := by
  have hge : g₁.Homotopy g₂ :=
    (homotopyHcomp (.refl g₁) h₂.symm).trans (homotopyHcomp h₁ (.refl g₂))
  exact ⟨g₁, ⟨h₁⟩, ⟨(homotopyHcomp (.refl f) hge).trans h₂⟩⟩

lemma IsTopHomotopyEquiv.of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : IsTopHomotopyEquiv (e : C(X, Y)) := by
  refine ⟨(e.symm : C(Y, X)), ?_, ?_⟩
  · have h : (e.symm : C(Y, X)).comp (e : C(X, Y)) = .id X := by ext x; simp
    exact ⟨h ▸ .refl _⟩
  · have h : (e : C(X, Y)).comp (e.symm : C(Y, X)) = .id Y := by ext y; simp
    exact ⟨h ▸ .refl _⟩

lemma IsTopHomotopyEquiv.of_isIso {X Y : TopCat.{0}} (f : X ⟶ Y) [IsIso f] :
    IsTopHomotopyEquiv f.hom := by
  refine ⟨(inv f).hom, ?_, ?_⟩
  · have h : (inv f).hom.comp f.hom = .id X := by
      ext x; exact ConcreteCategory.congr_hom (IsIso.hom_inv_id f) x
    exact ⟨h ▸ .refl _⟩
  · have h : f.hom.comp (inv f).hom = .id Y := by
      ext y; exact ConcreteCategory.congr_hom (IsIso.inv_hom_id f) y
    exact ⟨h ▸ .refl _⟩

lemma IsTopHomotopyEquiv.prodMap {X₁ Y₁ X₂ Y₂ : Type}
    [TopologicalSpace X₁] [TopologicalSpace Y₁] [TopologicalSpace X₂] [TopologicalSpace Y₂]
    {f₁ : C(X₁, Y₁)} {f₂ : C(X₂, Y₂)}
    (h₁ : IsTopHomotopyEquiv f₁) (h₂ : IsTopHomotopyEquiv f₂) :
    IsTopHomotopyEquiv (f₁.prodMap f₂) := by
  rcases h₁ with ⟨g₁, ⟨hl₁⟩, ⟨hr₁⟩⟩
  rcases h₂ with ⟨g₂, ⟨hl₂⟩, ⟨hr₂⟩⟩
  refine ⟨g₁.prodMap g₂, ?_, ?_⟩
  · exact ⟨{ toFun := fun p => (hl₁ (p.1, p.2.1), hl₂ (p.1, p.2.2))
             continuous_toFun :=
               (hl₁.continuous.comp (continuous_fst.prodMk
                 (continuous_fst.comp continuous_snd))).prodMk
               (hl₂.continuous.comp (continuous_fst.prodMk
                 (continuous_snd.comp continuous_snd)))
             map_zero_left := fun p => Prod.ext (hl₁.map_zero_left p.1) (hl₂.map_zero_left p.2)
             map_one_left := fun p => Prod.ext (hl₁.map_one_left p.1) (hl₂.map_one_left p.2) }⟩
  · exact ⟨{ toFun := fun p => (hr₁ (p.1, p.2.1), hr₂ (p.1, p.2.2))
             continuous_toFun :=
               (hr₁.continuous.comp (continuous_fst.prodMk
                 (continuous_fst.comp continuous_snd))).prodMk
               (hr₂.continuous.comp (continuous_fst.prodMk
                 (continuous_snd.comp continuous_snd)))
             map_zero_left := fun p => Prod.ext (hr₁.map_zero_left p.1) (hr₂.map_zero_left p.2)
             map_one_left := fun p => Prod.ext (hr₁.map_one_left p.1) (hr₂.map_one_left p.2) }⟩

/-! ### Clamping to `[0, 1]` and homotopy equivalence action on `π_m` -/

def clampI (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

lemma continuous_clampI : Continuous clampI :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

lemma clampI_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (clampI t : ℝ) = t := by
  change max (0 : ℝ) (min 1 t) = t; rw [min_eq_right h1, max_eq_right h0]

lemma clampI_of_le_zero {t : ℝ} (h : t ≤ 0) : clampI t = 0 := by
  apply Subtype.ext; change max (0 : ℝ) (min 1 t) = 0
  rw [min_eq_right (by linarith), max_eq_left h]

lemma clampI_of_one_le {t : ℝ} (h : 1 ≤ t) : clampI t = 1 := by
  apply Subtype.ext; change max (0 : ℝ) (min 1 t) = 1
  rw [min_eq_left h, max_eq_right (by norm_num)]

noncomputable def cubeRadius {m : ℕ} (hm : 0 < m) (u : Fin m → unitInterval) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun i : Fin m => (2 : ℝ) * abs ((u i : ℝ) - 1 / 2))

lemma continuous_cubeRadius {m : ℕ} (hm : 0 < m) : Continuous (cubeRadius hm) :=
  Continuous.finset_sup'_apply _ fun i _ =>
    continuous_const.mul ((continuous_subtype_val.comp (continuous_apply i)).sub
      continuous_const).abs

lemma cubeRadius_mem_Icc {m : ℕ} (hm : 0 < m) (u : Fin m → unitInterval) :
    cubeRadius hm u ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_trans (mul_nonneg (by norm_num) (abs_nonneg _))
    (Finset.le_sup' (fun i : Fin m => (2 : ℝ) * abs ((u i : ℝ) - 1 / 2))
      (Finset.mem_univ ⟨0, hm⟩)), ?_⟩
  refine Finset.sup'_le _ _ fun i _ => ?_
  have habs : abs ((u i : ℝ) - 1 / 2) ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [(u i).2.1], by linarith [(u i).2.2]⟩
  linarith

lemma cubeRadius_eq_one_iff {m : ℕ} (hm : 0 < m) (u : Fin m → unitInterval) :
    cubeRadius hm u = 1 ↔ u ∈ Cube.boundary (Fin m) := by
  constructor
  · intro hr
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      (fun j : Fin m => (2 : ℝ) * abs ((u j : ℝ) - 1 / 2))
    change cubeRadius hm u = _ at hi
    rw [hr] at hi
    have habs : abs ((u i : ℝ) - 1 / 2) = 1 / 2 := by linarith
    rcases eq_or_eq_neg_of_abs_eq habs with h | h
    · exact ⟨i, Or.inr (Subtype.ext (by change (u i : ℝ) = 1; linarith))⟩
    · exact ⟨i, Or.inl (Subtype.ext (by change (u i : ℝ) = 0; linarith))⟩
  · rintro ⟨i, hi | hi⟩
    · apply le_antisymm (cubeRadius_mem_Icc hm u).2
      refine le_trans ?_ (Finset.le_sup' (fun j : Fin m => (2 : ℝ) * abs ((u j : ℝ) - 1 / 2))
        (Finset.mem_univ i))
      rw [hi]; norm_num
    · apply le_antisymm (cubeRadius_mem_Icc hm u).2
      refine le_trans ?_ (Finset.le_sup' (fun j : Fin m => (2 : ℝ) * abs ((u j : ℝ) - 1 / 2))
        (Finset.mem_univ i))
      rw [hi]; norm_num

lemma innerRescale_mem_boundary {m : ℕ} (hm : 0 < m) {u : Fin m → unitInterval} {c : ℝ}
    (hc : 0 < c) (hrc : cubeRadius hm u = c) :
    (fun i : Fin m => clampI (((u i : ℝ) - 1 / 2) / c + 1 / 2)) ∈ Cube.boundary (Fin m) := by
  rw [← cubeRadius_eq_one_iff hm]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun j : Fin m => (2 : ℝ) * abs ((u j : ℝ) - 1 / 2))
  change cubeRadius hm u = _ at hi
  rw [hrc] at hi
  apply le_antisymm (cubeRadius_mem_Icc hm _).2
  refine le_trans ?_ (Finset.le_sup'
    (fun j : Fin m => (2 : ℝ) * abs ((clampI (((u j : ℝ) - 1 / 2) / c + 1 / 2) : ℝ) - 1 / 2))
    (Finset.mem_univ i))
  have habs : abs ((u i : ℝ) - 1 / 2) = c / 2 := by linarith
  have hcne : c ≠ 0 := ne_of_gt hc
  rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
  · have hv : ((u i : ℝ) - 1 / 2) / c + 1 / 2 = 1 := by
      rw [show (u i : ℝ) - 1 / 2 = c / 2 from hp]; field_simp; ring
    rw [hv, clampI_of_mem (by norm_num) (by norm_num)]; norm_num
  · have hv : ((u i : ℝ) - 1 / 2) / c + 1 / 2 = 0 := by
      rw [show (u i : ℝ) - 1 / 2 = -(c / 2) from hn]; field_simp; ring
    rw [hv, clampI_of_mem (by norm_num) (by norm_num)]; norm_num

/-- Parametric collar family: given a parameter space `P`, `Γ : C(P × I^m, X)`, `η : C(P × I, X)`,
and `s : C(P, I)` with `Γ(z, u) = η(z, 0)` on `∂(I^m)`, wraps `Γ(z, ·)` with a collar of width
`s(z) / 2` tracing `η(z, ·)` up to `η(z, s(z))` on `∂(I^m)`. -/
noncomputable def paramCollar {m : ℕ} (hm : 0 < m) {P X : Type}
    [TopologicalSpace P] [TopologicalSpace X]
    (Γ : C(P × (Fin m → unitInterval), X)) (η : C(P × unitInterval, X))
    (s : C(P, unitInterval))
    (hmatch : ∀ z, ∀ u ∈ Cube.boundary (Fin m), Γ (z, u) = η (z, 0)) :
    C(P × (Fin m → unitInterval), X) where
  toFun q :=
    if cubeRadius hm q.2 ≤ 1 - (s q.1 : ℝ) / 2 then
      Γ (q.1, fun i => clampI (((q.2 i : ℝ) - 1 / 2) / (1 - (s q.1 : ℝ) / 2) + 1 / 2))
    else
      η (q.1, clampI (2 * (cubeRadius hm q.2 - (1 - (s q.1 : ℝ) / 2))))
  continuous_toFun := by
    have hr : Continuous (fun q : P × (Fin m → unitInterval) => cubeRadius hm q.2) :=
      (continuous_cubeRadius hm).comp continuous_snd
    have hc : Continuous (fun q : P × (Fin m → unitInterval) => 1 - (s q.1 : ℝ) / 2) :=
      continuous_const.sub
        ((continuous_subtype_val.comp (s.continuous.comp continuous_fst)).div_const 2)
    have hc_pos : ∀ q : P × (Fin m → unitInterval), 0 < 1 - (s q.1 : ℝ) / 2 :=
      fun q => by linarith [(s q.1).2.2]
    refine Continuous.if_le ?_ ?_ hr hc fun q hrc => ?_
    · exact Γ.continuous.comp (continuous_fst.prodMk (continuous_pi fun i =>
        continuous_clampI.comp ((((continuous_subtype_val.comp
          ((continuous_apply i).comp continuous_snd)).sub continuous_const).div
          hc (fun q => ne_of_gt (hc_pos q))).add continuous_const)))
    · exact η.continuous.comp (continuous_fst.prodMk (continuous_clampI.comp
        (continuous_const.mul (hr.sub hc))))
    · rw [show clampI (2 * (cubeRadius hm q.2 - (1 - (s q.1 : ℝ) / 2))) = 0 from
        clampI_of_le_zero (by linarith)]
      exact hmatch q.1 _ (innerRescale_mem_boundary hm (hc_pos q) hrc)

lemma paramCollar_of_s_zero {m : ℕ} (hm : 0 < m) {P X : Type}
    [TopologicalSpace P] [TopologicalSpace X]
    (Γ : C(P × (Fin m → unitInterval), X)) (η : C(P × unitInterval, X))
    (s : C(P, unitInterval))
    (hmatch : ∀ z, ∀ u ∈ Cube.boundary (Fin m), Γ (z, u) = η (z, 0))
    {z : P} (hz : s z = 0) (u : Fin m → unitInterval) :
    paramCollar hm Γ η s hmatch (z, u) = Γ (z, u) := by
  have hle : cubeRadius hm u ≤ 1 - (s z : ℝ) / 2 := by
    rw [hz]; simpa using (cubeRadius_mem_Icc hm u).2
  dsimp only [paramCollar, ContinuousMap.coe_mk]
  rw [if_pos hle, hz, Set.Icc.coe_zero]
  congr 2; funext i; apply Subtype.ext
  have hv : ((u i : ℝ) - 1 / 2) / (1 - (0 : ℝ) / 2) + 1 / 2 = (u i : ℝ) := by ring
  rw [hv, clampI_of_mem (u i).2.1 (u i).2.2]

lemma paramCollar_boundary {m : ℕ} (hm : 0 < m) {P X : Type}
    [TopologicalSpace P] [TopologicalSpace X]
    (Γ : C(P × (Fin m → unitInterval), X)) (η : C(P × unitInterval, X))
    (s : C(P, unitInterval))
    (hmatch : ∀ z, ∀ u ∈ Cube.boundary (Fin m), Γ (z, u) = η (z, 0))
    (z : P) {u : Fin m → unitInterval} (hu : u ∈ Cube.boundary (Fin m)) :
    paramCollar hm Γ η s hmatch (z, u) = η (z, s z) := by
  by_cases hz : (s z : ℝ) = 0
  · have hz0 : s z = 0 := Subtype.ext hz
    rw [paramCollar_of_s_zero hm Γ η s hmatch hz0 u, hz0, hmatch z u hu]
  · have hspos : 0 < (s z : ℝ) := lt_of_le_of_ne (s z).2.1 (Ne.symm hz)
    have hr1 : cubeRadius hm u = 1 := (cubeRadius_eq_one_iff hm u).mpr hu
    have hnle : ¬ (1 : ℝ) ≤ 1 - (s z : ℝ) / 2 := by linarith
    dsimp only [paramCollar, ContinuousMap.coe_mk]
    rw [hr1, if_neg hnle]
    congr 2; apply Subtype.ext
    have hv : 2 * (1 - (1 - (s z : ℝ) / 2)) = (s z : ℝ) := by ring
    rw [hv, clampI_of_mem (s z).2.1 (s z).2.2]

noncomputable def pathTransportLoop {m : ℕ} (hm : 0 < m) {X : Type} [TopologicalSpace X]
    {x₀ x₁ : X} (p : C(unitInterval, X)) (hp0 : p 0 = x₀) (hp1 : p 1 = x₁)
    (γ : GenLoop (Fin m) X x₀) : GenLoop (Fin m) X x₁ :=
  let hmatch : ∀ z : PUnit, ∀ v ∈ Cube.boundary (Fin m),
      (γ.1.comp ContinuousMap.snd) (z, v) = (p.comp ContinuousMap.snd) (z, 0) :=
    fun _ v hv => (γ.2 v hv).trans hp0.symm
  ⟨(paramCollar (P := PUnit) hm (γ.1.comp ContinuousMap.snd) (p.comp ContinuousMap.snd)
      (ContinuousMap.const _ 1) hmatch).comp
      ⟨fun u => (PUnit.unit, u), continuous_const.prodMk continuous_id⟩,
   fun _ hu => (paramCollar_boundary hm (γ.1.comp ContinuousMap.snd)
      (p.comp ContinuousMap.snd) (ContinuousMap.const _ 1) hmatch PUnit.unit hu).trans hp1⟩

lemma genLoop_eq {m : ℕ} {X : Type} [TopologicalSpace X] {x₀ : X}
    {γ₁ γ₂ : GenLoop (Fin m) X x₀}
    (H : γ₁.1.HomotopyRel γ₂.1 (Cube.boundary (Fin m))) :
    (Quotient.mk'' γ₁ : π_ m X x₀) = Quotient.mk'' γ₂ :=
  @Quotient.sound _ (GenLoop.Homotopic.setoid (Fin m) x₀) γ₁ γ₂ ⟨H⟩

noncomputable def pathTransportPi {m : ℕ} (hm : 0 < m) {X : Type} [TopologicalSpace X]
    {x₀ x₁ : X} (p : C(unitInterval, X)) (hp0 : p 0 = x₀) (hp1 : p 1 = x₁) :
    π_ m X x₀ → π_ m X x₁ :=
  Quotient.map' (pathTransportLoop hm p hp0 hp1) fun γ₁ γ₂ ⟨H⟩ =>
    let hmH : ∀ t, ∀ u ∈ Cube.boundary (Fin m),
        H.toContinuousMap (t, u) = (p.comp ContinuousMap.snd) (t, 0) :=
      fun t u hu => (H.prop' t u hu).trans ((γ₁.2 u hu).trans hp0.symm)
    ⟨{ toContinuousMap := paramCollar hm H.toContinuousMap (p.comp ContinuousMap.snd)
         (ContinuousMap.const _ 1) hmH
       map_zero_left := fun u => by
         simp only [paramCollar, pathTransportLoop, ContinuousMap.coe_mk,
           ContinuousMap.comp_apply, ContinuousMap.const_apply, ContinuousMap.snd_apply]
         split_ifs <;> [exact H.map_zero_left _; rfl]
       map_one_left := fun u => by
         simp only [paramCollar, pathTransportLoop, ContinuousMap.coe_mk,
           ContinuousMap.comp_apply, ContinuousMap.const_apply, ContinuousMap.snd_apply]
         split_ifs <;> [exact H.map_one_left _; rfl]
       prop' := fun t u hu =>
         (paramCollar_boundary hm H.toContinuousMap (p.comp ContinuousMap.snd)
           (ContinuousMap.const _ 1) hmH t hu).trans
           (hp1.trans ((pathTransportLoop hm p hp0 hp1 γ₁).2 u hu).symm) }⟩

lemma genLoop_homotopy_mk {m : ℕ} {X : Type} [TopologicalSpace X] {x₀ : X}
    (γ₁ γ₂ : GenLoop (Fin m) X x₀)
    (H : γ₁.1.HomotopyRel γ₂.1 (Cube.boundary (Fin m))) :
    (Quotient.mk'' γ₁ : π_ m X x₀) = Quotient.mk'' γ₂ :=
  genLoop_eq H

lemma pathTransportPi_const {m : ℕ} (hm : 0 < m) {X : Type} [TopologicalSpace X]
    (x₀ : X) (α : π_ m X x₀) :
    pathTransportPi hm (ContinuousMap.const _ x₀) rfl rfl α = α := by
  refine Quotient.inductionOn' α fun γ =>
    genLoop_homotopy_mk (pathTransportLoop hm (ContinuousMap.const _ x₀) rfl rfl γ) γ
    { toContinuousMap := paramCollar hm (γ.1.comp ContinuousMap.snd)
        (ContinuousMap.const _ x₀) ⟨unitInterval.symm, unitInterval.continuous_symm⟩
        (fun _ u hu => γ.2 u hu)
      map_zero_left := fun u => by
        simp only [paramCollar, pathTransportLoop, ContinuousMap.coe_mk,
          ContinuousMap.comp_apply, ContinuousMap.const_apply, ContinuousMap.snd_apply,
          unitInterval.symm_zero]
      map_one_left := fun u =>
        paramCollar_of_s_zero hm _ _ _ _ unitInterval.symm_one u
      prop' := fun t u hu =>
        (paramCollar_boundary hm (γ.1.comp ContinuousMap.snd) (ContinuousMap.const _ x₀)
          ⟨unitInterval.symm, unitInterval.continuous_symm⟩ (fun _ v hv => γ.2 v hv) t hu).trans
          ((pathTransportLoop hm (ContinuousMap.const _ x₀) rfl rfl γ).2 u hu).symm }

lemma pathTransportPi_homotopic {m : ℕ} (hm : 0 < m) {X : Type} [TopologicalSpace X]
    {x₀ x₁ : X} {p q : C(unitInterval, X)} (hp0 : p 0 = x₀) (hp1 : p 1 = x₁)
    (hq0 : q 0 = x₀) (hq1 : q 1 = x₁)
    (H : p.HomotopyRel q ({0, 1} : Set unitInterval)) (α : π_ m X x₀) :
    pathTransportPi hm p hp0 hp1 α = pathTransportPi hm q hq0 hq1 α := by
  refine Quotient.inductionOn' α fun γ =>
    let hmH : ∀ t, ∀ u ∈ Cube.boundary (Fin m),
        (γ.1.comp ContinuousMap.snd) (t, u) = H.toContinuousMap (t, 0) :=
      fun t u hu => (γ.2 u hu).trans (hp0.symm.trans (H.prop' t 0 (Or.inl rfl)).symm)
    genLoop_homotopy_mk (pathTransportLoop hm p hp0 hp1 γ) (pathTransportLoop hm q hq0 hq1 γ)
    { toContinuousMap := paramCollar hm (γ.1.comp ContinuousMap.snd) H.toContinuousMap
        (ContinuousMap.const _ 1) hmH
      map_zero_left := fun u => by
        change paramCollar hm _ _ _ _ (0, u) = (pathTransportLoop hm p hp0 hp1 γ).1 u
        simp only [paramCollar, pathTransportLoop, ContinuousMap.coe_mk,
          ContinuousMap.comp_apply, ContinuousMap.const_apply, ContinuousMap.snd_apply]
        split_ifs <;> [rfl; exact H.map_zero_left _]
      map_one_left := fun u => by
        change paramCollar hm _ _ _ _ (1, u) = (pathTransportLoop hm q hq0 hq1 γ).1 u
        simp only [paramCollar, pathTransportLoop, ContinuousMap.coe_mk,
          ContinuousMap.comp_apply, ContinuousMap.const_apply, ContinuousMap.snd_apply]
        split_ifs <;> [rfl; exact H.map_one_left _]
      prop' := fun t u hu =>
        (paramCollar_boundary hm (γ.1.comp ContinuousMap.snd) H.toContinuousMap
          (ContinuousMap.const _ 1) hmH t hu).trans
          ((H.prop' t 1 (Or.inr rfl)).trans
            (hp1.trans ((pathTransportLoop hm p hp0 hp1 γ).2 u hu).symm)) }

lemma pathTransportPi_comp_symm {m : ℕ} (hm : 0 < m) {X : Type} [TopologicalSpace X]
    {x₀ x₁ : X} (p : C(unitInterval, X)) (hp0 : p 0 = x₀) (hp1 : p 1 = x₁)
    (α : π_ m X x₀) :
    pathTransportPi hm (p.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩)
      (by simpa using hp1) (by simpa using hp0)
      (pathTransportPi hm p hp0 hp1 α) = α := by
  refine Quotient.inductionOn' α fun γ => ?_
  let pFam : C(unitInterval × unitInterval, X) :=
    p.comp ⟨fun q => ⟨(1 - (q.1 : ℝ)) * (q.2 : ℝ), by
      constructor <;> nlinarith [q.1.2.1, q.1.2.2, q.2.2.1, q.2.2.2]⟩, by continuity⟩
  let qFam : C(unitInterval × unitInterval, X) :=
    p.comp ⟨fun q => ⟨(1 - (q.1 : ℝ)) * (1 - (q.2 : ℝ)), by
      constructor <;> nlinarith [q.1.2.1, q.1.2.2, q.2.2.1, q.2.2.2]⟩, by continuity⟩
  have hinner_m : ∀ (t : unitInterval) (u : Fin m → unitInterval), u ∈ Cube.boundary (Fin m) →
      (γ.1.comp (ContinuousMap.snd : C(unitInterval × (Fin m → unitInterval), _))) (t, u) =
      pFam (t, 0) :=
    fun _ u hu => (γ.2 u hu).trans (by simp [pFam, hp0])
  let inner := paramCollar hm (γ.1.comp ContinuousMap.snd) pFam (ContinuousMap.const _ 1) hinner_m
  have houter_m : ∀ (t : unitInterval) (u : Fin m → unitInterval), u ∈ Cube.boundary (Fin m) →
      inner (t, u) = qFam (t, 0) :=
    fun t u hu =>
      (paramCollar_boundary hm _ pFam (ContinuousMap.const _ 1) hinner_m t hu).trans
        (by simp [pFam, qFam])
  let outer := paramCollar hm inner qFam (ContinuousMap.const _ 1) houter_m
  let c0 : C(unitInterval, X) := ContinuousMap.const _ x₀
  let qrev : C(unitInterval, X) := p.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  have hqr0 : qrev 0 = x₁ := (congrArg p unitInterval.symm_zero).trans hp1
  have hqr1 : qrev 1 = x₀ := (congrArg p unitInterval.symm_one).trans hp0
  have hstep : pathTransportPi hm qrev hqr0 hqr1
        (pathTransportPi hm p hp0 hp1 (Quotient.mk'' γ)) =
      pathTransportPi hm c0 (rfl : c0 0 = x₀) (rfl : c0 1 = x₀)
        (pathTransportPi hm c0 (rfl : c0 0 = x₀) (rfl : c0 1 = x₀) (Quotient.mk'' γ)) :=
    genLoop_homotopy_mk
      (pathTransportLoop hm qrev hqr0 hqr1 (pathTransportLoop hm p hp0 hp1 γ))
      (pathTransportLoop hm c0 rfl rfl (pathTransportLoop hm c0 rfl rfl γ))
      { toContinuousMap := outer
        map_zero_left := fun u => by
          change outer (0, u) = (pathTransportLoop hm qrev hqr0 hqr1
            (pathTransportLoop hm p hp0 hp1 γ)).1 u
          simp only [outer, inner, paramCollar, pathTransportLoop, pFam, qFam, qrev,
            ContinuousMap.coe_mk, ContinuousMap.comp_apply,
            ContinuousMap.const_apply, ContinuousMap.snd_apply,
            Set.Icc.coe_zero, sub_zero, one_mul]
          split_ifs with h1 h2
          · rfl
          · congr 1
          · congr 1
        map_one_left := fun u => by
          change outer (1, u) = (pathTransportLoop hm c0 rfl rfl
            (pathTransportLoop hm c0 rfl rfl γ)).1 u
          simp only [outer, inner, paramCollar, pathTransportLoop, pFam, qFam, c0,
            ContinuousMap.coe_mk, ContinuousMap.comp_apply,
            ContinuousMap.const_apply, ContinuousMap.snd_apply,
            Set.Icc.coe_one, sub_self, zero_mul]
          split_ifs with h1 h2
          · rfl
          · exact (congrArg p (Subtype.ext (rfl : (0 : ℝ) = ((0 : unitInterval) : ℝ)))).trans hp0
          · exact (congrArg p (Subtype.ext (rfl : (0 : ℝ) = ((0 : unitInterval) : ℝ)))).trans hp0
        prop' := fun t u hu => by
          change outer (t, u) = _
          refine (paramCollar_boundary hm inner qFam (ContinuousMap.const _ 1)
            houter_m t hu).trans ?_
          change p ⟨(1 - (t : ℝ)) * (1 - (1 : ℝ)), _⟩ = _
          have hz : (⟨(1 - (t : ℝ)) * (1 - (1 : ℝ)),
              by constructor <;> nlinarith [t.2.1, t.2.2]⟩ : unitInterval) = 0 :=
            Subtype.ext (by change (1 - (t : ℝ)) * (1 - 1) = 0; ring)
          rw [hz]
          exact hp0.trans ((pathTransportLoop hm qrev hqr0 hqr1
            (pathTransportLoop hm p hp0 hp1 γ)).2 u hu).symm }
  exact hstep.trans ((pathTransportPi_const hm x₀ _).trans
    (pathTransportPi_const hm x₀ (Quotient.mk'' γ)))

lemma pathTransportPi_bijective {m : ℕ} (hm : 0 < m) {X : Type} [TopologicalSpace X]
    {x₀ x₁ : X} (p : C(unitInterval, X)) (hp0 : p 0 = x₀) (hp1 : p 1 = x₁) :
    Function.Bijective (pathTransportPi hm p hp0 hp1) := by
  let q : C(unitInterval, X) := p.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩
  have hq0 : q 0 = x₁ := by simpa [q] using hp1
  have hq1 : q 1 = x₀ := by simpa [q] using hp0
  refine ⟨fun a b hab => ?_, fun b => ?_⟩
  · have := congrArg (pathTransportPi hm q hq0 hq1) hab
    rwa [pathTransportPi_comp_symm, pathTransportPi_comp_symm] at this
  · refine ⟨pathTransportPi hm q hq0 hq1 b, ?_⟩
    have hqq : q.comp ⟨unitInterval.symm, unitInterval.continuous_symm⟩ = p := by
      ext s; simp [q]
    have heq : ∀ (r : C(unitInterval, X)) (hr : r = p) (hr0 : r 0 = x₀) (hr1 : r 1 = x₁)
        (z : π_ m X x₀),
        pathTransportPi hm p hp0 hp1 z = pathTransportPi hm r hr0 hr1 z := by
      rintro r rfl _ _ _; rfl
    rw [heq _ hqq (by simpa using hq1) (by simpa using hq0)]
    exact pathTransportPi_comp_symm hm q hq0 hq1 b

noncomputable def topPiMap (m : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀) : π_ m X x₀ → π_ m Y y₀ :=
  Quotient.map'
    (fun γ => ⟨f.comp γ.1, fun u hu => (congrArg f (γ.2 u hu)).trans hf⟩)
    (fun _ _ h => Nonempty.map (fun H => H.compContinuousMap f) h)

lemma topPiMap_comp (m : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x₀ : X} {y₀ : Y} {z₀ : Z}
    (f : C(X, Y)) (g : C(Y, Z)) (hf : f x₀ = y₀) (hg : g y₀ = z₀) (α : π_ m X x₀) :
    topPiMap m g hg (topPiMap m f hf α) =
      topPiMap m (g.comp f) ((congrArg g hf).trans hg) α := by
  refine Quotient.inductionOn' α fun _ => rfl

lemma topPiMap_id (m : ℕ) {X : Type} [TopologicalSpace X] {x₀ : X}
    (hf : (ContinuousMap.id X) x₀ = x₀) (α : π_ m X x₀) :
    topPiMap m (.id X) hf α = α := by
  refine Quotient.inductionOn' α fun _ => rfl

lemma topPiMap_homotopy_eq_transport {m : ℕ} (hm : 0 < m) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ y₁ : Y}
    {f₀ f₁ : C(X, Y)} (H : f₀.Homotopy f₁) (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₁)
    (α : π_ m X x₀) :
    pathTransportPi hm
      ⟨fun t => H (t, x₀), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
      ((H.map_zero_left x₀).trans hf₀) ((H.map_one_left x₀).trans hf₁)
      (topPiMap m f₀ hf₀ α) = topPiMap m f₁ hf₁ α := by
  refine Quotient.inductionOn' α fun γ => ?_
  dsimp only [pathTransportPi, topPiMap, Quotient.map'_mk'']
  let Γ : C(unitInterval × (Fin m → unitInterval), Y) :=
    H.toContinuousMap.comp ((ContinuousMap.id _).prodMap γ.1)
  let η : C(unitInterval × unitInterval, Y) :=
    ⟨fun q => H (clampI ((q.1 : ℝ) + (q.2 : ℝ)), x₀),
     H.continuous.comp ((continuous_clampI.comp
       ((continuous_subtype_val.comp continuous_fst).add
         (continuous_subtype_val.comp continuous_snd))).prodMk continuous_const)⟩
  let fγ : GenLoop (Fin m) Y y₀ :=
    ⟨f₀.comp γ.1, fun u hu => (congrArg f₀ (γ.2 u hu)).trans hf₀⟩
  let hpath : C(unitInterval, Y) :=
    ⟨fun t => H (t, x₀), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hp0 : hpath 0 = y₀ := (H.map_zero_left x₀).trans hf₀
  have hp1 : hpath 1 = y₁ := (H.map_one_left x₀).trans hf₁
  exact genLoop_homotopy_mk (pathTransportLoop hm hpath hp0 hp1 fγ)
    ⟨f₁.comp γ.1, fun u hu => (congrArg f₁ (γ.2 u hu)).trans hf₁⟩
    { toContinuousMap := paramCollar hm Γ η ⟨unitInterval.symm, unitInterval.continuous_symm⟩
        fun t u hu => by
          change H (t, γ.1 u) = H (clampI ((t : ℝ) + ((0 : unitInterval) : ℝ)), x₀)
          rw [γ.2 u hu, Set.Icc.coe_zero, add_zero]
          exact congrArg (fun s => H (s, x₀)) (Subtype.ext (clampI_of_mem t.2.1 t.2.2)).symm
      map_zero_left := fun u => by
        change paramCollar hm Γ η _ _ (0, u) = (pathTransportLoop hm hpath hp0 hp1 fγ).1 u
        simp only [paramCollar, pathTransportLoop, Γ, η, fγ, hpath, ContinuousMap.coe_mk,
          ContinuousMap.comp_apply, ContinuousMap.prodMap_apply,
          ContinuousMap.const_apply, ContinuousMap.snd_apply,
          unitInterval.symm_zero, Set.Icc.coe_zero, zero_add]
        split_ifs with h
        · exact H.map_zero_left (γ.1 _)
        · exact congrArg (fun s => H (s, x₀))
            (Subtype.ext (clampI_of_mem (clampI _).2.1 (clampI _).2.2))
      map_one_left := fun u =>
        (paramCollar_of_s_zero hm Γ η _ _ unitInterval.symm_one u).trans (H.map_one_left (γ u))
      prop' := fun t u hu => by
        refine (paramCollar_boundary hm Γ η ⟨unitInterval.symm, unitInterval.continuous_symm⟩
          (fun z v hv => by
            change H (z, γ.1 v) = H (clampI ((z : ℝ) + ((0 : unitInterval) : ℝ)), x₀)
            rw [γ.2 v hv, Set.Icc.coe_zero, add_zero]
            exact congrArg (fun s => H (s, x₀)) (Subtype.ext (clampI_of_mem z.2.1 z.2.2)).symm)
          t hu).trans ?_
        have h1 : clampI ((t : ℝ) + (1 - (t : ℝ))) = 1 := clampI_of_one_le (by linarith)
        change H (clampI ((t : ℝ) + (1 - (t : ℝ))), x₀) = _
        rw [h1]
        exact ((H.map_one_left x₀).trans hf₁).trans
          ((pathTransportLoop hm hpath hp0 hp1 fγ).2 u hu).symm }

lemma topPiMap_bijective_of_isTopHomotopyEquiv (m : ℕ) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    {f : C(X, Y)} (hf : f x₀ = y₀) (heq : IsTopHomotopyEquiv f) :
    Function.Bijective (topPiMap m f hf) := by
  rcases heq with ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩
  cases m with
  | zero =>
    have hret : ∀ γ : GenLoop (Fin 0) X x₀,
        (⟦⟨g.comp (f.comp γ.1), fun _ ⟨i, _⟩ => Fin.elim0 i⟩⟧ : π_ 0 X x₀) = ⟦γ⟧ := fun γ =>
      Quotient.sound' ⟨{
        toFun := fun q => H₁ (q.1, γ q.2)
        continuous_toFun := H₁.continuous.comp
          (continuous_fst.prodMk (γ.1.continuous.comp continuous_snd))
        map_zero_left := fun u => H₁.map_zero_left (γ u)
        map_one_left := fun u => H₁.map_one_left (γ u)
        prop' := fun _ _ ⟨i, _⟩ => Fin.elim0 i }⟩
    have hinj : Function.Injective (topPiMap 0 f hf) := fun a b hab => by
      refine Quotient.inductionOn₂' a b (fun γa γb h => ?_) hab
      rcases Quotient.exact' h with ⟨K⟩
      have hmid : (⟦⟨g.comp (f.comp γa.1), fun _ ⟨i, _⟩ => Fin.elim0 i⟩⟧ : π_ 0 X x₀) =
          ⟦⟨g.comp (f.comp γb.1), fun _ ⟨i, _⟩ => Fin.elim0 i⟩⟧ :=
        Quotient.sound' ⟨K.compContinuousMap g⟩
      exact (hret γa).symm.trans (hmid.trans (hret γb))
    have hsurj : Function.Surjective (topPiMap 0 f hf) := fun β => by
      refine Quotient.inductionOn' β fun γ => ?_
      refine ⟨⟦⟨ContinuousMap.const _ (g (γ Fin.elim0)), fun _ ⟨i, _⟩ => Fin.elim0 i⟩⟧,
        Quotient.sound' ⟨{
          toFun := fun q => H₂ (q.1, γ q.2)
          continuous_toFun := H₂.continuous.comp
            (continuous_fst.prodMk (γ.1.continuous.comp continuous_snd))
          map_zero_left := fun u => by
            rw [Subsingleton.elim u Fin.elim0]; exact H₂.map_zero_left _
          map_one_left := fun u => H₂.map_one_left (γ u)
          prop' := fun _ _ ⟨i, _⟩ => Fin.elim0 i }⟩⟩
    exact ⟨hinj, hsurj⟩
  | succ d =>
    have hm : 0 < d + 1 := Nat.succ_pos d
    have hinj_of : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
        {a₀ : A} {b₀ : B} (φ : C(A, B)) (ψ : C(B, A)) (hφ : φ a₀ = b₀)
        (H : (ψ.comp φ).Homotopy (.id A)),
        Function.Injective (topPiMap (d + 1) φ hφ) := by
      intro A B _ _ a₀ b₀ φ ψ hφ H a₁ a₂ hab
      have hφψ : (ψ.comp φ) a₀ = ψ b₀ := congrArg ψ hφ
      have h1 := (topPiMap_id (d + 1) rfl a₁).symm.trans
        ((topPiMap_homotopy_eq_transport hm H (x₀ := a₀) (y₀ := ψ b₀) (y₁ := a₀)
          hφψ rfl a₁).symm.trans
        (congrArg (pathTransportPi hm _ _ _)
          (topPiMap_comp (d + 1) φ ψ hφ (rfl : ψ b₀ = ψ b₀) a₁).symm))
      have h2 := (topPiMap_id (d + 1) rfl a₂).symm.trans
        ((topPiMap_homotopy_eq_transport hm H (x₀ := a₀) (y₀ := ψ b₀) (y₁ := a₀)
          hφψ rfl a₂).symm.trans
        (congrArg (pathTransportPi hm _ _ _)
          (topPiMap_comp (d + 1) φ ψ hφ (rfl : ψ b₀ = ψ b₀) a₂).symm))
      exact h1.trans ((congrArg
        (fun z => pathTransportPi hm _ _ _ (topPiMap (d + 1) ψ (rfl : ψ b₀ = ψ b₀) z))
        hab).trans h2.symm)
    have hsurj_of : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
        (b₀ : B) (φ : C(A, B)) (ψ : C(B, A))
        (H : (φ.comp ψ).Homotopy (.id B)),
        Function.Surjective (topPiMap (d + 1) φ (x₀ := ψ b₀) (y₀ := φ (ψ b₀)) rfl) := by
      intro A B _ _ b₀ φ ψ H β
      let hpB : C(unitInterval, B) :=
        ⟨fun t => H (t, b₀), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
      have hB0 : hpB 0 = φ (ψ b₀) := (H.map_zero_left b₀).trans rfl
      have hB1 : hpB 1 = b₀ := (H.map_one_left b₀).trans rfl
      let β' : π_ (d + 1) B b₀ := pathTransportPi hm hpB hB0 hB1 β
      refine ⟨topPiMap (d + 1) ψ (x₀ := b₀) (y₀ := ψ b₀) rfl β', ?_⟩
      have htr := (topPiMap_homotopy_eq_transport hm H
        (x₀ := b₀) (y₀ := φ (ψ b₀)) (y₁ := b₀) rfl rfl β').trans (topPiMap_id (d + 1) rfl β')
      rw [← topPiMap_comp (d + 1) ψ φ (rfl : ψ b₀ = ψ b₀)
        (rfl : φ (ψ b₀) = φ (ψ b₀))] at htr
      exact (pathTransportPi_bijective hm hpB hB0 hB1).1 htr
    refine ⟨hinj_of f g hf H₁, fun β => ?_⟩
    let hpath : C(unitInterval, X) :=
      ⟨fun t => H₁ (t, x₀), H₁.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hp0 : hpath 0 = g y₀ := (H₁.map_zero_left x₀).trans (congrArg g hf)
    have hp1 : hpath 1 = x₀ := H₁.map_one_left x₀
    let fp : C(unitInterval, Y) := f.comp hpath
    have hfp0 : fp 0 = f (g y₀) := congrArg f hp0
    have hfp1 : fp 1 = y₀ := (congrArg f hp1).trans hf
    obtain ⟨β₀, hβ₀⟩ := (pathTransportPi_bijective hm fp hfp0 hfp1).2 β
    obtain ⟨α₀, hα₀⟩ := hsurj_of y₀ f g H₂ β₀
    refine ⟨pathTransportPi hm hpath hp0 hp1 α₀, ?_⟩
    have hnat : topPiMap (d + 1) f hf (pathTransportPi hm hpath hp0 hp1 α₀) =
        pathTransportPi hm fp hfp0 hfp1
          (topPiMap (d + 1) f (x₀ := g y₀) (y₀ := f (g y₀)) rfl α₀) := by
      refine Quotient.inductionOn' α₀ fun γ =>
        let fγ : GenLoop (Fin (d + 1)) Y (f (g y₀)) :=
          ⟨f.comp γ.1, fun v hv => congrArg f (γ.2 v hv)⟩
        genLoop_homotopy_mk
          ⟨f.comp (pathTransportLoop hm hpath hp0 hp1 γ).1,
            fun u hu => (congrArg f ((pathTransportLoop hm hpath hp0 hp1 γ).2 u hu)).trans hf⟩
          (pathTransportLoop hm fp hfp0 hfp1 fγ)
          { toContinuousMap := (f.comp (pathTransportLoop hm hpath hp0 hp1 γ).1).comp
              ContinuousMap.snd
            map_zero_left := fun _ => rfl
            map_one_left := fun u => by
              change f ((pathTransportLoop hm hpath hp0 hp1 γ).1 u) =
                (pathTransportLoop hm fp hfp0 hfp1 fγ).1 u
              simp only [pathTransportLoop, paramCollar, fγ, ContinuousMap.coe_mk,
                ContinuousMap.comp_apply, ContinuousMap.const_apply, ContinuousMap.snd_apply]
              split_ifs <;> rfl
            prop' := fun _ _ _ => rfl }
    rw [hnat, hα₀, hβ₀]

/-! ### Vogt's lemma: upgrading a homotopy equivalence to an adjoint homotopy equivalence -/

/-- Path homotopy operations for `P`-parameterized families `P → (I → Y)`. -/
noncomputable def pConcat {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a b : C(P × unitInterval, Y)) (hab : ∀ x, a (x, 1) = b (x, 0)) :
    C(P × unitInterval, Y) :=
  ⟨fun q => if (q.2 : ℝ) ≤ 1 / 2 then a (q.1, clampI (2 * (q.2 : ℝ)))
            else b (q.1, clampI (2 * (q.2 : ℝ) - 1)),
   Continuous.if_le
     (a.continuous.comp (continuous_fst.prodMk (continuous_clampI.comp
       (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))
     (b.continuous.comp (continuous_fst.prodMk (continuous_clampI.comp
       ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))))
     (continuous_subtype_val.comp continuous_snd) continuous_const fun q hq => by
       rw [hq, show clampI (2 * (1 / 2 : ℝ)) = 1 from clampI_of_one_le (by norm_num),
         show clampI (2 * (1 / 2 : ℝ) - 1) = 0 from clampI_of_le_zero (by norm_num), hab q.1]⟩

@[simp] lemma pConcat_zero {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a b : C(P × unitInterval, Y)) (hab : ∀ x, a (x, 1) = b (x, 0)) (x : P) :
    pConcat a b hab (x, 0) = a (x, 0) := by
  have h : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
  change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = a (x, 0)
  rw [if_pos h, Set.Icc.coe_zero, mul_zero, clampI_of_le_zero le_rfl]

@[simp] lemma pConcat_one {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a b : C(P × unitInterval, Y)) (hab : ∀ x, a (x, 1) = b (x, 0)) (x : P) :
    pConcat a b hab (x, 1) = b (x, 1) := by
  have h : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
  change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = b (x, 1)
  rw [if_neg h, Set.Icc.coe_one, mul_one, clampI_of_one_le (by norm_num)]

noncomputable def pRev {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a : C(P × unitInterval, Y)) : C(P × unitInterval, Y) :=
  ⟨fun q => a (q.1, unitInterval.symm q.2),
   a.continuous.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩

@[simp] lemma pRev_zero {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a : C(P × unitInterval, Y)) (x : P) : pRev a (x, 0) = a (x, 1) := by simp [pRev]

@[simp] lemma pRev_one {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a : C(P × unitInterval, Y)) (x : P) : pRev a (x, 1) = a (x, 0) := by simp [pRev]

/-- Parameterized path homotopy rel `{0, 1}`. -/
def PHomotopic {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a b : C(P × unitInterval, Y)) : Prop :=
  ∃ W : C(unitInterval × (P × unitInterval), Y),
    (∀ x s, W (0, (x, s)) = a (x, s)) ∧
    (∀ x s, W (1, (x, s)) = b (x, s)) ∧
    (∀ t x, W (t, (x, 0)) = a (x, 0)) ∧
    (∀ t x, W (t, (x, 1)) = a (x, 1))

lemma PHomotopic.refl {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a : C(P × unitInterval, Y)) : PHomotopic a a :=
  ⟨a.comp ContinuousMap.snd, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

lemma PHomotopic.of_eq {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    {a b : C(P × unitInterval, Y)} (h : ∀ x s, a (x, s) = b (x, s)) : PHomotopic a b :=
  (show a = b from ContinuousMap.ext fun q => h q.1 q.2) ▸ PHomotopic.refl a

lemma PHomotopic.symm {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    {a b : C(P × unitInterval, Y)} (h : PHomotopic a b) : PHomotopic b a := by
  rcases h with ⟨W, h0, h1, hl, hr⟩
  exact ⟨W.comp ((⟨unitInterval.symm, unitInterval.continuous_symm⟩ :
      C(unitInterval, unitInterval)).prodMap (.id _)),
    fun x s => by simpa using h1 x s,
    fun x s => by simpa using h0 x s,
    fun t x => by dsimp; exact ((hl (unitInterval.symm t) x).trans (hl 1 x).symm).trans (h1 x 0),
    fun t x => by dsimp; exact ((hr (unitInterval.symm t) x).trans (hr 1 x).symm).trans (h1 x 1)⟩

lemma PHomotopic.trans {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    {a b c : C(P × unitInterval, Y)} (h1 : PHomotopic a b) (h2 : PHomotopic b c) :
    PHomotopic a c := by
  rcases h1 with ⟨W1, h10, h11, h1l, h1r⟩
  rcases h2 with ⟨W2, h20, h21, h2l, h2r⟩
  refine ⟨⟨fun q => if (q.1 : ℝ) ≤ 1 / 2 then W1 (clampI (2 * (q.1 : ℝ)), q.2)
                    else W2 (clampI (2 * (q.1 : ℝ) - 1), q.2),
    Continuous.if_le
      (W1.continuous.comp ((continuous_clampI.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd))
      (W2.continuous.comp ((continuous_clampI.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
          continuous_const)).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun q hq => by
        rw [hq, clampI_of_one_le (by norm_num), clampI_of_le_zero (by norm_num),
          h11 q.2.1 q.2.2, h20 q.2.1 q.2.2]⟩,
    fun x s => by
      change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = a (x, s)
      rw [if_pos (by norm_num), Set.Icc.coe_zero, mul_zero, clampI_of_le_zero le_rfl, h10],
    fun x s => by
      change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = c (x, s)
      rw [if_neg (by norm_num), Set.Icc.coe_one, mul_one, clampI_of_one_le (by norm_num), h21],
    fun t x => by
      dsimp; split_ifs <;> [exact h1l _ x; exact (h2l _ x).trans ((h11 x 0).symm.trans (h1l 1 x))],
    fun t x => by
      dsimp; split_ifs <;> [exact h1r _ x; exact (h2r _ x).trans ((h11 x 1).symm.trans (h1r 1 x))]⟩

lemma PHomotopic.congr {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    {a₁ a₂ b₁ b₂ : C(P × unitInterval, Y)} (hab₁ : ∀ x, a₁ (x, 1) = b₁ (x, 0))
    (hab₂ : ∀ x, a₂ (x, 1) = b₂ (x, 0))
    (ha : PHomotopic a₁ a₂) (hb : PHomotopic b₁ b₂) :
    PHomotopic (pConcat a₁ b₁ hab₁) (pConcat a₂ b₂ hab₂) := by
  rcases ha with ⟨Wa, ha0, ha1, hal, har⟩
  rcases hb with ⟨Wb, hb0, hb1, hbl, hbr⟩
  refine ⟨⟨fun q => if (q.2.2 : ℝ) ≤ 1 / 2 then Wa (q.1, (q.2.1, clampI (2 * (q.2.2 : ℝ))))
                    else Wb (q.1, (q.2.1, clampI (2 * (q.2.2 : ℝ) - 1))),
    Continuous.if_le
      (Wa.continuous.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_clampI.comp (continuous_const.mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))))
      (Wb.continuous.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_clampI.comp ((continuous_const.mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).sub
          continuous_const)))))
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) continuous_const
      fun q hq => by
        rw [hq, clampI_of_one_le (by norm_num), clampI_of_le_zero (by norm_num),
          har q.1 q.2.1, hab₁ q.2.1, hbl q.1 q.2.1]⟩,
    fun x s => by dsimp [pConcat]; split_ifs <;> [exact ha0 _ _; exact hb0 _ _],
    fun x s => by dsimp [pConcat]; split_ifs <;> [exact ha1 _ _; exact hb1 _ _],
    fun t x => by
      change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [if_pos (by norm_num), Set.Icc.coe_zero, mul_zero, clampI_of_le_zero le_rfl,
        hal t x, pConcat_zero],
    fun t x => by
      change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [if_neg (by norm_num), Set.Icc.coe_one, mul_one, clampI_of_one_le (by norm_num),
        hbr t x, pConcat_one]⟩

lemma PHomotopic.assoc {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a b c : C(P × unitInterval, Y)) (hab : ∀ x, a (x, 1) = b (x, 0))
    (hbc : ∀ x, b (x, 1) = c (x, 0)) :
    PHomotopic (pConcat (pConcat a b hab) c (fun x => (pConcat_one a b hab x).trans (hbc x)))
      (pConcat a (pConcat b c hbc) (fun x => (hab x).trans (pConcat_zero b c hbc x).symm)) := by
  let cut1 : unitInterval → ℝ := fun t => (1 + (t : ℝ)) / 4
  let cut2 : unitInterval → ℝ := fun t => (2 + (t : ℝ)) / 4
  have hc1 : Continuous (fun q : unitInterval × (P × unitInterval) => cut1 q.1) :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 4
  have hc2 : Continuous (fun q : unitInterval × (P × unitInterval) => cut2 q.1) :=
    (continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 4
  have hs : Continuous (fun q : unitInterval × (P × unitInterval) => (q.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hd1 : ∀ q : unitInterval × (P × unitInterval), cut1 q.1 ≠ 0 := fun q => by
    dsimp [cut1]; linarith [q.1.2.1]
  have hd3 : ∀ q : unitInterval × (P × unitInterval), 1 - cut2 q.1 ≠ 0 := fun q => by
    dsimp [cut2]; linarith [q.1.2.2]
  let partBC : C(unitInterval × (P × unitInterval), Y) :=
    ⟨fun q => if (q.2.2 : ℝ) ≤ cut2 q.1
              then b (q.2.1, clampI (4 * ((q.2.2 : ℝ) - cut1 q.1)))
              else c (q.2.1, clampI (((q.2.2 : ℝ) - cut2 q.1) / (1 - cut2 q.1))),
     Continuous.if_le
       (b.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
         (continuous_clampI.comp (continuous_const.mul (hs.sub hc1)))))
       (c.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
         (continuous_clampI.comp ((hs.sub hc2).div (continuous_const.sub hc2) hd3))))
       hs hc2 fun q hq => by
         rw [hq, show 4 * (cut2 q.1 - cut1 q.1) = 1 by dsimp [cut1, cut2]; ring,
           sub_self, zero_div, clampI_of_one_le le_rfl, clampI_of_le_zero le_rfl, hbc q.2.1]⟩
  refine ⟨⟨fun q => if (q.2.2 : ℝ) ≤ cut1 q.1
                    then a (q.2.1, clampI ((q.2.2 : ℝ) / cut1 q.1))
                    else partBC q,
    Continuous.if_le
      (a.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_clampI.comp (hs.div hc1 hd1))))
      partBC.continuous hs hc1 fun q hq => by
        have h12 : cut1 q.1 ≤ cut2 q.1 := by dsimp [cut1, cut2]; linarith
        simp only [partBC, ContinuousMap.coe_mk, hq, if_pos h12,
          div_self (hd1 q), sub_self, mul_zero,
          clampI_of_one_le le_rfl, clampI_of_le_zero le_rfl, hab q.2.1]⟩,
    fun x s => by
      dsimp [partBC, cut1, cut2, pConcat]
      by_cases h1 : (s : ℝ) ≤ 1 / 4
      · have h1' : (s : ℝ) ≤ (1 + 0) / 4 := by linarith
        have h2' : (s : ℝ) ≤ 1 / 2 := by linarith
        have hcl : (clampI (2 * (s : ℝ)) : ℝ) = 2 * (s : ℝ) :=
          clampI_of_mem (by linarith [s.2.1]) (by linarith)
        have h3' : (clampI (2 * (s : ℝ)) : ℝ) ≤ 1 / 2 := by rw [hcl]; linarith
        rw [if_pos h1', if_pos h2', if_pos h3']
        congr 2; apply Subtype.ext
        rw [hcl, clampI_of_mem (by linarith [s.2.1]) (by linarith),
          clampI_of_mem (by linarith [s.2.1]) (by linarith)]
        ring
      · have h1' : ¬ (s : ℝ) ≤ (1 + 0) / 4 := by linarith
        rw [if_neg h1']
        by_cases h2 : (s : ℝ) ≤ 1 / 2
        · have h2' : (s : ℝ) ≤ (2 + 0) / 4 := by linarith
          have hcl : (clampI (2 * (s : ℝ)) : ℝ) = 2 * (s : ℝ) :=
            clampI_of_mem (by linarith) (by linarith)
          have h3' : ¬ (clampI (2 * (s : ℝ)) : ℝ) ≤ 1 / 2 := by rw [hcl]; linarith
          rw [if_pos h2', if_pos h2, if_neg h3']
          congr 2; apply Subtype.ext
          rw [hcl, clampI_of_mem (by linarith) (by linarith),
            clampI_of_mem (by linarith) (by linarith)]
          ring
        · have h2' : ¬ (s : ℝ) ≤ (2 + 0) / 4 := by linarith
          rw [if_neg h2', if_neg h2]
          congr 3; ring,
    fun x s => by
      dsimp [partBC, cut1, cut2, pConcat]
      by_cases h1 : (s : ℝ) ≤ 1 / 2
      · have h1' : (s : ℝ) ≤ (1 + 1) / 4 := by linarith
        rw [if_pos h1', if_pos h1]; congr 3; ring
      · have h1' : ¬ (s : ℝ) ≤ (1 + 1) / 4 := by linarith
        rw [if_neg h1', if_neg h1]
        have hcl : (clampI (2 * (s : ℝ) - 1) : ℝ) = 2 * (s : ℝ) - 1 :=
          clampI_of_mem (by linarith) (by linarith [s.2.2])
        by_cases h2 : (s : ℝ) ≤ 3 / 4
        · have h2' : (s : ℝ) ≤ (2 + 1) / 4 := by linarith
          have h3' : (clampI (2 * (s : ℝ) - 1) : ℝ) ≤ 1 / 2 := by rw [hcl]; linarith
          rw [if_pos h2', if_pos h3']; congr 2; apply Subtype.ext; rw [hcl]; ring_nf
        · have h2' : ¬ (s : ℝ) ≤ (2 + 1) / 4 := by linarith
          have h3' : ¬ (clampI (2 * (s : ℝ) - 1) : ℝ) ≤ 1 / 2 := by rw [hcl]; linarith
          rw [if_neg h2', if_neg h3']; congr 2; apply Subtype.ext; rw [hcl]; ring_nf,
    fun t x => by
      have h : (0 : ℝ) ≤ cut1 t := by dsimp [cut1]; linarith [t.2.1]
      simp [h, zero_div, clampI_of_le_zero le_rfl],
    fun t x => by
      have h1 : ¬ (1 : ℝ) ≤ cut1 t := by dsimp [cut1]; linarith [t.2.2]
      have h2 : ¬ (1 : ℝ) ≤ cut2 t := by dsimp [cut2]; linarith [t.2.2]
      simp [partBC, h1, h2, div_self (hd3 (t, (x, 1))), clampI_of_one_le le_rfl]⟩

noncomputable def pConstLeft {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a : C(P × unitInterval, Y)) : C(P × unitInterval, Y) :=
  ⟨fun q => a (q.1, 0), a.continuous.comp (continuous_fst.prodMk continuous_const)⟩

noncomputable def pConstRight {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a : C(P × unitInterval, Y)) : C(P × unitInterval, Y) :=
  ⟨fun q => a (q.1, 1), a.continuous.comp (continuous_fst.prodMk continuous_const)⟩

lemma PHomotopic.constLeft_concat {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a : C(P × unitInterval, Y)) :
    PHomotopic (pConcat (pConstLeft a) a (fun _ => rfl)) a := by
  refine ⟨⟨fun q => a (q.2.1, clampI ((2 * (q.2.2 : ℝ) - (1 - (q.1 : ℝ))) / (1 + (q.1 : ℝ)))),
    a.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_clampI.comp (((continuous_const.mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).sub
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).div
        (continuous_const.add (continuous_subtype_val.comp continuous_fst))
        (fun q => by linarith [q.1.2.1]))))⟩,
    fun x s => by
      dsimp [pConcat, pConstLeft]
      split_ifs with h
      · rw [clampI_of_le_zero (by linarith)]
      · congr 3; ring,
    fun x s => by
      dsimp
      have hv : (2 * (s : ℝ) - (1 - 1)) / (1 + 1) = (s : ℝ) := by ring
      rw [hv]; congr 2; exact Subtype.ext (clampI_of_mem s.2.1 s.2.2),
    fun t x => by
      dsimp
      rw [clampI_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith [t.2.2])
        (by linarith [t.2.1]))]
      exact (pConcat_zero (pConstLeft a) a (fun _ => rfl) x).symm,
    fun t x => by
      dsimp
      have hden : 1 + (t : ℝ) ≠ 0 := by linarith [t.2.1]
      have hv : (2 * (1 : ℝ) - (1 - (t : ℝ))) / (1 + (t : ℝ)) = 1 := by
        field_simp; ring
      rw [hv, clampI_of_one_le le_rfl]
      exact (pConcat_one (pConstLeft a) a (fun _ => rfl) x).symm⟩

lemma PHomotopic.concat_constRight {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a : C(P × unitInterval, Y)) :
    PHomotopic (pConcat a (pConstRight a) (fun _ => rfl)) a := by
  refine ⟨⟨fun q => a (q.2.1, clampI (2 * (q.2.2 : ℝ) / (1 + (q.1 : ℝ)))),
    a.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_clampI.comp ((continuous_const.mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).div
        (continuous_const.add (continuous_subtype_val.comp continuous_fst))
        (fun q => by linarith [q.1.2.1]))))⟩,
    fun x s => by
      dsimp [pConcat, pConstRight]
      split_ifs with h
      · congr 3; ring
      · rw [clampI_of_one_le (by linarith)],
    fun x s => by
      dsimp
      have hv : 2 * (s : ℝ) / (1 + 1) = (s : ℝ) := by ring
      rw [hv]; congr 2; exact Subtype.ext (clampI_of_mem s.2.1 s.2.2),
    fun t x => by
      dsimp; rw [mul_zero, zero_div, clampI_of_le_zero le_rfl]
      exact (pConcat_zero a (pConstRight a) (fun _ => rfl) x).symm,
    fun t x => by
      dsimp
      have h1 : 1 ≤ 2 * (1 : ℝ) / (1 + (t : ℝ)) := by
        rw [one_le_div (by linarith [t.2.1])]; linarith [t.2.2]
      rw [clampI_of_one_le h1]
      exact (pConcat_one a (pConstRight a) (fun _ => rfl) x).symm⟩

lemma PHomotopic.rev_concat {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a : C(P × unitInterval, Y)) :
    PHomotopic (pConcat (pRev a) a (fun x => pRev_one a x)) (pConstRight a) := by
  refine ⟨⟨fun q => if (q.2.2 : ℝ) ≤ 1 / 2
                    then a (q.2.1, clampI (1 - (1 - (q.1 : ℝ)) * 2 * (q.2.2 : ℝ)))
                    else a (q.2.1, clampI (1 - (1 - (q.1 : ℝ)) * (2 - 2 * (q.2.2 : ℝ)))),
    Continuous.if_le
      (a.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_clampI.comp (continuous_const.sub (((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul continuous_const).mul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))))
      (a.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_clampI.comp (continuous_const.sub ((continuous_const.sub
          (continuous_subtype_val.comp continuous_fst)).mul (continuous_const.sub
          (continuous_const.mul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))))))
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) continuous_const
      fun q hq => by rw [hq]; congr 3; ring⟩,
    fun x s => by
      dsimp [pConcat, pRev]
      split_ifs with h
      · have hcl : (clampI (2 * (s : ℝ)) : ℝ) = 2 * (s : ℝ) :=
          clampI_of_mem (by linarith [s.2.1]) (by linarith)
        congr 2; apply Subtype.ext
        rw [unitInterval.coe_symm_eq, hcl,
          clampI_of_mem (by linarith) (by linarith [s.2.1])]; ring
      · congr 3; ring,
    fun x s => by
      dsimp [pConstRight]; split_ifs <;> simp [clampI_of_one_le le_rfl],
    fun t x => by
      change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [if_pos (by norm_num), Set.Icc.coe_zero, mul_zero, sub_zero, clampI_of_one_le le_rfl]
      exact ((pConcat_zero (pRev a) a _ x).trans (pRev_zero a x)).symm,
    fun t x => by
      change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [if_neg (by norm_num), Set.Icc.coe_one, mul_one, sub_self, mul_zero, sub_zero,
        clampI_of_one_le le_rfl]
      exact (pConcat_one (pRev a) a _ x).symm⟩

lemma PHomotopic.concat_rev {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (a : C(P × unitInterval, Y)) :
    PHomotopic (pConcat a (pRev a) (fun x => (pRev_zero a x).symm)) (pConstLeft a) := by
  have h := PHomotopic.rev_concat (pRev a)
  have hsym : PHomotopic a (pRev (pRev a)) :=
    PHomotopic.of_eq fun x s => by dsimp [pRev]; rw [unitInterval.symm_symm]
  exact (PHomotopic.congr (fun x => (pRev_zero a x).symm) (fun x => pRev_one (pRev a) x)
    hsym (PHomotopic.refl (pRev a))).trans
    (h.trans (PHomotopic.of_eq fun x _ => pRev_one a x))

/-- Square lemma: given `S : C(P × (I × I), Y)` with edges `top(s) = S(s, 0)`,
`bot(s) = S(s, 1)`, `left(t) = S(0, t)`, `right(t) = S(1, t)`, we have
`pConcat (pConcat (pRev left) top) right` homotopic to `bot` rel endpoints. -/
lemma PHomotopic.of_square {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y]
    (S : C(P × (unitInterval × unitInterval), Y)) :
    let top : C(P × unitInterval, Y) :=
      ⟨fun q => S (q.1, (q.2, 0)),
       S.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))⟩
    let bot : C(P × unitInterval, Y) :=
      ⟨fun q => S (q.1, (q.2, 1)),
       S.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))⟩
    let lft : C(P × unitInterval, Y) :=
      ⟨fun q => S (q.1, (0, q.2)),
       S.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
    let rgt : C(P × unitInterval, Y) :=
      ⟨fun q => S (q.1, (1, q.2)),
       S.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
    PHomotopic (pConcat (pConcat (pRev lft) top (fun x => pRev_one lft x)) rgt
      (fun x => pConcat_one _ _ _ x)) bot := by
  intro top bot lft rgt
  -- Deform the 3-segment path (0,1)->(0,t)->(1,t)->(1,1) as t goes 0 -> 1, then collapse consts!
  let pathT : C(unitInterval × (P × unitInterval), Y) :=
    ⟨fun q =>
      let t := (q.1 : ℝ)
      let s := (q.2.2 : ℝ)
      if s ≤ 1 / 4 then S (q.2.1, (0, clampI (1 - 4 * s * (1 - t))))
      else if s ≤ 1 / 2 then S (q.2.1, (clampI (4 * s - 1), q.1))
      else S (q.2.1, (1, clampI (t + (2 * s - 1) * (1 - t)))),
     by
       have ht : Continuous (fun q : unitInterval × (P × unitInterval) => (q.1 : ℝ)) :=
         continuous_subtype_val.comp continuous_fst
       have hs : Continuous (fun q : unitInterval × (P × unitInterval) => (q.2.2 : ℝ)) :=
         continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
       have hp : Continuous (fun q : unitInterval × (P × unitInterval) => q.2.1) :=
         continuous_fst.comp continuous_snd
       have h23 : Continuous (fun q : unitInterval × (P × unitInterval) =>
           if (q.2.2 : ℝ) ≤ 1 / 2 then S (q.2.1, (clampI (4 * (q.2.2 : ℝ) - 1), q.1))
           else S (q.2.1, (1, clampI ((q.1 : ℝ) + (2 * (q.2.2 : ℝ) - 1) * (1 - (q.1 : ℝ)))))) :=
         Continuous.if_le
           (S.continuous.comp (hp.prodMk ((continuous_clampI.comp
             ((continuous_const.mul hs).sub continuous_const)).prodMk continuous_fst)))
           (S.continuous.comp (hp.prodMk (continuous_const.prodMk (continuous_clampI.comp
             (ht.add (((continuous_const.mul hs).sub continuous_const).mul
               (continuous_const.sub ht)))))))
           hs continuous_const fun q hq => by
             rw [hq]
             have h1 : clampI (4 * (1 / 2 : ℝ) - 1) = 1 := clampI_of_one_le (by norm_num)
             have h2 : clampI ((q.1 : ℝ) + (2 * (1 / 2 : ℝ) - 1) * (1 - (q.1 : ℝ))) = q.1 := by
               apply Subtype.ext
               have : (q.1 : ℝ) + (2 * (1 / 2 : ℝ) - 1) * (1 - (q.1 : ℝ)) = (q.1 : ℝ) := by ring
               rw [this, clampI_of_mem q.1.2.1 q.1.2.2]
             rw [h1, h2]
       refine Continuous.if_le
         (S.continuous.comp (hp.prodMk (continuous_const.prodMk (continuous_clampI.comp
           (continuous_const.sub (((continuous_const.mul hs).mul
             (continuous_const.sub ht))))))))
         h23 hs continuous_const fun q hq => by
           rw [hq, if_pos (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)]
           have h1 : clampI (1 - 4 * (1 / 4 : ℝ) * (1 - (q.1 : ℝ))) = q.1 := by
             apply Subtype.ext
             have : 1 - 4 * (1 / 4 : ℝ) * (1 - (q.1 : ℝ)) = (q.1 : ℝ) := by ring
             rw [this, clampI_of_mem q.1.2.1 q.1.2.2]
           have h2 : clampI (4 * (1 / 4 : ℝ) - 1) = 0 := clampI_of_le_zero (by norm_num)
           rw [h1, h2]⟩
  let mid := pConcat (pConcat (pConstLeft bot) bot (fun _ => rfl)) (pConstRight bot)
    (fun x => pConcat_one _ _ _ x)
  have hA : PHomotopic (pConcat (pConcat (pRev lft) top (fun x => pRev_one lft x)) rgt
      (fun x => pConcat_one _ _ _ x)) mid :=
    ⟨pathT,
     fun x s => by
       dsimp [pathT, pConcat, pRev, lft, top, rgt]
       by_cases h1 : (s : ℝ) ≤ 1 / 4
       · have h2 : (s : ℝ) ≤ 1 / 2 := by linarith
         have hcl : (clampI (2 * (s : ℝ)) : ℝ) = 2 * (s : ℝ) :=
           clampI_of_mem (by linarith [s.2.1]) (by linarith)
         have h3 : (clampI (2 * (s : ℝ)) : ℝ) ≤ 1 / 2 := by rw [hcl]; linarith
         rw [if_pos h1, if_pos h2, if_pos h3]
         congr 3; apply Subtype.ext
         have hcl2 : (clampI (2 * (2 * (s : ℝ))) : ℝ) = 4 * (s : ℝ) := by
           rw [show 2 * (2 * (s : ℝ)) = 4 * (s : ℝ) by ring]
           exact clampI_of_mem (by linarith [s.2.1]) (by linarith)
         rw [unitInterval.coe_symm_eq, hcl, hcl2,
           clampI_of_mem (by linarith) (by linarith [s.2.1])]; ring
       · rw [if_neg h1]
         by_cases h2 : (s : ℝ) ≤ 1 / 2
         · have hcl : (clampI (2 * (s : ℝ)) : ℝ) = 2 * (s : ℝ) :=
             clampI_of_mem (by linarith) (by linarith)
           have h3 : ¬ (clampI (2 * (s : ℝ)) : ℝ) ≤ 1 / 2 := by rw [hcl]; linarith
           rw [if_pos h2, if_pos h2, if_neg h3]
           congr 3; apply Subtype.ext
           rw [hcl, clampI_of_mem (by linarith) (by linarith),
             clampI_of_mem (by linarith) (by linarith)]; ring
         · rw [if_neg h2, if_neg h2]; congr 4; ring,
     fun x s => by
       dsimp [pathT, mid, pConcat, pConstLeft, pConstRight, bot]
       by_cases h1 : (s : ℝ) ≤ 1 / 4
       · have h2 : (s : ℝ) ≤ 1 / 2 := by linarith
         have h3 : (clampI (2 * (s : ℝ)) : ℝ) ≤ 1 / 2 := by
           rw [clampI_of_mem (by linarith [s.2.1]) (by linarith)]; linarith
         rw [if_pos h1, if_pos h2, if_pos h3]; simp [clampI_of_one_le le_rfl]
       · rw [if_neg h1]
         by_cases h2 : (s : ℝ) ≤ 1 / 2
         · have hcl : (clampI (2 * (s : ℝ)) : ℝ) = 2 * (s : ℝ) :=
             clampI_of_mem (by linarith) (by linarith)
           have h3 : ¬ (clampI (2 * (s : ℝ)) : ℝ) ≤ 1 / 2 := by rw [hcl]; linarith
           rw [if_pos h2, if_pos h2, if_neg h3]
           congr 3; apply Subtype.ext
           rw [hcl, clampI_of_mem (by linarith) (by linarith),
             clampI_of_mem (by linarith) (by linarith)]; ring
         · rw [if_neg h2, if_neg h2]; simp [clampI_of_one_le le_rfl],
     fun t x => by
       change (if ((0 : unitInterval) : ℝ) ≤ 1 / 4 then _ else _) = _
       rw [Set.Icc.coe_zero, if_pos (by norm_num), mul_zero, zero_mul, sub_zero,
         clampI_of_one_le le_rfl]
       exact ((pConcat_zero _ rgt _ x).trans
         ((pConcat_zero (pRev lft) top _ x).trans (pRev_zero lft x))).symm,
     fun t x => by
       change (if ((1 : unitInterval) : ℝ) ≤ 1 / 4 then _ else _) = _
       rw [Set.Icc.coe_one, if_neg (by norm_num), if_neg (by norm_num),
         show (t : ℝ) + (2 * 1 - 1) * (1 - (t : ℝ)) = 1 by ring,
         clampI_of_one_le le_rfl]
       exact (pConcat_one _ rgt _ x).symm⟩
  exact hA.trans ((PHomotopic.congr _ _
    (PHomotopic.constLeft_concat bot) (PHomotopic.refl _)).trans
    (PHomotopic.concat_constRight bot))

/-- Vogt's lemma: every homotopy equivalence upgrades to an adjoint homotopy equivalence
`(g, H : g ∘ f ≃ id, K : f ∘ g ≃ id)` with `f(H(x, ·))` homotopic rel `{0, 1}` to `K(f x, ·)`. -/
lemma adjoint_homotopy_equiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : IsTopHomotopyEquiv f) :
    ∃ (g : C(Y, X)) (H : C(X × unitInterval, X)) (K : C(Y × unitInterval, Y)),
      (∀ x, H (x, 0) = g (f x)) ∧ (∀ x, H (x, 1) = x) ∧
      (∀ y, K (y, 0) = f (g y)) ∧ (∀ y, K (y, 1) = y) ∧
      PHomotopic (f.comp H) (K.comp (f.prodMap (.id _))) := by
  rcases hf with ⟨g, ⟨H₀⟩, ⟨K₀⟩⟩
  let H : C(X × unitInterval, X) :=
    ⟨fun q => H₀ (q.2, q.1), H₀.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let K : C(Y × unitInterval, Y) :=
    ⟨fun q => K₀ (q.2, q.1), K₀.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  let H1 : C(X × unitInterval, X) := pRev (H.comp ((g.comp f).prodMap (.id _)))
  let H2 : C(X × unitInterval, X) := g.comp (K.comp (f.prodMap (.id _)))
  have h12 : ∀ x, H1 (x, 1) = H2 (x, 0) := fun x => by simp [H1, H2, pRev, H, K]
  have h23 : ∀ x, H2 (x, 1) = H (x, 0) := fun x => by simp [H2, H, K]
  let H' : C(X × unitInterval, X) :=
    pConcat (pConcat H1 H2 h12) H (fun x => (pConcat_one H1 H2 h12 x).trans (h23 x))
  refine ⟨g, H', K,
    fun x => by simp [H', H1, H],
    fun x => by simp [H', H],
    fun y => K₀.map_zero_left y,
    fun y => K₀.map_one_left y, ?_⟩
  let α : C(X × unitInterval, Y) := f.comp H
  let β : C(X × unitInterval, Y) := K.comp (f.prodMap (.id _))
  let γ : C(X × unitInterval, Y) := f.comp (H.comp ((g.comp f).prodMap (.id _)))
  let δ : C(X × unitInterval, Y) := K.comp ((f.comp (g.comp f)).prodMap (.id _))
  let S1 : C(X × (unitInterval × unitInterval), Y) :=
    ⟨fun q => K (β (q.1, q.2.1), q.2.2),
     K.continuous.comp ((β.continuous.comp
       (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
       (continuous_snd.comp continuous_snd))⟩
  have sq1 := PHomotopic.of_square S1; clear sq1
  let S2 : C(X × (unitInterval × unitInterval), Y) :=
    ⟨fun q => K (α (q.1, q.2.1), q.2.2),
     K.continuous.comp ((α.continuous.comp
       (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
       (continuous_snd.comp continuous_snd))⟩
  let S3 : C(X × (unitInterval × unitInterval), Y) :=
    ⟨fun q => f (H (H (q.1, q.2.1), q.2.2)),
     f.continuous.comp (H.continuous.comp ((H.continuous.comp
       (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
       (continuous_snd.comp continuous_snd)))⟩
  have ofSq_eq : ∀ (S : C(X × (unitInterval × unitInterval), Y))
      (l u r b : C(X × unitInterval, Y))
      (hlu : ∀ x, (pRev l) (x, 1) = u (x, 0)) (hur : ∀ x, u (x, 1) = r (x, 0))
      (hl : ∀ x s, l (x, s) = S (x, (0, s))) (hu : ∀ x s, u (x, s) = S (x, (s, 0)))
      (hr : ∀ x s, r (x, s) = S (x, (1, s))) (hb : ∀ x s, b (x, s) = S (x, (s, 1))),
      PHomotopic (pConcat (pConcat (pRev l) u hlu) r
        (fun x => (pConcat_one _ _ _ x).trans (hur x))) b := by
    intro S l u r b hlu hur hl hu hr hb
    exact ((PHomotopic.congr _ _
      (PHomotopic.congr _ _ (PHomotopic.of_eq fun x s => hl x (unitInterval.symm s))
        (PHomotopic.of_eq hu)) (PHomotopic.of_eq hr)).trans
      (PHomotopic.of_square S)).trans (PHomotopic.of_eq fun x s => (hb x s).symm)
  have solve_mid : ∀ (l u r b : C(X × unitInterval, Y))
      (hlu : ∀ x, (pRev l) (x, 1) = u (x, 0))
      (hur : ∀ x, u (x, 1) = r (x, 0))
      (hlb : ∀ x, l (x, 1) = b (x, 0))
      (hbr : ∀ x, b (x, 1) = (pRev r) (x, 0)),
      PHomotopic (pConcat (pConcat (pRev l) u hlu) r
        (fun x => (pConcat_one _ _ _ x).trans (hur x))) b →
      PHomotopic u (pConcat (pConcat l b hlb) (pRev r)
        (fun x => (pConcat_one _ _ _ x).trans (hbr x))) := by
    intro l u r b hlu hur hlb hbr hsq
    let inner := pConcat (pRev l) u hlu
    have hinner_r : ∀ x, inner (x, 1) = r (x, 0) :=
      fun x => (pConcat_one _ _ _ x).trans (hur x)
    let big := pConcat inner r hinner_r
    have hl_big : ∀ x, l (x, 1) = big (x, 0) := fun x => by simp [big, inner, hlb]
    have hstep1 : PHomotopic
        (pConcat (pConcat l big hl_big) (pRev r) (fun x => by simp [big]))
        (pConcat (pConcat l b hlb) (pRev r)
          (fun x => (pConcat_one _ _ _ x).trans (hbr x))) :=
      PHomotopic.congr _ _ (PHomotopic.congr _ _ (.refl l) hsq) (.refl (pRev r))
    have hlhs : PHomotopic
        (pConcat (pConcat l big hl_big) (pRev r) (fun x => by simp [big])) u := by
      refine (PHomotopic.assoc l big (pRev r) hl_big (fun x => by simp [big])).trans ?_
      refine (PHomotopic.congr _ (fun x => by simp [inner]) (.refl l)
        ((PHomotopic.assoc inner r (pRev r) hinner_r (fun x => by simp)).trans
          ((PHomotopic.congr (fun x => (hinner_r x).trans (pConcat_zero _ _ _ x).symm)
              (fun _ => rfl) (.refl inner)
            ((PHomotopic.concat_rev r).trans
              (PHomotopic.of_eq (b := pConstRight inner) fun x _ => (hinner_r x).symm))).trans
            (PHomotopic.concat_constRight inner)))).trans ?_
      exact (PHomotopic.assoc l (pRev l) u (fun x => by simp) hlu).symm.trans
        ((PHomotopic.congr (fun x => (pConcat_one _ _ _ x).trans (hlu x)) (fun _ => rfl)
          ((PHomotopic.concat_rev l).trans
            (PHomotopic.of_eq (b := pConstLeft u) fun x _ => (pRev_one l x).symm.trans (hlu x)))
          (.refl u)).trans (PHomotopic.constLeft_concat u))
    exact hlhs.symm.trans hstep1
  have hfgβ : PHomotopic (f.comp H2) δ := by
    have h1 := solve_mid δ (f.comp H2) β β
      (fun x => by simp [δ, H2, K])
      (fun x => by simp [H2, β, K])
      (fun x => by simp [δ, β, K])
      (fun x => by simp [β, K])
      (ofSq_eq S1 δ (f.comp H2) β β (fun x => by simp [δ, H2, K]) (fun x => by simp [H2, β, K])
        (fun x s => by simp [S1, δ, β, K]) (fun x s => by simp [S1, H2, β, K])
        (fun x s => by simp [S1, β, K]) (fun x s => by simp [S1, β, K]))
    exact h1.trans ((PHomotopic.assoc δ β (pRev β) (fun x => by simp [δ, β, K])
      (fun x => by simp)).trans
      ((PHomotopic.congr _ _ (.refl δ)
        ((PHomotopic.concat_rev β).trans
          (PHomotopic.of_eq (b := pConstRight δ) fun x _ =>
            by simp [pConstLeft, pConstRight, δ, β, K]))).trans
        (PHomotopic.concat_constRight δ)))
  let fgα : C(X × unitInterval, Y) := (f.comp g).comp α
  have hfgα_β : ∀ x, fgα (x, 1) = β (x, 0) := fun x => by simp [fgα, α, β, H, K]
  have hδ_fgα : ∀ x, (pRev δ) (x, 1) = fgα (x, 0) := fun x => by simp [δ, fgα, α, H, K]
  have hδ : PHomotopic δ
      (pConcat (pConcat fgα β hfgα_β) (pRev α) (fun x => by simp [α, β, H, K])) := by
    have h2 : PHomotopic (pConcat (pConcat (pRev δ) fgα hδ_fgα) β
        (fun x => (pConcat_one _ _ _ x).trans (hfgα_β x))) α :=
      ofSq_eq S2 δ fgα β α hδ_fgα hfgα_β
        (fun x s => by simp [S2, δ, α, H, K]) (fun x s => by simp [S2, fgα, α, H, K])
        (fun x s => by simp [S2, α, β, H, K]) (fun x s => by simp [S2, α, H, K])
    have h2' : PHomotopic (pConcat (pRev δ) (pConcat fgα β hfgα_β)
        (fun x => by simp [hδ_fgα])) α :=
      (PHomotopic.assoc (pRev δ) fgα β hδ_fgα hfgα_β).symm.trans h2
    have hδα : ∀ x, δ (x, 1) = α (x, 0) := fun x => by simp [δ, α, H, K]
    have h3 : PHomotopic (pConcat δ α hδα) (pConcat fgα β hfgα_β) :=
      (PHomotopic.congr _ _ (.refl δ) h2'.symm).trans
        ((PHomotopic.assoc δ (pRev δ) (pConcat fgα β hfgα_β)
          (fun x => by simp) (fun x => by simp [hδ_fgα])).symm.trans
          ((PHomotopic.congr _ _
            ((PHomotopic.concat_rev δ).trans
              (PHomotopic.of_eq (b := pConstLeft (pConcat fgα β hfgα_β)) fun x _ =>
                ((pRev_one δ x).symm.trans (hδ_fgα x)).trans (pConcat_zero fgα β hfgα_β x).symm))
            (.refl _)).trans (PHomotopic.constLeft_concat _)))
    have h4 := PHomotopic.congr
      (fun x => by simp [α, H]) (fun x => by simp [α, β, H, K])
      h3 (PHomotopic.refl (pRev α))
    exact ((PHomotopic.congr _ _ (.refl δ)
      ((PHomotopic.concat_rev α).trans
        (PHomotopic.of_eq (b := pConstRight δ) fun x _ => (hδα x).symm))).trans
      (PHomotopic.concat_constRight δ)).symm.trans
      ((PHomotopic.assoc δ α (pRev α) hδα (fun x => by simp)).symm.trans h4)
  have hγ_fgα : ∀ x, (pRev γ) (x, 1) = fgα (x, 0) := fun x => by simp [γ, fgα, α, H]
  have hfgα_α : ∀ x, fgα (x, 1) = α (x, 0) := fun x => by simp [fgα, α, H]
  have hsq3 : PHomotopic (pConcat (pConcat (pRev γ) fgα hγ_fgα) α
      (fun x => (pConcat_one _ _ _ x).trans (hfgα_α x))) α :=
    ofSq_eq S3 γ fgα α α hγ_fgα hfgα_α
      (fun x s => by simp [S3, γ, H]) (fun x s => by simp [S3, fgα, α, H])
      (fun x s => by simp [S3, α, H]) (fun x s => by simp [S3, α, H])
  have hfH' : PHomotopic (f.comp H')
      (pConcat (pConcat (pRev γ) (f.comp H2)
        (fun x => by simp [γ, H2, H, K])) α
        (fun x => by simp [H2, α, H, K])) :=
    PHomotopic.of_eq fun x s => by
      change f (H' (x, s)) = _
      simp only [H', pConcat, pRev, H1, γ, α, ContinuousMap.coe_mk,
        ContinuousMap.comp_apply]
      split_ifs with c1 c2 <;> rfl
  let uβ := pConcat fgα β hfgα_β
  have huβ_α : ∀ x, uβ (x, 1) = (pRev α) (x, 0) := fun x => by simp [uβ, α, β, H, K]
  let w := pConcat uβ (pRev α) huβ_α
  refine hfH'.trans ?_
  refine (PHomotopic.congr _ (fun x => by simp)
    (PHomotopic.congr _ (fun x => by simp [hγ_fgα]) (.refl (pRev γ)) (hfgβ.trans hδ))
    (.refl α)).trans ?_
  refine (PHomotopic.assoc (pRev γ) w α
    (fun x => by simp [w, uβ, hγ_fgα]) (fun x => by simp [w])).trans ?_
  refine (PHomotopic.congr _ (fun x => by simp [uβ, hγ_fgα]) (.refl (pRev γ))
    ((PHomotopic.assoc uβ (pRev α) α huβ_α (fun x => by simp)).trans
      ((PHomotopic.congr _ (fun _ => rfl) (.refl uβ)
        ((PHomotopic.rev_concat α).trans
          (PHomotopic.of_eq (b := pConstRight uβ) fun x _ =>
            (pRev_zero α x).symm.trans (huβ_α x).symm))).trans
        (PHomotopic.concat_constRight uβ)))).trans ?_
  refine (PHomotopic.assoc (pRev γ) fgα β hγ_fgα hfgα_β).symm.trans ?_
  have hcancel : PHomotopic (pConcat (pRev γ) fgα hγ_fgα) (pConstLeft β) := by
    let pγ := pConcat (pRev γ) fgα hγ_fgα
    have h := PHomotopic.congr
      (fun x => by simp) (fun x => by simp) hsq3 (.refl (pRev α))
    exact ((PHomotopic.congr _ _ (.refl pγ)
      ((PHomotopic.concat_rev α).trans
        (PHomotopic.of_eq (b := pConstRight pγ) fun x _ =>
          by simp [pConstLeft, pConstRight, pγ, hfgα_α]))).trans
      (PHomotopic.concat_constRight pγ)).symm.trans
      ((PHomotopic.assoc pγ α (pRev α) (fun x => by simp [pγ, hfgα_α])
        (fun x => by simp)).symm.trans
        (h.trans ((PHomotopic.concat_rev α).trans
          (PHomotopic.of_eq (b := pConstLeft β) fun x _ =>
            by simp [pConstLeft, α, β, H, K]))))
  exact (PHomotopic.congr _ _ hcancel (.refl β)).trans (PHomotopic.constLeft_concat β)

/-! ### Double mapping cylinder & Gluing Lemma for homotopy equivalences -/

abbrev DMCSum (X₀ X₁ X₂ : Type) : Type := X₁ ⊕ (X₀ × unitInterval) ⊕ X₂

def DMCRel {X₀ X₁ X₂ : Type} (g : X₀ → X₁) (i : X₀ → X₂)
    (a b : DMCSum X₀ X₁ X₂) : Prop :=
  (∃ x : X₀, a = .inr (.inl (x, 0)) ∧ b = .inl (g x)) ∨
  (∃ x : X₀, a = .inr (.inl (x, 1)) ∧ b = .inr (.inr (i x)))

def DMC {X₀ X₁ X₂ : Type} [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace X₂]
    (g : C(X₀, X₁)) (i : C(X₀, X₂)) : Type :=
  Quot (DMCRel g i)

instance instTopDMC {X₀ X₁ X₂ : Type} [TopologicalSpace X₀] [TopologicalSpace X₁]
    [TopologicalSpace X₂] (g : C(X₀, X₁)) (i : C(X₀, X₂)) : TopologicalSpace (DMC g i) :=
  inferInstanceAs (TopologicalSpace (Quot (DMCRel g i)))

def dmcIn1 {X₀ X₁ X₂ : Type} [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace X₂]
    {g : C(X₀, X₁)} {i : C(X₀, X₂)} : C(X₁, DMC g i) :=
  ⟨fun x => Quot.mk _ (.inl x), continuous_quot_mk.comp continuous_inl⟩

def dmcMid {X₀ X₁ X₂ : Type} [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace X₂]
    {g : C(X₀, X₁)} {i : C(X₀, X₂)} : C(X₀ × unitInterval, DMC g i) :=
  ⟨fun p => Quot.mk _ (.inr (.inl p)),
   continuous_quot_mk.comp (continuous_inr.comp continuous_inl)⟩

def dmcIn2 {X₀ X₁ X₂ : Type} [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace X₂]
    {g : C(X₀, X₁)} {i : C(X₀, X₂)} : C(X₂, DMC g i) :=
  ⟨fun x => Quot.mk _ (.inr (.inr x)),
   continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩

lemma dmcMid_zero {X₀ X₁ X₂ : Type} [TopologicalSpace X₀] [TopologicalSpace X₁]
    [TopologicalSpace X₂] {g : C(X₀, X₁)} {i : C(X₀, X₂)} (x : X₀) :
    (dmcMid (g := g) (i := i)) (x, 0) = dmcIn1 (g x) :=
  Quot.sound (Or.inl ⟨x, rfl, rfl⟩)

lemma dmcMid_one {X₀ X₁ X₂ : Type} [TopologicalSpace X₀] [TopologicalSpace X₁]
    [TopologicalSpace X₂] {g : C(X₀, X₁)} {i : C(X₀, X₂)} (x : X₀) :
    (dmcMid (g := g) (i := i)) (x, 1) = dmcIn2 (i x) :=
  Quot.sound (Or.inr ⟨x, rfl, rfl⟩)

def dmcDesc {X₀ X₁ X₂ Z : Type} [TopologicalSpace X₀] [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Z] {g : C(X₀, X₁)} {i : C(X₀, X₂)}
    (c₁ : C(X₁, Z)) (cm : C(X₀ × unitInterval, Z)) (c₂ : C(X₂, Z))
    (h0 : ∀ x, cm (x, 0) = c₁ (g x)) (h1 : ∀ x, cm (x, 1) = c₂ (i x)) : C(DMC g i, Z) :=
  ⟨Quot.lift (Sum.elim c₁ (Sum.elim cm c₂))
     (fun _ _ r => by rcases r with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;> [exact h0 x; exact h1 x]),
   continuous_quot_lift _ (c₁.continuous.sumElim (cm.continuous.sumElim c₂.continuous))⟩

def dmcHomotopy {X₀ X₁ X₂ Z : Type} [TopologicalSpace X₀] [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Z] {g : C(X₀, X₁)} {i : C(X₀, X₂)}
    {f₀ f₁ : C(DMC g i, Z)}
    (H₁ : C(X₁ × unitInterval, Z)) (Hm : C((X₀ × unitInterval) × unitInterval, Z))
    (H₂ : C(X₂ × unitInterval, Z))
    (h0 : ∀ t x, Hm ((x, 0), t) = H₁ (g x, t))
    (h1 : ∀ t x, Hm ((x, 1), t) = H₂ (i x, t))
    (ht0 : (∀ x, H₁ (x, 0) = f₀ (dmcIn1 x)) ∧ (∀ p, Hm (p, 0) = f₀ (dmcMid p)) ∧
           (∀ x, H₂ (x, 0) = f₀ (dmcIn2 x)))
    (ht1 : (∀ x, H₁ (x, 1) = f₁ (dmcIn1 x)) ∧ (∀ p, Hm (p, 1) = f₁ (dmcMid p)) ∧
           (∀ x, H₂ (x, 1) = f₁ (dmcIn2 x))) :
    f₀.Homotopy f₁ := by
  let cur : C(DMC g i, C(unitInterval, Z)) :=
    dmcDesc H₁.curry Hm.curry H₂.curry
      (fun x => ContinuousMap.ext fun t => h0 t x)
      (fun x => ContinuousMap.ext fun t => h1 t x)
  exact
    { toFun := fun q => cur q.2 q.1
      continuous_toFun := continuous_eval.comp ((cur.continuous.comp continuous_snd).prodMk
        continuous_fst)
      map_zero_left := fun z => by
        refine @Quot.ind _ _ (fun w => cur w 0 = f₀ w) (fun w => ?_) z
        rcases w with x | p | x
        · exact ht0.1 x
        · exact ht0.2.1 p
        · exact ht0.2.2 x
      map_one_left := fun z => by
        refine @Quot.ind _ _ (fun w => cur w 1 = f₁ w) (fun w => ?_) z
        rcases w with x | p | x
        · exact ht1.1 x
        · exact ht1.2.1 p
        · exact ht1.2.2 x }

noncomputable def swapConcat {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z]
    (U V : C((A × unitInterval) × unitInterval, Z))
    (huv : ∀ a t, U ((a, 1), t) = V ((a, 0), t)) :
    C((A × unitInterval) × unitInterval, Z) :=
  ⟨fun q => if (q.1.2 : ℝ) ≤ 1 / 2 then U ((q.1.1, clampI (2 * (q.1.2 : ℝ))), q.2)
            else V ((q.1.1, clampI (2 * (q.1.2 : ℝ) - 1)), q.2),
   Continuous.if_le
     (U.continuous.comp (((continuous_fst.comp continuous_fst).prodMk
       (continuous_clampI.comp (continuous_const.mul (continuous_subtype_val.comp
         (continuous_snd.comp continuous_fst))))).prodMk continuous_snd))
     (V.continuous.comp (((continuous_fst.comp continuous_fst).prodMk
       (continuous_clampI.comp ((continuous_const.mul (continuous_subtype_val.comp
         (continuous_snd.comp continuous_fst))).sub continuous_const))).prodMk continuous_snd))
     (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)) continuous_const
     fun q hq => by
       rw [hq, clampI_of_one_le (by norm_num), clampI_of_le_zero (by norm_num), huv q.1.1 q.2]⟩

@[simp] lemma swapConcat_zero {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z]
    (U V : C((A × unitInterval) × unitInterval, Z))
    (huv : ∀ a t, U ((a, 1), t) = V ((a, 0), t)) (a : A) (t : unitInterval) :
    swapConcat U V huv ((a, 0), t) = U ((a, 0), t) := by
  change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = U ((a, 0), t)
  rw [if_pos (by norm_num), Set.Icc.coe_zero, mul_zero, clampI_of_le_zero le_rfl]

@[simp] lemma swapConcat_one {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z]
    (U V : C((A × unitInterval) × unitInterval, Z))
    (huv : ∀ a t, U ((a, 1), t) = V ((a, 0), t)) (a : A) (t : unitInterval) :
    swapConcat U V huv ((a, 1), t) = V ((a, 1), t) := by
  change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = V ((a, 1), t)
  rw [if_neg (by norm_num), Set.Icc.coe_one, mul_one, clampI_of_one_le (by norm_num)]

/-- Common 5-segment retraction of `DMC g i` from homotopies `E_r : e_r ≃ id` (`r = 0, 1, 2`). -/
lemma dmcFiveSeg_homotopic_id {A₀ A₁ A₂ : Type}
    [TopologicalSpace A₀] [TopologicalSpace A₁] [TopologicalSpace A₂]
    {g : C(A₀, A₁)} {i : C(A₀, A₂)}
    {e₀ : C(A₀, A₀)} {e₁ : C(A₁, A₁)} {e₂ : C(A₂, A₂)}
    (E₀ : C(A₀ × unitInterval, A₀)) (E₁ : C(A₁ × unitInterval, A₁))
    (E₂ : C(A₂ × unitInterval, A₂))
    (hE00 : ∀ a, E₀ (a, 0) = e₀ a) (hE01 : ∀ a, E₀ (a, 1) = a)
    (hE10 : ∀ a, E₁ (a, 0) = e₁ a) (hE11 : ∀ a, E₁ (a, 1) = a)
    (hE20 : ∀ a, E₂ (a, 0) = e₂ a) (hE21 : ∀ a, E₂ (a, 1) = a) :
    let s1 : C(A₀ × unitInterval, DMC g i) :=
      ⟨fun q => dmcIn1 (e₁ (g (E₀ (q.1, unitInterval.symm q.2)))),
       dmcIn1.continuous.comp (e₁.continuous.comp (g.continuous.comp
         (E₀.continuous.comp (continuous_fst.prodMk
           (unitInterval.continuous_symm.comp continuous_snd)))))⟩
    let s2 : C(A₀ × unitInterval, DMC g i) :=
      ⟨fun q => dmcIn1 (E₁ (g (e₀ q.1), q.2)),
       dmcIn1.continuous.comp (E₁.continuous.comp
         ((g.continuous.comp (e₀.continuous.comp continuous_fst)).prodMk continuous_snd))⟩
    let s3 : C(A₀ × unitInterval, DMC g i) :=
      ⟨fun q => dmcMid (e₀ q.1, q.2),
       dmcMid.continuous.comp ((e₀.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    let s4 : C(A₀ × unitInterval, DMC g i) :=
      ⟨fun q => dmcIn2 (E₂ (i (e₀ q.1), unitInterval.symm q.2)),
       dmcIn2.continuous.comp (E₂.continuous.comp
         ((i.continuous.comp (e₀.continuous.comp continuous_fst)).prodMk
           (unitInterval.continuous_symm.comp continuous_snd)))⟩
    let s5 : C(A₀ × unitInterval, DMC g i) :=
      ⟨fun q => dmcIn2 (e₂ (i (E₀ q))),
       dmcIn2.continuous.comp (e₂.continuous.comp (i.continuous.comp E₀.continuous))⟩
    let mid := pConcat (pConcat (pConcat (pConcat s1 s2
      (fun a => by simp [s1, s2, hE00, hE10])) s3
      (fun a => by simp [s2, s3, hE11, dmcMid_zero])) s4
      (fun a => by simp [s3, s4, hE21, dmcMid_one])) s5
      (fun a => by simp [s4, s5, hE00, hE20])
    Nonempty ((dmcDesc (g := g) (i := i) (dmcIn1.comp e₁) mid (dmcIn2.comp e₂)
      (fun a => by simp [mid, s1, hE01])
      (fun a => by simp [mid, s5, hE01])).Homotopy (.id (DMC g i))) := by
  intro s1 s2 s3 s4 s5 mid
  let f1 := dmcDesc (g := g) (i := i) (dmcIn1.comp e₁) mid (dmcIn2.comp e₂)
    (fun a => by simp [mid, s1, hE01])
    (fun a => by simp [mid, s5, hE01])
  have hcl0 : ∀ u : unitInterval, clampI (max 0 (u : ℝ)) = u := fun u =>
    Subtype.ext ((congrArg (fun v => (clampI v : ℝ)) (max_eq_right u.2.1)).trans
      (clampI_of_mem u.2.1 u.2.2))
  let S1B : C((A₀ × unitInterval) × unitInterval, DMC g i) :=
    ⟨fun q => dmcIn1 (E₁ (g (E₀ (q.1.1, unitInterval.symm q.1.2)), q.2)),
     dmcIn1.continuous.comp (E₁.continuous.comp ((g.continuous.comp (E₀.continuous.comp
       ((continuous_fst.comp continuous_fst).prodMk (unitInterval.continuous_symm.comp
         (continuous_snd.comp continuous_fst))))).prodMk continuous_snd))⟩
  let S2B : C((A₀ × unitInterval) × unitInterval, DMC g i) :=
    ⟨fun q => dmcIn1 (E₁ (g (e₀ q.1.1), clampI (max (q.2 : ℝ) (q.1.2 : ℝ)))),
     dmcIn1.continuous.comp (E₁.continuous.comp ((g.continuous.comp (e₀.continuous.comp
       (continuous_fst.comp continuous_fst))).prodMk (continuous_clampI.comp
       ((continuous_subtype_val.comp continuous_snd).max
         (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))))⟩
  let S3B : C((A₀ × unitInterval) × unitInterval, DMC g i) := s3.comp ContinuousMap.fst
  let S4B : C((A₀ × unitInterval) × unitInterval, DMC g i) :=
    ⟨fun q => dmcIn2 (E₂ (i (e₀ q.1.1), clampI (max (q.2 : ℝ) (unitInterval.symm q.1.2 : ℝ)))),
     dmcIn2.continuous.comp (E₂.continuous.comp ((i.continuous.comp (e₀.continuous.comp
       (continuous_fst.comp continuous_fst))).prodMk (continuous_clampI.comp
       ((continuous_subtype_val.comp continuous_snd).max
         (continuous_subtype_val.comp (unitInterval.continuous_symm.comp
           (continuous_snd.comp continuous_fst)))))))⟩
  let S5B : C((A₀ × unitInterval) × unitInterval, DMC g i) :=
    ⟨fun q => dmcIn2 (E₂ (i (E₀ q.1), q.2)),
     dmcIn2.continuous.comp (E₂.continuous.comp
       ((i.continuous.comp (E₀.continuous.comp continuous_fst)).prodMk continuous_snd))⟩
  have hcl_max0' : ∀ u : unitInterval, clampI (max 0 (1 - (u : ℝ))) = unitInterval.symm u :=
    fun u => hcl0 (unitInterval.symm u)
  have hcl_self : ∀ t : unitInterval, clampI (t : ℝ) = t :=
    fun t => Subtype.ext (clampI_of_mem t.2.1 t.2.2)
  have hcl_max1 : ∀ r : ℝ, clampI (max 1 r) = 1 :=
    fun r => clampI_of_one_le (le_max_left 1 r)
  let SB := swapConcat (swapConcat (swapConcat (swapConcat S1B S2B fun a t => by
      simp [S1B, S2B, max_eq_left t.2.1, hE00, hcl_self])
    S3B fun a t => by
      simp [S2B, S3B, s3, max_eq_right t.2.2, clampI_of_one_le le_rfl, hE11, dmcMid_zero])
    S4B fun a t => by
      simp [S3B, S4B, s3, max_eq_right t.2.2, clampI_of_one_le le_rfl, hE21, dmcMid_one])
    S5B fun a t => by
      simp [S4B, S5B, max_eq_left t.2.1, hE00, hcl_self]
  let f2 : C(DMC g i, DMC g i) :=
    dmcDesc (g := g) (i := i) dmcIn1
      ⟨fun p => SB (p, 1), SB.continuous.comp (continuous_id.prodMk continuous_const)⟩
      dmcIn2
      (fun a => by simp [SB, S1B, hE01, hE11])
      (fun a => by simp [SB, S5B, hE01, hE21])
  have h12 : f1.Homotopy f2 :=
    dmcHomotopy (dmcIn1.comp E₁) SB (dmcIn2.comp E₂)
      (fun t a => by simp [SB, S1B, hE01])
      (fun t a => by simp [SB, S5B, hE01])
      ⟨fun a => by change dmcIn1 (E₁ (a, 0)) = dmcIn1 (e₁ a); rw [hE10],
       fun ⟨a, s⟩ => by
         change SB ((a, s), 0) = mid (a, s)
         simp only [SB, swapConcat, mid, pConcat, ContinuousMap.coe_mk]
         repeat (split_ifs <;> simp [S1B, S2B, S3B, S4B, S5B, s1, s2, s3, s4, s5,
           hE10, hE20, hcl0, hcl_max0']),
       fun a => by change dmcIn2 (E₂ (a, 0)) = dmcIn2 (e₂ a); rw [hE20]⟩
      ⟨fun a => by change dmcIn1 (E₁ (a, 1)) = dmcIn1 a; rw [hE11], fun _ => rfl,
       fun a => by change dmcIn2 (E₂ (a, 1)) = dmcIn2 a; rw [hE21]⟩
  let emax : C(A₀ × (unitInterval × unitInterval), A₀) :=
    ⟨fun q => E₀ (q.1, clampI (max (q.2.2 : ℝ) (q.2.1 : ℝ))),
     E₀.continuous.comp (continuous_fst.prodMk (continuous_clampI.comp
       ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).max
         (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))))⟩
  let SC : C((A₀ × unitInterval) × unitInterval, DMC g i) :=
    swapConcat (swapConcat (swapConcat (swapConcat
      ⟨fun q => dmcMid (emax (q.1.1, (unitInterval.symm q.1.2, q.2)), 0),
       dmcMid.continuous.comp ((emax.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
         ((unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)).prodMk
           continuous_snd))).prodMk continuous_const)⟩
      ⟨fun q => dmcMid (E₀ (q.1.1, q.2), 0),
       dmcMid.continuous.comp ((E₀.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
         continuous_snd)).prodMk continuous_const)⟩
      fun a t => by simp [emax, max_eq_left t.2.1, hcl_self])
      ⟨fun q => dmcMid (E₀ (q.1.1, q.2), q.1.2),
       dmcMid.continuous.comp ((E₀.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
         continuous_snd)).prodMk (continuous_snd.comp continuous_fst))⟩
      fun a t => by simp)
      ⟨fun q => dmcMid (E₀ (q.1.1, q.2), 1),
       dmcMid.continuous.comp ((E₀.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
         continuous_snd)).prodMk continuous_const)⟩
      fun a t => by simp)
      ⟨fun q => dmcMid (emax (q.1.1, (q.1.2, q.2)), 1),
       dmcMid.continuous.comp ((emax.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
         ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).prodMk continuous_const)⟩
      fun a t => by simp [emax, max_eq_left t.2.1, hcl_self]
  let uFun : C(unitInterval, unitInterval) :=
    ⟨fun s =>
      if (s : ℝ) ≤ 1 / 2 then
        if (clampI (2 * (s : ℝ)) : ℝ) ≤ 1 / 2 then
          if (clampI (2 * (clampI (2 * (s : ℝ)) : ℝ)) : ℝ) ≤ 1 / 2 then 0
          else clampI (2 * (clampI (2 * (clampI (2 * (s : ℝ)) : ℝ)) : ℝ) - 1)
        else 1
      else 1,
     by
       have h2 : Continuous (fun s : unitInterval => (clampI (2 * (s : ℝ)) : ℝ)) :=
         continuous_subtype_val.comp (continuous_clampI.comp
           (continuous_const.mul continuous_subtype_val))
       have h3 : Continuous (fun s : unitInterval =>
           (clampI (2 * (clampI (2 * (s : ℝ)) : ℝ)) : ℝ)) :=
         continuous_subtype_val.comp (continuous_clampI.comp (continuous_const.mul h2))
       refine Continuous.if_le
         (Continuous.if_le
           (Continuous.if_le continuous_const
             (continuous_clampI.comp ((continuous_const.mul h3).sub continuous_const))
             h3 continuous_const fun s hs => by rw [hs, clampI_of_le_zero (by norm_num)])
           continuous_const h2 continuous_const fun s hs => by
             rw [hs, clampI_of_one_le (by norm_num),
               if_neg (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2),
               Set.Icc.coe_one, clampI_of_one_le (by norm_num)])
         continuous_const continuous_subtype_val continuous_const fun s hs => by
           rw [hs, clampI_of_one_le (by norm_num),
             if_neg (by norm_num : ¬ ((1 : unitInterval) : ℝ) ≤ 1 / 2)]⟩
  have hu0 : uFun 0 = 0 := by
    change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = 0
    rw [if_pos (by norm_num), Set.Icc.coe_zero, mul_zero, clampI_of_le_zero le_rfl,
      if_pos (by norm_num), Set.Icc.coe_zero, mul_zero, clampI_of_le_zero le_rfl,
      if_pos (by norm_num)]
  have hu1 : uFun 1 = 1 := by
    change (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then _ else _) = 1
    rw [if_neg (by norm_num)]
  let f3 : C(DMC g i, DMC g i) :=
    dmcDesc (g := g) (i := i) dmcIn1 ⟨fun p => dmcMid (p.1, uFun p.2),
      dmcMid.continuous.comp (continuous_fst.prodMk (uFun.continuous.comp continuous_snd))⟩
      dmcIn2 (fun a => by rw [ContinuousMap.coe_mk, hu0, dmcMid_zero])
      (fun a => by rw [ContinuousMap.coe_mk, hu1, dmcMid_one])
  have h23 : f2.Homotopy f3 :=
    dmcHomotopy (dmcIn1.comp ContinuousMap.fst) SC (dmcIn2.comp ContinuousMap.fst)
      (fun t a => by
        simp [SC, emax, max_eq_right t.2.2, clampI_of_one_le le_rfl, hE01, dmcMid_zero])
      (fun t a => by
        simp [SC, emax, max_eq_right t.2.2, clampI_of_one_le le_rfl, hE01, dmcMid_one])
      ⟨fun _ => rfl,
       fun ⟨a, s⟩ => by
         change SC ((a, s), 0) = SB ((a, s), 1)
         simp only [SC, SB, swapConcat, ContinuousMap.coe_mk]
         repeat (split_ifs <;> simp [emax, S1B, S2B, S3B, S4B, S5B, s3, hE11, hE21, hE00, hcl0,
           hcl_max0', hcl_max1, dmcMid_zero, dmcMid_one]),
       fun _ => rfl⟩
      ⟨fun _ => rfl,
       fun ⟨a, s⟩ => by
         change SC ((a, s), 1) = dmcMid (a, uFun s)
         simp only [SC, uFun, swapConcat, ContinuousMap.coe_mk]
         repeat (split_ifs <;> simp [emax, hcl_max1, hE01]),
       fun _ => rfl⟩
  have h34 : f3.Homotopy (.id _) :=
    dmcHomotopy (dmcIn1.comp ContinuousMap.fst)
      ⟨fun q => dmcMid (q.1.1, clampI ((1 - (q.2 : ℝ)) * (uFun q.1.2 : ℝ) +
          (q.2 : ℝ) * (q.1.2 : ℝ))),
       dmcMid.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
         (continuous_clampI.comp (((continuous_const.sub
           (continuous_subtype_val.comp continuous_snd)).mul (continuous_subtype_val.comp
           (uFun.continuous.comp (continuous_snd.comp continuous_fst)))).add
           ((continuous_subtype_val.comp continuous_snd).mul
             (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))))⟩
      (dmcIn2.comp ContinuousMap.fst)
      (fun t a => by simp [hu0, clampI_of_le_zero le_rfl, dmcMid_zero])
      (fun t a => by
        simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
          hu1, Set.Icc.coe_one, mul_one]
        rw [show (1 - (t : ℝ)) + (t : ℝ) = 1 by ring, clampI_of_one_le le_rfl, dmcMid_one])
      ⟨fun _ => rfl,
       fun ⟨a, s⟩ => by
         change dmcMid (a, clampI ((1 - (0 : ℝ)) * (uFun s : ℝ) + 0 * (s : ℝ))) =
           dmcMid (a, uFun s)
         simp [hcl_self],
       fun _ => rfl⟩
      ⟨fun _ => rfl,
       fun ⟨a, s⟩ => by
         change dmcMid (a, clampI ((1 - (1 : ℝ)) * (uFun s : ℝ) + 1 * (s : ℝ))) =
           dmcMid (a, s)
         simp [hcl_self],
       fun _ => rfl⟩
  exact ⟨h12.trans (h23.trans h34)⟩

def dmcMap {X₀ X₁ X₂ Y₀ Y₁ Y₂ : Type}
    [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₀] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {g : C(X₀, X₁)} {i : C(X₀, X₂)} {g' : C(Y₀, Y₁)} {i' : C(Y₀, Y₂)}
    (f₀ : C(X₀, Y₀)) (f₁ : C(X₁, Y₁)) (f₂ : C(X₂, Y₂))
    (hg : f₁.comp g = g'.comp f₀) (hi : f₂.comp i = i'.comp f₀) :
    C(DMC g i, DMC g' i') :=
  dmcDesc (dmcIn1.comp f₁) (dmcMid.comp (f₀.prodMap (.id _))) (dmcIn2.comp f₂)
    (fun x => (dmcMid_zero (f₀ x)).trans (congrArg dmcIn1 (ContinuousMap.congr_fun hg x).symm))
    (fun x => (dmcMid_one (f₀ x)).trans (congrArg dmcIn2 (ContinuousMap.congr_fun hi x).symm))

lemma dmcMap_isTopHomotopyEquiv {X₀ X₁ X₂ Y₀ Y₁ Y₂ : Type}
    [TopologicalSpace X₀] [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₀] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {g : C(X₀, X₁)} {i : C(X₀, X₂)} {g' : C(Y₀, Y₁)} {i' : C(Y₀, Y₂)}
    (f₀ : C(X₀, Y₀)) (f₁ : C(X₁, Y₁)) (f₂ : C(X₂, Y₂))
    (hg : f₁.comp g = g'.comp f₀) (hi : f₂.comp i = i'.comp f₀)
    (he₀ : IsTopHomotopyEquiv f₀) (he₁ : IsTopHomotopyEquiv f₁)
    (he₂ : IsTopHomotopyEquiv f₂) :
    IsTopHomotopyEquiv (dmcMap f₀ f₁ f₂ hg hi) := by
  obtain ⟨k₀, H₀, K₀, hH00, hH01, hK00, hK01, hAdj0⟩ := adjoint_homotopy_equiv he₀
  obtain ⟨k₁, H₁, K₁, hH10, hH11, hK10, hK11, hAdj1⟩ := adjoint_homotopy_equiv he₁
  obtain ⟨k₂, H₂, K₂, hH20, hH21, hK20, hK21, hAdj2⟩ := adjoint_homotopy_equiv he₂
  have hg_pt : ∀ x, f₁ (g x) = g' (f₀ x) := ContinuousMap.congr_fun hg
  have hi_pt : ∀ x, f₂ (i x) = i' (f₀ x) := ContinuousMap.congr_fun hi
  let seg1 : C(Y₀ × unitInterval, DMC g i) :=
    ⟨fun q => dmcIn1 (k₁ (g' (K₀ (q.1, unitInterval.symm q.2)))),
     dmcIn1.continuous.comp (k₁.continuous.comp (g'.continuous.comp
       (K₀.continuous.comp (continuous_fst.prodMk
         (unitInterval.continuous_symm.comp continuous_snd)))))⟩
  let seg2 : C(Y₀ × unitInterval, DMC g i) :=
    ⟨fun q => dmcIn1 (H₁ (g (k₀ q.1), q.2)),
     dmcIn1.continuous.comp (H₁.continuous.comp
       ((g.continuous.comp (k₀.continuous.comp continuous_fst)).prodMk continuous_snd))⟩
  let seg3 : C(Y₀ × unitInterval, DMC g i) :=
    ⟨fun q => dmcMid (k₀ q.1, q.2),
     dmcMid.continuous.comp ((k₀.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let seg4 : C(Y₀ × unitInterval, DMC g i) :=
    ⟨fun q => dmcIn2 (H₂ (i (k₀ q.1), unitInterval.symm q.2)),
     dmcIn2.continuous.comp (H₂.continuous.comp
       ((i.continuous.comp (k₀.continuous.comp continuous_fst)).prodMk
         (unitInterval.continuous_symm.comp continuous_snd)))⟩
  let seg5 : C(Y₀ × unitInterval, DMC g i) :=
    ⟨fun q => dmcIn2 (k₂ (i' (K₀ q))),
     dmcIn2.continuous.comp (k₂.continuous.comp (i'.continuous.comp K₀.continuous))⟩
  let pm := pConcat (pConcat (pConcat (pConcat seg1 seg2
    (fun y => by simp [seg1, seg2, hK00, hH10, hg_pt])) seg3
    (fun y => by simp [seg2, seg3, hH11, dmcMid_zero])) seg4
    (fun y => by simp [seg3, seg4, hH21, dmcMid_one])) seg5
    (fun y => by simp [seg4, seg5, hK00, hH20, hi_pt])
  let ψ : C(DMC g' i', DMC g i) :=
    dmcDesc (dmcIn1.comp k₁) pm (dmcIn2.comp k₂)
      (fun y => by simp [pm, seg1, hK01])
      (fun y => by simp [pm, seg5, hK01])
  let F := dmcMap f₀ f₁ f₂ hg hi
  refine ⟨ψ, ?_, ?_⟩
  · -- ψ ∘ F ≃ id_{DMC g i}
    rcases hAdj0.symm with ⟨W0, hW00, hW01, hW0l, hW0r⟩
    obtain ⟨hFive⟩ := dmcFiveSeg_homotopic_id (g := g) (i := i)
      (e₀ := k₀.comp f₀) (e₁ := k₁.comp f₁) (e₂ := k₂.comp f₂)
      H₀ H₁ H₂ hH00 hH01 hH10 hH11 hH20 hH21
    have h1A : PHomotopic (seg1.comp (f₀.prodMap (.id _)))
        ⟨fun q => dmcIn1 ((k₁.comp f₁) (g (H₀ (q.1, unitInterval.symm q.2)))),
         dmcIn1.continuous.comp ((k₁.comp f₁).continuous.comp (g.continuous.comp
           (H₀.continuous.comp (continuous_fst.prodMk
             (unitInterval.continuous_symm.comp continuous_snd)))))⟩ :=
      ⟨⟨fun q => dmcIn1 (k₁ (g' (W0 (q.1, (q.2.1, unitInterval.symm q.2.2))))),
        dmcIn1.continuous.comp (k₁.continuous.comp (g'.continuous.comp (W0.continuous.comp
          (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
            (unitInterval.continuous_symm.comp (continuous_snd.comp continuous_snd)))))))⟩,
       fun x s => by simp [seg1, hW00], fun x s => by simp [hW01, hg_pt],
       fun t x => by simp [seg1, hW0r], fun t x => by simp [seg1, hW0l]⟩
    have h5A : PHomotopic (seg5.comp (f₀.prodMap (.id _)))
        ⟨fun q => dmcIn2 ((k₂.comp f₂) (i (H₀ q))),
         dmcIn2.continuous.comp ((k₂.comp f₂).continuous.comp
           (i.continuous.comp H₀.continuous))⟩ :=
      ⟨⟨fun q => dmcIn2 (k₂ (i' (W0 q))),
        dmcIn2.continuous.comp (k₂.continuous.comp (i'.continuous.comp W0.continuous))⟩,
       fun x s => by simp [seg5, hW00], fun x s => by simp [hW01, hi_pt],
       fun t x => by simp [seg5, hW0l], fun t x => by simp [seg5, hW0r]⟩
    have hcongrA := PHomotopic.congr
      (fun x => by simp [seg4, seg5, hK00, hH20, hi_pt])
      (fun x => by simp [seg4, hH00, hH20])
      (PHomotopic.congr
        (fun x => by simp [seg3, seg4, hH21, dmcMid_one])
        (fun x => by simp [seg3, seg4, hH21, dmcMid_one])
        (PHomotopic.congr
          (fun x => by simp [seg2, seg3, hH11, dmcMid_zero])
          (fun x => by simp [seg2, seg3, hH11, dmcMid_zero])
          (PHomotopic.congr
            (fun x => by simp [seg1, seg2, hK00, hH10, hg_pt])
            (fun x => by simp [seg2, hH00, hH10])
            h1A (.refl (seg2.comp (f₀.prodMap (.id _)))))
          (.refl (seg3.comp (f₀.prodMap (.id _)))))
        (.refl (seg4.comp (f₀.prodMap (.id _)))))
      h5A
    have hmid := PHomotopic.trans (PHomotopic.of_eq (a := pm.comp (f₀.prodMap (.id _)))
      fun x s => by
        change pm (f₀ x, s) = _
        simp only [pm, pConcat, ContinuousMap.coe_mk]
        repeat (split_ifs <;> rfl)) hcongrA
    rcases hmid with ⟨WA, hWA0, hWA1, hWAl, hWAr⟩
    refine ⟨(dmcHomotopy
      ((dmcIn1.comp (k₁.comp f₁)).comp ContinuousMap.fst)
      ⟨fun q => WA (q.2, q.1), WA.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
      ((dmcIn2.comp (k₂.comp f₂)).comp ContinuousMap.fst)
      (fun t x => (hWAl t x).trans (by simp [pm, seg1, hK01, hg_pt]))
      (fun t x => (hWAr t x).trans (by simp [pm, seg5, hK01, hi_pt]))
      ⟨fun _ => rfl, fun p => hWA0 p.1 p.2, fun _ => rfl⟩
      ⟨fun _ => rfl, fun p => hWA1 p.1 p.2, fun _ => rfl⟩).trans hFive⟩
  · -- F ∘ ψ ≃ id_{DMC g' i'}
    rcases hAdj1 with ⟨W1, hW10, hW11, hW1l, hW1r⟩
    rcases hAdj2 with ⟨W2, hW20, hW21, hW2l, hW2r⟩
    obtain ⟨hFive⟩ := dmcFiveSeg_homotopic_id (g := g') (i := i')
      (e₀ := f₀.comp k₀) (e₁ := f₁.comp k₁) (e₂ := f₂.comp k₂)
      K₀ K₁ K₂ hK00 hK01 hK10 hK11 hK20 hK21
    have hF1 : ∀ x, F (dmcIn1 x) = dmcIn1 (f₁ x) := fun _ => rfl
    have hFm : ∀ x s, F (dmcMid (x, s)) = dmcMid (f₀ x, s) := fun _ _ => rfl
    have hF2 : ∀ x, F (dmcIn2 x) = dmcIn2 (f₂ x) := fun _ => rfl
    have h2R : PHomotopic (F.comp seg2)
        ⟨fun q => dmcIn1 (K₁ (g' ((f₀.comp k₀) q.1), q.2)),
         dmcIn1.continuous.comp (K₁.continuous.comp
           ((g'.continuous.comp ((f₀.comp k₀).continuous.comp continuous_fst)).prodMk
             continuous_snd))⟩ :=
      ⟨⟨fun q => dmcIn1 (W1 (q.1, (g (k₀ q.2.1), q.2.2))),
        dmcIn1.continuous.comp (W1.continuous.comp (continuous_fst.prodMk
          ((g.continuous.comp (k₀.continuous.comp (continuous_fst.comp continuous_snd))).prodMk
            (continuous_snd.comp continuous_snd))))⟩,
       fun y s => by simp [seg2, hF1, hW10],
       fun y s => by simp [hW11, hg_pt],
       fun t y => by simp [seg2, hF1, hW1l],
       fun t y => by simp [seg2, hF1, hW1r]⟩
    have h4R : PHomotopic (F.comp seg4)
        ⟨fun q => dmcIn2 (K₂ (i' ((f₀.comp k₀) q.1), unitInterval.symm q.2)),
         dmcIn2.continuous.comp (K₂.continuous.comp
           ((i'.continuous.comp ((f₀.comp k₀).continuous.comp continuous_fst)).prodMk
             (unitInterval.continuous_symm.comp continuous_snd)))⟩ :=
      ⟨⟨fun q => dmcIn2 (W2 (q.1, (i (k₀ q.2.1), unitInterval.symm q.2.2))),
        dmcIn2.continuous.comp (W2.continuous.comp (continuous_fst.prodMk
          ((i.continuous.comp (k₀.continuous.comp (continuous_fst.comp continuous_snd))).prodMk
            (unitInterval.continuous_symm.comp (continuous_snd.comp continuous_snd)))))⟩,
       fun y s => by simp [seg4, hF2, hW20],
       fun y s => by simp [hW21, hi_pt],
       fun t y => by simp [seg4, hF2, hW2r],
       fun t y => by simp [seg4, hF2, hW2l]⟩
    have hcongrR := PHomotopic.congr
      (fun y => by rw [pConcat_one]; simp [seg4, seg5, hF2, hK00, hH20, hi_pt])
      (fun y => by rw [pConcat_one]; simp [seg5, hF2, hK00, hK20])
      (PHomotopic.congr
        (fun y => by
          rw [pConcat_one]; dsimp [seg3, seg4]
          rw [hFm, dmcMid_one, unitInterval.symm_zero, hH21, hF2, hi_pt])
        (fun y => by
          rw [pConcat_one]; dsimp [seg3]
          rw [hFm, dmcMid_one, unitInterval.symm_zero, hK21])
        (PHomotopic.congr
          (fun y => by
            rw [pConcat_one]; dsimp [seg2, seg3]
            rw [hH11, hF1, hg_pt, hFm, dmcMid_zero])
          (fun y => by
            rw [pConcat_one]; dsimp [seg3]
            rw [hK11, hFm, dmcMid_zero])
          (PHomotopic.congr
            (fun y => by simp [seg1, seg2, hF1, hK00, hH10, hg_pt])
            (fun y => by simp [seg1, hF1, hK00, hK10])
            (.refl (F.comp seg1)) h2R)
          (.refl (F.comp seg3)))
        h4R)
      (.refl (F.comp seg5))
    have hmid := PHomotopic.trans (PHomotopic.of_eq (a := F.comp pm) fun y s => by
      dsimp [pm, pConcat]
      repeat (split_ifs <;> try rfl)) hcongrR
    rcases hmid with ⟨WR, hWR0, hWR1, hWRl, hWRr⟩
    refine ⟨(dmcHomotopy
      ((dmcIn1.comp (f₁.comp k₁)).comp ContinuousMap.fst)
      ⟨fun q => WR (q.2, q.1), WR.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
      ((dmcIn2.comp (f₂.comp k₂)).comp ContinuousMap.fst)
      (fun t y => (hWRl t y).trans (by simp [pm, seg1, hF1, hK01]))
      (fun t y => (hWRr t y).trans (by simp [pm, seg5, hF2, hK01]))
      ⟨fun _ => rfl, fun p => hWR0 p.1 p.2, fun _ => rfl⟩
      ⟨fun _ => rfl, fun p => hWR1 p.1 p.2, fun _ => rfl⟩).trans hFive⟩

/-! ### Homotopy Extension Property (HEP), Gluing Lemma, and subcomplex HEP -/

def HasHEP {A X : TopCat.{0}} (i : A ⟶ X) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (f : C(X, Z)) (h : C(A × unitInterval, Z)),
    (∀ a, h (a, 0) = f (i a)) →
    ∃ H : C(X × unitInterval, Z), (∀ x, H (x, 0) = f x) ∧ ∀ a t, H (i a, t) = h (a, t)

private def discreteBool : TopCat.{0} :=
  letI : TopologicalSpace Bool := ⊤
  TopCat.of Bool

private noncomputable def neqBool {X : TopCat.{0}} (p : X) : X ⟶ discreteBool :=
  letI : TopologicalSpace Bool := ⊤
  TopCat.ofHom (X := X) (Y := Bool)
    ⟨fun q => @ite Bool (q = p) (Classical.propDecidable _) false true, continuous_top⟩

private def trueBool {X : TopCat.{0}} : X ⟶ discreteBool :=
  letI : TopologicalSpace Bool := ⊤
  TopCat.ofHom (X := X) (Y := Bool) ⟨fun _ => true, continuous_top⟩

lemma isPushout_jointly_surjective {X₀ X₁ X₂ P : TopCat.{0}} {g : X₀ ⟶ X₁} {i : X₀ ⟶ X₂}
    {j₁ : X₁ ⟶ P} {j₂ : X₂ ⟶ P} (hpo : IsPushout g i j₁ j₂) (p : P) :
    (∃ x, j₁ x = p) ∨ (∃ x, j₂ x = p) := by
  by_contra hne; push Not at hne
  have heq : (trueBool : P ⟶ _) = neqBool p := hpo.hom_ext
    (by ext x; exact (if_neg (hne.1 x)).symm)
    (by ext x; exact (if_neg (hne.2 x)).symm)
  exact Bool.noConfusion ((ConcreteCategory.congr_hom heq p).trans (if_pos rfl))

lemma dmcCollapse_isTopHomotopyEquiv {X₀ X₁ X₂ P : TopCat.{0}} {g : X₀ ⟶ X₁} {i : X₀ ⟶ X₂}
    {j₁ : X₁ ⟶ P} {j₂ : X₂ ⟶ P} (hpo : IsPushout g i j₁ j₂) (hi : HasHEP i) :
    IsTopHomotopyEquiv (dmcDesc j₁.hom (j₁.hom.comp (g.hom.comp ContinuousMap.fst)) j₂.hom
      (fun _ => rfl) (fun x => ConcreteCategory.congr_hom hpo.w x)) := by
  let col : C(DMC g.hom i.hom, P) :=
    dmcDesc j₁.hom (j₁.hom.comp (g.hom.comp ContinuousMap.fst)) j₂.hom
      (fun _ => rfl) (fun x => ConcreteCategory.congr_hom hpo.w x)
  obtain ⟨Q, hQ0, hQi⟩ := hi (DMC g.hom i.hom) dmcIn2
    ⟨fun p => dmcMid (p.1, unitInterval.symm p.2),
     dmcMid.continuous.comp (continuous_fst.prodMk
       (unitInterval.continuous_symm.comp continuous_snd))⟩
    (fun x => by simp [dmcMid_one])
  let secMor : P ⟶ TopCat.of (DMC g.hom i.hom) :=
    hpo.desc (TopCat.ofHom dmcIn1)
      (TopCat.ofHom (Q.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))))
      (by ext x; change dmcIn1 (g x) = Q (i x, 1); rw [hQi x 1]; simp [dmcMid_zero])
  have hsec1 : ∀ x, secMor (j₁ x) = dmcIn1 x :=
    fun x => ConcreteCategory.congr_hom (hpo.inl_desc _ _ _) x
  have hsec2 : ∀ x, secMor (j₂ x) = Q (x, 1) :=
    fun x => ConcreteCategory.congr_hom (hpo.inr_desc _ _ _) x
  refine ⟨secMor.hom, ?_, ?_⟩
  · refine ⟨dmcHomotopy
      (dmcIn1.comp ContinuousMap.fst)
      ⟨fun q => dmcMid (q.1.1, ⟨(q.2 : ℝ) * (q.1.2 : ℝ),
        ⟨mul_nonneg q.2.2.1 q.1.2.2.1, mul_le_one₀ q.2.2.2 q.1.2.2.1 q.1.2.2.2⟩⟩),
       dmcMid.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
         (((continuous_subtype_val.comp continuous_snd).mul
           (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).subtype_mk _))⟩
      (Q.comp ((ContinuousMap.id _).prodMap ⟨unitInterval.symm, unitInterval.continuous_symm⟩))
      (fun t x => by simp [mul_zero, dmcMid_zero])
      (fun t x => by
        change dmcMid (x, ⟨(t : ℝ) * 1, _⟩) = Q (i x, unitInterval.symm t)
        rw [hQi]; simp)
      ⟨fun x => (hsec1 x).symm,
       fun ⟨x, s⟩ => by
         change dmcMid (x, ⟨0 * (s : ℝ), _⟩) = secMor (j₁ (g x))
         simp [zero_mul, hsec1, dmcMid_zero],
       fun x => by
         change Q (x, unitInterval.symm 0) = secMor (j₂ x)
         rw [unitInterval.symm_zero, hsec2]⟩
      ⟨fun _ => rfl,
       fun ⟨x, s⟩ => by
         change dmcMid (x, ⟨1 * (s : ℝ), _⟩) = dmcMid (x, s); simp [one_mul],
       fun x => by
         change Q (x, unitInterval.symm 1) = dmcIn2 x
         rw [unitInterval.symm_one, hQ0]⟩⟩
  · let H1 : C(X₁ × unitInterval, P) := j₁.hom.comp ContinuousMap.fst
    let H2 : C(X₂ × unitInterval, P) :=
      col.comp (Q.comp ((ContinuousMap.id _).prodMap
        ⟨unitInterval.symm, unitInterval.continuous_symm⟩))
    let cur : P ⟶ TopCat.of C(unitInterval, P) :=
      hpo.desc (TopCat.ofHom H1.curry) (TopCat.ofHom H2.curry)
        (by ext x : 1; exact ContinuousMap.ext fun t => by
              change j₁ (g x) = col (Q (i x, unitInterval.symm t)); rw [hQi]; rfl)
    have hc1 : ∀ x t, cur (j₁ x) t = H1 (x, t) := fun x t => by
      change ((j₁ ≫ cur) x) t = H1 (x, t); rw [hpo.inl_desc]; rfl
    have hc2 : ∀ x t, cur (j₂ x) t = H2 (x, t) := fun x t => by
      change ((j₂ ≫ cur) x) t = H2 (x, t); rw [hpo.inr_desc]; rfl
    exact ⟨{
      toFun := fun q => cur q.2 q.1
      continuous_toFun := continuous_eval.comp ((cur.hom.continuous.comp continuous_snd).prodMk
        continuous_fst)
      map_zero_left := fun p => by
        rcases isPushout_jointly_surjective hpo p with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · exact (hc1 x 0).trans (by change j₁ x = col (secMor (j₁ x)); rw [hsec1]; rfl)
        · exact (hc2 x 0).trans (by
            change col (Q (x, unitInterval.symm 0)) = col (secMor (j₂ x))
            rw [unitInterval.symm_zero, hsec2])
      map_one_left := fun p => by
        rcases isPushout_jointly_surjective hpo p with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · exact hc1 x 1
        · exact (hc2 x 1).trans (by
            change col (Q (x, unitInterval.symm 1)) = j₂ x
            rw [unitInterval.symm_one, hQ0]; rfl) }⟩

lemma gluing_isTopHomotopyEquiv {X₀ X₁ X₂ P Y₀ Y₁ Y₂ Q : TopCat.{0}}
    {g : X₀ ⟶ X₁} {i : X₀ ⟶ X₂} {j₁ : X₁ ⟶ P} {j₂ : X₂ ⟶ P}
    {g' : Y₀ ⟶ Y₁} {i' : Y₀ ⟶ Y₂} {j₁' : Y₁ ⟶ Q} {j₂' : Y₂ ⟶ Q}
    (hpoX : IsPushout g i j₁ j₂) (hpoY : IsPushout g' i' j₁' j₂')
    (hiX : HasHEP i) (hiY : HasHEP i')
    (f₀ : X₀ ⟶ Y₀) (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (fP : P ⟶ Q)
    (hg : g ≫ f₁ = f₀ ≫ g') (hi : i ≫ f₂ = f₀ ≫ i')
    (hj₁ : j₁ ≫ fP = f₁ ≫ j₁') (hj₂ : j₂ ≫ fP = f₂ ≫ j₂')
    (he₀ : IsTopHomotopyEquiv f₀.hom) (he₁ : IsTopHomotopyEquiv f₁.hom)
    (he₂ : IsTopHomotopyEquiv f₂.hom) :
    IsTopHomotopyEquiv fP.hom := by
  let colX := dmcDesc j₁.hom (j₁.hom.comp (g.hom.comp ContinuousMap.fst)) j₂.hom
    (fun _ => rfl) (fun x => ConcreteCategory.congr_hom hpoX.w x)
  let colY := dmcDesc j₁'.hom (j₁'.hom.comp (g'.hom.comp ContinuousMap.fst)) j₂'.hom
    (fun _ => rfl) (fun y => ConcreteCategory.congr_hom hpoY.w y)
  have hcolY : IsTopHomotopyEquiv colY := dmcCollapse_isTopHomotopyEquiv hpoY hiY
  have hg' : f₁.hom.comp g.hom = g'.hom.comp f₀.hom :=
    ContinuousMap.ext fun x => ConcreteCategory.congr_hom hg x
  have hi' : f₂.hom.comp i.hom = i'.hom.comp f₀.hom :=
    ContinuousMap.ext fun x => ConcreteCategory.congr_hom hi x
  have hM : IsTopHomotopyEquiv (dmcMap f₀.hom f₁.hom f₂.hom hg' hi') :=
    dmcMap_isTopHomotopyEquiv f₀.hom f₁.hom f₂.hom hg' hi' he₀ he₁ he₂
  have hcomm : fP.hom.comp colX = colY.comp (dmcMap f₀.hom f₁.hom f₂.hom hg' hi') := by
    ext z
    refine @Quot.ind _ _
      (fun w => fP (colX w) = colY (dmcMap f₀.hom f₁.hom f₂.hom hg' hi' w))
      (fun w => ?_) z
    rcases w with x | ⟨x, _⟩ | x
    · exact ConcreteCategory.congr_hom hj₁ x
    · exact (ConcreteCategory.congr_hom hj₁ (g x)).trans
        (congrArg j₁' (ConcreteCategory.congr_hom hg x))
    · exact ConcreteCategory.congr_hom hj₂ x
  have hcomp : IsTopHomotopyEquiv (fP.hom.comp colX) := hcomm.symm ▸ hM.comp hcolY
  rcases dmcCollapse_isTopHomotopyEquiv hpoX hiX with ⟨secX, ⟨hsc⟩, ⟨hcs⟩⟩
  have hsec : IsTopHomotopyEquiv secX := ⟨colX, ⟨hcs⟩, ⟨hsc⟩⟩
  exact IsTopHomotopyEquiv.of_homotopy (hsec.comp hcomp)
    (homotopyHcomp (.refl fP.hom) hcs)

lemma HasHEP.of_arrow_iso {A X A' X' : TopCat.{0}} {i : A ⟶ X} {i' : A' ⟶ X'}
    (eA : A ≅ A') (eX : X ≅ X') (hw : i ≫ eX.hom = eA.hom ≫ i') (hi : HasHEP i) :
    HasHEP i' := by
  intro Z _ f h h0
  obtain ⟨H, hH0, hHi⟩ := hi Z (f.comp eX.hom.hom)
    (h.comp (eA.hom.hom.prodMap (.id _)))
    (fun a => (h0 (eA.hom a)).trans (congrArg f (ConcreteCategory.congr_hom hw a).symm))
  refine ⟨H.comp (eX.inv.hom.prodMap (.id _)),
    fun x => (hH0 _).trans (congrArg f (ConcreteCategory.congr_hom eX.inv_hom_id x)),
    fun a' t => ?_⟩
  have hcomm : eX.inv (i' a') = i (eA.inv a') := by
    apply (TopCat.homeoOfIso eX).injective
    have h1 : eX.hom (eX.inv (i' a')) = i' a' :=
      ConcreteCategory.congr_hom eX.inv_hom_id (i' a')
    have h2 : eX.hom (i (eA.inv a')) = i' (eA.hom (eA.inv a')) :=
      ConcreteCategory.congr_hom hw (eA.inv a')
    have h3 : eA.hom (eA.inv a') = a' := ConcreteCategory.congr_hom eA.inv_hom_id a'
    exact h1.trans ((congrArg i' h3.symm).trans h2.symm)
  change H (eX.inv (i' a'), t) = h (a', t)
  rw [hcomm, hHi]
  exact congrArg (fun b => h (b, t)) (ConcreteCategory.congr_hom eA.inv_hom_id a')

lemma HasHEP.of_pushout {A X B Y : TopCat.{0}} {t : A ⟶ B} {i : A ⟶ X}
    {r : B ⟶ Y} {b : X ⟶ Y} (hpo : IsPushout t i r b) (hi : HasHEP i) :
    HasHEP r := by
  intro Z _ f h h0
  obtain ⟨Hx, hHx0, hHxi⟩ := hi Z (f.comp b.hom)
    (h.comp (t.hom.prodMap (.id _)))
    (fun a => (h0 (t a)).trans (congrArg f (ConcreteCategory.congr_hom hpo.w a)))
  let cur : Y ⟶ TopCat.of C(unitInterval, Z) :=
    hpo.desc (TopCat.ofHom h.curry) (TopCat.ofHom Hx.curry)
      (by ext a : 1; exact ContinuousMap.ext fun s => (hHxi a s).symm)
  have hr : ∀ y s, cur (r y) s = h (y, s) := fun y s => by
    change ((r ≫ cur) y) s = h (y, s); rw [hpo.inl_desc]; rfl
  have hb : ∀ x s, cur (b x) s = Hx (x, s) := fun x s => by
    change ((b ≫ cur) x) s = Hx (x, s); rw [hpo.inr_desc]; rfl
  refine ⟨⟨fun q => cur q.1 q.2,
    continuous_eval.comp ((cur.hom.continuous.comp continuous_fst).prodMk continuous_snd)⟩,
    fun y => ?_, hr⟩
  rcases isPushout_jointly_surjective hpo y with ⟨y₀, rfl⟩ | ⟨x₀, rfl⟩
  · exact (hr y₀ 0).trans (h0 y₀)
  · exact (hb x₀ 0).trans (hHx0 x₀)

lemma HasHEP.of_sigma {ι : Type} {A X : ι → TopCat.{0}} (i : ∀ c, A c ⟶ X c)
    (hi : ∀ c, HasHEP (i c)) : HasHEP (Limits.Sigma.map i) := by
  intro Z _ f h h0
  have hmap_ι : ∀ c, Sigma.ι A c ≫ Limits.Sigma.map i = i c ≫ Sigma.ι X c :=
    fun c => colimit.ι_desc _ (Discrete.mk c)
  choose Hc hHc0 hHci using fun c =>
    hi c Z (f.comp (Sigma.ι X c).hom)
      (h.comp ((Sigma.ι A c).hom.prodMap (.id _)))
      (fun a => (h0 _).trans (congrArg f (ConcreteCategory.congr_hom (hmap_ι c) a)))
  let cur : (∐ X) ⟶ TopCat.of C(unitInterval, Z) :=
    Sigma.desc fun c => TopCat.ofHom (Hc c).curry
  have hcur : ∀ c x s, cur (Sigma.ι X c x) s = Hc c (x, s) := fun c x s => by
    change ((Sigma.ι X c ≫ cur) x) s = Hc c (x, s); rw [Sigma.ι_desc]; rfl
  have sigmaSurj : ∀ {W : ι → TopCat.{0}} (w : (∐ W : TopCat.{0})),
      ∃ c w₀, Sigma.ι W c w₀ = w := fun {W} w => by
    by_contra hne; push Not at hne
    have heq : (trueBool : (∐ W) ⟶ _) = neqBool w := Sigma.hom_ext _ _ fun c => by
      ext w₀; exact (if_neg (hne c w₀)).symm
    exact Bool.noConfusion ((ConcreteCategory.congr_hom heq w).trans (if_pos rfl))
  refine ⟨⟨fun q => cur q.1 q.2,
    continuous_eval.comp ((cur.hom.continuous.comp continuous_fst).prodMk continuous_snd)⟩,
    fun x => ?_, fun a s => ?_⟩
  · rcases sigmaSurj x with ⟨c, x₀, rfl⟩
    exact (hcur c x₀ 0).trans (hHc0 c x₀)
  · rcases sigmaSurj a with ⟨c, a₀, rfl⟩
    change cur ((Sigma.ι A c ≫ Limits.Sigma.map i) a₀) s = h (Sigma.ι A c a₀, s)
    rw [show Sigma.ι A c ≫ Limits.Sigma.map i = i c ≫ Sigma.ι X c from
      colimit.ι_desc _ (Discrete.mk c)]
    exact (hcur c (i c a₀) s).trans (hHci c a₀ s)

lemma HasHEP.of_nat_colimit (F : ℕ ⥤ TopCat.{0}) (c : Cocone F) (hc : IsColimit c)
    (hstep : ∀ d : ℕ, HasHEP (F.map (homOfLE (Nat.le_succ d)))) :
    HasHEP (c.ι.app 0) := by
  intro Z _ f h h0
  let step : ∀ (d : ℕ)
      (prev : { Hd : C(F.obj d × unitInterval, Z) // ∀ x, Hd (x, 0) = f (c.ι.app d x) }),
      { Hd1 : C(F.obj (d + 1) × unitInterval, Z) //
        (∀ x, Hd1 (x, 0) = f (c.ι.app (d + 1) x)) ∧
        ∀ x t, Hd1 (F.map (homOfLE (Nat.le_succ d)) x, t) = prev.1 (x, t) } :=
    fun d prev =>
      let hex := hstep d Z (f.comp (c.ι.app (d + 1)).hom) prev.1 fun x =>
        (prev.2 x).trans (congrArg f
          (ConcreteCategory.congr_hom (c.w (homOfLE (Nat.le_succ d))) x).symm)
      ⟨hex.choose, hex.choose_spec⟩
  let seq : ∀ d, { Hd : C(F.obj d × unitInterval, Z) // ∀ x, Hd (x, 0) = f (c.ι.app d x) } :=
    Nat.rec ⟨h, h0⟩ fun d prev => ⟨(step d prev).1, (step d prev).2.1⟩
  have hle : ∀ {a b : ℕ} (hab : a ≤ b) x t,
      (seq b).1 (F.map (homOfLE hab) x, t) = (seq a).1 (x, t) := by
    intro a b hab
    induction hab with
    | refl => intro x t; simp
    | @step k hak ih =>
      intro x t
      have hcomp : homOfLE (Nat.le_succ_of_le hak) = homOfLE hak ≫ homOfLE (Nat.le_succ k) := rfl
      rw [hcomp, F.map_comp]
      exact ((step k (seq k)).2.2 _ t).trans (ih x t)
  let coc : Cocone F :=
    { pt := TopCat.of C(unitInterval, Z)
      ι := { app := fun d => TopCat.ofHom (seq d).1.curry
             naturality := fun _ _ φ => by
               ext x : 1; exact ContinuousMap.ext fun t => hle (leOfHom φ) x t } }
  let cur : c.pt ⟶ TopCat.of C(unitInterval, Z) := hc.desc coc
  have hcur : ∀ d x t, cur (c.ι.app d x) t = (seq d).1 (x, t) := fun d x t => by
    change ((c.ι.app d ≫ cur) x) t = (seq d).1 (x, t); rw [hc.fac coc d]; rfl
  refine ⟨⟨fun q => cur q.1 q.2,
    continuous_eval.comp ((cur.hom.continuous.comp continuous_fst).prodMk continuous_snd)⟩,
    fun x => ?_, fun a t => hcur 0 a t⟩
  have hcov : ∃ d x₀, c.ι.app d x₀ = x := by
    by_contra hne; push Not at hne
    have heq : (trueBool : c.pt ⟶ _) = neqBool x := hc.hom_ext fun d => by
      ext x₀; exact (if_neg (hne d x₀)).symm
    exact Bool.noConfusion ((ConcreteCategory.congr_hom heq x).trans (if_pos rfl))
  rcases hcov with ⟨d, x₀, rfl⟩
  exact (hcur d x₀ 0).trans ((seq d).2 x₀)

/-- Radial retraction proving `HasHEP` for `|∂Δ[d].ι| : |∂Δ[d]| ⟶ |Δ[d]|` for all `d : ℕ`. -/
lemma hasHEP_boundary (d : ℕ) : HasHEP (SSet.toTop.map (SSet.boundary.{0} d).ι) := by
  let bdryMap := SSet.toTop.map (SSet.boundary.{0} d).ι
  let e : |(Δ[d] : SSet.{0})| ≃ₜ stdSimplex ℝ (Fin (d + 1)) := (⦋d⦌).toTopHomeo
  let B : Set (stdSimplex ℝ (Fin (d + 1))) := Set.ofPred fun u => ∃ j : Fin (d + 1), u.1 j = 0
  cases d with
  | zero =>
    intro Z _ f _ _
    have hempty : ∀ a : |(SSet.boundary.{0} 0 : SSet.{0})|, False := fun a => by
      have hs0 : ∀ (m : SimplexCategoryᵒᵖ) (s : (SSet.boundary.{0} 0 : SSet.{0}).obj m), False :=
        fun m ⟨s, hs⟩ => by
          rw [SSet.boundary_zero] at hs; exact hs
      let toEmp : (SSet.boundary.{0} 0 : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of PEmpty) :=
        { app := fun m => TypeCat.ofHom fun s => (hs0 m s).elim
          naturality := fun m _ _ => by ext s; exact (hs0 m s).elim }
      exact PEmpty.elim ((sSetTopAdj.homEquiv _ _).symm toEmp a)
    exact ⟨f.comp ContinuousMap.fst, fun _ => rfl, fun a => (hempty a).elim⟩
  | succ k =>
    have stdMap_apply : ∀ {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (v : stdSimplex ℝ (Fin (a + 1)))
        (i : Fin (b + 1)),
        (stdSimplex.map θ v).1 i =
          ∑ r ∈ Finset.univ.filter (fun r => θ.toOrderHom r = i), v.1 r := fun θ v i => by
      change (FunOnFinite.linearMap ℝ ℝ θ.toOrderHom v.1) i = _
      exact FunOnFinite.linearMap_apply_apply ℝ ℝ θ.toOrderHom v.1 i
    let liftFace : ∀ j : Fin (k + 2),
        (Δ[k] : SSet.{0}) ⟶ (SSet.boundary.{0} (k + 1) : SSet.{0}) :=
      fun j => SSet.Subcomplex.lift (SSet.stdSimplex.δ j) (by
        rw [SSet.boundary_eq_iSup]
        refine le_trans ?_ (le_iSup (fun i : Fin (k + 2) => SSet.stdSimplex.face {i}ᶜ) j)
        intro ⟨m⟩ s hs
        induction m using SimplexCategory.rec with | _ m =>
        rcases hs with ⟨x, rfl⟩
        intro a ha
        simp only [Finset.top_eq_univ, Finset.mem_image, Finset.mem_univ, true_and] at ha
        rcases ha with ⟨r, rfl⟩
        exact Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (Fin.succAbove_ne j _)))
    have notSurj_of_boundary : ∀ {m : ℕ} (s : (SSet.boundary.{0} (k + 1)).obj (op ⦋m⦌)),
        ∃ j : Fin (k + 2), ∀ r : Fin (m + 1),
          (SSet.stdSimplex.objEquiv s.1).toOrderHom r ≠ j := fun {m} ⟨s, hs⟩ => by
      rw [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hs
      rcases hs with ⟨j, hmiss⟩
      refine ⟨j, fun r hr => ?_⟩
      have hmem : j ∈ Finset.image (SSet.stdSimplex.objEquiv s).toOrderHom ⊤ :=
        Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
      exact Finset.notMem_singleton.mp (Finset.mem_compl.mp (hmiss hmem)) rfl
    have hmap_inB : ∀ a : |(SSet.boundary.{0} (k + 1) : SSet.{0})|, e (bdryMap a) ∈ B := by
      let prodFn : C(stdSimplex ℝ (Fin (k + 2)), ℝ) :=
        ⟨fun v => ∏ j : Fin (k + 2), v.1 j,
         continuous_finsetProd _ fun j _ => (continuous_apply j).comp continuous_subtype_val⟩
      let m1 : |(SSet.boundary.{0} (k + 1) : SSet.{0})| ⟶ TopCat.of ℝ :=
        TopCat.ofHom (prodFn.comp ((e : C(_, _)).comp bdryMap.hom))
      let m2 : |(SSet.boundary.{0} (k + 1) : SSet.{0})| ⟶ TopCat.of ℝ :=
        TopCat.ofHom (ContinuousMap.const _ 0)
      have hm : m1 = m2 := by
        apply (sSetTopAdj.homEquiv _ _).injective
        apply NatTrans.ext; funext ⟨m⟩
        induction m using SimplexCategory.rec with | _ m =>
        refine ConcreteCategory.hom_ext _ _ fun s => ?_
        obtain ⟨j, hj⟩ := notSurj_of_boundary s
        have hcomp : SSet.yonedaEquiv.symm s ≫ (SSet.boundary.{0} (k + 1)).ι =
            SSet.stdSimplex.map (SSet.stdSimplex.objEquiv s.1) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
          exact (SSet.stdSimplex.objEquiv.symm_apply_apply s.1).symm
        suffices htop : SSet.toTop.map (SSet.yonedaEquiv.symm s) ≫ m1 =
            SSet.toTop.map (SSet.yonedaEquiv.symm s) ≫ m2 by
          have h1 := (Adjunction.homEquiv_naturality_left sSetTopAdj
            (SSet.yonedaEquiv.symm s) m1).symm
          have h2 := (Adjunction.homEquiv_naturality_left sSetTopAdj
            (SSet.yonedaEquiv.symm s) m2).symm
          have h3 : SSet.yonedaEquiv.symm s ≫ (sSetTopAdj.homEquiv _ _) m1 =
              SSet.yonedaEquiv.symm s ≫ (sSetTopAdj.homEquiv _ _) m2 := by
            rw [h1, h2, htop]
          simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using
            congrArg SSet.yonedaEquiv h3
        ext u : 1
        obtain ⟨v, rfl⟩ := (⦋m⦌).toTopHomeo.symm.surjective u
        have hval : (SSet.toTop.map (SSet.yonedaEquiv.symm s) ≫ m1) ((⦋m⦌).toTopHomeo.symm v) =
            prodFn (e ((SSet.toTop.map
              (SSet.yonedaEquiv.symm s ≫ (SSet.boundary.{0} (k + 1)).ι))
              ((⦋m⦌).toTopHomeo.symm v))) := by
          change prodFn (e ((SSet.toTop.map (SSet.yonedaEquiv.symm s) ≫
            SSet.toTop.map (SSet.boundary.{0} (k + 1)).ι) _)) = _
          rw [← SSet.toTop.map_comp]
        have hrhs : (SSet.toTop.map (SSet.yonedaEquiv.symm s) ≫ m2)
            ((⦋m⦌).toTopHomeo.symm v) = 0 := rfl
        rw [hval, hrhs, hcomp]
        have hnat := (SimplexCategory.toTopHomeo_naturality_apply
          (SSet.stdSimplex.objEquiv s.1) ((⦋m⦌).toTopHomeo.symm v)).trans
          (congrArg (stdSimplex.map (SSet.stdSimplex.objEquiv s.1))
            ((⦋m⦌).toTopHomeo.apply_symm_apply v))
        change prodFn (e _) = 0; rw [hnat]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [stdMap_apply]
        refine Finset.sum_eq_zero fun r hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact (hj r hr).elim
      intro a
      have ha : ∏ j : Fin (k + 2), (e (bdryMap a)).1 j = 0 := ConcreteCategory.congr_hom hm a
      obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp ha
      exact ⟨j, hj⟩
    let dropJ : ∀ {n : ℕ} (j : Fin (n + 2)) (u : stdSimplex ℝ (Fin (n + 2))),
        u.1 j = 0 → stdSimplex ℝ (Fin (n + 1)) :=
      fun j u huj => ⟨fun r => u.1 (j.succAbove r), fun _ => u.2.1 _, by
        have hsum := Fin.sum_univ_succAbove u.1 j
        rw [u.2.2, huj, zero_add] at hsum; exact hsum.symm⟩
    have hmap_dropJ : ∀ {n : ℕ} (j : Fin (n + 2)) (u : stdSimplex ℝ (Fin (n + 2)))
        (huj : u.1 j = 0),
        stdSimplex.map (SimplexCategory.δ j) (dropJ j u huj) = u := fun j u huj => by
      apply Subtype.ext; funext i
      rw [stdMap_apply]
      by_cases hij : i = j
      · subst hij; rw [huj]
        refine Finset.sum_eq_zero fun r hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact (Fin.succAbove_ne i r hr).elim
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
        refine Finset.sum_eq_single r (fun r' hr' hne => ?_) (fun hm' => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
          exact (hne (Fin.succAbove_right_injective hr')).elim
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm'
          exact (hm' rfl).elim
    intro Z _ f h h0
    let faceVal : ∀ (j : Fin (k + 2)) (u : B), u.1.1 j = 0 → unitInterval → Z :=
      fun j u huj t => h (SSet.toTop.map (liftFace j)
        ((⦋k⦌).toTopHomeo.symm (dropJ j u.1 huj)), t)
    have hfaceAgree : ∀ (i j : Fin (k + 2)) (u : B) (hui : u.1.1 i = 0) (huj : u.1.1 j = 0) t,
        faceVal i u hui t = faceVal j u huj t := by
      intro i j u hui huj t
      by_cases hij : i = j
      · subst hij; rfl
      · wlog hlt : i < j generalizing i j hui huj
        · exact (this j i huj hui (Ne.symm hij)
            (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))).symm
        cases k with
        | zero =>
          have hsum : u.1.1 0 + u.1.1 1 = 1 := by simpa [Fin.sum_univ_two] using u.1.2.2
          have hltv : i.1 < j.1 := hlt
          have hi0 : i = 0 := Fin.ext (by change i.1 = 0; omega)
          have hj1 : j = 1 := Fin.ext (by change j.1 = 1; omega)
          subst hi0; subst hj1; linarith
        | succ m =>
          let i' : Fin (m + 2) := ⟨i.1, by omega⟩
          have hi' : i'.castSucc = i := Fin.ext rfl
          let j' : Fin (m + 2) := j.pred (by rintro rfl; exact Fin.not_lt_zero i hlt)
          have hj' : j'.succ = j := Fin.succ_pred j _
          have hij' : i' ≤ j' := Fin.le_def.mpr (by
            have : j'.1 + 1 = j.1 := congrArg Fin.val hj'; change i.1 ≤ j'.1; omega)
          have hδ : SSet.stdSimplex.{0}.δ i' ≫ liftFace j =
              SSet.stdSimplex.{0}.δ j' ≫ liftFace i := by
            rw [← cancel_mono (SSet.boundary.{0} (m + 2)).ι, Category.assoc, Category.assoc,
              SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, ← hi', ← hj']
            exact SSet.stdSimplex.δ_comp_δ hij'
          have hji : j.succAbove i' = i :=
            (Fin.succAbove_of_castSucc_lt j i' (hi'.symm ▸ hlt)).trans hi'
          have hij_sa : i.succAbove j' = j := by
            rw [← hi', ← hj']; exact Fin.succAbove_castSucc_of_le i' j' hij'
          have hdj0 : (dropJ j u.1 huj).1 i' = 0 := by change u.1.1 (j.succAbove i') = 0; rwa [hji]
          let w := dropJ i' (dropJ j u.1 huj) hdj0
          have hdj : stdSimplex.map (SimplexCategory.δ i') w = dropJ j u.1 huj :=
            hmap_dropJ i' _ hdj0
          have hdi : stdSimplex.map (SimplexCategory.δ j') w = dropJ i u.1 hui := by
            have hdi0 : (dropJ i u.1 hui).1 j' = 0 := by
              change u.1.1 (i.succAbove j') = 0; rwa [hij_sa]
            have hweq : w = dropJ j' (dropJ i u.1 hui) hdi0 := by
              apply Subtype.ext; funext r
              change u.1.1 (j.succAbove (i'.succAbove r)) =
                u.1.1 (i.succAbove (j'.succAbove r))
              rw [← hi', ← hj']
              exact congrArg u.1.1 (congrArg (fun θ : ⦋m⦌ ⟶ ⦋m + 2⦌ => θ.toOrderHom r)
                (SimplexCategory.δ_comp_δ (n := m) hij'))
            rw [hweq]; exact hmap_dropJ j' _ hdi0
          dsimp [faceVal]
          rw [← hdi, ← hdj, SimplexCategory.toTopHomeo_symm_naturality_apply,
            SimplexCategory.toTopHomeo_symm_naturality_apply]
          congr 2
          exact (ConcreteCategory.congr_hom (SSet.toTop.map_comp _ _).symm _).trans
            ((congrArg (fun φ => SSet.toTop.map φ _) hδ.symm).trans
              (ConcreteCategory.congr_hom (SSet.toTop.map_comp _ _) _))
    let Cset : Fin (k + 2) → Set (B × unitInterval) := fun j => Set.ofPred fun q => q.1.1.1 j = 0
    have hCclosed : ∀ j, IsClosed (Cset j) := fun j =>
      isClosed_eq ((continuous_apply j).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst))) continuous_const
    let hBfun : B × unitInterval → Z := fun q =>
      faceVal q.1.2.choose q.1 q.1.2.choose_spec q.2
    have hB_eq : ∀ j (q : B × unitInterval) (hq : q.1.1.1 j = 0),
        hBfun q = faceVal j q.1 hq q.2 :=
      fun j q hq => hfaceAgree _ j q.1 q.1.2.choose_spec hq q.2
    have hBcont : Continuous hBfun := by
      rw [continuous_iff_isClosed]; intro F hF
      have hunion : hBfun ⁻¹' F = ⋃ j : Fin (k + 2), Cset j ∩ hBfun ⁻¹' F := by
        ext q; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Cset]
        exact ⟨fun hq => ⟨q.1.2.choose, q.1.2.choose_spec, hq⟩, fun ⟨_, _, hq⟩ => hq⟩
      rw [hunion]; refine isClosed_iUnion_of_finite fun j => ?_
      have hdrop_cont : Continuous (fun q : Cset j => dropJ j q.1.1.1 q.2) :=
        Continuous.subtype_mk (continuous_pi fun r => (continuous_apply (j.succAbove r)).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp
            (continuous_fst.comp (continuous_subtype_val (p := (· ∈ Cset j))))))) _
      let gj : C(Cset j, Z) :=
        ⟨fun q => faceVal j q.1.1 q.2 q.1.2,
         h.continuous.comp (((SSet.toTop.map (liftFace j)).hom.continuous.comp
           ((⦋k⦌).toTopHomeo.symm.continuous.comp hdrop_cont)).prodMk
           (continuous_snd.comp continuous_subtype_val))⟩
      have hpre : ((↑) : Cset j → B × unitInterval) '' (gj ⁻¹' F) = Cset j ∩ hBfun ⁻¹' F := by
        ext q; constructor
        · rintro ⟨⟨q', hq'⟩, hgf, rfl⟩
          exact ⟨hq', by change hBfun q' ∈ F; rwa [hB_eq j q' hq']⟩
        · rintro ⟨hq, hbf⟩
          exact ⟨⟨q, hq⟩, by change faceVal j q.1 hq q.2 ∈ F; rwa [← hB_eq j q hq], rfl⟩
      rw [← hpre]
      exact (hCclosed j).isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage gj.continuous)
    have hBagree : ∀ (a : |(SSet.boundary.{0} (k + 1) : SSet.{0})|) (t : unitInterval),
        hBfun (⟨e (bdryMap a), hmap_inB a⟩, t) = h (a, t) := fun a t => by
      let lhsM : |(SSet.boundary.{0} (k + 1) : SSet.{0})| ⟶ TopCat.of Z :=
        TopCat.ofHom ⟨fun a' => hBfun (⟨e (bdryMap a'), hmap_inB a'⟩, t),
          hBcont.comp (((e.continuous.comp bdryMap.hom.continuous).subtype_mk _).prodMk
            continuous_const)⟩
      let rhsM : |(SSet.boundary.{0} (k + 1) : SSet.{0})| ⟶ TopCat.of Z :=
        TopCat.ofHom ⟨fun a' => h (a', t),
          h.continuous.comp (continuous_id.prodMk continuous_const)⟩
      suffices lhsM = rhsM from ConcreteCategory.congr_hom this a
      apply (sSetTopAdj.homEquiv _ _).injective
      apply NatTrans.ext; funext ⟨m⟩
      induction m using SimplexCategory.rec with | _ m =>
      refine ConcreteCategory.hom_ext _ _ fun s => ?_
      obtain ⟨j, β, hβ⟩ : ∃ (j : Fin (k + 2)) (β : ⦋m⦌ ⟶ ⦋k⦌),
          SSet.yonedaEquiv.symm s = SSet.stdSimplex.map β ≫ liftFace j := by
        obtain ⟨j, hmiss⟩ := notSurj_of_boundary s
        let α : ⦋m⦌ ⟶ ⦋k + 1⦌ := SSet.stdSimplex.objEquiv s.1
        let βfun : Fin (m + 1) → Fin (k + 1) := fun r =>
          if hlt : α.toOrderHom r < j then ⟨(α.toOrderHom r).1,
            by have : (α.toOrderHom r).1 < j.1 := hlt; have := j.2; omega⟩
          else ⟨(α.toOrderHom r).1 - 1, by
            have hle : j.1 ≤ (α.toOrderHom r).1 := not_lt.mp hlt
            have hne : j.1 ≠ (α.toOrderHom r).1 := fun h => hmiss r (Fin.ext h.symm)
            have : (α.toOrderHom r).1 < k + 2 := (α.toOrderHom r).2; omega⟩
        have hsucc : ∀ r, j.succAbove (βfun r) = α.toOrderHom r := fun r => by
          dsimp [βfun]; split_ifs with hlt
          · exact Fin.ext (by rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl)
          · have hle : j.1 ≤ (α.toOrderHom r).1 := not_lt.mp hlt
            have hne : j.1 ≠ (α.toOrderHom r).1 := fun h => hmiss r (Fin.ext h.symm)
            apply Fin.ext; rw [Fin.succAbove_of_le_castSucc]
            · change (α.toOrderHom r).1 - 1 + 1 = (α.toOrderHom r).1; omega
            · exact Fin.le_def.mpr (by change j.1 ≤ (α.toOrderHom r).1 - 1; omega)
        let β : ⦋m⦌ ⟶ ⦋k⦌ := SimplexCategory.Hom.mk
          { toFun := βfun
            monotone' := fun _ _ hr =>
              (Fin.succAbove_le_succAbove_iff (p := j)).mp
                ((hsucc _).symm ▸ (hsucc _).symm ▸ α.toOrderHom.monotone hr) }
        refine ⟨j, β, ?_⟩
        rw [← cancel_mono (SSet.boundary.{0} (k + 1)).ι, Category.assoc, SSet.Subcomplex.lift_ι]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        apply SSet.stdSimplex.objEquiv.injective
        ext r : 3; exact (hsucc r).symm
      apply ((TopCat.of Z).toSSetObjEquiv (op ⦋m⦌)).injective
      ext v : 1
      let a' := SSet.toTop.map (SSet.yonedaEquiv.symm s) ((⦋m⦌).toTopHomeo.symm v)
      change lhsM a' = rhsM a'
      have ha' : a' = SSet.toTop.map (liftFace j)
          ((⦋k⦌).toTopHomeo.symm (stdSimplex.map β v)) := by
        dsimp [a']; rw [hβ, SSet.toTop.map_comp]
        change SSet.toTop.map (liftFace j) (SSet.toTop.map (SSet.stdSimplex.map β) _) = _
        rw [← SimplexCategory.toTopHomeo_symm_naturality_apply]
      have he' : e (bdryMap a') =
          stdSimplex.map (SimplexCategory.δ j) (stdSimplex.map β v) := by
        rw [ha']; change e ((SSet.toTop.map (liftFace j) ≫ bdryMap) _) = _
        rw [← SSet.toTop.map_comp, SSet.Subcomplex.lift_ι]
        exact (SimplexCategory.toTopHomeo_naturality_apply (SimplexCategory.δ j) _).trans
          (congrArg (stdSimplex.map (SimplexCategory.δ j))
            ((⦋k⦌).toTopHomeo.apply_symm_apply _))
      have hj0 : (e (bdryMap a')).1 j = 0 := by
        rw [he', stdMap_apply]
        refine Finset.sum_eq_zero fun r hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        exact (Fin.succAbove_ne j r hr).elim
      have hdrop : dropJ j (e (bdryMap a')) hj0 = stdSimplex.map β v := by
        apply Subtype.ext; funext r; change (e (bdryMap a')).1 (j.succAbove r) = _
        rw [he', stdMap_apply]
        refine Finset.sum_eq_single r (fun r' hr' hne => ?_) (fun hm' => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
          exact (hne (Fin.succAbove_right_injective hr')).elim
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm'
          exact (hm' rfl).elim
      change hBfun (⟨e (bdryMap a'), _⟩, t) = h (a', t)
      rw [hB_eq j _ hj0]; dsimp [faceVal]; rw [hdrop, ← ha']
    have hB0 : ∀ u : B, hBfun (u, 0) = f (e.symm u.1) := fun u => by
      rcases u.2 with ⟨j, hj⟩
      let a := SSet.toTop.map (liftFace j) ((⦋k⦌).toTopHomeo.symm (dropJ j u.1 hj))
      have hea : e (bdryMap a) = u.1 := by
        change e ((SSet.toTop.map (liftFace j) ≫ bdryMap) _) = u.1
        rw [← SSet.toTop.map_comp, SSet.Subcomplex.lift_ι]
        exact (SimplexCategory.toTopHomeo_naturality_apply (SimplexCategory.δ j) _).trans
          ((congrArg (stdSimplex.map (SimplexCategory.δ j))
            ((⦋k⦌).toTopHomeo.apply_symm_apply _)).trans (hmap_dropJ j u.1 hj))
      have hu : u = ⟨e (bdryMap a), hmap_inB a⟩ := Subtype.ext hea.symm
      rw [hu, hBagree a 0, h0 a, e.symm_apply_apply]
    let N : ℝ := (k + 2 : ℕ)
    have hNpos : 0 < N := by dsimp [N]; positivity
    let μ : stdSimplex ℝ (Fin (k + 2)) → ℝ := fun u =>
      N * Finset.univ.inf' Finset.univ_nonempty (fun j => u.1 j)
    have hμcont : Continuous μ :=
      continuous_const.mul (Continuous.finset_inf'_apply _ fun j _ =>
        (continuous_apply j).comp continuous_subtype_val)
    have hμ0 : ∀ u, 0 ≤ μ u := fun u => by
      refine mul_nonneg (le_of_lt hNpos) ?_
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => u.1 i)
      exact hj ▸ u.2.1 j
    have hμ_zero_of_B : ∀ u : B, μ u.1 = 0 := fun u => by
      rcases u.2 with ⟨j, hj⟩
      refine le_antisymm ?_ (hμ0 u.1)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hNpos)
        (hj ▸ Finset.inf'_le (fun i => u.1.1 i) (Finset.mem_univ j))
    let ptSimp : ∀ (u : stdSimplex ℝ (Fin (k + 2))) (lam : ℝ),
        0 ≤ lam → 0 ≤ (1 - lam) + lam * μ u → stdSimplex ℝ (Fin (k + 2)) :=
      fun u lam hlam hge =>
        ⟨fun j => (1 - lam) / N + lam * u.1 j,
         fun j => by
           have hmul : μ u / N ≤ u.1 j := by
             dsimp [μ]; rw [mul_div_cancel_left₀ _ (ne_of_gt hNpos)]
             exact Finset.inf'_le (fun i => u.1 i) (Finset.mem_univ j)
           have h1 : ((1 - lam) + lam * μ u) / N ≤ (1 - lam) / N + lam * u.1 j := by
             have : ((1 - lam) + lam * μ u) / N = (1 - lam) / N + lam * (μ u / N) := by ring
             rw [this]; linarith [mul_le_mul_of_nonneg_left hmul hlam]
           exact le_trans (div_nonneg hge (le_of_lt hNpos)) h1,
         by
           simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
             ← Finset.mul_sum, u.2.2, mul_one]
           change N * ((1 - lam) / N) + lam = 1
           rw [mul_div_cancel₀ _ (ne_of_gt hNpos)]; ring⟩
    let S1 : Set (stdSimplex ℝ (Fin (k + 2)) × unitInterval) :=
      Set.ofPred fun q => (q.2 : ℝ) ≤ 2 * μ q.1
    let S2 : Set (stdSimplex ℝ (Fin (k + 2)) × unitInterval) :=
      Set.ofPred fun q => 2 * μ q.1 ≤ (q.2 : ℝ)
    have h1_ge : ∀ q : S1,
        0 ≤ (1 - 2 / (2 - (q.1.2 : ℝ))) + 2 / (2 - (q.1.2 : ℝ)) * μ q.1.1 :=
      fun ⟨⟨u, t⟩, hle⟩ => by
        have hle' : (t : ℝ) ≤ 2 * μ u := hle
        have hd : 0 < 2 - (t : ℝ) := by linarith [t.2.2]
        have heq : (1 - 2 / (2 - (t : ℝ))) + 2 / (2 - (t : ℝ)) * μ u =
            (2 * μ u - (t : ℝ)) / (2 - (t : ℝ)) := by field_simp; ring
        rw [heq]; exact div_nonneg (by linarith) (le_of_lt hd)
    have h2_den : ∀ q : S2, 0 < 1 - μ q.1.1 := fun ⟨⟨u, t⟩, hle⟩ => by
      have hle' : 2 * μ u ≤ (t : ℝ) := hle
      linarith [t.2.2]
    have h2_ge : ∀ q : S2,
        0 ≤ (1 - 1 / (1 - μ q.1.1)) + 1 / (1 - μ q.1.1) * μ q.1.1 := fun q => by
      have hd := ne_of_gt (h2_den q)
      have : (1 - 1 / (1 - μ q.1.1)) + 1 / (1 - μ q.1.1) * μ q.1.1 = 0 := by field_simp; ring
      linarith
    have h2_inB : ∀ q : S2,
        ptSimp q.1.1 (1 / (1 - μ q.1.1)) (le_of_lt (one_div_pos.mpr (h2_den q))) (h2_ge q) ∈ B :=
      fun q => by
        obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => q.1.1.1 i)
        refine ⟨j, ?_⟩
        change (1 - 1 / (1 - μ q.1.1)) / N + 1 / (1 - μ q.1.1) * q.1.1.1 j = 0
        have hμj : q.1.1.1 j = μ q.1.1 / N := by
          dsimp [μ]; rw [hj, mul_div_cancel_left₀ _ (ne_of_gt hNpos)]
        rw [hμj]; have hd := ne_of_gt (h2_den q); have hN := ne_of_gt hNpos
        field_simp; ring
    let g1 : C(S1, Z) :=
      ⟨fun q => f (e.symm (ptSimp q.1.1 (2 / (2 - (q.1.2 : ℝ)))
        (div_nonneg (by norm_num) (by linarith [q.1.2.2.2])) (h1_ge q))),
       by
         have hlam : Continuous (fun q : S1 => 2 / (2 - (q.1.2 : ℝ))) :=
           continuous_const.div (continuous_const.sub (continuous_subtype_val.comp
             (continuous_snd.comp continuous_subtype_val))) (fun q => by linarith [q.1.2.2.2])
         exact f.continuous.comp (e.symm.continuous.comp ((continuous_pi fun j =>
           ((continuous_const.sub hlam).div_const N).add (hlam.mul
             ((continuous_apply j).comp (continuous_subtype_val.comp
               (continuous_fst.comp continuous_subtype_val))))).subtype_mk _))⟩
    let g2 : C(S2, Z) :=
      ⟨fun q => hBfun (⟨ptSimp q.1.1 (1 / (1 - μ q.1.1))
          (le_of_lt (one_div_pos.mpr (h2_den q))) (h2_ge q), h2_inB q⟩,
        clampI (((q.1.2 : ℝ) - 2 * μ q.1.1) / (1 - μ q.1.1))),
       by
         have hden : Continuous (fun q : S2 => 1 - μ q.1.1) :=
           continuous_const.sub (hμcont.comp (continuous_fst.comp continuous_subtype_val))
         have hlam : Continuous (fun q : S2 => 1 / (1 - μ q.1.1)) :=
           continuous_const.div hden (fun q => ne_of_gt (h2_den q))
         exact hBcont.comp ((((continuous_pi fun j =>
           ((continuous_const.sub hlam).div_const N).add (hlam.mul
             ((continuous_apply j).comp (continuous_subtype_val.comp
               (continuous_fst.comp continuous_subtype_val))))).subtype_mk _).subtype_mk _).prodMk
           (continuous_clampI.comp (((continuous_subtype_val.comp
             (continuous_snd.comp continuous_subtype_val)).sub (continuous_const.mul
             (hμcont.comp (continuous_fst.comp continuous_subtype_val)))).div hden
             (fun q => ne_of_gt (h2_den q)))))⟩
    let Hfn : stdSimplex ℝ (Fin (k + 2)) × unitInterval → Z := fun q =>
      if hq : (q.2 : ℝ) ≤ 2 * μ q.1 then g1 ⟨q, hq⟩ else g2 ⟨q, le_of_not_ge hq⟩
    have hHcont : Continuous Hfn := by
      have hSc1 : IsClosed S1 := isClosed_le (continuous_subtype_val.comp continuous_snd)
        (continuous_const.mul (hμcont.comp continuous_fst))
      have hSc2 : IsClosed S2 := isClosed_le (continuous_const.mul (hμcont.comp continuous_fst))
        (continuous_subtype_val.comp continuous_snd)
      rw [continuous_iff_isClosed]; intro F hF
      have hsplit : Hfn ⁻¹' F =
          ((↑) : S1 → _) '' (g1 ⁻¹' F) ∪ ((↑) : S2 → _) '' (g2 ⁻¹' F) := by
        ext q; constructor
        · intro hq
          have hqF : Hfn q ∈ F := hq
          by_cases hc : (q.2 : ℝ) ≤ 2 * μ q.1
          · exact Or.inl ⟨⟨q, hc⟩, by
              change g1 ⟨q, hc⟩ ∈ F; dsimp only [Hfn] at hqF; rwa [dif_pos hc] at hqF, rfl⟩
          · exact Or.inr ⟨⟨q, le_of_not_ge hc⟩, by
              change g2 ⟨q, le_of_not_ge hc⟩ ∈ F
              dsimp only [Hfn] at hqF; rwa [dif_neg hc] at hqF, rfl⟩
        · rintro (⟨⟨q, hc⟩, hq, rfl⟩ | ⟨⟨q, hc⟩, hq, rfl⟩)
          · have hqF : g1 ⟨q, hc⟩ ∈ F := hq
            have hc' : (q.2 : ℝ) ≤ 2 * μ q.1 := hc
            change Hfn q ∈ F; dsimp only [Hfn]; rw [dif_pos hc']; exact hqF
          · have hqF : g2 ⟨q, hc⟩ ∈ F := hq
            change Hfn q ∈ F
            by_cases hc' : (q.2 : ℝ) ≤ 2 * μ q.1
            · simp only [Hfn, dif_pos hc']
              have heq : (q.2 : ℝ) = 2 * μ q.1 := le_antisymm hc' hc
              have hlam_eq : 2 / (2 - (q.2 : ℝ)) = 1 / (1 - μ q.1) := by
                rw [heq]; have hd := ne_of_gt (h2_den ⟨q, hc⟩); field_simp
              have hcl0 : clampI (((q.2 : ℝ) - 2 * μ q.1) / (1 - μ q.1)) = 0 := by
                rw [heq, sub_self, zero_div]; exact clampI_of_le_zero le_rfl
              have hmatch : g2 ⟨q, hc⟩ = g1 ⟨q, hc'⟩ := by
                dsimp [g1, g2]; rw [hcl0, hB0]; congr 2; apply Subtype.ext; funext j
                change (1 - 1 / (1 - μ q.1)) / N + 1 / (1 - μ q.1) * q.1.1 j =
                  (1 - 2 / (2 - (q.2 : ℝ))) / N + 2 / (2 - (q.2 : ℝ)) * q.1.1 j
                rw [hlam_eq]
              exact hmatch ▸ hqF
            · simpa only [Hfn, dif_neg hc'] using hqF
      rw [hsplit]
      exact (hSc1.isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage g1.continuous)).union
        (hSc2.isClosedEmbedding_subtypeVal.isClosedMap _ (hF.preimage g2.continuous))
    refine ⟨(⟨Hfn, hHcont⟩ : C(_, Z)).comp ((e : C(_, _)).prodMap (.id _)),
      fun x => ?_, fun a t => ?_⟩
    · have hc : ((0 : unitInterval) : ℝ) ≤ 2 * μ (e x) := by
        rw [Set.Icc.coe_zero]; linarith [hμ0 (e x)]
      change Hfn (e x, 0) = f x; simp only [Hfn, dif_pos hc]; dsimp [g1]
      have hpt : ptSimp (e x) (2 / (2 - 0)) (by norm_num) (h1_ge ⟨(e x, 0), hc⟩) = e x := by
        apply Subtype.ext; funext j; simp [ptSimp]
      rw [hpt, e.symm_apply_apply]
    · let u : B := ⟨e (bdryMap a), hmap_inB a⟩
      have hμz : μ u.1 = 0 := hμ_zero_of_B u
      change Hfn (u.1, t) = h (a, t)
      rw [← hBagree a t]
      by_cases ht : (t : ℝ) = 0
      · have ht0 : t = 0 := Subtype.ext ht
        have hc : ((0 : unitInterval) : ℝ) ≤ 2 * μ u.1 := by rw [Set.Icc.coe_zero, hμz]; norm_num
        subst ht0; simp only [Hfn, dif_pos hc]; rw [hB0 u]; dsimp [g1]
        congr 2; apply Subtype.ext; funext j; simp [ptSimp]
      · have hnle : ¬ (t : ℝ) ≤ 2 * μ u.1 := by
          rw [hμz]; linarith [lt_of_le_of_ne t.2.1 (Ne.symm ht)]
        simp only [Hfn, dif_neg hnle]; dsimp [g2]; congr 1; apply Prod.ext
        · apply Subtype.ext; apply Subtype.ext; funext j; simp [ptSimp, hμz]; rfl
        · apply Subtype.ext; simp [hμz, clampI_of_mem t.2.1 t.2.2]

/-- Every subcomplex inclusion `A.ι : A ⟶ X` in `SSet.{0}` realizes to a map with `HasHEP`. -/
lemma hasHEP_toTop_subcomplex {X : SSet.{0}} (A : X.Subcomplex) :
    HasHEP (SSet.toTop.map A.ι) := by
  let sk : ℕ →o X.Subcomplex := SSet.skeletonOfMono A.ι
  let G : ℕ ⥤ SSet.{0} :=
    { obj := fun d => (sk d : SSet.{0})
      map := fun h => SSet.Subcomplex.homOfLE (sk.monotone (leOfHom h))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have hstep : ∀ d : ℕ, HasHEP ((G ⋙ SSet.toTop).map (homOfLE (Nat.le_succ d))) := fun d => by
    have hpo_top := (SSet.relativeCellComplexOfMono.isPushout A.ι d).map SSet.toTop
    refine HasHEP.of_pushout hpo_top ?_
    let ι := SSet.relativeCellComplexOfMono.Cell A.ι d
    let eB : (∐ fun _ : ι => SSet.toTop.obj (SSet.boundary.{0} d : SSet.{0})) ≅
        SSet.toTop.obj (SSet.relativeCellComplexOfMono.sigmaBoundary A.ι d) :=
      (PreservesCoproduct.iso SSet.toTop _).symm
    let eS : (∐ fun _ : ι => SSet.toTop.obj (Δ[d] : SSet.{0})) ≅
        SSet.toTop.obj (SSet.relativeCellComplexOfMono.sigmaStdSimplex A.ι d) :=
      (PreservesCoproduct.iso SSet.toTop _).symm
    refine HasHEP.of_arrow_iso eB eS ?_ (HasHEP.of_sigma _ fun _ => hasHEP_boundary d)
    refine Sigma.hom_ext _ _ fun c => ?_
    have h1 : Sigma.ι (fun _ : ι => SSet.toTop.obj (SSet.boundary.{0} d : SSet.{0})) c ≫
        Limits.Sigma.map (fun _ : ι => SSet.toTop.map (SSet.boundary.{0} d).ι) =
        SSet.toTop.map (SSet.boundary.{0} d).ι ≫
          Sigma.ι (fun _ : ι => SSet.toTop.obj (Δ[d] : SSet.{0})) c :=
      colimit.ι_desc _ (Discrete.mk c)
    rw [← Category.assoc, h1, Category.assoc]
    simp only [eB, eS, Iso.symm_hom, PreservesCoproduct.inv_hom]
    rw [Limits.ι_comp_sigmaComparison, ← Category.assoc (Sigma.ι _ c),
      Limits.ι_comp_sigmaComparison, ← SSet.toTop.map_comp, ← SSet.toTop.map_comp]
    exact congrArg SSet.toTop.map (SSet.relativeCellComplexOfMono.Cell.ι_l c).symm
  let cocG : Cocone G :=
    { pt := X
      ι := { app := fun d => (sk d).ι, naturality := fun _ _ _ => by simp [G] } }
  have htop : ∀ (k : SimplexCategoryᵒᵖ) (x : X.obj k), ∃ d, x ∈ (sk d).obj k := fun k x => by
    have : x ∈ (⨆ d, sk d).obj k := by rw [SSet.iSup_skeletonOfMono]; trivial
    simpa using this
  have hcolimG : IsColimit cocG :=
    { desc := fun s =>
        { app := fun k => TypeCat.ofHom fun x =>
            (s.ι.app (htop k x).choose).app k ⟨x, (htop k x).choose_spec⟩
          naturality := fun {k l} θ => by
            ext x
            let d1 := (htop k x).choose
            let d2 := (htop l (X.map θ x)).choose
            have h1 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (s.w (homOfLE (le_max_left d1 d2))) k)
              ⟨x, (htop k x).choose_spec⟩
            have h2 := ConcreteCategory.congr_hom
              (NatTrans.congr_app (s.w (homOfLE (le_max_right d1 d2))) l)
              ⟨X.map θ x, (htop l (X.map θ x)).choose_spec⟩
            exact h2.symm.trans ((ConcreteCategory.congr_hom
              ((s.ι.app (max d1 d2)).naturality θ) _).trans (congrArg (s.pt.map θ) h1)) }
      fac := fun s d => by
        ext k ⟨x, hx⟩
        let d0 := (htop k x).choose
        exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (s.w (homOfLE (le_max_right d d0))) k)
          ⟨x, (htop k x).choose_spec⟩).symm.trans
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (s.w (homOfLE (le_max_left d d0))) k) ⟨x, hx⟩)
      uniq := fun s m hm => by
        ext k x
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (hm (htop k x).choose) k)
          ⟨x, (htop k x).choose_spec⟩ }
  have hhep0 : HasHEP (SSet.toTop.map (sk 0).ι) :=
    HasHEP.of_nat_colimit (G ⋙ SSet.toTop) _ (isColimitOfPreserves SSet.toTop hcolimG) hstep
  have hsk0 : sk 0 = A := by
    rw [SSet.skeletonOfMono_zero]; ext m x; simp
  exact HasHEP.of_arrow_iso (SSet.toTop.mapIso (SSet.Subcomplex.eqToIso hsk0)) (Iso.refl _)
    (by simp only [Iso.refl_hom, Category.comp_id, Functor.mapIso_hom, ← SSet.toTop.map_comp]
        congr 1) hhep0

/-! ## Section 1B: Milnor realization, canonical coordinates, products, and compact exhaustion -/

structure Disc (α : Type) : Type where
  val : α

instance instTopDisc (α : Type) : TopologicalSpace (Disc α) := ⊥

instance instDiscreteDisc (α : Type) : DiscreteTopology (Disc α) := ⟨rfl⟩

def MilnorCell (X : SSet.{0}) : Type :=
  Σ p : ℕ, Disc (X _⦋p⦌) × stdSimplex ℝ (Fin (p + 1))

instance instTopMilnorCell (X : SSet.{0}) : TopologicalSpace (MilnorCell X) :=
  inferInstanceAs (TopologicalSpace (Σ p : ℕ, Disc (X _⦋p⦌) × stdSimplex ℝ (Fin (p + 1))))

def MilnorRel (X : SSet.{0}) (a b : MilnorCell X) : Prop :=
  ∃ (p q : ℕ) (θ : ⦋q⦌ ⟶ ⦋p⦌) (x : X _⦋p⦌) (v : stdSimplex ℝ (Fin (q + 1))),
    a = ⟨q, ⟨X.map θ.op x⟩, v⟩ ∧ b = ⟨p, ⟨x⟩, stdSimplex.map θ v⟩

def Milnor (X : SSet.{0}) : Type := Quot (MilnorRel X)

instance instTopMilnor (X : SSet.{0}) : TopologicalSpace (Milnor X) :=
  inferInstanceAs (TopologicalSpace (Quot (MilnorRel X)))

def milnorMk (X : SSet.{0}) (p : ℕ) (x : X _⦋p⦌) : C(stdSimplex ℝ (Fin (p + 1)), Milnor X) :=
  ⟨fun u => Quot.mk _ ⟨p, ⟨x⟩, u⟩,
   continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_const.prodMk continuous_id))⟩

lemma milnorMk_map (X : SSet.{0}) {p q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) (x : X _⦋p⦌)
    (v : stdSimplex ℝ (Fin (q + 1))) :
    milnorMk X q (X.map θ.op x) v = milnorMk X p x (stdSimplex.map θ v) :=
  Quot.sound ⟨p, q, θ, x, v, rfl, rfl⟩

def milnorLift {X : SSet.{0}} {Z : Type} [TopologicalSpace Z]
    (f : ∀ (p : ℕ) (_ : X _⦋p⦌), C(stdSimplex ℝ (Fin (p + 1)), Z))
    (hf : ∀ {p q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) (y : X _⦋p⦌) (v : stdSimplex ℝ (Fin (q + 1))),
      f q (X.map θ.op y) v = f p y (stdSimplex.map θ v)) :
    C(Milnor X, Z) :=
  ⟨Quot.lift (fun c => f c.1 c.2.1.val c.2.2)
     (fun _ _ ⟨_, _, θ, y, v, ha, hb⟩ => by subst ha; subst hb; exact hf θ y v),
   continuous_quot_lift _ (continuous_sigma fun p =>
     continuous_prod_of_discrete_left.mpr fun a => (f p a.val).continuous)⟩

lemma isClosed_milnor_iff (X : SSet.{0}) (S : Set (Milnor X)) :
    IsClosed S ↔ ∀ (p : ℕ) (x : X _⦋p⦌), IsClosed (milnorMk X p x ⁻¹' S) := by
  refine ⟨fun hS p x => hS.preimage (milnorMk X p x).continuous, fun h => ?_⟩
  rw [← isOpen_compl_iff]
  exact isOpen_sigma_iff.mpr fun p => isOpen_prod_iff.mpr fun x u hxu =>
    ⟨{x}, (milnorMk X p x.val ⁻¹' S)ᶜ, isOpen_discrete _, (h p x.val).isOpen_compl,
      Set.mem_singleton x, hxu, fun ⟨x', _⟩ ⟨hx', hu'⟩ => by
        rcases Set.mem_singleton_iff.mp hx' with rfl; exact hu'⟩

noncomputable def phiMap (X : SSet.{0}) (p : ℕ) (x : X _⦋p⦌) :
    C(stdSimplex ℝ (Fin (p + 1)), |X|) :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm x)).hom.comp ((⦋p⦌).toTopHomeo.symm : C(_, _))

lemma yonedaEquiv_symm_app_eq {X : SSet.{0}} {p q : ℕ} (x : X _⦋p⦌) (θ : ⦋q⦌ ⟶ ⦋p⦌) :
    (SSet.yonedaEquiv.symm x).app (op ⦋q⦌) (SSet.stdSimplex.objEquiv.symm θ) =
      X.map θ.op x := by
  have hid : (SSet.yonedaEquiv.symm x).app (op ⦋p⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) = x :=
    SSet.yonedaEquiv.apply_symm_apply x
  have hθ : SSet.stdSimplex.objEquiv.symm θ =
      (Δ[p] : SSet.{0}).map θ.op (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) := by
    apply SSet.stdSimplex.objEquiv.injective; ext r : 3; rfl
  rw [hθ]
  exact (ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm x).naturality θ.op) _).trans
    (congrArg (X.map θ.op) hid)

lemma yonedaEquiv_symm_map_eq {X : SSet.{0}} {p q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) (x : X _⦋p⦌) :
    SSet.yonedaEquiv.symm (X.map θ.op x) =
      SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm x := by
  apply SSet.yonedaEquiv.injective
  have h1 := SSet.yonedaEquiv.apply_symm_apply (X.map θ.op x)
  rw [h1, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  exact (yonedaEquiv_symm_app_eq x θ).symm

lemma phiMap_map (X : SSet.{0}) {p q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) (x : X _⦋p⦌)
    (v : stdSimplex ℝ (Fin (q + 1))) :
    phiMap X q (X.map θ.op x) v = phiMap X p x (stdSimplex.map θ v) := by
  change SSet.toTop.map (SSet.yonedaEquiv.symm (X.map θ.op x)) ((⦋q⦌).toTopHomeo.symm v) =
    SSet.toTop.map (SSet.yonedaEquiv.symm x) ((⦋p⦌).toTopHomeo.symm (stdSimplex.map θ v))
  rw [yonedaEquiv_symm_map_eq, SSet.toTop.map_comp]
  change SSet.toTop.map (SSet.yonedaEquiv.symm x)
    (SSet.toTop.map (SSet.stdSimplex.map θ) ((⦋q⦌).toTopHomeo.symm v)) = _
  rw [← SimplexCategory.toTopHomeo_symm_naturality_apply θ v]

noncomputable def milnorToTop (X : SSet.{0}) : C(Milnor X, |X|) :=
  milnorLift (phiMap X) (fun θ x v => phiMap_map X θ x v)

noncomputable def milnorNatApp (X : SSet.{0}) :
    ∀ m : SimplexCategory, X.obj (op m) → (TopCat.toSSet.obj (TopCat.of (Milnor X))).obj (op m) :=
  SimplexCategory.rec fun m x =>
    ((TopCat.of (Milnor X)).toSSetObjEquiv (op ⦋m⦌)).symm (milnorMk X m x)

noncomputable def milnorNatTrans (X : SSet.{0}) :
    X ⟶ TopCat.toSSet.obj (TopCat.of (Milnor X)) where
  app m := TypeCat.ofHom (milnorNatApp X m.unop)
  naturality := fun {m n} θ => by
    induction m using Opposite.rec with | op m =>
    induction n using Opposite.rec with | op n =>
    induction m using SimplexCategory.rec with | _ m =>
    induction n using SimplexCategory.rec with | _ n =>
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    change milnorNatApp X ⦋n⦌ (X.map θ x) =
      (TopCat.toSSet.obj (TopCat.of (Milnor X))).map θ.unop.op (milnorNatApp X ⦋m⦌ x)
    dsimp only [milnorNatApp, SimplexCategory.rec]
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    exact congrArg ((TopCat.of (Milnor X)).toSSetObjEquiv (op ⦋n⦌)).symm
      (ContinuousMap.ext fun v => milnorMk_map X θ.unop x v)

noncomputable def milnorHomeo (X : SSet.{0}) : Milnor X ≃ₜ |X| where
  toFun := milnorToTop X
  invFun := ((sSetTopAdj.homEquiv X (TopCat.of (Milnor X))).symm (milnorNatTrans X)).hom
  left_inv z := by
    let invMor : |X| ⟶ TopCat.of (Milnor X) :=
      (sSetTopAdj.homEquiv X (TopCat.of (Milnor X))).symm (milnorNatTrans X)
    refine @Quot.ind _ _ (fun w => invMor (milnorToTop X w) = w) (fun ⟨p, ⟨x⟩, u⟩ => ?_) z
    have hadj : SSet.toTop.map (SSet.yonedaEquiv.symm x) ≫ invMor =
        TopCat.ofHom ((milnorMk X p x).comp ((⦋p⦌).toTopHomeo : C(_, _))) := by
      apply (sSetTopAdj.homEquiv (Δ[p] : SSet.{0}) (TopCat.of (Milnor X))).injective
      rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
      apply ((TopCat.of (Milnor X)).toSSetObjEquiv (op ⦋p⦌)).injective
      ext v : 1
      have hl : ((TopCat.of (Milnor X)).toSSetObjEquiv (op ⦋p⦌)
          ((milnorNatTrans X).app (op ⦋p⦌) x)) v = milnorMk X p x v := by
        dsimp [milnorNatTrans, milnorNatApp]; rw [Equiv.apply_symm_apply]
      have hr : ((TopCat.of (Milnor X)).toSSetObjEquiv (op ⦋p⦌)
          (SSet.yonedaEquiv ((sSetTopAdj.homEquiv Δ[p] (TopCat.of (Milnor X)))
            (TopCat.ofHom ((milnorMk X p x).comp (⦋p⦌).toTopHomeo))))) v =
          milnorMk X p x ((⦋p⦌).toTopHomeo
            (SSet.toTop.map (SSet.stdSimplex.map (𝟙 ⦋p⦌)) ((⦋p⦌).toTopHomeo.symm v))) := rfl
      have hid : SSet.stdSimplex.map (𝟙 ⦋p⦌) = 𝟙 (Δ[p] : SSet.{0}) := SSet.stdSimplex.map_id ⦋p⦌
      rw [hl, hr, hid, SSet.toTop.map_id]
      exact congrArg (milnorMk X p x) ((⦋p⦌).toTopHomeo.apply_symm_apply v).symm
    change (SSet.toTop.map (SSet.yonedaEquiv.symm x) ≫ invMor) ((⦋p⦌).toTopHomeo.symm u) =
      milnorMk X p x u
    rw [hadj]
    exact congrArg (milnorMk X p x) ((⦋p⦌).toTopHomeo.apply_symm_apply u)
  right_inv y := by
    let invMor : |X| ⟶ TopCat.of (Milnor X) :=
      (sSetTopAdj.homEquiv X (TopCat.of (Milnor X))).symm (milnorNatTrans X)
    suffices hri_mor : invMor ≫ TopCat.ofHom (milnorToTop X) = 𝟙 |X| from
      ConcreteCategory.congr_hom hri_mor y
    apply (sSetTopAdj.homEquiv X |X|).injective
    rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
    apply NatTrans.ext; funext ⟨m⟩
    induction m using SimplexCategory.rec with | _ m =>
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply (|X|.toSSetObjEquiv (op ⦋m⦌)).injective
    ext v : 1
    change milnorToTop X (milnorMk X m x v) = phiMap X m x v
    rfl
  continuous_toFun := (milnorToTop X).continuous
  continuous_invFun :=
    ((sSetTopAdj.homEquiv X (TopCat.of (Milnor X))).symm (milnorNatTrans X)).hom.continuous

lemma milnorHomeo_mk (X : SSet.{0}) (p : ℕ) (x : X _⦋p⦌) (u : stdSimplex ℝ (Fin (p + 1))) :
    milnorHomeo X (milnorMk X p x u) = phiMap X p x u := rfl

def milnorMap {X Y : SSet.{0}} (f : X ⟶ Y) : C(Milnor X, Milnor Y) :=
  milnorLift (fun p x => milnorMk Y p (f.app (op ⦋p⦌) x)) fun θ x v => by
    have hnat : f.app _ (X.map θ.op x) = Y.map θ.op (f.app _ x) :=
      ConcreteCategory.congr_hom (f.naturality θ.op) x
    rw [hnat]; exact milnorMk_map Y θ _ v

lemma milnorHomeo_naturality {X Y : SSet.{0}} (f : X ⟶ Y) (z : Milnor X) :
    milnorHomeo Y (milnorMap f z) = SSet.toTop.map f (milnorHomeo X z) := by
  refine @Quot.ind _ _
    (fun w => milnorHomeo Y (milnorMap f w) = SSet.toTop.map f (milnorHomeo X w))
    (fun ⟨p, ⟨x⟩, u⟩ => ?_) z
  have hy : SSet.yonedaEquiv.symm (f.app (op ⦋p⦌) x) = SSet.yonedaEquiv.symm x ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv.apply_symm_apply]
  change SSet.toTop.map (SSet.yonedaEquiv.symm (f.app (op ⦋p⦌) x)) ((⦋p⦌).toTopHomeo.symm u) =
    SSet.toTop.map f (SSet.toTop.map (SSet.yonedaEquiv.symm x) ((⦋p⦌).toTopHomeo.symm u))
  rw [hy, SSet.toTop.map_comp]; rfl

lemma isClosed_toTop_iff (X : SSet.{0}) (S : Set |X|) :
    IsClosed S ↔ ∀ (p : ℕ) (x : X _⦋p⦌), IsClosed (phiMap X p x ⁻¹' S) := by
  rw [← (milnorHomeo X).isClosed_preimage, isClosed_milnor_iff]; rfl

/-! ### Unique interior non-degenerate representation -/

abbrev IntSimplex (p : ℕ) : Type :=
  Subtype fun u : stdSimplex ℝ (Fin (p + 1)) => ∀ i : Fin (p + 1), 0 < u.1 i

abbrev CanonCell (X : SSet.{0}) : Type :=
  Σ p : ℕ, X.nonDegenerate p × IntSimplex p

noncomputable def simplexSupp {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) : Finset (Fin (p + 1)) :=
  Finset.univ.filter fun i => 0 < u.1 i

lemma simplexSupp_nonempty {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) :
    (simplexSupp u).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∀ i : Fin (p + 1), u.1 i = 0 := fun i => by
    refine le_antisymm (not_lt.mp fun hi => ?_) (u.2.1 i)
    have : i ∈ simplexSupp u := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [h] at this; exact Finset.notMem_empty i this
  have h1 := u.2.2
  simp [h0] at h1

lemma simplexSupp_card_eq {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) :
    (simplexSupp u).card = (simplexSupp u).card - 1 + 1 := by
  have := (simplexSupp_nonempty u).card_pos; omega

lemma stdSimplex_map_apply {q p : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) (v : stdSimplex ℝ (Fin (q + 1)))
    (i : Fin (p + 1)) :
    (stdSimplex.map θ v).1 i =
      ∑ j ∈ Finset.univ.filter (fun j => θ.toOrderHom j = i), v.1 j :=
  FunOnFinite.linearMap_apply_apply ℝ ℝ θ.toOrderHom v.1 i

noncomputable def suppIncl {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) :
    ⦋(simplexSupp u).card - 1⦌ ⟶ ⦋p⦌ :=
  SimplexCategory.Hom.mk ((simplexSupp u).orderEmbOfFin (simplexSupp_card_eq u)).toOrderHom

lemma strictMono_eqToHom {a b : ℕ} (h : a = b) :
    StrictMono (eqToHom (show ⦋a⦌ = ⦋b⦌ by rw [h])).toOrderHom := by
  subst h; exact fun _ _ hlt => hlt

lemma suppIncl_eq_eqToHom {k : ℕ} (v : IntSimplex k)
    (hcard : (simplexSupp v.1).card - 1 = k) :
    suppIncl v.1 = eqToHom (by rw [hcard]) := by
  apply SimplexCategory.Hom.ext; apply OrderHom.ext
  have hc1 : (simplexSupp v.1).card - 1 + 1 = k + 1 := congrArg (· + 1) hcard
  have hsi : StrictMono (suppIncl v.1).toOrderHom :=
    ((simplexSupp v.1).orderEmbOfFin (simplexSupp_card_eq v.1)).strictMono
  have he : StrictMono
      (eqToHom (show ⦋(simplexSupp v.1).card - 1⦌ = ⦋k⦌ by rw [hcard])).toOrderHom :=
    strictMono_eqToHom hcard
  have h1 : StrictMono (fun r : Fin (k + 1) =>
      (suppIncl v.1).toOrderHom (Fin.cast hc1.symm r)) :=
    fun _ _ h => hsi (Fin.lt_def.mpr h)
  have h2 : StrictMono (fun r : Fin (k + 1) =>
      (eqToHom (show ⦋(simplexSupp v.1).card - 1⦌ = ⦋k⦌ by rw [hcard])).toOrderHom
        (Fin.cast hc1.symm r)) :=
    fun _ _ h => he (Fin.lt_def.mpr h)
  have heq : (fun r : Fin (k + 1) => (suppIncl v.1).toOrderHom (Fin.cast hc1.symm r)) =
      (fun r : Fin (k + 1) =>
        (eqToHom (show ⦋(simplexSupp v.1).card - 1⦌ = ⦋k⦌ by rw [hcard])).toOrderHom
          (Fin.cast hc1.symm r)) := by
    rw [← StrictMono.range_inj h1 h2]
    have hsurj : ∀ (f : Fin (k + 1) → Fin (k + 1)), StrictMono f → Set.range f = Set.univ :=
      fun f hf => Set.range_eq_univ.mpr
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf.injective, rfl⟩).2
    rw [hsurj _ h1, hsurj _ h2]
  funext r
  simpa using congrFun heq (Fin.cast hc1 r)

noncomputable def suppInt {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) :
    IntSimplex ((simplexSupp u).card - 1) :=
  let emb := (simplexSupp u).orderEmbOfFin (simplexSupp_card_eq u)
  have hemb : ∀ r, emb r ∈ simplexSupp u :=
    fun r => Finset.orderEmbOfFin_mem (simplexSupp u) (simplexSupp_card_eq u) r
  ⟨⟨fun r => u.1 (emb r), fun r => u.2.1 (emb r), by
      have hsum : ∑ r : Fin ((simplexSupp u).card - 1 + 1), u.1 (emb r) =
          ∑ i ∈ simplexSupp u, u.1 i := by
        refine Finset.sum_bij (fun r _ => emb r) (fun r _ => hemb r)
          (fun _ _ _ _ h => emb.injective h) (fun i hi => ?_) (fun _ _ => rfl)
        have hmem : i ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin (simplexSupp u) (simplexSupp_card_eq u)]
          exact Finset.mem_coe.mpr hi
        rcases hmem with ⟨r, rfl⟩
        exact ⟨r, Finset.mem_univ r, rfl⟩
      rw [hsum, ← u.2.2]
      refine Finset.sum_subset (f := u.1) (Finset.subset_univ (simplexSupp u))
        fun i _ hi => ?_
      simp only [simplexSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (u.2.1 i)⟩,
   fun r => (Finset.mem_filter.mp (hemb r)).2⟩

lemma stdSimplex_map_suppIncl {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) :
    stdSimplex.map (suppIncl u) (suppInt u).1 = u := by
  let emb := (simplexSupp u).orderEmbOfFin (simplexSupp_card_eq u)
  apply Subtype.ext; funext i
  rw [stdSimplex_map_apply]
  by_cases hi : i ∈ simplexSupp u
  · have hmem : i ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin (simplexSupp u) (simplexSupp_card_eq u)]; exact hi
    rcases hmem with ⟨r, rfl⟩
    refine Finset.sum_eq_single r (fun r' hr' hne => ?_) (fun hnr => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
      exact (hne (emb.injective hr')).elim
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnr
      exact (hnr rfl).elim
  · have h0 : u.1 i = 0 := by
      simp only [simplexSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi (u.2.1 i)
    rw [h0]; refine Finset.sum_eq_zero fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact (hi (hr ▸ Finset.orderEmbOfFin_mem (simplexSupp u) (simplexSupp_card_eq u) r)).elim

lemma intSimplex_map_epi {r k : ℕ} (π : ⦋r⦌ ⟶ ⦋k⦌) [Epi π] (u : IntSimplex r) :
    ∀ i : Fin (k + 1), 0 < (stdSimplex.map π u.1).1 i := fun i => by
  rw [stdSimplex_map_apply]
  obtain ⟨j, rfl⟩ := (SimplexCategory.epi_iff_surjective.mp ‹Epi π›) i
  exact Finset.sum_pos' (fun a _ => u.1.2.1 a)
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩, u.2 j⟩

noncomputable def cellCanon (X : SSet.{0}) (c : MilnorCell X) : CanonCell X :=
  let r := (simplexSupp c.2.2).card - 1
  let x' : X _⦋r⦌ := X.map (suppIncl c.2.2).op c.2.1.val
  let hnd := X.exists_nonDegenerate x'
  let k : ℕ := hnd.choose
  let π : ⦋r⦌ ⟶ ⦋k⦌ := hnd.choose_spec.choose
  haveI : Epi π := hnd.choose_spec.choose_spec.choose
  let y : X.nonDegenerate k := hnd.choose_spec.choose_spec.choose_spec.choose
  ⟨k, y, ⟨stdSimplex.map π (suppInt c.2.2).1, intSimplex_map_epi π (suppInt c.2.2)⟩⟩

lemma stdSimplex_map_comp_apply {a b c : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (g : ⦋b⦌ ⟶ ⦋c⦌)
    (v : stdSimplex ℝ (Fin (a + 1))) :
    stdSimplex.map (f ≫ g) v = stdSimplex.map g (stdSimplex.map f v) := by
  apply Subtype.ext; funext i
  simp only [stdSimplex_map_apply, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
    Function.comp_apply, Finset.sum_filter]
  have hpush : ∀ j : Fin (b + 1),
      (if g.toOrderHom j = i then ∑ r : Fin (a + 1), if f.toOrderHom r = j then v.1 r else 0
       else 0) =
      ∑ r : Fin (a + 1), if g.toOrderHom j = i ∧ f.toOrderHom r = j then v.1 r else 0 := by
    intro j; split_ifs with h <;> simp [h]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : g.toOrderHom (f.toOrderHom j) = i
  · rw [if_pos h]
    have hs := Finset.sum_eq_single
      (f := fun k : Fin (b + 1) => if g.toOrderHom k = i ∧ f.toOrderHom j = k then v.1 j else 0)
      (f.toOrderHom j)
      (fun k _ hk => if_neg fun h' => hk h'.2.symm)
      (fun hk => absurd (Finset.mem_univ _) hk)
    dsimp only at hs
    rw [hs, if_pos ⟨h, rfl⟩]
  · rw [if_neg h]
    refine (Finset.sum_eq_zero
      (f := fun k : Fin (b + 1) => if g.toOrderHom k = i ∧ f.toOrderHom j = k then v.1 j else 0)
      fun k _ => ?_).symm
    exact if_neg fun h' : g.toOrderHom k = i ∧ f.toOrderHom j = k => h (h'.2 ▸ h'.1)

lemma stdSimplex_map_eqToHom_cancel {a b : ℕ} (h : a = b) (v : stdSimplex ℝ (Fin (a + 1))) :
    stdSimplex.map (eqToHom (show ⦋b⦌ = ⦋a⦌ by rw [h]))
      (stdSimplex.map (eqToHom (show ⦋a⦌ = ⦋b⦌ by rw [h])) v) = v := by
  subst h; apply Subtype.ext; funext i; simp

lemma cellCanon_exists (X : SSet.{0}) {p : ℕ} (x : X _⦋p⦌) (u : stdSimplex ℝ (Fin (p + 1))) :
    ∃ (k : ℕ) (π : ⦋(simplexSupp u).card - 1⦌ ⟶ ⦋k⦌) (hπ : Epi π) (y : X.nonDegenerate k),
      X.map π.op y.1 = X.map (suppIncl u).op x ∧
      cellCanon X ⟨p, ⟨x⟩, u⟩ =
        ⟨k, y, ⟨stdSimplex.map π (suppInt u).1, @intSimplex_map_epi _ _ π hπ (suppInt u)⟩⟩ := by
  let x' := X.map (suppIncl u).op x
  let hnd := X.exists_nonDegenerate x'
  exact ⟨hnd.choose, hnd.choose_spec.choose, hnd.choose_spec.choose_spec.choose,
    hnd.choose_spec.choose_spec.choose_spec.choose,
    hnd.choose_spec.choose_spec.choose_spec.choose_spec.symm, rfl⟩

lemma cellCanon_spec (X : SSet.{0}) {p : ℕ} (x : X _⦋p⦌) (u : stdSimplex ℝ (Fin (p + 1)))
    {k : ℕ} (π : ⦋(simplexSupp u).card - 1⦌ ⟶ ⦋k⦌) [Epi π] (y : X.nonDegenerate k)
    (hy : X.map π.op y.1 = X.map (suppIncl u).op x) :
    cellCanon X ⟨p, ⟨x⟩, u⟩ =
      ⟨k, y, ⟨stdSimplex.map π (suppInt u).1, intSimplex_map_epi π (suppInt u)⟩⟩ := by
  obtain ⟨k₀, π₀, hπ₀, y₀, hy₀, hdef⟩ := cellCanon_exists X x u
  rw [hdef]
  have hk : k₀ = k :=
    X.unique_nonDegenerate_dim _ (f₁ := π₀) (f₂ := π) (y₁ := y₀) (y₂ := y) hy₀.symm hy.symm
  subst hk
  have hyeq : y₀ = y :=
    X.unique_nonDegenerate_simplex _ (f₁ := π₀) (f₂ := π) (y₁ := y₀) (y₂ := y) hy₀.symm hy.symm
  have hπeq : π₀ = π :=
    X.unique_nonDegenerate_map _ (f₁ := π₀) (f₂ := π) (y₁ := y₀) (y₂ := y) hy₀.symm hy.symm
  subst hyeq; subst hπeq; rfl

lemma cellCanon_rel (X : SSet.{0}) {a b : MilnorCell X} (hr : MilnorRel X a b) :
    cellCanon X a = cellCanon X b := by
  rcases hr with ⟨p, q, θ, x, w, rfl, rfl⟩
  let u := stdSimplex.map θ w
  have hsupp : simplexSupp u = (simplexSupp w).image θ.toOrderHom := by
    ext i; simp only [simplexSupp, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, u, stdSimplex_map_apply]
    constructor
    · intro hpos
      obtain ⟨j, hj, hwj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpos)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨j, lt_of_le_of_ne (w.2.1 j) (Ne.symm hwj), hj⟩
    · rintro ⟨j, hwj, rfl⟩
      exact Finset.sum_pos' (fun a _ => w.2.1 a)
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩, hwj⟩
  let embW := (simplexSupp w).orderEmbOfFin (simplexSupp_card_eq w)
  let embU := (simplexSupp u).orderEmbOfFin (simplexSupp_card_eq u)
  have hembW : ∀ r, embW r ∈ simplexSupp w :=
    fun r => Finset.orderEmbOfFin_mem (simplexSupp w) (simplexSupp_card_eq w) r
  have hembU : ∀ s, embU s ∈ simplexSupp u :=
    fun s => Finset.orderEmbOfFin_mem (simplexSupp u) (simplexSupp_card_eq u) s
  have hmemU : ∀ r, θ.toOrderHom (embW r) ∈ Set.range embU := fun r => by
    rw [Finset.range_orderEmbOfFin (simplexSupp u) (simplexSupp_card_eq u), hsupp]
    exact Finset.mem_image_of_mem _ (hembW r)
  let ρfun : Fin ((simplexSupp w).card - 1 + 1) → Fin ((simplexSupp u).card - 1 + 1) :=
    fun r => (hmemU r).choose
  have hρ : ∀ r, embU (ρfun r) = θ.toOrderHom (embW r) := fun r => (hmemU r).choose_spec
  let ρ : ⦋(simplexSupp w).card - 1⦌ ⟶ ⦋(simplexSupp u).card - 1⦌ :=
    SimplexCategory.Hom.mk
      { toFun := ρfun
        monotone' := fun r₁ r₂ hle => embU.le_iff_le.mp
          ((hρ r₁).symm ▸ (hρ r₂).symm ▸ θ.toOrderHom.monotone (embW.monotone hle)) }
  have hρ_surj : Function.Surjective ρ.toOrderHom := fun s => by
    have hs : embU s ∈ (simplexSupp w).image θ.toOrderHom := hsupp ▸ hembU s
    rcases Finset.mem_image.mp hs with ⟨j, hj, hθj⟩
    have hjr : j ∈ Set.range embW := by
      rw [Finset.range_orderEmbOfFin (simplexSupp w) (simplexSupp_card_eq w)]; exact hj
    rcases hjr with ⟨r, rfl⟩
    exact ⟨r, embU.injective ((hρ r).trans hθj)⟩
  have : Epi ρ := SimplexCategory.epi_iff_surjective.mpr hρ_surj
  have hcomm : ρ ≫ suppIncl u = suppIncl w ≫ θ := by ext r : 3; exact hρ r
  have hmap_ρ : stdSimplex.map ρ (suppInt w).1 = (suppInt u).1 := by
    apply Subtype.ext; funext s
    rw [stdSimplex_map_apply]
    have hrhs : (suppInt u).1.1 s = (stdSimplex.map θ w).1 (embU s) := rfl
    rw [hrhs, stdSimplex_map_apply]
    have hdrop0 : ∑ j ∈ Finset.univ.filter (fun j => θ.toOrderHom j = embU s), w.1 j =
        ∑ j ∈ (simplexSupp w).filter (fun j => θ.toOrderHom j = embU s), w.1 j :=
      (Finset.sum_subset (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ j,
          (Finset.mem_filter.mp hj).2⟩) fun j hj hnj => by
        have h1 := (Finset.mem_filter.mp hj).2
        have hnw : j ∉ simplexSupp w := fun hw => hnj (Finset.mem_filter.mpr ⟨hw, h1⟩)
        simp only [simplexSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnw
        exact le_antisymm hnw (w.2.1 j)).symm
    rw [hdrop0]
    refine Finset.sum_bij (fun r _ => embW r)
      (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact ⟨hembW r, (hρ r).symm.trans (congrArg embU hr)⟩)
      (fun _ _ _ _ h => embW.injective h)
      (fun j hj => ?_) (fun _ _ => rfl)
    rcases Finset.mem_filter.mp hj with ⟨hjw, hθj⟩
    have hjr : j ∈ Set.range embW := by
      rw [Finset.range_orderEmbOfFin (simplexSupp w) (simplexSupp_card_eq w)]; exact hjw
    rcases hjr with ⟨r, rfl⟩
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, embU.injective ((hρ r).trans hθj)⟩, rfl⟩
  obtain ⟨k, π, hπ, y, hy⟩ := X.exists_nonDegenerate (X.map (suppIncl u).op x)
  rw [cellCanon_spec X x u π y hy.symm]
  have : Epi (ρ ≫ π) := epi_comp ρ π
  have hyw : X.map (ρ ≫ π).op y.1 = X.map (suppIncl w).op (X.map θ.op x) := by
    rw [op_comp, Functor.map_comp_apply, ← hy, ← Functor.map_comp_apply, ← op_comp, hcomm,
      op_comp, Functor.map_comp_apply]
  rw [cellCanon_spec X (X.map θ.op x) w (ρ ≫ π) y hyw]
  congr 2; apply Subtype.ext
  exact (stdSimplex_map_comp_apply ρ π (suppInt w).1).trans
    (congrArg (stdSimplex.map π) hmap_ρ)

noncomputable def canonRep (X : SSet.{0}) : Milnor X → CanonCell X :=
  Quot.lift (cellCanon X) fun _ _ => cellCanon_rel X

def canonEmbed (X : SSet.{0}) (c : CanonCell X) : Milnor X :=
  milnorMk X c.1 c.2.1.1 c.2.2.1

lemma canonEmbed_canonRep (X : SSet.{0}) (z : Milnor X) :
    canonEmbed X (canonRep X z) = z := by
  refine @Quot.ind _ _ (fun w => canonEmbed X (canonRep X w) = w) (fun ⟨p, ⟨x⟩, u⟩ => ?_) z
  obtain ⟨k, π, _, y, hy, hdef⟩ := cellCanon_exists X x u
  change canonEmbed X (cellCanon X ⟨p, ⟨x⟩, u⟩) = milnorMk X p x u
  rw [hdef]; dsimp [canonEmbed]
  rw [← milnorMk_map X π y.1 (suppInt u).1, hy, milnorMk_map X (suppIncl u) x (suppInt u).1,
    stdSimplex_map_suppIncl]

lemma canonRep_of_int_nd (X : SSet.{0}) {k : ℕ} (y : X.nonDegenerate k) (v : IntSimplex k) :
    canonRep X (milnorMk X k y.1 v.1) = ⟨k, y, v⟩ := by
  have hsupp : simplexSupp v.1 = Finset.univ :=
    Finset.eq_univ_of_forall fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ i, v.2 i⟩
  have hcard : (simplexSupp v.1).card - 1 = k := by rw [hsupp, Finset.card_fin]; omega
  let e : ⦋(simplexSupp v.1).card - 1⦌ ⟶ ⦋k⦌ := eqToHom (by rw [hcard])
  have hinc : suppIncl v.1 = e := suppIncl_eq_eqToHom v hcard
  have : Epi e := inferInstance
  have hy : X.map e.op y.1 = X.map (suppIncl v.1).op y.1 := by rw [hinc]
  change cellCanon X ⟨k, ⟨y.1⟩, v.1⟩ = ⟨k, y, v⟩
  rw [cellCanon_spec X y.1 v.1 e y hy]
  congr 2; apply Subtype.ext
  have : stdSimplex.map e (suppInt v.1).1 = stdSimplex.map (suppIncl v.1) (suppInt v.1).1 :=
    congrArg (fun φ : ⦋(simplexSupp v.1).card - 1⦌ ⟶ ⦋k⦌ =>
      stdSimplex.map φ (suppInt v.1).1) hinc.symm
  exact this.trans (stdSimplex_map_suppIncl v.1)

lemma canonRep_injective (X : SSet.{0}) : Function.Injective (canonRep X) :=
  Function.LeftInverse.injective (canonEmbed_canonRep X)

lemma toTop_map_injective_of_mono {A X : SSet.{0}} (f : A ⟶ X) [Mono f] :
    Function.Injective (SSet.toTop.map f) := by
  intro a₁ a₂ h
  obtain ⟨z₁, rfl⟩ := (milnorHomeo A).surjective a₁
  obtain ⟨z₂, rfl⟩ := (milnorHomeo A).surjective a₂
  rw [← milnorHomeo_naturality, ← milnorHomeo_naturality] at h
  have hm : milnorMap f z₁ = milnorMap f z₂ := (milnorHomeo X).injective h
  congr 1; apply canonRep_injective A
  have hpush : ∀ (z : Milnor A) {k : ℕ} (y : A.nonDegenerate k) (v : IntSimplex k),
      canonRep A z = ⟨k, y, v⟩ →
      canonRep X (milnorMap f z) =
        ⟨k, ⟨f.app (op ⦋k⦌) y.1, (SSet.nonDegenerate_iff_of_mono f y.1).mpr y.2⟩, v⟩ :=
    fun z {k} y v hz => by
      rw [← canonEmbed_canonRep A z, hz]; dsimp [canonEmbed]
      exact canonRep_of_int_nd X
        ⟨f.app (op ⦋_⦌) y.1, (SSet.nonDegenerate_iff_of_mono f y.1).mpr y.2⟩ v
  rcases hz₁ : canonRep A z₁ with ⟨k₁, y₁, v₁⟩
  rcases hz₂ : canonRep A z₂ with ⟨k₂, y₂, v₂⟩
  have hc := (hpush z₁ y₁ v₁ hz₁).symm.trans ((congrArg (canonRep X) hm).trans (hpush z₂ y₂ v₂ hz₂))
  have hk : k₁ = k₂ := congrArg Sigma.fst hc
  subst hk
  have hpair := Prod.mk.inj (eq_of_heq (Sigma.mk.inj hc).2)
  have hinj : Function.Injective (f.app (op ⦋k₁⦌)) :=
    (mono_iff_injective (f.app (op ⦋k₁⦌))).mp inferInstance
  rw [show y₁ = y₂ from Subtype.ext (hinj (congrArg Subtype.val hpair.1)), hpair.2]

/-! ### Compactness of finite realizations, closed subcomplex embeddings, T1, exhaustion -/

lemma compactSpace_toTop_of_finite (X : SSet.{0}) [X.Finite] : CompactSpace |X| := by
  have : Finite X.N := inferInstance
  let S := Σ s : X.N, stdSimplex ℝ (Fin (s.dim + 1))
  let cover : S → |X| := fun ⟨s, u⟩ => phiMap X s.dim s.simplex u
  have hcont : Continuous cover := continuous_sigma fun s => (phiMap X s.dim s.simplex).continuous
  have hsurj : Function.Surjective cover := fun z => by
    obtain ⟨w, rfl⟩ := (milnorHomeo X).surjective z
    rw [← canonEmbed_canonRep X w]
    rcases canonRep X w with ⟨k, y, v⟩
    exact ⟨⟨SSet.N.mk y.1 y.2, v.1⟩, rfl⟩
  exact ⟨by rw [← Set.range_eq_univ.mpr hsurj]; exact isCompact_range hcont⟩

lemma t2Space_toTop_of_subcomplex_stdSimplex {q : ℕ} (A : (Δ[q] : SSet.{0}).Subcomplex) :
    T2Space |(A : SSet.{0})| := by
  have hinj : Function.Injective ((⦋q⦌).toTopHomeo ∘ SSet.toTop.map A.ι) :=
    (⦋q⦌).toTopHomeo.injective.comp (toTop_map_injective_of_mono A.ι)
  have hcont : Continuous ((⦋q⦌).toTopHomeo ∘ SSet.toTop.map A.ι) :=
    (⦋q⦌).toTopHomeo.continuous.comp (SSet.toTop.map A.ι).hom.continuous
  exact T2Space.of_injective_continuous hinj hcont

lemma isClosedEmbedding_toTop_subcomplex {X : SSet.{0}} (A : X.Subcomplex) :
    Topology.IsClosedEmbedding (SSet.toTop.map A.ι) := by
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (SSet.toTop.map A.ι).hom.continuous (toTop_map_injective_of_mono A.ι) fun C hC => ?_
  rw [isClosed_toTop_iff]
  intro p x
  let fx : (Δ[p] : SSet.{0}) ⟶ X := SSet.yonedaEquiv.symm x
  let B : (Δ[p] : SSet.{0}).Subcomplex := A.preimage fx
  let gB : (B : SSet.{0}) ⟶ (A : SSet.{0}) :=
    SSet.Subcomplex.lift (B.ι ≫ fx) (by
      intro m b hb; rcases hb with ⟨b₀, rfl⟩; exact b₀.2)
  have hgB : gB ≫ A.ι = B.ι ≫ fx := SSet.Subcomplex.lift_ι _ _
  have : CompactSpace |(B : SSet.{0})| := compactSpace_toTop_of_finite (B : SSet.{0})
  let K : Set |(B : SSet.{0})| := SSet.toTop.map gB ⁻¹' C
  have hKc : IsCompact K := (hC.preimage (SSet.toTop.map gB).hom.continuous).isCompact
  have hpre : phiMap X p x ⁻¹' (SSet.toTop.map A.ι '' C) =
      ((⦋p⦌).toTopHomeo ∘ SSet.toTop.map B.ι) '' K := by
    ext u; constructor
    · rintro ⟨a, haC, hau⟩
      obtain ⟨wa, rfl⟩ := (milnorHomeo (A : SSet.{0})).surjective a
      rw [← canonEmbed_canonRep _ wa] at haC hau
      rcases hca : canonRep (A : SSet.{0}) wa with ⟨k, ya, va⟩
      rw [hca] at haC hau; dsimp [canonEmbed] at hau
      have hya_nd : ya.1.1 ∈ X.nonDegenerate k :=
        (SSet.nonDegenerate_iff_of_mono A.ι ya.1).mpr ya.2
      have hLHS : milnorHomeo X (milnorMk X k ya.1.1 va.1) =
          milnorHomeo X (milnorMk X p x u) :=
        (milnorHomeo_naturality A.ι (milnorMk (A : SSet.{0}) k ya.1 va.1)).trans hau
      have hcan : canonRep X (milnorMk X p x u) = ⟨k, ⟨ya.1.1, hya_nd⟩, va⟩ := by
        rw [← (milnorHomeo X).injective hLHS]
        exact canonRep_of_int_nd X ⟨ya.1.1, hya_nd⟩ va
      let x' := X.map (suppIncl u).op x
      obtain ⟨k₀, π₀, hπ₀, y₀, hy₀⟩ := X.exists_nonDegenerate x'
      have hcs : canonRep X (milnorMk X p x u) =
          ⟨k₀, y₀, ⟨stdSimplex.map π₀ (suppInt u).1, intSimplex_map_epi π₀ (suppInt u)⟩⟩ :=
        cellCanon_spec X x u π₀ y₀ hy₀.symm
      have hcomb := hcs.symm.trans hcan
      have hk : k₀ = k := congrArg Sigma.fst hcomb
      subst hk
      have hy0_eq : y₀.1 = ya.1.1 :=
        congrArg Subtype.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hcomb).2)).1
      have hx'_inA : x' ∈ A.obj (op ⦋(simplexSupp u).card - 1⦌) := by
        rw [hy₀, hy0_eq]; exact A.map π₀.op ya.1.2
      have hmemB : SSet.stdSimplex.objEquiv.symm (suppIncl u) ∈
          B.obj (op ⦋(simplexSupp u).card - 1⦌) := by
        change fx.app _ (SSet.stdSimplex.objEquiv.symm (suppIncl u)) ∈ A.obj _
        rwa [yonedaEquiv_symm_app_eq x (suppIncl u)]
      let bpt : |(B : SSet.{0})| :=
        phiMap (B : SSet.{0}) _ ⟨SSet.stdSimplex.objEquiv.symm (suppIncl u), hmemB⟩ (suppInt u).1
      have hbpt_u : (⦋p⦌).toTopHomeo (SSet.toTop.map B.ι bpt) = u := by
        have hbc : SSet.yonedaEquiv.symm
            (⟨SSet.stdSimplex.objEquiv.symm (suppIncl u), hmemB⟩ : B.obj _) ≫ B.ι =
            SSet.stdSimplex.map (suppIncl u) := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
          exact congrArg (B.ι.app _) (Equiv.apply_symm_apply SSet.yonedaEquiv _)
        have hstep : SSet.toTop.map B.ι bpt =
            SSet.toTop.map (SSet.stdSimplex.map (suppIncl u))
              ((⦋(simplexSupp u).card - 1⦌).toTopHomeo.symm (suppInt u).1) := by
          rw [← hbc, SSet.toTop.map_comp]; rfl
        rw [hstep]
        exact (SimplexCategory.toTopHomeo_naturality_apply (suppIncl u) _).trans
          ((congrArg (stdSimplex.map (suppIncl u))
            ((⦋(simplexSupp u).card - 1⦌).toTopHomeo.apply_symm_apply _)).trans
            (stdSimplex_map_suppIncl u))
      have hbpt_a : SSet.toTop.map A.ι (SSet.toTop.map gB bpt) = phiMap X p x u := by
        change (SSet.toTop.map gB ≫ SSet.toTop.map A.ι) bpt = _
        rw [← SSet.toTop.map_comp, hgB, SSet.toTop.map_comp]
        have hbi : SSet.toTop.map B.ι bpt = (⦋p⦌).toTopHomeo.symm u :=
          (⦋p⦌).toTopHomeo.injective (hbpt_u.trans ((⦋p⦌).toTopHomeo.apply_symm_apply u).symm)
        change SSet.toTop.map fx (SSet.toTop.map B.ι bpt) = _
        rw [hbi]; rfl
      refine ⟨bpt, ?_, hbpt_u⟩
      change SSet.toTop.map gB bpt ∈ C
      rwa [toTop_map_injective_of_mono A.ι (hbpt_a.trans hau.symm)]
    · rintro ⟨bpt, hbK, rfl⟩
      refine ⟨SSet.toTop.map gB bpt, hbK, ?_⟩
      change (SSet.toTop.map gB ≫ SSet.toTop.map A.ι) bpt =
        SSet.toTop.map fx ((⦋p⦌).toTopHomeo.symm ((⦋p⦌).toTopHomeo (SSet.toTop.map B.ι bpt)))
      rw [← SSet.toTop.map_comp, hgB, Homeomorph.symm_apply_apply, SSet.toTop.map_comp]; rfl
  rw [hpre]
  exact (hKc.image ((⦋p⦌).toTopHomeo.continuous.comp
    (SSet.toTop.map B.ι).hom.continuous)).isClosed

lemma t1Space_toTop (X : SSet.{0}) : T1Space |X| := by
  refine ⟨fun z => ?_⟩
  obtain ⟨w, rfl⟩ := (milnorHomeo X).surjective z
  rw [← canonEmbed_canonRep X w]
  rcases canonRep X w with ⟨k, y, v⟩
  let A : X.Subcomplex := SSet.Subcomplex.ofSimplex y.1
  let yA : (A : SSet.{0}) _⦋k⦌ := ⟨y.1, SSet.Subcomplex.mem_ofSimplex_obj y.1⟩
  let zA : |(A : SSet.{0})| := phiMap (A : SSet.{0}) k yA v.1
  have hzA : SSet.toTop.map A.ι zA = milnorHomeo X (canonEmbed X ⟨k, y, v⟩) :=
    (milnorHomeo_naturality A.ι (milnorMk (A : SSet.{0}) k yA v.1)).symm
  have hsingle : ({milnorHomeo X (canonEmbed X ⟨k, y, v⟩)} : Set |X|) =
      SSet.toTop.map A.ι '' {zA} := by rw [Set.image_singleton, hzA]
  rw [hsingle]
  refine (isClosedEmbedding_toTop_subcomplex A).isClosedMap _ ?_
  rw [isClosed_toTop_iff]
  intro p a
  have ha_mem : a.1 ∈ (SSet.Subcomplex.ofSimplex y.1).obj (op ⦋p⦌) := a.2
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff] at ha_mem
  rcases ha_mem with ⟨θ, hθ⟩
  have hsub : phiMap (A : SSet.{0}) p a ⁻¹' {zA} = stdSimplex.map θ ⁻¹' {v.1} := by
    ext u; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    have hmap : phiMap (A : SSet.{0}) p a u =
        phiMap (A : SSet.{0}) k yA (stdSimplex.map θ u) := by
      have ha : a = (A : SSet.{0}).map θ.op yA := Subtype.ext hθ.symm
      rw [ha]; exact phiMap_map (A : SSet.{0}) θ yA u
    rw [hmap]
    constructor
    · intro heq
      have hX : milnorMk X k y.1 (stdSimplex.map θ u) = milnorMk X k y.1 v.1 := by
        apply (milnorHomeo X).injective
        have : SSet.toTop.map A.ι (milnorHomeo (A : SSet.{0})
              (milnorMk (A : SSet.{0}) k yA (stdSimplex.map θ u))) =
            SSet.toTop.map A.ι (milnorHomeo (A : SSet.{0})
              (milnorMk (A : SSet.{0}) k yA v.1)) := congrArg (SSet.toTop.map A.ι) heq
        rwa [← milnorHomeo_naturality, ← milnorHomeo_naturality] at this
      let u' := stdSimplex.map θ u
      have hc := (congrArg (canonRep X) hX).trans (canonRep_of_int_nd X y v)
      obtain ⟨k₀, π₀, hπ₀, y₀, hy₀⟩ := X.exists_nonDegenerate (X.map (suppIncl u').op y.1)
      have hcs : canonRep X (milnorMk X k y.1 u') =
          ⟨k₀, y₀, ⟨stdSimplex.map π₀ (suppInt u').1, intSimplex_map_epi π₀ (suppInt u')⟩⟩ :=
        cellCanon_spec X y.1 u' π₀ y₀ hy₀.symm
      have hcomb := hcs.symm.trans hc
      have hk0 : k₀ = k := congrArg Sigma.fst hcomb
      subst hk0
      have hle1 : k₀ ≤ (simplexSupp u').card - 1 := by
        have hsurj := SimplexCategory.epi_iff_surjective.mp hπ₀
        have := Fintype.card_le_of_surjective _ hsurj
        simp only [Fintype.card_fin] at this; omega
      have hle2 : (simplexSupp u').card ≤ k₀ + 1 :=
        (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_fin])
      have hcard : (simplexSupp u').card = k₀ + 1 := by
        have hpos : 0 < (simplexSupp u').card := (simplexSupp_nonempty u').card_pos
        omega
      have hfull : simplexSupp u' = Finset.univ :=
        Finset.eq_univ_of_card _ (hcard.trans (Finset.card_fin (k₀ + 1)).symm)
      have hint : ∀ i : Fin (k₀ + 1), 0 < u'.1 i := fun i =>
        (Finset.mem_filter.mp (show i ∈ simplexSupp u' by rw [hfull]; exact Finset.mem_univ i)).2
      have hc' := (canonRep_of_int_nd X y ⟨u', hint⟩).symm.trans hc
      exact congrArg Subtype.val (Prod.mk.inj (eq_of_heq (Sigma.mk.inj hc').2)).2
    · intro heq; exact congrArg (phiMap (A : SSet.{0}) k yA) heq
  rw [hsub]
  have hcont_map : Continuous (stdSimplex.map θ) :=
    Continuous.subtype_mk (continuous_pi fun i => by
      change Continuous (fun u : stdSimplex ℝ (Fin (p + 1)) => (stdSimplex.map θ u).1 i)
      have hfn : (fun u : stdSimplex ℝ (Fin (p + 1)) => (stdSimplex.map θ u).1 i) =
          fun u => ∑ j ∈ Finset.univ.filter (fun j => θ.toOrderHom j = i), u.1 j :=
        funext fun u => stdSimplex_map_apply θ u i
      rw [hfn]
      exact continuous_finsetSum _ fun j _ =>
        (continuous_apply j).comp continuous_subtype_val) _
  exact isClosed_singleton.preimage hcont_map

lemma toTop_compact_exhaustion (X : SSet.{0}) (F : ℕ →o X.Subcomplex) (hF : ⨆ q, F q = ⊤)
    {K : Type} [TopologicalSpace K] [CompactSpace K] (g : C(K, |X|)) :
    ∃ (q : ℕ) (g' : C(K, |(F q : SSet.{0})|)),
      (SSet.toTop.map (F q).ι).hom.comp g' = g := by
  have : T1Space |X| := t1Space_toTop X
  let R : ℕ → Set |X| := fun q => Set.range (SSet.toTop.map (F q).ι)
  have hR_mono : Monotone R := fun q₁ q₂ hle => by
    rintro _ ⟨a, rfl⟩
    refine ⟨SSet.toTop.map (SSet.Subcomplex.homOfLE (F.monotone hle)) a, ?_⟩
    change (SSet.toTop.map _ ≫ SSet.toTop.map (F q₂).ι) a = _
    rw [← SSet.toTop.map_comp]; rfl
  have hphi_mem : ∀ (p : ℕ) (x : X _⦋p⦌), ∃ q, Set.range (phiMap X p x) ⊆ R q := fun p x => by
    have hx : x ∈ (⨆ q, F q).obj (op ⦋p⦌) := by rw [hF]; trivial
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    rcases hx with ⟨q, hxq⟩
    refine ⟨q, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact ⟨phiMap (F q : SSet.{0}) p ⟨x, hxq⟩ u,
      (milnorHomeo_naturality (F q).ι (milnorMk (F q : SSet.{0}) p ⟨x, hxq⟩ u)).symm⟩
  have hcov : ∀ z : |X|, ∃ q, z ∈ R q := fun z => by
    obtain ⟨w, rfl⟩ := (milnorHomeo X).surjective z
    refine @Quot.ind _ _ (fun w' => ∃ q, milnorHomeo X w' ∈ R q) (fun ⟨p, ⟨x⟩, u⟩ => ?_) w
    obtain ⟨q, hq⟩ := hphi_mem p x
    exact ⟨q, hq ⟨u, rfl⟩⟩
  have hex_q : ∃ q : ℕ, Set.range g ⊆ R q := by
    by_contra hnot
    simp only [not_exists, Set.not_subset] at hnot
    have hstep : ∀ q : ℕ, ∃ z : |X|, z ∈ Set.range g ∧ ∃ q' : ℕ, q < q' ∧ z ∉ R q ∧ z ∈ R q' :=
      fun q => by
        rcases hnot q with ⟨z, hzg, hzn⟩
        rcases hcov z with ⟨q', hzq'⟩
        exact ⟨z, hzg, q', lt_of_not_ge fun hle => hzn (hR_mono hle hzq'), hzn, hzq'⟩
    let stepFn : ℕ × |X| → ℕ × |X| := fun prev =>
      let qnext := (hstep prev.1).choose_spec.2.choose
      (qnext, (hstep qnext).choose)
    let seq : ℕ → ℕ × |X| := Nat.rec (0, (hstep 0).choose) (fun _ => stepFn)
    have hseq_snd : ∀ n, (seq n).2 = (hstep (seq n).1).choose := fun n => by
      cases n <;> rfl
    have hq_strict : StrictMono (fun n => (seq n).1) :=
      strictMono_nat_of_lt_succ fun n => (hstep (seq n).1).choose_spec.2.choose_spec.1
    have hz_in : ∀ n, (seq n).2 ∈ Set.range g :=
      fun n => hseq_snd n ▸ (hstep (seq n).1).choose_spec.1
    have hz_not : ∀ n, (seq n).2 ∉ R (seq n).1 :=
      fun n => hseq_snd n ▸ (hstep (seq n).1).choose_spec.2.choose_spec.2.1
    have hz_mem : ∀ n, (seq n).2 ∈ R (seq (n + 1)).1 :=
      fun n => hseq_snd n ▸ (hstep (seq n).1).choose_spec.2.choose_spec.2.2
    have hz_inj : Function.Injective (fun n => (seq n).2) := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exfalso; apply hz_not b; rw [← show (seq a).2 = (seq b).2 from hab]
        exact hR_mono (hq_strict.monotone (Nat.succ_le_of_lt hlt)) (hz_mem a)
      · rfl
      · exfalso; apply hz_not a; rw [show (seq a).2 = (seq b).2 from hab]
        exact hR_mono (hq_strict.monotone (Nat.succ_le_of_lt hgt)) (hz_mem b)
    have hclosed_sub : ∀ J : Set ℕ, IsClosed ((fun n => (seq n).2) '' J) := fun J => by
      rw [isClosed_toTop_iff]
      intro p x
      obtain ⟨Q, hQ⟩ := hphi_mem p x
      have hfin : ((fun n => (seq n).2) '' J ∩ R Q).Finite := by
        refine ((Finset.range Q).finite_toSet.image (fun n => (seq n).2)).subset ?_
        rintro _ ⟨⟨n, -, rfl⟩, hnQ⟩
        refine ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
        by_contra hge
        have hle : Q ≤ (seq n).1 := le_trans (not_lt.mp hge) (hq_strict.id_le n)
        exact hz_not n (hR_mono hle hnQ)
      have heq : phiMap X p x ⁻¹' ((fun n => (seq n).2) '' J) =
          phiMap X p x ⁻¹' ((fun n => (seq n).2) '' J ∩ R Q) := by
        ext u; exact ⟨fun hu => ⟨hu, hQ ⟨u, rfl⟩⟩, fun hu => hu.1⟩
      rw [heq]; exact hfin.isClosed.preimage (phiMap X p x).continuous
    let D : Set |X| := Set.range (fun n => (seq n).2)
    have hD_closed : IsClosed D := by
      change IsClosed (Set.range (fun n => (seq n).2))
      rw [← Set.image_univ]; exact hclosed_sub Set.univ
    have hD_compact : IsCompact D :=
      (isCompact_range g.continuous).of_isClosed_subset hD_closed
        (by rintro _ ⟨n, rfl⟩; exact hz_in n)
    obtain ⟨fin, hfin_cov⟩ := hD_compact.elim_finite_subcover
      (fun n : ℕ => ((fun m => (seq m).2) '' ({n}ᶜ : Set ℕ))ᶜ)
      (fun n => (hclosed_sub _).isOpen_compl)
      (fun z ⟨n, hn⟩ => Set.mem_iUnion.mpr ⟨n, fun ⟨m, hm, hmz⟩ =>
        hm (hz_inj (hmz.trans hn.symm))⟩)
    have hsub : (Set.univ : Set ℕ) ⊆ (fin : Set ℕ) := fun n _ => by
      have := hfin_cov (⟨n, rfl⟩ : (seq n).2 ∈ D)
      simp only [Set.mem_iUnion, Set.mem_compl_iff] at this
      rcases this with ⟨m, hm, hnotm⟩
      by_cases hnm : n = m
      · exact hnm ▸ hm
      · exact (hnotm ⟨n, hnm, rfl⟩).elim
    exact Set.infinite_univ (fin.finite_toSet.subset hsub)
  rcases hex_q with ⟨q, hq⟩
  have hce := isClosedEmbedding_toTop_subcomplex (F q)
  have hl : ∀ k : K, ∃ a : |(F q : SSet.{0})|, SSet.toTop.map (F q).ι a = g k :=
    fun k => hq ⟨k, rfl⟩
  refine ⟨q, ⟨fun k => (hl k).choose, hce.isInducing.continuous_iff.mpr ?_⟩,
    ContinuousMap.ext fun k => (hl k).choose_spec⟩
  have hcomp : SSet.toTop.map (F q).ι ∘ (fun k => (hl k).choose) = g :=
    funext fun k => (hl k).choose_spec
  rw [hcomp]; exact g.continuous

/-! ### Milnor's Product Theorem via cumulative tail sums -/

def tailSum {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) (i : Fin (p + 1)) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => i ≤ a), u.1 a

lemma tailSum_zero {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) : tailSum u 0 = 1 := by
  have : Finset.univ.filter (fun a : Fin (p + 1) => (0 : Fin (p + 1)) ≤ a) = Finset.univ :=
    Finset.eq_univ_of_forall fun a => Finset.mem_filter.mpr ⟨Finset.mem_univ a, Fin.zero_le a⟩
  rw [tailSum, this, u.2.2]

lemma tailSum_antitone {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) : Antitone (tailSum u) :=
  fun _ _ hle => Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ ha => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_trans hle (Finset.mem_filter.mp ha).2⟩)
    (fun a _ _ => u.2.1 a)

lemma tailSum_strictAnti {p : ℕ} (u : IntSimplex p) : StrictAnti (tailSum u.1) := by
  intro i j hij
  refine Finset.sum_lt_sum_of_subset
    (fun a ha => Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, le_trans hij.le (Finset.mem_filter.mp ha).2⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩)
    (fun hi => not_le.mpr hij (Finset.mem_filter.mp hi).2)
    (u.2 i) (fun a _ _ => u.1.2.1 a)

lemma tailSum_pos {p : ℕ} (u : IntSimplex p) (i : Fin (p + 1)) : 0 < tailSum u.1 i :=
  Finset.sum_pos' (fun a _ => u.1.2.1 a)
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩, u.2 i⟩

lemma tailSum_step {p : ℕ} (u : stdSimplex ℝ (Fin (p + 1))) (i : Fin (p + 1)) :
    u.1 i = tailSum u i - (if h : i.1 + 1 < p + 1 then tailSum u ⟨i.1 + 1, h⟩ else 0) := by
  split_ifs with h
  · have hsplit : Finset.univ.filter (fun a : Fin (p + 1) => i ≤ a) =
        insert i (Finset.univ.filter fun a : Fin (p + 1) => (⟨i.1 + 1, h⟩ : Fin (p + 1)) ≤ a) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff]; omega
    have hni : i ∉ Finset.univ.filter
        (fun a : Fin (p + 1) => (⟨i.1 + 1, h⟩ : Fin (p + 1)) ≤ a) := by
      simp [Fin.le_def]
    rw [tailSum, tailSum, hsplit, Finset.sum_insert hni]; ring
  · have hsingle : Finset.univ.filter (fun a : Fin (p + 1) => i ≤ a) = {i} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]; have := a.2; have := i.2; omega
    rw [tailSum, hsingle, Finset.sum_singleton, sub_zero]

lemma tailSum_injective {p : ℕ} {u₁ u₂ : stdSimplex ℝ (Fin (p + 1))}
    (h : tailSum u₁ = tailSum u₂) : u₁ = u₂ := by
  apply Subtype.ext; funext i
  rw [tailSum_step u₁ i, tailSum_step u₂ i, h]

lemma tailSum_map {r p : ℕ} (α : ⦋r⦌ ⟶ ⦋p⦌) (w : stdSimplex ℝ (Fin (r + 1))) (i : Fin (p + 1)) :
    tailSum (stdSimplex.map α w) i =
      ∑ c ∈ Finset.univ.filter (fun c => i ≤ α.toOrderHom c), w.1 c := by
  dsimp [tailSum]
  simp_rw [stdSimplex_map_apply]
  rw [← Finset.sum_biUnion
    (fun a _ b _ hab => Finset.disjoint_left.mpr fun c hca hcb =>
      hab ((Finset.mem_filter.mp hca).2.symm.trans (Finset.mem_filter.mp hcb).2))]
  congr 1; ext c
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨a, hia, hac⟩ => hac ▸ hia, fun hic => ⟨α.toOrderHom c, hic, rfl⟩⟩

noncomputable def toTopProdMap (X Y : SSet.{0}) : C(|X ⊗ Y|, |X| × |Y|) :=
  (SSet.toTop.map (fst X Y)).hom.prodMk (SSet.toTop.map (snd X Y)).hom

lemma toTopProdMap_bijective (X Y : SSet.{0}) : Function.Bijective (toTopProdMap X Y) := by
  let proj : Milnor (X ⊗ Y) → Milnor X × Milnor Y :=
    fun z => (milnorMap (fst X Y) z, milnorMap (snd X Y) z)
  suffices hbij : Function.Bijective proj by
    have hcomm : (toTopProdMap X Y : |X ⊗ Y| → |X| × |Y|) =
        Prod.map (milnorHomeo X) (milnorHomeo Y) ∘ proj ∘ (milnorHomeo (X ⊗ Y)).symm := by
      funext z; apply Prod.ext
      · exact ((milnorHomeo_naturality (fst X Y) _).trans
          (congrArg (SSet.toTop.map (fst X Y)) ((milnorHomeo (X ⊗ Y)).apply_symm_apply z))).symm
      · exact ((milnorHomeo_naturality (snd X Y) _).trans
          (congrArg (SSet.toTop.map (snd X Y)) ((milnorHomeo (X ⊗ Y)).apply_symm_apply z))).symm
    rw [hcomm]
    exact ((milnorHomeo X).bijective.prodMap (milnorHomeo Y).bijective).comp
      (hbij.comp (milnorHomeo (X ⊗ Y)).symm.bijective)
  let mkAlpha : ∀ {r p : ℕ} (t : Fin (r + 1) → ℝ) (ht_anti : Antitone t) (ht_le1 : ∀ c, t c ≤ 1)
      (u : stdSimplex ℝ (Fin (p + 1))), ⦋r⦌ ⟶ ⦋p⦌ :=
    fun t ht_anti ht_le1 u => SimplexCategory.Hom.mk
      { toFun := fun c => (Finset.univ.filter fun i => t c ≤ tailSum u i).max'
          ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [tailSum_zero]; exact ht_le1 c⟩⟩
        monotone' := fun c₁ c₂ hle => Finset.max'_subset _ fun i hi =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ i,
            le_trans (ht_anti hle) (Finset.mem_filter.mp hi).2⟩ }
  have mkAlpha_le_iff : ∀ {r p : ℕ} (t : Fin (r + 1) → ℝ) (ht_anti : Antitone t)
      (ht_le1 : ∀ c, t c ≤ 1) (u : stdSimplex ℝ (Fin (p + 1))) (i : Fin (p + 1))
      (c : Fin (r + 1)),
      i ≤ (mkAlpha t ht_anti ht_le1 u).toOrderHom c ↔ t c ≤ tailSum u i := by
    intro r p t ht_anti ht_le1 u i c
    let S := Finset.univ.filter fun i' => t c ≤ tailSum u i'
    have hne : S.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [tailSum_zero]; exact ht_le1 c⟩⟩
    change i ≤ S.max' hne ↔ t c ≤ tailSum u i
    exact ⟨fun hle => le_trans (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
        (tailSum_antitone u hle),
      fun htc => Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, htc⟩)⟩
  refine ⟨?_, ?_⟩
  · -- Injectivity!
    intro z₁ z₂ heq
    have hx_eq : canonRep X (milnorMap (fst X Y) z₁) = canonRep X (milnorMap (fst X Y) z₂) :=
      congrArg (canonRep X) (Prod.mk.inj heq).1
    have hy_eq : canonRep Y (milnorMap (snd X Y) z₁) = canonRep Y (milnorMap (snd X Y) z₂) :=
      congrArg (canonRep Y) (Prod.mk.inj heq).2
    rcases hx : canonRep X (milnorMap (fst X Y) z₁) with ⟨p, x, u⟩
    rcases hy : canonRep Y (milnorMap (snd X Y) z₁) with ⟨q, y, v⟩
    let T : Finset ℝ :=
      Finset.univ.image (tailSum u.1) ∪ Finset.univ.image (tailSum v.1)
    have hTne : T.Nonempty := ⟨1, Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, tailSum_zero u.1⟩)⟩
    have hTcard : T.card = T.card - 1 + 1 := by have := hTne.card_pos; omega
    let embT := T.orderEmbOfFin hTcard
    let tStd : Fin (T.card - 1 + 1) → ℝ := fun c => embT c.rev
    have htStd_anti : StrictAnti tStd := fun _ _ h => embT.strictMono (Fin.rev_lt_rev.mpr h)
    have htStd_le1 : ∀ c, tStd c ≤ 1 := fun c => by
      have hm : tStd c ∈ T := Finset.orderEmbOfFin_mem T hTcard c.rev
      rcases Finset.mem_union.mp hm with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, -, hiu⟩
        rw [← hiu, ← tailSum_zero u.1]; exact tailSum_antitone u.1 (Fin.zero_le i)
      · rcases Finset.mem_image.mp h2 with ⟨j, -, hjv⟩
        rw [← hjv, ← tailSum_zero v.1]; exact tailSum_antitone v.1 (Fin.zero_le j)
    have huniq : ∀ z : Milnor (X ⊗ Y),
        canonRep X (milnorMap (fst X Y) z) = ⟨p, x, u⟩ →
        canonRep Y (milnorMap (snd X Y) z) = ⟨q, y, v⟩ →
        ∃ (xy₀ : (X ⊗ Y).nonDegenerate (T.card - 1)) (w₀ : IntSimplex (T.card - 1)),
          canonRep (X ⊗ Y) z = ⟨T.card - 1, xy₀, w₀⟩ ∧
          xy₀.1 = (X.map (mkAlpha tStd htStd_anti.antitone htStd_le1 u.1).op x.1,
                   Y.map (mkAlpha tStd htStd_anti.antitone htStd_le1 v.1).op y.1) ∧
          tailSum w₀.1 = tStd := by
      intro z hzx hzy
      conv at hzx => lhs; rw [← canonEmbed_canonRep _ z]
      conv at hzy => lhs; rw [← canonEmbed_canonRep _ z]
      rcases hcz : canonRep (X ⊗ Y) z with ⟨r, xy, w⟩
      have hfull : simplexSupp w.1 = Finset.univ :=
        Finset.eq_univ_of_forall fun c => Finset.mem_filter.mpr ⟨Finset.mem_univ c, w.2 c⟩
      have hcard : (simplexSupp w.1).card - 1 = r := by rw [hfull, Finset.card_fin]; omega
      have hinc : suppIncl w.1 = eqToHom (by rw [hcard]) := suppIncl_eq_eqToHom w hcard
      have hfactor : ∀ {Z : SSet.{0}} (z₀ : Z _⦋r⦌) {m : ℕ} (s : Z.nonDegenerate m)
          (t₀ : IntSimplex m),
          canonRep Z (milnorMk Z r z₀ w.1) = ⟨m, s, t₀⟩ →
          ∃ (γ : ⦋r⦌ ⟶ ⦋m⦌), Epi γ ∧ Z.map γ.op s.1 = z₀ ∧ stdSimplex.map γ w.1 = t₀.1 := by
        intro Z z₀ m s t₀ hc
        obtain ⟨m₀, π₀, hπ₀, s₀, hs₀⟩ := Z.exists_nonDegenerate (Z.map (suppIncl w.1).op z₀)
        have hcs : canonRep Z (milnorMk Z r z₀ w.1) =
            ⟨m₀, s₀, ⟨stdSimplex.map π₀ (suppInt w.1).1, intSimplex_map_epi π₀ (suppInt w.1)⟩⟩ :=
          cellCanon_spec Z z₀ w.1 π₀ s₀ hs₀.symm
        have hcomb := hcs.symm.trans hc
        have hm : m₀ = m := congrArg Sigma.fst hcomb; subst hm
        have hpair := Prod.mk.inj (eq_of_heq (Sigma.mk.inj hcomb).2)
        have hss : s₀ = s := hpair.1; subst hss
        have hmap : stdSimplex.map π₀ (suppInt w.1).1 = t₀.1 := congrArg Subtype.val hpair.2
        let e : ⦋r⦌ ⟶ ⦋(simplexSupp w.1).card - 1⦌ := eqToHom (by rw [hcard])
        refine ⟨e ≫ π₀, epi_comp e π₀, ?_, ?_⟩
        · rw [op_comp, Functor.map_comp_apply, ← hs₀, hinc, ← Functor.map_comp_apply, ← op_comp,
            eqToHom_trans, eqToHom_refl, op_id, Functor.map_id_apply]
        · rw [stdSimplex_map_comp_apply]
          have hew : stdSimplex.map e w.1 = (suppInt w.1).1 := by
            have h1 : stdSimplex.map e w.1 =
                stdSimplex.map e (stdSimplex.map (suppIncl w.1) (suppInt w.1).1) :=
              congrArg (stdSimplex.map e) (stdSimplex_map_suppIncl w.1).symm
            have h2 : stdSimplex.map e (stdSimplex.map (suppIncl w.1) (suppInt w.1).1) =
                stdSimplex.map e (stdSimplex.map
                  (eqToHom (show ⦋(simplexSupp w.1).card - 1⦌ = ⦋r⦌ by rw [hcard]))
                  (suppInt w.1).1) :=
              congrArg (fun φ : ⦋(simplexSupp w.1).card - 1⦌ ⟶ ⦋r⦌ =>
                stdSimplex.map e (stdSimplex.map φ (suppInt w.1).1)) hinc
            exact h1.trans (h2.trans (stdSimplex_map_eqToHom_cancel hcard (suppInt w.1).1))
          rw [hew, hmap]
      have hzx' : canonRep X (milnorMk X r xy.1.1 w.1) = ⟨p, x, u⟩ := by rw [hcz] at hzx; exact hzx
      have hzy' : canonRep Y (milnorMk Y r xy.1.2 w.1) = ⟨q, y, v⟩ := by rw [hcz] at hzy; exact hzy
      obtain ⟨α, hα, hαx, hαw⟩ := hfactor xy.1.1 x u hzx'
      obtain ⟨β, hβ, hβy, hβw⟩ := hfactor xy.1.2 y v hzy'
      have himg : Finset.univ.image (tailSum w.1) = T := by
        ext val; simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c, rfl⟩
          by_cases hc0 : c.1 = 0
          · have : c = 0 := Fin.ext hc0
            subst this; exact Or.inl ⟨0, (tailSum_zero u.1).trans (tailSum_zero w.1).symm⟩
          · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hc0
            have hdr : d < r := by have := c.2; omega
            let cprev : Fin (r + 1) := ⟨d, by omega⟩
            have hstep : α.toOrderHom cprev < α.toOrderHom c ∨
                β.toOrderHom cprev < β.toOrderHom c := by
              by_contra hboth; push Not at hboth
              have ha_eq : α.toOrderHom cprev = α.toOrderHom c :=
                le_antisymm (α.toOrderHom.monotone (Fin.le_def.mpr (by change d ≤ c.1; omega)))
                  hboth.1
              have hb_eq : β.toOrderHom cprev = β.toOrderHom c :=
                le_antisymm (β.toOrderHom.monotone (Fin.le_def.mpr (by change d ≤ c.1; omega)))
                  hboth.2
              obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
              let di : Fin (r' + 1) := ⟨d, hdr⟩
              have hfac : ∀ {m : ℕ} (γ : ⦋r' + 1⦌ ⟶ ⦋m⦌),
                  γ.toOrderHom cprev = γ.toOrderHom c →
                  γ = SimplexCategory.σ di ≫ SimplexCategory.δ di.castSucc ≫ γ := by
                intro m γ hγ; ext a : 3
                change γ.toOrderHom a =
                  γ.toOrderHom (di.castSucc.succAbove (di.predAbove a))
                have hval : ∀ x : Fin (r' + 2),
                    (di.castSucc.succAbove (di.predAbove x)).1 =
                      if x.1 = d then d + 1 else x.1 := fun x => by
                  by_cases hle : x.1 ≤ d
                  · have hxle : x ≤ di.castSucc := Fin.le_def.mpr hle
                    rw [Fin.predAbove_of_le_castSucc _ _ hxle]
                    by_cases hlt : x.1 < d
                    · rw [if_neg (by omega), Fin.succAbove_of_castSucc_lt]
                      · rfl
                      · exact Fin.lt_def.mpr hlt
                    · have hxd : x.1 = d := by omega
                      rw [if_pos hxd, Fin.succAbove_of_le_castSucc]
                      · change x.1 + 1 = d + 1; omega
                      · exact Fin.le_def.mpr (by change d ≤ x.1; omega)
                  · rw [if_neg (by omega)]
                    have hxgt : di.castSucc < x := Fin.lt_def.mpr (by change d < x.1; omega)
                    rw [Fin.predAbove_of_castSucc_lt _ _ hxgt, Fin.succAbove_of_le_castSucc]
                    · change x.1 - 1 + 1 = x.1; omega
                    · exact Fin.le_def.mpr (by change d ≤ x.1 - 1; omega)
                by_cases had : a.1 = d
                · have ha1 : a = cprev := Fin.ext had
                  have ha2 : di.castSucc.succAbove (di.predAbove a) = c :=
                    Fin.ext ((hval a).trans ((if_pos had).trans hd.symm))
                  subst ha1; rw [ha2, hγ]
                · rw [show di.castSucc.succAbove (di.predAbove a) = a from
                    Fin.ext ((hval a).trans (if_neg had))]
              have hdeg : xy.1 ∈ (X ⊗ Y).degenerate (r' + 1) := by
                rw [SSet.mem_degenerate_iff]
                let zprev : (X ⊗ Y) _⦋r'⦌ :=
                  (X.map (SimplexCategory.δ di.castSucc ≫ α).op x.1,
                   Y.map (SimplexCategory.δ di.castSucc ≫ β).op y.1)
                refine ⟨r', Nat.lt_succ_self r', SimplexCategory.σ di, inferInstance, zprev,
                  Prod.ext ?_ ?_⟩
                · change X.map (SimplexCategory.σ di).op
                    (X.map (SimplexCategory.δ di.castSucc ≫ α).op x.1) = xy.1.1
                  rw [← Functor.map_comp_apply, ← op_comp, ← hfac α ha_eq, hαx]
                · change Y.map (SimplexCategory.σ di).op
                    (Y.map (SimplexCategory.δ di.castSucc ≫ β).op y.1) = xy.1.2
                  rw [← Functor.map_comp_apply, ← op_comp, ← hfac β hb_eq, hβy]
              exact xy.2 hdeg
            have hfilt : ∀ {m : ℕ} (γ : ⦋r⦌ ⟶ ⦋m⦌), γ.toOrderHom cprev < γ.toOrderHom c →
                tailSum (stdSimplex.map γ w.1) (γ.toOrderHom c) = tailSum w.1 c := by
              intro m γ hlt
              rw [tailSum_map, tailSum]; congr 1; ext a
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun hle => ?_, fun hle => γ.toOrderHom.monotone hle⟩
              by_contra hna
              have hacp : a ≤ cprev := Fin.le_def.mpr (by
                have : a.1 < c.1 := not_le.mp hna; change a.1 ≤ d; omega)
              exact not_le.mpr (lt_of_le_of_lt (γ.toOrderHom.monotone hacp) hlt) hle
            rcases hstep with ha | hb
            · exact Or.inl ⟨α.toOrderHom c, by rw [← hαw, hfilt α ha]⟩
            · exact Or.inr ⟨β.toOrderHom c, by rw [← hβw, hfilt β hb]⟩
        · have hsub_epi : ∀ {m : ℕ} (γ : ⦋r⦌ ⟶ ⦋m⦌) [Epi γ] (i : Fin (m + 1)),
              ∃ c, tailSum w.1 c = tailSum (stdSimplex.map γ w.1) i := by
            intro m γ hγ i
            obtain ⟨c₁, rfl⟩ := (SimplexCategory.epi_iff_surjective.mp hγ) i
            let S := Finset.univ.filter fun a => γ.toOrderHom c₁ ≤ γ.toOrderHom a
            have hne : S.Nonempty := ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, le_rfl⟩⟩
            refine ⟨S.min' hne, ?_⟩
            rw [tailSum_map, tailSum]; congr 1; ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h => le_trans (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
                (γ.toOrderHom.monotone h),
              fun h => Finset.min'_le S a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)⟩
          rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
          · rw [← hαw]; exact hsub_epi α i
          · rw [← hβw]; exact hsub_epi β j
      have hrcard : r + 1 = T.card := by
        rw [← himg, Finset.card_image_of_injective _ (tailSum_strictAnti w).injective,
          Finset.card_fin]
      have hr : r = T.card - 1 := by omega
      subst hr
      have htw : tailSum w.1 = tStd := by
        have hst1 : StrictMono (fun c : Fin (T.card - 1 + 1) => tailSum w.1 c.rev) :=
          fun a b h => tailSum_strictAnti w (Fin.rev_lt_rev.mpr h)
        have hst2 : StrictMono (fun c : Fin (T.card - 1 + 1) => tStd c.rev) :=
          fun a b h => htStd_anti (Fin.rev_lt_rev.mpr h)
        have hrng : Set.range (fun c : Fin (T.card - 1 + 1) => tailSum w.1 c.rev) =
            Set.range (fun c : Fin (T.card - 1 + 1) => tStd c.rev) := by
          ext val; constructor
          · rintro ⟨c, rfl⟩
            have hm : tailSum w.1 c.rev ∈ Set.range embT := by
              rw [Finset.range_orderEmbOfFin T hTcard]; apply Finset.mem_coe.mpr
              have hmem : tailSum w.1 c.rev ∈ T := by
                have hin : tailSum w.1 c.rev ∈ Finset.univ.image (tailSum w.1) :=
                  Finset.mem_image_of_mem (tailSum w.1) (Finset.mem_univ c.rev)
                rwa [himg] at hin
              exact Finset.mem_coe.mpr hmem
            rcases hm with ⟨c', hc'⟩
            exact ⟨c', by dsimp [tStd]; rw [Fin.rev_rev, hc']⟩
          · rintro ⟨c, rfl⟩
            have hm : tStd c.rev ∈ Finset.univ.image (tailSum w.1) := by
              rw [himg]; dsimp [tStd]; exact Finset.orderEmbOfFin_mem T hTcard _
            rcases Finset.mem_image.mp hm with ⟨c', -, hc'⟩
            exact ⟨c'.rev, by dsimp; rw [Fin.rev_rev, hc']⟩
        have heq_rev := (StrictMono.range_inj hst1 hst2).mp hrng
        funext c
        have := congrFun heq_rev c.rev
        simpa [Fin.rev_rev] using this
      have hrec_map : ∀ {m : ℕ} (γ : ⦋T.card - 1⦌ ⟶ ⦋m⦌) (t₀ : stdSimplex ℝ (Fin (m + 1))),
          stdSimplex.map γ w.1 = t₀ →
          γ = mkAlpha tStd htStd_anti.antitone htStd_le1 t₀ := by
        intro m γ t₀ hγw; ext c : 3
        apply le_antisymm
        · rw [mkAlpha_le_iff tStd htStd_anti.antitone htStd_le1, ← htw, ← hγw,
            tailSum_map, tailSum]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a,
              γ.toOrderHom.monotone (Finset.mem_filter.mp ha).2⟩)
            (fun a _ _ => w.1.2.1 a)
        · by_contra hlt
          let j₀ := (mkAlpha tStd htStd_anti.antitone htStd_le1 t₀).toOrderHom c
          have hgt : γ.toOrderHom c < j₀ := not_le.mp hlt
          have hle_t : tailSum w.1 c ≤ tailSum t₀ j₀ := by
            rw [htw]; exact (mkAlpha_le_iff tStd htStd_anti.antitone htStd_le1 t₀ j₀ c).mp le_rfl
          rw [← hγw, tailSum_map, tailSum] at hle_t
          have hlt_sum : ∑ a ∈ Finset.univ.filter (fun a => j₀ ≤ γ.toOrderHom a),
                w.1.1 a <
              ∑ a ∈ Finset.univ.filter (fun a => c ≤ a), w.1.1 a :=
            Finset.sum_lt_sum_of_subset
              (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ a, le_of_not_gt fun hca =>
                not_le.mpr (lt_of_le_of_lt (γ.toOrderHom.monotone (le_of_lt hca)) hgt)
                  (Finset.mem_filter.mp ha).2⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ c, le_rfl⟩)
              (fun hc => not_le.mpr hgt (Finset.mem_filter.mp hc).2)
              (w.2 c) (fun a _ _ => w.1.2.1 a)
          linarith
      refine ⟨xy, w, rfl, Prod.ext ?_ ?_, htw⟩
      · rw [← hαx, hrec_map α u.1 hαw]
      · rw [← hβy, hrec_map β v.1 hβw]
    obtain ⟨xy₁, w₁, hc1, hxy1, hw1⟩ := huniq z₁ hx hy
    obtain ⟨xy₂, w₂, hc2, hxy2, hw2⟩ := huniq z₂ (hx_eq.symm.trans hx) (hy_eq.symm.trans hy)
    apply canonRep_injective (X ⊗ Y)
    rw [hc1, hc2]; congr 1
    exact Prod.ext (Subtype.ext (hxy1.trans hxy2.symm))
      (Subtype.ext (tailSum_injective (hw1.trans hw2.symm)))
  · rintro ⟨zx, zy⟩
    rw [← canonEmbed_canonRep X zx, ← canonEmbed_canonRep Y zy]
    rcases canonRep X zx with ⟨p, x, u⟩
    rcases canonRep Y zy with ⟨q, y, v⟩
    let T : Finset ℝ :=
      Finset.univ.image (tailSum u.1) ∪ Finset.univ.image (tailSum v.1)
    have h1T : (1 : ℝ) ∈ T := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, tailSum_zero u.1⟩)
    have hTcard : T.card = T.card - 1 + 1 := by
      have := Finset.Nonempty.card_pos ⟨1, h1T⟩; omega
    let r := T.card - 1
    let embT := T.orderEmbOfFin hTcard
    let t : Fin (r + 1) → ℝ := fun c => embT c.rev
    have ht_anti : StrictAnti t := fun _ _ h => embT.strictMono (Fin.rev_lt_rev.mpr h)
    have ht_pos : ∀ c, 0 < t c := fun c => by
      rcases Finset.mem_union.mp (Finset.orderEmbOfFin_mem T hTcard c.rev) with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, -, hiu⟩
        change 0 < (T.orderEmbOfFin hTcard c.rev : ℝ); rw [← hiu]; exact tailSum_pos u i
      · rcases Finset.mem_image.mp h2 with ⟨j, -, hjv⟩
        change 0 < (T.orderEmbOfFin hTcard c.rev : ℝ); rw [← hjv]; exact tailSum_pos v j
    have ht_le1 : ∀ c, t c ≤ 1 := fun c => by
      rcases Finset.mem_union.mp (Finset.orderEmbOfFin_mem T hTcard c.rev) with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, -, hiu⟩
        change (T.orderEmbOfFin hTcard c.rev : ℝ) ≤ 1
        rw [← hiu, ← tailSum_zero u.1]; exact tailSum_antitone u.1 (Fin.zero_le i)
      · rcases Finset.mem_image.mp h2 with ⟨j, -, hjv⟩
        change (T.orderEmbOfFin hTcard c.rev : ℝ) ≤ 1
        rw [← hjv, ← tailSum_zero v.1]; exact tailSum_antitone v.1 (Fin.zero_le j)
    have ht0 : t 0 = 1 := by
      apply le_antisymm (ht_le1 0)
      have h1r : (1 : ℝ) ∈ Set.range embT := by
        rw [Finset.range_orderEmbOfFin T hTcard]; exact Finset.mem_coe.mpr h1T
      rcases h1r with ⟨c, hc⟩
      rw [← hc]; exact embT.monotone (Fin.le_def.mpr (by
        change c.1 ≤ (0 : Fin (r + 1)).rev.1; simp [Fin.rev]; omega))
    let wfun : Fin (r + 1) → ℝ := fun c =>
      t c - (if h : c.1 + 1 < r + 1 then t ⟨c.1 + 1, h⟩ else 0)
    have hw_pos : ∀ c, 0 < wfun c := fun c => by
      dsimp [wfun]; split_ifs with h
      · exact sub_pos.mpr (ht_anti (Fin.lt_def.mpr (Nat.lt_succ_self c.1)))
      · exact sub_pos.mpr (ht_pos c)
    have hw_tail : ∀ c : Fin (r + 1),
        ∑ a ∈ Finset.univ.filter (fun a => c ≤ a), wfun a = t c := fun c => by
      obtain ⟨k, hk⟩ : ∃ k, r - c.1 = k := ⟨_, rfl⟩
      induction k generalizing c with
      | zero =>
        have hcr : c.1 = r := by have := c.2; omega
        have hsingle : Finset.univ.filter (fun a : Fin (r + 1) => c ≤ a) = {c} := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.le_def, Fin.ext_iff]; have := a.2; omega
        have hn : ¬ c.1 + 1 < r + 1 := by omega
        rw [hsingle, Finset.sum_singleton]; dsimp [wfun]; rw [dif_neg hn, sub_zero]
      | succ k ih =>
        have hlt : c.1 + 1 < r + 1 := by omega
        let c1 : Fin (r + 1) := ⟨c.1 + 1, hlt⟩
        have hsplit : Finset.univ.filter (fun a : Fin (r + 1) => c ≤ a) =
            insert c (Finset.univ.filter fun a => c1 ≤ a) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff, c1]; omega
        have hnc : c ∉ Finset.univ.filter (fun a => c1 ≤ a) := by simp [Fin.le_def, c1]
        rw [hsplit, Finset.sum_insert hnc, ih c1 (by change r - (c.1 + 1) = k; omega)]
        dsimp [wfun]; rw [dif_pos hlt]; ring
    let w : stdSimplex ℝ (Fin (r + 1)) :=
      ⟨wfun, fun c => le_of_lt (hw_pos c), by
        have h := hw_tail 0
        have huniv : Finset.univ.filter (fun a : Fin (r + 1) => 0 ≤ a) = Finset.univ :=
          Finset.eq_univ_of_forall fun a => Finset.mem_filter.mpr ⟨Finset.mem_univ a, Fin.zero_le a⟩
        rw [huniv, ht0] at h; exact h⟩
    let α := mkAlpha t ht_anti.antitone ht_le1 u.1
    let β := mkAlpha t ht_anti.antitone ht_le1 v.1
    have hproj : ∀ {m : ℕ} (s : stdSimplex ℝ (Fin (m + 1))),
        (∀ i, tailSum s i ∈ T) →
        stdSimplex.map (mkAlpha t ht_anti.antitone ht_le1 s) w = s := by
      intro m s hsT; apply tailSum_injective; funext i
      rw [tailSum_map]
      have hmem : tailSum s i ∈ Set.range embT := by
        rw [Finset.range_orderEmbOfFin T hTcard]; exact Finset.mem_coe.mpr (hsT i)
      rcases hmem with ⟨c₀, hc₀⟩
      have htc : t c₀.rev = tailSum s i := by dsimp [t]; rw [Fin.rev_rev, hc₀]
      rw [← htc, ← hw_tail c₀.rev]
      congr 1; ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkAlpha_le_iff, ← htc]
      exact ⟨fun h => le_of_not_gt fun hlt => not_le.mpr (ht_anti hlt) h,
        fun h => ht_anti.antitone h⟩
    have hαw : stdSimplex.map α w = u.1 :=
      hproj u.1 fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hβw : stdSimplex.map β w = v.1 :=
      hproj v.1 fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    refine ⟨milnorMk (X ⊗ Y) r (X.map α.op x.1, Y.map β.op y.1) w, Prod.ext ?_ ?_⟩
    · change milnorMk X r (X.map α.op x.1) w = milnorMk X p x.1 u.1
      rw [milnorMk_map, hαw]
    · change milnorMk Y r (Y.map β.op y.1) w = milnorMk Y q y.1 v.1
      rw [milnorMk_map, hβw]

/-- For every `X : SSet.{0}` and every finite `Y : SSet.{0}` with `T2Space |Y|`
(in particular `Y = Δ[q]` and `Y = ∂Δ[q]`), `|X ⊗ Y| ≃ₜ |X| × |Y|` naturally. -/
lemma toTopProdHomeo_exists (X Y : SSet.{0}) [Y.Finite] [T2Space |Y|] :
    ∃ invMap : C(|X| × |Y|, |X ⊗ Y|),
      Function.LeftInverse invMap (toTopProdMap X Y) ∧
      Function.RightInverse invMap (toTopProdMap X Y) := by
  have : CompactSpace |Y| := compactSpace_toTop_of_finite Y
  let stdHomeo : ∀ p : ℕ, |(Δ[p] : SSet.{0}) ⊗ Y| ≃ₜ |(Δ[p] : SSet.{0})| × |Y| := fun p =>
    letI : CompactSpace |(Δ[p] : SSet.{0}) ⊗ Y| := compactSpace_toTop_of_finite _
    letI : T2Space |(Δ[p] : SSet.{0})| :=
      T2Space.of_injective_continuous (⦋p⦌).toTopHomeo.injective (⦋p⦌).toTopHomeo.continuous
    letI : T2Space (|(Δ[p] : SSet.{0})| × |Y|) := inferInstance
    (toTopProdMap (Δ[p] : SSet.{0}) Y).continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ (toTopProdMap_bijective (Δ[p] : SSet.{0}) Y))
  let cellCur : ∀ (p : ℕ) (x : X _⦋p⦌), C(stdSimplex ℝ (Fin (p + 1)), C(|Y|, |X ⊗ Y|)) :=
    fun p x =>
      (((SSet.toTop.map (SSet.yonedaEquiv.symm x ▷ Y)).hom.comp
        ⟨(stdHomeo p).symm, (stdHomeo p).symm.continuous⟩).comp
        ((⟨(⦋p⦌).toTopHomeo.symm, (⦋p⦌).toTopHomeo.symm.continuous⟩ : C(_, _)).prodMap
          (.id |Y|))).curry
  have hcell_nat : ∀ {p q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) (x : X _⦋p⦌)
      (v : stdSimplex ℝ (Fin (q + 1))) (y : |Y|),
      cellCur q (X.map θ.op x) v y = cellCur p x (stdSimplex.map θ v) y := by
    intro p q θ x v y
    have hyx : SSet.yonedaEquiv.symm (X.map θ.op x) =
        SSet.stdSimplex.map θ ≫ SSet.yonedaEquiv.symm x := yonedaEquiv_symm_map_eq θ x
    have hθ_inv : SSet.toTop.map (SSet.stdSimplex.map θ ▷ Y)
        ((stdHomeo q).symm ((⦋q⦌).toTopHomeo.symm v, y)) =
        (stdHomeo p).symm ((⦋p⦌).toTopHomeo.symm (stdSimplex.map θ v), y) := by
      apply (stdHomeo p).injective
      rw [Homeomorph.apply_symm_apply, SimplexCategory.toTopHomeo_symm_naturality_apply θ v]
      have hcomm : toTopProdMap (Δ[p] : SSet.{0}) Y
          (SSet.toTop.map (SSet.stdSimplex.map θ ▷ Y)
            ((stdHomeo q).symm ((⦋q⦌).toTopHomeo.symm v, y))) =
          Prod.map (SSet.toTop.map (SSet.stdSimplex.map θ)) id
            (stdHomeo q ((stdHomeo q).symm ((⦋q⦌).toTopHomeo.symm v, y))) := by
        apply Prod.ext
        · change (SSet.toTop.map _ ≫ SSet.toTop.map (fst _ _)) _ =
            (SSet.toTop.map (fst _ _) ≫ SSet.toTop.map _) _
          rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, whiskerRight_fst]
        · change (SSet.toTop.map _ ≫ SSet.toTop.map (snd _ _)) _ = SSet.toTop.map (snd _ _) _
          rw [← SSet.toTop.map_comp, whiskerRight_snd]
      exact hcomm.trans (by rw [Homeomorph.apply_symm_apply]; rfl)
    dsimp [cellCur]
    rw [hyx, comp_whiskerRight, SSet.toTop.map_comp]
    change SSet.toTop.map (SSet.yonedaEquiv.symm x ▷ Y)
      (SSet.toTop.map (SSet.stdSimplex.map θ ▷ Y) _) = _
    exact congrArg (SSet.toTop.map (SSet.yonedaEquiv.symm x ▷ Y)) hθ_inv
  let mCur : C(Milnor X, C(|Y|, |X ⊗ Y|)) :=
    milnorLift cellCur (fun θ x v => ContinuousMap.ext fun y => hcell_nat θ x v y)
  let invMap : C(|X| × |Y|, |X ⊗ Y|) :=
    ⟨fun q => mCur ((milnorHomeo X).symm q.1) q.2,
     continuous_eval.comp ((mCur.continuous.comp
       ((milnorHomeo X).symm.continuous.comp continuous_fst)).prodMk continuous_snd)⟩
  have hri : Function.RightInverse invMap (toTopProdMap X Y) := by
    rintro ⟨zx, y⟩
    obtain ⟨wx, rfl⟩ := (milnorHomeo X).surjective zx
    refine @Quot.ind _ _
      (fun w => toTopProdMap X Y (invMap (milnorHomeo X w, y)) = (milnorHomeo X w, y))
      (fun ⟨p, ⟨x⟩, u⟩ => ?_) wx
    change toTopProdMap X Y (mCur ((milnorHomeo X).symm (milnorHomeo X (milnorMk X p x u))) y) = _
    rw [Homeomorph.symm_apply_apply]
    change toTopProdMap X Y (SSet.toTop.map (SSet.yonedaEquiv.symm x ▷ Y)
      ((stdHomeo p).symm ((⦋p⦌).toTopHomeo.symm u, y))) = (phiMap X p x u, y)
    have hnat : toTopProdMap X Y (SSet.toTop.map (SSet.yonedaEquiv.symm x ▷ Y)
        ((stdHomeo p).symm ((⦋p⦌).toTopHomeo.symm u, y))) =
        Prod.map (SSet.toTop.map (SSet.yonedaEquiv.symm x)) id
          (stdHomeo p ((stdHomeo p).symm ((⦋p⦌).toTopHomeo.symm u, y))) := by
      apply Prod.ext
      · change (SSet.toTop.map _ ≫ SSet.toTop.map (fst _ _)) _ =
          (SSet.toTop.map (fst _ _) ≫ SSet.toTop.map _) _
        rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, whiskerRight_fst]
      · change (SSet.toTop.map _ ≫ SSet.toTop.map (snd _ _)) _ = SSet.toTop.map (snd _ _) _
        rw [← SSet.toTop.map_comp, whiskerRight_snd]
    rw [hnat, Homeomorph.apply_symm_apply]; rfl
  exact ⟨invMap, fun z => (toTopProdMap_bijective X Y).1 (hri (toTopProdMap X Y z)), hri⟩

noncomputable def toTopProdHomeo (X Y : SSet.{0}) [Y.Finite] [T2Space |Y|] :
    |X ⊗ Y| ≃ₜ |X| × |Y| where
  toFun := toTopProdMap X Y
  invFun := (toTopProdHomeo_exists X Y).choose
  left_inv := (toTopProdHomeo_exists X Y).choose_spec.1
  right_inv := (toTopProdHomeo_exists X Y).choose_spec.2
  continuous_toFun := (toTopProdMap X Y).continuous
  continuous_invFun := (toTopProdHomeo_exists X Y).choose.continuous

@[simp] lemma toTopProdHomeo_apply (X Y : SSet.{0}) [Y.Finite] [T2Space |Y|] (z : |X ⊗ Y|) :
    toTopProdHomeo X Y z = (SSet.toTop.map (fst X Y) z, SSet.toTop.map (snd X Y) z) := rfl

lemma toTop_stdSimplex_t2 (q : ℕ) : T2Space |(Δ[q] : SSet.{0})| :=
  T2Space.of_injective_continuous (⦋q⦌).toTopHomeo.injective (⦋q⦌).toTopHomeo.continuous

lemma toTop_boundary_t2 (q : ℕ) : T2Space |(SSet.boundary.{0} q : SSet.{0})| :=
  t2Space_toTop_of_subcomplex_stdSimplex (SSet.boundary.{0} q)

/-- Every simplicial homotopy `H : X ⊗ Δ[1] ⟶ Y` realizes to a topological homotopy
between `|ι₀ ≫ H|` and `|ι₁ ≫ H|`. -/
noncomputable def simplicialHomotopyToTop {X Y : SSet.{0}} (H : X ⊗ Δ[1] ⟶ Y) :
    (SSet.toTop.map (SSet.ι₀ ≫ H)).hom.Homotopy (SSet.toTop.map (SSet.ι₁ ≫ H)).hom := by
  have : T2Space |(Δ[1] : SSet.{0})| := toTop_stdSimplex_t2 1
  let eProd : |X ⊗ Δ[1]| ≃ₜ |X| × |(Δ[1] : SSet.{0})| := toTopProdHomeo X Δ[1]
  let eI : |(Δ[1] : SSet.{0})| ≃ₜ TopCat.I.{0} := TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI
  have heI0 : eI.symm (ULift.up (0 : unitInterval)) =
      SSet.toTop.map (SSet.stdSimplex.δ 1) default := by
    apply eI.injective; refine (eI.apply_symm_apply _).trans ?_; symm
    apply ULift.down_injective
    change stdSimplexHomeomorphUnitInterval ((⦋1⦌).toTopHomeo
      (SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ 1)) default)) = 0
    rw [← stdSimplexHomeomorphUnitInterval_zero, SimplexCategory.toTopHomeo_naturality_apply,
      Subsingleton.elim ((⦋0⦌).toTopHomeo default) (stdSimplex.vertex 0), stdSimplex.map_vertex]
    rfl
  have heI1 : eI.symm (ULift.up (1 : unitInterval)) =
      SSet.toTop.map (SSet.stdSimplex.δ 0) default := by
    apply eI.injective; refine (eI.apply_symm_apply _).trans ?_; symm
    apply ULift.down_injective
    change stdSimplexHomeomorphUnitInterval ((⦋1⦌).toTopHomeo
      (SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ 0)) default)) = 1
    rw [← stdSimplexHomeomorphUnitInterval_one, SimplexCategory.toTopHomeo_naturality_apply,
      Subsingleton.elim ((⦋0⦌).toTopHomeo default) (stdSimplex.vertex 0), stdSimplex.map_vertex]
    rfl
  have hι0 : ∀ x : |X|, eProd.symm (x, eI.symm (ULift.up 0)) = SSet.toTop.map SSet.ι₀ x := by
    intro x; apply eProd.injective
    refine (eProd.apply_symm_apply _).trans ?_; rw [heI0]; symm
    apply Prod.ext
    · change (SSet.toTop.map SSet.ι₀ ≫ SSet.toTop.map (fst _ _)) x = x
      rw [← SSet.toTop.map_comp]; simp
    · change (SSet.toTop.map SSet.ι₀ ≫ SSet.toTop.map (snd _ _)) x = _
      rw [← SSet.toTop.map_comp]
      have hs : SSet.ι₀ ≫ snd X Δ[1] =
          (toUnit X ≫ SSet.stdSimplex.isTerminalObj₀.from _) ≫ SSet.stdSimplex.δ (1 : Fin 2) := by
        ext ⟨m⟩ z; induction m using SimplexCategory.rec with | _ m =>
        apply SSet.stdSimplex.objEquiv.injective; ext r : 3
        simp [SSet.ι₀, SSet.stdSimplex.δ_one_eq_const]
      rw [hs, SSet.toTop.map_comp]
      exact congrArg (SSet.toTop.map (SSet.stdSimplex.δ 1)) (Subsingleton.elim _ _)
  have hι1 : ∀ x : |X|, eProd.symm (x, eI.symm (ULift.up 1)) = SSet.toTop.map SSet.ι₁ x := by
    intro x; apply eProd.injective
    refine (eProd.apply_symm_apply _).trans ?_; rw [heI1]; symm
    apply Prod.ext
    · change (SSet.toTop.map SSet.ι₁ ≫ SSet.toTop.map (fst _ _)) x = x
      rw [← SSet.toTop.map_comp]; simp
    · change (SSet.toTop.map SSet.ι₁ ≫ SSet.toTop.map (snd _ _)) x = _
      rw [← SSet.toTop.map_comp]
      have hs : SSet.ι₁ ≫ snd X Δ[1] =
          (toUnit X ≫ SSet.stdSimplex.isTerminalObj₀.from _) ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
        ext ⟨m⟩ z; induction m using SimplexCategory.rec with | _ m =>
        apply SSet.stdSimplex.objEquiv.injective; ext r : 3
        simp [SSet.ι₁, SSet.stdSimplex.δ_zero_eq_const]
      rw [hs, SSet.toTop.map_comp]
      exact congrArg (SSet.toTop.map (SSet.stdSimplex.δ 0)) (Subsingleton.elim _ _)
  exact
    { toFun := fun q => SSet.toTop.map H (eProd.symm (q.2, eI.symm (ULift.up q.1)))
      continuous_toFun := (SSet.toTop.map H).hom.continuous.comp
        (eProd.symm.continuous.comp (continuous_snd.prodMk
          (eI.symm.continuous.comp (continuous_uliftUp.comp continuous_fst))))
      map_zero_left := fun x => by
        dsimp only; rw [hι0, SSet.toTop.map_comp]; rfl
      map_one_left := fun x => by
        dsimp only; rw [hι1, SSet.toTop.map_comp]; rfl }

/-! ## Section 2: Bisimplicial realization theorem for levelwise homotopy equivalences -/

section Bisimplicial

open Classical

lemma hasHEP_id (X : TopCat.{0}) : HasHEP (𝟙 X) :=
  fun _ _ _ h h0 => ⟨h, fun x => h0 x, fun _ _ => rfl⟩

lemma isPushout_subcomplex_sup {X : SSet.{0}} (A C : X.Subcomplex) :
    IsPushout
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ C ≤ A))
      (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ C ≤ C))
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ C))
      (SSet.Subcomplex.homOfLE (le_sup_right : C ≤ A ⊔ C)) := by
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
    (show SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ C ≤ A) ≫
        SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ C) =
      SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ C ≤ C) ≫
        SSet.Subcomplex.homOfLE (le_sup_right : C ≤ A ⊔ C) from rfl)
    (fun s =>
      { app := fun k => TypeCat.ofHom fun z : (A ⊔ C).obj k =>
          if hA : z.1 ∈ A.obj k then s.inl.app k ⟨z.1, hA⟩
          else s.inr.app k ⟨z.1, (Set.mem_union z.1 (A.obj k) (C.obj k)).mp z.2 |>.resolve_left hA⟩
        naturality := fun {k l} θ => ConcreteCategory.hom_ext _ _ fun z => by
          have hinr : ∀ (w : X.obj k) (hw : w ∈ C.obj k) (hAC : w ∈ (A ⊔ C).obj k),
              (if hA : w ∈ A.obj k then s.inl.app k ⟨w, hA⟩
               else s.inr.app k ⟨w,
                 (Set.mem_union w (A.obj k) (C.obj k)).mp hAC |>.resolve_left hA⟩) =
                s.inr.app k ⟨w, hw⟩ := fun w hw _ => by
            split_ifs with hA
            · exact ConcreteCategory.congr_hom (congrArg (fun t => t.app k) s.condition)
                ⟨w, ⟨hA, hw⟩⟩
            · rfl
          have hinr_l : ∀ (w : X.obj l) (hw : w ∈ C.obj l) (hAC : w ∈ (A ⊔ C).obj l),
              (if hA : w ∈ A.obj l then s.inl.app l ⟨w, hA⟩
               else s.inr.app l ⟨w,
                 (Set.mem_union w (A.obj l) (C.obj l)).mp hAC |>.resolve_left hA⟩) =
                s.inr.app l ⟨w, hw⟩ := fun w hw _ => by
            split_ifs with hA
            · exact ConcreteCategory.congr_hom (congrArg (fun t => t.app l) s.condition)
                ⟨w, ⟨hA, hw⟩⟩
            · rfl
          by_cases hA : z.1 ∈ A.obj k
          · have hAl : X.map θ z.1 ∈ A.obj l := A.map θ hA
            change (if h : X.map θ z.1 ∈ A.obj l then s.inl.app l ⟨X.map θ z.1, h⟩ else _) =
              s.pt.map θ (if h : z.1 ∈ A.obj k then s.inl.app k ⟨z.1, h⟩ else _)
            rw [dif_pos hAl, dif_pos hA]
            exact ConcreteCategory.congr_hom (s.inl.naturality θ) ⟨z.1, hA⟩
          · have hC : z.1 ∈ C.obj k :=
              (Set.mem_union z.1 (A.obj k) (C.obj k)).mp z.2 |>.resolve_left hA
            have hCl : X.map θ z.1 ∈ C.obj l := C.map θ hC
            refine (hinr_l (X.map θ z.1) hCl ((A ⊔ C).map θ z.2)).trans ?_
            refine Eq.trans ?_ (congrArg (s.pt.map θ) (hinr z.1 hC z.2).symm)
            exact ConcreteCategory.congr_hom (s.inr.naturality θ) ⟨z.1, hC⟩ })
    (fun s => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => dif_pos a.2))
    (fun s => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun c => by
      change (if hA : c.1 ∈ A.obj k then s.inl.app k ⟨c.1, hA⟩ else _) = s.inr.app k c
      split_ifs with hA
      · exact ConcreteCategory.congr_hom (congrArg (fun t => t.app k) s.condition) ⟨c.1, ⟨hA, c.2⟩⟩
      · rfl))
    (fun s m h1 h2 => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z => by
      change m.app k z = if hA : z.1 ∈ A.obj k then s.inl.app k ⟨z.1, hA⟩ else _
      split_ifs with hA
      · exact (ConcreteCategory.congr_hom (congrArg (fun t => t.app k) h1) ⟨z.1, hA⟩)
      · exact (ConcreteCategory.congr_hom (congrArg (fun t => t.app k) h2)
          ⟨z.1, (Set.mem_union z.1 (A.obj k) (C.obj k)).mp z.2 |>.resolve_left hA⟩))))

def subcomplexProdIso {X Y : SSet.{0}} (S : X.Subcomplex) (T : Y.Subcomplex) :
    (S.prod T : SSet.{0}) ≅ (S : SSet.{0}) ⊗ (T : SSet.{0}) :=
  NatIso.ofComponents
    (fun _ => Equiv.toIso
      { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
        invFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    (fun _ => rfl)

def subcomplexTopIso (X : SSet.{0}) : ((⊤ : X.Subcomplex) : SSet.{0}) ≅ X :=
  NatIso.ofComponents
    (fun _ => Equiv.toIso
      { toFun := fun z => z.1
        invFun := fun x => ⟨x, trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
    (fun _ => rfl)

lemma isIso_toRange_of_retraction {A B : SSet.{0}} (f : A ⟶ B) (r : B ⟶ A)
    (hfr : f ≫ r = 𝟙 A) : IsIso (SSet.Subcomplex.toRange f) :=
  ⟨⟨{ app := fun k => TypeCat.ofHom fun z => r.app k z.1
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun z =>
        ConcreteCategory.congr_hom (r.naturality θ) z.1 },
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a =>
      ConcreteCategory.congr_hom (congrArg (fun t : A ⟶ A => t.app k) hfr) a),
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨b, a, ha⟩ =>
      Subtype.ext (by
        change f.app k (r.app k b) = b
        rw [← ha]
        exact congrArg (f.app k)
          (ConcreteCategory.congr_hom (congrArg (fun t : A ⟶ A => t.app k) hfr) a)))⟩⟩

lemma isIso_lift_image_of_retraction {A B : SSet.{0}} (f : A ⟶ B) (r : B ⟶ A)
    (hfr : f ≫ r = 𝟙 A) (S : A.Subcomplex) (T : B.Subcomplex) (hST : S.image f = T) :
    IsIso (SSet.Subcomplex.lift (S.ι ≫ f)
      (show SSet.Subcomplex.range (S.ι ≫ f) ≤ T by
        rw [← hST]; intro k _ ⟨a, ha⟩; exact ⟨a.1, a.2, ha⟩) :
      (S : SSet.{0}) ⟶ (T : SSet.{0})) :=
  ⟨⟨{ app := fun k => TypeCat.ofHom fun z : T.obj k =>
        ⟨r.app k z.1, by
          have hz : z.1 ∈ (S.image f).obj k := by rw [hST]; exact z.2
          rcases hz with ⟨a, haS, ha⟩
          have hrfa : r.app k (f.app k a) = a :=
            ConcreteCategory.congr_hom (congrArg (fun t : A ⟶ A => t.app k) hfr) a
          rw [← ha, hrfa]; exact haS⟩
      naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun z =>
        Subtype.ext (ConcreteCategory.congr_hom (r.naturality θ) z.1) },
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a =>
      Subtype.ext (ConcreteCategory.congr_hom (congrArg (fun t : A ⟶ A => t.app k) hfr) a.1)),
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z =>
      Subtype.ext (by
        have hz : z.1 ∈ (S.image f).obj k := by rw [hST]; exact z.2
        rcases hz with ⟨a, _, ha⟩
        change f.app k (r.app k z.1) = z.1
        rw [← ha]
        exact congrArg (f.app k)
          (ConcreteCategory.congr_hom (congrArg (fun t : A ⟶ A => t.app k) hfr) a)))⟩⟩

lemma isTopHomotopyEquiv_whiskerRight {X₁ X₂ : SSet.{0}} (f : X₁ ⟶ X₂) (Y : SSet.{0})
    [Y.Finite] [T2Space |Y|] (hf : IsTopHomotopyEquiv (SSet.toTop.map f).hom) :
    IsTopHomotopyEquiv (SSet.toTop.map (f ▷ Y)).hom := by
  let e₁ := toTopProdHomeo X₁ Y
  let e₂ := toTopProdHomeo X₂ Y
  have hfac : (SSet.toTop.map (f ▷ Y)).hom =
      (⟨e₂.symm, e₂.symm.continuous⟩ : C(_, _)).comp
        (((SSet.toTop.map f).hom.prodMap (.id |Y|)).comp ⟨e₁, e₁.continuous⟩) := by
    ext z : 1
    apply e₂.injective
    change e₂ (SSet.toTop.map (f ▷ Y) z) = e₂ (e₂.symm _)
    rw [e₂.apply_symm_apply]
    apply Prod.ext
    · change (SSet.toTop.map (f ▷ Y) ≫ SSet.toTop.map (fst _ _)) z =
        (SSet.toTop.map (fst _ _) ≫ SSet.toTop.map f) z
      rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, whiskerRight_fst]
    · change (SSet.toTop.map (f ▷ Y) ≫ SSet.toTop.map (snd _ _)) z =
        SSet.toTop.map (snd _ _) z
      rw [← SSet.toTop.map_comp, whiskerRight_snd]
  rw [hfac]
  exact ((IsTopHomotopyEquiv.of_homeomorph e₁).comp
    (hf.prodMap (IsTopHomotopyEquiv.id |Y|))).comp (IsTopHomotopyEquiv.of_homeomorph e₂.symm)

lemma isTopHomotopyEquiv_fst_stdSimplex (X : SSet.{0}) (q : ℕ) :
    IsTopHomotopyEquiv (SSet.toTop.map (fst X (Δ[q] : SSet.{0}))).hom := by
  have : T2Space |(Δ[q] : SSet.{0})| := toTop_stdSimplex_t2 q
  let e := toTopProdHomeo X (Δ[q] : SSet.{0})
  have hfac : (SSet.toTop.map (fst X (Δ[q] : SSet.{0}))).hom =
      (ContinuousMap.fst : C(|X| × |(Δ[q] : SSet.{0})|, |X|)).comp ⟨e, e.continuous⟩ :=
    ContinuousMap.ext fun _ => rfl
  rw [hfac]
  refine (IsTopHomotopyEquiv.of_homeomorph e).comp ?_
  let eq := (⦋q⦌).toTopHomeo
  let v₀ : stdSimplex ℝ (Fin (q + 1)) := stdSimplex.vertex 0
  let sec : C(|X|, |X| × |(Δ[q] : SSet.{0})|) :=
    (ContinuousMap.id |X|).prodMk (ContinuousMap.const |X| (eq.symm v₀))
  have hconv : ∀ (t : unitInterval) (u : stdSimplex ℝ (Fin (q + 1))),
      (fun i : Fin (q + 1) => (1 - (t : ℝ)) * v₀.1 i + (t : ℝ) * u.1 i) ∈
        stdSimplex ℝ (Fin (q + 1)) := fun t u =>
    ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (v₀.2.1 i))
        (mul_nonneg t.2.1 (u.2.1 i)),
     by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, v₀.2.2, u.2.2]; ring⟩
  refine ⟨sec, ⟨{
    toFun := fun p => (p.2.1, eq.symm ⟨fun i =>
      (1 - (p.1 : ℝ)) * v₀.1 i + (p.1 : ℝ) * (eq p.2.2).1 i, hconv p.1 (eq p.2.2)⟩)
    continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
      (eq.symm.continuous.comp (Continuous.subtype_mk (continuous_pi fun i =>
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).mul
            ((continuous_apply i).comp (continuous_subtype_val.comp
              (eq.continuous.comp (continuous_snd.comp continuous_snd)))))) _))
    map_zero_left := fun p => by
      refine Prod.ext rfl ?_
      change eq.symm _ = eq.symm v₀; congr 1; apply Subtype.ext; funext i
      simp [Set.Icc.coe_zero]
    map_one_left := fun p => by
      refine Prod.ext rfl ?_
      refine (congrArg eq.symm (Subtype.ext (funext fun i => ?_))).trans
        (eq.symm_apply_apply p.2)
      simp [Set.Icc.coe_one] }⟩, ⟨ContinuousMap.Homotopy.refl (.id |X|)⟩⟩

def bisimpS0 (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (q : ℕ) :
    B.obj (op ⦋0⦌) ⟶ B.obj (op ⦋q⦌) :=
  B.map (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op

def bisimpV0 (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (q : ℕ) :
    B.obj (op ⦋q⦌) ⟶ B.obj (op ⦋0⦌) :=
  B.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op

lemma bisimpS0_comp_map (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) {p q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) :
    bisimpS0 B p ≫ B.map θ.op = bisimpS0 B q := by
  dsimp [bisimpS0]; rw [← B.map_comp, ← op_comp]
  exact congrArg (fun φ : ⦋q⦌ ⟶ ⦋0⦌ => B.map φ.op) (Subsingleton.elim _ _)

lemma bisimpS0_v0 (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (q : ℕ) :
    bisimpS0 B q ≫ bisimpV0 B q = 𝟙 (B.obj (op ⦋0⦌)) := by
  dsimp [bisimpS0, bisimpV0]; rw [← B.map_comp, ← op_comp]
  rw [show SimplexCategory.const ⦋0⦌ ⦋q⦌ 0 ≫ SimplexCategory.const ⦋q⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from
    Subsingleton.elim _ _, op_id, B.map_id]

def bisimpLsub (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (d k : ℕ) :
    (B.obj (op ⦋d + 1⦌)).Subcomplex :=
  ⨆ (j : Fin (d + 1)), ⨆ (_ : j.1 < k),
    SSet.Subcomplex.range (B.map (SimplexCategory.σ j).op)

lemma mem_bisimpLsub_iff (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (d k : ℕ)
    {m : SimplexCategoryᵒᵖ} (x : (B.obj (op ⦋d + 1⦌)).obj m) :
    x ∈ (bisimpLsub B d k).obj m ↔
      ∃ (j : Fin (d + 1)), j.1 < k ∧
        x ∈ Set.range ((B.map (SimplexCategory.σ j).op).app m) := by
  simp only [bisimpLsub, Subfunctor.iSup_obj, Set.mem_iUnion, exists_prop]; rfl

def bisimpS0ToLsub (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (d k : ℕ) (hk : 1 ≤ k) :
    B.obj (op ⦋0⦌) ⟶ (bisimpLsub B d k : SSet.{0}) :=
  SSet.Subcomplex.lift (bisimpS0 B (d + 1)) (by
    intro m _ hx
    rcases hx with ⟨x₀, rfl⟩
    rw [mem_bisimpLsub_iff]
    refine ⟨⟨0, d.succ_pos⟩, lt_of_lt_of_le Nat.zero_lt_one hk, (bisimpS0 B d).app m x₀, ?_⟩
    exact ConcreteCategory.congr_hom
      (congrArg (fun t : B.obj (op ⦋0⦌) ⟶ B.obj (op ⦋d + 1⦌) => t.app m)
        (bisimpS0_comp_map B (SimplexCategory.σ 0))) x₀)

lemma isTopHomotopyEquiv_bisimpS0ToLsub (B : SimplexCategoryᵒᵖ ⥤ SSet.{0})
    (hB : ∀ q : ℕ, IsTopHomotopyEquiv (SSet.toTop.map (bisimpS0 B q)).hom) :
    ∀ (d k : ℕ) (hk1 : 1 ≤ k) (_ : k ≤ d + 1),
      IsTopHomotopyEquiv (SSet.toTop.map (bisimpS0ToLsub B d k hk1)).hom := by
  have base_one : ∀ d : ℕ,
      IsTopHomotopyEquiv (SSet.toTop.map (bisimpS0ToLsub B d 1 le_rfl)).hom := fun d => by
    let σ0 : B.obj (op ⦋d⦌) ⟶ B.obj (op ⦋d + 1⦌) := B.map (SimplexCategory.σ 0).op
    let δ0 : B.obj (op ⦋d + 1⦌) ⟶ B.obj (op ⦋d⦌) := B.map (SimplexCategory.δ 0).op
    have hret : σ0 ≫ δ0 = 𝟙 _ := by
      dsimp [σ0, δ0]; rw [← B.map_comp, ← op_comp]
      have h0 : SimplexCategory.δ (0 : Fin (d + 2)) ≫ SimplexCategory.σ (0 : Fin (d + 1)) =
          𝟙 ⦋d⦌ := SimplexCategory.δ_comp_σ_self (i := (0 : Fin (d + 1)))
      rw [h0, op_id, B.map_id]
    have heq : bisimpLsub B d 1 = SSet.Subcomplex.range σ0 := by
      ext m x; rw [mem_bisimpLsub_iff]
      refine ⟨fun ⟨j, hj, hx⟩ => by
        have : j = 0 := Fin.ext (show j.1 = 0 by omega)
        subst this; exact hx,
        fun hx => ⟨0, Nat.zero_lt_one, hx⟩⟩
    let liftMap : B.obj (op ⦋d⦌) ⟶ (bisimpLsub B d 1 : SSet.{0}) :=
      SSet.Subcomplex.lift σ0 (by rw [heq])
    have : IsIso liftMap := by
      have him : (⊤ : (B.obj (op ⦋d⦌)).Subcomplex).image σ0 = bisimpLsub B d 1 := by
        rw [heq]; ext m x
        exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, trivial, hy⟩⟩
      let g : ((⊤ : (B.obj (op ⦋d⦌)).Subcomplex) : SSet.{0}) ⟶ (bisimpLsub B d 1 : SSet.{0}) :=
        SSet.Subcomplex.lift ((⊤ : (B.obj (op ⦋d⦌)).Subcomplex).ι ≫ σ0)
          (show SSet.Subcomplex.range _ ≤ bisimpLsub B d 1 by
            rw [← him]; intro m _ ⟨a, ha⟩; exact ⟨a.1, a.2, ha⟩)
      have : IsIso g := isIso_lift_image_of_retraction σ0 δ0 hret ⊤ _ him
      have hfg : liftMap = (subcomplexTopIso (B.obj (op ⦋d⦌))).inv ≫ g := rfl
      rw [hfg]; infer_instance
    have hcomp : bisimpS0 B d ≫ liftMap = bisimpS0ToLsub B d 1 le_rfl := by
      rw [← cancel_mono (bisimpLsub B d 1).ι, Category.assoc]
      exact (congrArg (bisimpS0 B d ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans
        ((bisimpS0_comp_map B (SimplexCategory.σ 0)).trans (SSet.Subcomplex.lift_ι _ _).symm)
    rw [← hcomp, SSet.toTop.map_comp]
    exact (hB d).comp (IsTopHomotopyEquiv.of_isIso (SSet.toTop.map liftMap))
  intro d
  induction d with
  | zero =>
    intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk; exact base_one 0
  | succ e ih_e =>
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k' ih_k =>
      intro hk1 hk2
      by_cases hk0 : k' = 0
      · subst hk0; exact base_one (e + 1)
      · have hk'1 : 1 ≤ k' := by omega
        have hk'2 : k' ≤ e + 1 := by omega
        let j0 : Fin (e + 2) := ⟨k', hk2⟩
        let sk : B.obj (op ⦋e + 1⦌) ⟶ B.obj (op ⦋e + 2⦌) := B.map (SimplexCategory.σ j0).op
        let rk : B.obj (op ⦋e + 2⦌) ⟶ B.obj (op ⦋e + 1⦌) :=
          B.map (SimplexCategory.δ j0.castSucc).op
        have hret : sk ≫ rk = 𝟙 _ := by
          dsimp [sk, rk]; rw [← B.map_comp, ← op_comp,
            SimplexCategory.δ_comp_σ_self, op_id, B.map_id]
        let A := bisimpLsub B (e + 1) k'
        let C := SSet.Subcomplex.range sk
        have hsup : A ⊔ C = bisimpLsub B (e + 1) (k' + 1) := by
          ext m x
          change x ∈ A.obj m ∨ x ∈ C.obj m ↔ _
          rw [mem_bisimpLsub_iff, mem_bisimpLsub_iff]
          constructor
          · rintro (⟨j, hj, hx⟩ | hx)
            · exact ⟨j, by omega, hx⟩
            · exact ⟨j0, lt_add_one k', hx⟩
          · rintro ⟨j, hj, hx⟩
            by_cases hlt : j.1 < k'
            · exact Or.inl ⟨j, hlt, hx⟩
            · have hjeq : j = j0 := Fin.ext (by change j.1 = k'; omega)
              subst hjeq; exact Or.inr hx
        have hinf : (bisimpLsub B e k').image sk = A ⊓ C := by
          ext m x
          constructor
          · rintro ⟨v, hv, rfl⟩
            refine ⟨?_, ⟨v, rfl⟩⟩
            rw [mem_bisimpLsub_iff] at hv ⊢
            rcases hv with ⟨j, hj, w, rfl⟩
            let jl : Fin (e + 1) := ⟨k' - 1, by omega⟩
            have hjl_succ : jl.succ = j0 := Fin.ext (by change k' - 1 + 1 = k'; omega)
            have hle : j ≤ jl := Fin.le_def.mpr (by change j.1 ≤ k' - 1; omega)
            have hss : SimplexCategory.σ j0 ≫ SimplexCategory.σ j =
                SimplexCategory.σ j.castSucc ≫ SimplexCategory.σ jl := by
              rw [← hjl_succ]; exact (SimplexCategory.σ_comp_σ hle).symm
            refine ⟨j.castSucc, hj, (B.map (SimplexCategory.σ jl).op).app m w, ?_⟩
            change (B.map (SimplexCategory.σ j.castSucc).op).app m
              ((B.map (SimplexCategory.σ jl).op).app m w) =
              (B.map (SimplexCategory.σ j0).op).app m
                ((B.map (SimplexCategory.σ j).op).app m w)
            have hmap : B.map (SimplexCategory.σ jl).op ≫
                B.map (SimplexCategory.σ j.castSucc).op =
                B.map (SimplexCategory.σ j).op ≫ B.map (SimplexCategory.σ j0).op := by
              rw [← B.map_comp, ← B.map_comp, ← op_comp, ← op_comp, hss]
            exact ConcreteCategory.congr_hom (congrArg (fun t : _ ⟶ _ => NatTrans.app t m) hmap) w
          · rintro ⟨hxA, v, rfl⟩
            refine ⟨v, ?_, rfl⟩
            rw [mem_bisimpLsub_iff] at hxA ⊢
            rcases hxA with ⟨j, hj, u, hu⟩
            let j' : Fin (e + 1) := ⟨j.1, by omega⟩
            have hj_eq : j = j'.castSucc := Fin.ext rfl
            let jl : Fin (e + 1) := ⟨k' - 1, by omega⟩
            have hjl_succ : jl.succ = j0 := Fin.ext (by change k' - 1 + 1 = k'; omega)
            have hds : SimplexCategory.δ j0.succ ≫ SimplexCategory.σ j =
                SimplexCategory.σ j' ≫ SimplexCategory.δ jl.succ := by
              rw [hj_eq, ← hjl_succ]
              have hgt : j'.castSucc < jl.succ := Fin.lt_def.mpr
                (by change j.1 < k' - 1 + 1; omega)
              exact SimplexCategory.δ_comp_σ_of_gt hgt
            have hv_eq : v = (B.map (SimplexCategory.δ j0.succ).op).app m
                ((B.map (SimplexCategory.σ j).op).app m u) := by
              rw [hu]
              have h1 : sk ≫ B.map (SimplexCategory.δ j0.succ).op = 𝟙 _ := by
                dsimp [sk]; rw [← B.map_comp, ← op_comp,
                  SimplexCategory.δ_comp_σ_succ, op_id, B.map_id]
              exact (ConcreteCategory.congr_hom
                (congrArg (fun t : _ ⟶ _ => NatTrans.app t m) h1) v).symm
            refine ⟨j', hj, (B.map (SimplexCategory.δ jl.succ).op).app m u, ?_⟩
            rw [hv_eq]
            have hmap : B.map (SimplexCategory.δ jl.succ).op ≫
                B.map (SimplexCategory.σ j').op =
                B.map (SimplexCategory.σ j).op ≫ B.map (SimplexCategory.δ j0.succ).op := by
              rw [← B.map_comp, ← B.map_comp, ← op_comp, ← op_comp, hds]
            exact ConcreteCategory.congr_hom (congrArg (fun t : _ ⟶ _ => NatTrans.app t m) hmap) u
        let gInf : (bisimpLsub B e k' : SSet.{0}) ⟶
            ((A ⊓ C : (B.obj (op ⦋e + 2⦌)).Subcomplex) : SSet.{0}) :=
          SSet.Subcomplex.lift ((bisimpLsub B e k').ι ≫ sk)
            (show SSet.Subcomplex.range _ ≤ A ⊓ C by
              rw [← hinf]; intro m _ ⟨a, ha⟩; exact ⟨a.1, a.2, ha⟩)
        have : IsIso gInf := isIso_lift_image_of_retraction sk rk hret _ _ hinf
        have : IsIso (SSet.Subcomplex.toRange sk) := isIso_toRange_of_retraction sk rk hret
        let f₀ : B.obj (op ⦋0⦌) ⟶ ((A ⊓ C : (B.obj (op ⦋e + 2⦌)).Subcomplex) : SSet.{0}) :=
          bisimpS0ToLsub B e k' hk'1 ≫ gInf
        let f₁ : B.obj (op ⦋0⦌) ⟶ (A : SSet.{0}) := bisimpS0ToLsub B (e + 1) k' hk'1
        let f₂ : B.obj (op ⦋0⦌) ⟶ (C : SSet.{0}) :=
          bisimpS0 B (e + 1) ≫ SSet.Subcomplex.toRange sk
        let eSup : ((A ⊔ C : (B.obj (op ⦋e + 2⦌)).Subcomplex) : SSet.{0}) ≅
            (bisimpLsub B (e + 1) (k' + 1) : SSet.{0}) :=
          SSet.Subcomplex.eqToIso hsup
        let fP : B.obj (op ⦋0⦌) ⟶ ((A ⊔ C : (B.obj (op ⦋e + 2⦌)).Subcomplex) : SSet.{0}) :=
          bisimpS0ToLsub B (e + 1) (k' + 1) hk1 ≫ eSup.inv
        have hpoX : IsPushout (𝟙 |B.obj (op ⦋0⦌)|) (𝟙 |B.obj (op ⦋0⦌)|)
            (𝟙 |B.obj (op ⦋0⦌)|) (𝟙 |B.obj (op ⦋0⦌)|) :=
          IsPushout.of_horiz_isIso ⟨rfl⟩
        have hpoY := (isPushout_subcomplex_sup A C).map SSet.toTop
        have hiY : HasHEP (SSet.toTop.map
            (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ C ≤ C))) := by
          let sub : (C : SSet.{0}).Subcomplex := (A ⊓ C).preimage C.ι
          let eSub : ((A ⊓ C : (B.obj (op ⦋e + 2⦌)).Subcomplex) : SSet.{0}) ≅ (sub : SSet.{0}) :=
            NatIso.ofComponents
              (fun _ => Equiv.toIso
                { toFun := fun z => ⟨⟨z.1, z.2.2⟩, z.2⟩
                  invFun := fun z => ⟨z.1.1, z.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl })
              (fun _ => rfl)
          have hsub : SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ C ≤ C) = eSub.hom ≫ sub.ι := rfl
          rw [hsub, SSet.toTop.map_comp]
          exact HasHEP.of_arrow_iso (SSet.toTop.mapIso eSub).symm (Iso.refl _)
            (by simp) (hasHEP_toTop_subcomplex sub)
        have heP : IsTopHomotopyEquiv (SSet.toTop.map fP).hom :=
          gluing_isTopHomotopyEquiv hpoX hpoY (hasHEP_id _) hiY
            (SSet.toTop.map f₀) (SSet.toTop.map f₁) (SSet.toTop.map f₂) (SSet.toTop.map fP)
            (by rw [Category.id_comp, ← SSet.toTop.map_comp]
                refine congrArg SSet.toTop.map
                  (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x₀ =>
                    Subtype.ext ?_))
                exact (ConcreteCategory.congr_hom
                  (congrArg (fun t : _ ⟶ _ => NatTrans.app t m)
                    (bisimpS0_comp_map B (SimplexCategory.σ j0))) x₀).symm)
            (by rw [Category.id_comp, ← SSet.toTop.map_comp]
                exact congrArg SSet.toTop.map
                  (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun _ =>
                    Subtype.ext rfl)))
            (by rw [Category.id_comp, ← SSet.toTop.map_comp]
                refine congrArg SSet.toTop.map
                  (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x₀ =>
                    Subtype.ext ?_))
                have heSup : ∀ (T₁ T₂ : (B.obj (op ⦋e + 2⦌)).Subcomplex) (h : T₁ = T₂)
                    (z : T₂.obj m), ((SSet.Subcomplex.eqToIso h).inv.app m z).1 = z.1 := by
                  intro T₁ T₂ h z; subst h; rfl
                exact heSup _ _ hsup _)
            (by rw [Category.id_comp, ← SSet.toTop.map_comp]
                refine congrArg SSet.toTop.map
                  (NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x₀ =>
                    Subtype.ext ?_))
                have heSup : ∀ (T₁ T₂ : (B.obj (op ⦋e + 2⦌)).Subcomplex) (h : T₁ = T₂)
                    (z : T₂.obj m), ((SSet.Subcomplex.eqToIso h).inv.app m z).1 = z.1 := by
                  intro T₁ T₂ h z; subst h; rfl
                exact (heSup _ _ hsup _).trans (ConcreteCategory.congr_hom
                  (congrArg (fun t : _ ⟶ _ => NatTrans.app t m)
                    (bisimpS0_comp_map B (SimplexCategory.σ j0))) x₀).symm)
            (by rw [SSet.toTop.map_comp]
                exact (ih_e k' hk'1 hk'2).comp
                  (IsTopHomotopyEquiv.of_isIso (SSet.toTop.map gInf)))
            (ih_k hk'1 (by omega))
            (by rw [SSet.toTop.map_comp]
                exact (hB (e + 1)).comp
                  (IsTopHomotopyEquiv.of_isIso (SSet.toTop.map (SSet.Subcomplex.toRange sk))))
        have hback : bisimpS0ToLsub B (e + 1) (k' + 1) hk1 = fP ≫ eSup.hom := by simp [fP]
        rw [hback, SSet.toTop.map_comp]
        exact heP.comp (IsTopHomotopyEquiv.of_isIso (SSet.toTop.map eSup.hom))

lemma hasHEP_toTop_homOfLE {X : SSet.{0}} {S T : X.Subcomplex} (h : S ≤ T) :
    HasHEP (SSet.toTop.map (SSet.Subcomplex.homOfLE h)) := by
  let sub : (T : SSet.{0}).Subcomplex := S.preimage T.ι
  let eSub : (S : SSet.{0}) ≅ (sub : SSet.{0}) :=
    NatIso.ofComponents
      (fun m => Equiv.toIso
        { toFun := fun z => ⟨⟨z.1, h m z.2⟩, z.2⟩
          invFun := fun z => ⟨z.1.1, z.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      (fun _ => rfl)
  have hsub : SSet.Subcomplex.homOfLE h = eSub.hom ≫ sub.ι := rfl
  rw [hsub, SSet.toTop.map_comp]
  exact HasHEP.of_arrow_iso (SSet.toTop.mapIso eSub).symm (Iso.refl _)
    (by simp) (hasHEP_toTop_subcomplex sub)

def bisimpPsub (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (d : ℕ) :
    (B.obj (op ⦋d + 1⦌) ⊗ (Δ[d + 1] : SSet.{0})).Subcomplex :=
  ((⊤ : (B.obj (op ⦋d + 1⦌)).Subcomplex).prod (SSet.boundary.{0} (d + 1))) ⊔
    ((bisimpLsub B d (d + 1)).prod ⊤)

def bisimpS0ProdToPsub (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (d : ℕ) :
    B.obj (op ⦋0⦌) ⊗ (Δ[d + 1] : SSet.{0}) ⟶ (bisimpPsub B d : SSet.{0}) :=
  SSet.Subcomplex.lift (bisimpS0 B (d + 1) ▷ (Δ[d + 1] : SSet.{0})) (by
    intro m _ hz
    rcases hz with ⟨⟨x₀, α⟩, rfl⟩
    refine Or.inr ⟨?_, trivial⟩
    change (bisimpS0 B (d + 1)).app m x₀ ∈ (bisimpLsub B d (d + 1)).obj m
    exact ((bisimpS0ToLsub B d (d + 1) (Nat.succ_pos d)).app m x₀).2)

lemma isTopHomotopyEquiv_bisimpS0ProdToPsub (B : SimplexCategoryᵒᵖ ⥤ SSet.{0})
    (hB : ∀ q : ℕ, IsTopHomotopyEquiv (SSet.toTop.map (bisimpS0 B q)).hom) (d : ℕ) :
    IsTopHomotopyEquiv (SSet.toTop.map (bisimpS0ProdToPsub B d)).hom := by
  have : T2Space |(Δ[d + 1] : SSet.{0})| := toTop_stdSimplex_t2 (d + 1)
  have : T2Space |(SSet.boundary.{0} (d + 1) : SSet.{0})| := toTop_boundary_t2 (d + 1)
  let B0 := B.obj (op ⦋0⦌)
  let Bq := B.obj (op ⦋d + 1⦌)
  let L := bisimpLsub B d (d + 1)
  let Bd := SSet.boundary.{0} (d + 1)
  let A : (Bq ⊗ (Δ[d + 1] : SSet.{0})).Subcomplex := (⊤ : Bq.Subcomplex).prod Bd
  let C : (Bq ⊗ (Δ[d + 1] : SSet.{0})).Subcomplex := L.prod ⊤
  let iB0 : B0 ⊗ (Bd : SSet.{0}) ⟶ B0 ⊗ (Δ[d + 1] : SSet.{0}) := B0 ◁ Bd.ι
  have hpoX : IsPushout (𝟙 |B0 ⊗ (Bd : SSet.{0})|) (SSet.toTop.map iB0)
      (SSet.toTop.map iB0) (𝟙 |B0 ⊗ (Δ[d + 1] : SSet.{0})|) :=
    IsPushout.of_horiz_isIso ⟨by simp⟩
  have hiX : HasHEP (SSet.toTop.map iB0) := by
    let sub0 : (B0 ⊗ (Δ[d + 1] : SSet.{0})).Subcomplex := (⊤ : B0.Subcomplex).prod Bd
    let e0 : (sub0 : SSet.{0}) ≅ B0 ⊗ (Bd : SSet.{0}) :=
      subcomplexProdIso ⊤ Bd ≪≫ whiskerRightIso (subcomplexTopIso B0) (Bd : SSet.{0})
    have hi0 : iB0 = e0.inv ≫ sub0.ι := rfl
    rw [hi0, SSet.toTop.map_comp]
    exact HasHEP.of_arrow_iso (SSet.toTop.mapIso e0) (Iso.refl _)
      (by simp) (hasHEP_toTop_subcomplex sub0)
  have hpoY := (isPushout_subcomplex_sup A C).map SSet.toTop
  have hiY : HasHEP (SSet.toTop.map (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ C ≤ C))) :=
    hasHEP_toTop_homOfLE inf_le_right
  have : SSet.Finite (Bd : SSet.{0}) := inferInstance
  let sL : B0 ⟶ (L : SSet.{0}) := bisimpS0ToLsub B d (d + 1) (Nat.succ_pos d)
  have hsL : IsTopHomotopyEquiv (SSet.toTop.map sL).hom :=
    isTopHomotopyEquiv_bisimpS0ToLsub B hB d (d + 1) (Nat.succ_pos d) le_rfl
  let eInf : (L : SSet.{0}) ⊗ (Bd : SSet.{0}) ≅
      ((A ⊓ C : (Bq ⊗ (Δ[d + 1] : SSet.{0})).Subcomplex) : SSet.{0}) :=
    NatIso.ofComponents
      (fun _ => Equiv.toIso
        { toFun := fun p => ⟨(p.1.1, p.2.1), ⟨⟨trivial, p.2.2⟩, ⟨p.1.2, trivial⟩⟩⟩
          invFun := fun z => (⟨z.1.1, z.2.2.1⟩, ⟨z.1.2, z.2.1.2⟩)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
      (fun _ => rfl)
  let eA : Bq ⊗ (Bd : SSet.{0}) ≅ (A : SSet.{0}) :=
    (subcomplexProdIso ⊤ Bd ≪≫ whiskerRightIso (subcomplexTopIso Bq) (Bd : SSet.{0})).symm
  let eC : (L : SSet.{0}) ⊗ (Δ[d + 1] : SSet.{0}) ≅ (C : SSet.{0}) :=
    (subcomplexProdIso L ⊤ ≪≫ whiskerLeftIso (L : SSet.{0}) (subcomplexTopIso _)).symm
  let f₀ : B0 ⊗ (Bd : SSet.{0}) ⟶
      ((A ⊓ C : (Bq ⊗ (Δ[d + 1] : SSet.{0})).Subcomplex) : SSet.{0}) :=
    (sL ▷ (Bd : SSet.{0})) ≫ eInf.hom
  let f₁ : B0 ⊗ (Bd : SSet.{0}) ⟶ (A : SSet.{0}) := (bisimpS0 B (d + 1) ▷ (Bd : SSet.{0})) ≫ eA.hom
  let f₂ : B0 ⊗ (Δ[d + 1] : SSet.{0}) ⟶ (C : SSet.{0}) :=
    (sL ▷ (Δ[d + 1] : SSet.{0})) ≫ eC.hom
  exact gluing_isTopHomotopyEquiv hpoX hpoY hiX hiY
    (SSet.toTop.map f₀) (SSet.toTop.map f₁) (SSet.toTop.map f₂)
    (SSet.toTop.map (bisimpS0ProdToPsub B d))
    (by rw [Category.id_comp, ← SSet.toTop.map_comp]; exact congrArg SSet.toTop.map rfl)
    (by rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp]; exact congrArg SSet.toTop.map rfl)
    (by refine (SSet.toTop.map_comp iB0 (bisimpS0ProdToPsub B d)).symm.trans ?_
        refine Eq.trans ?_
          (SSet.toTop.map_comp f₁ (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ C)))
        exact congrArg SSet.toTop.map rfl)
    (by rw [Category.id_comp, ← SSet.toTop.map_comp]; exact congrArg SSet.toTop.map rfl)
    (by rw [SSet.toTop.map_comp]
        exact (isTopHomotopyEquiv_whiskerRight sL (Bd : SSet.{0}) hsL).comp
          (IsTopHomotopyEquiv.of_isIso (SSet.toTop.map eInf.hom)))
    (by rw [SSet.toTop.map_comp]
        exact (isTopHomotopyEquiv_whiskerRight (bisimpS0 B (d + 1)) (Bd : SSet.{0})
          (hB (d + 1))).comp (IsTopHomotopyEquiv.of_isIso (SSet.toTop.map eA.hom)))
    (by rw [SSet.toTop.map_comp]
        exact (isTopHomotopyEquiv_whiskerRight sL (Δ[d + 1] : SSet.{0}) hsL).comp
          (IsTopHomotopyEquiv.of_isIso (SSet.toTop.map eC.hom)))

def bisimpDiag (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) : SSet.{0} where
  obj k := (B.obj k).obj k
  map {k l} θ := TypeCat.ofHom fun x => (B.map θ).app l ((B.obj k).map θ x)
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    change (B.map (𝟙 k)).app k ((B.obj k).map (𝟙 k) x) = x
    rw [B.map_id, (B.obj k).map_id]; rfl
  map_comp {k l m} θ₁ θ₂ := ConcreteCategory.hom_ext _ _ fun x => by
    change (B.map (θ₁ ≫ θ₂)).app m ((B.obj k).map (θ₁ ≫ θ₂) x) =
      (B.map θ₂).app m ((B.obj l).map θ₂ ((B.map θ₁).app l ((B.obj k).map θ₁ x)))
    rw [B.map_comp, (B.obj k).map_comp, NatTrans.comp_app, types_comp_apply, types_comp_apply]
    exact congrArg ((B.map θ₂).app m)
      (ConcreteCategory.congr_hom ((B.map θ₁).naturality θ₂) ((B.obj k).map θ₁ x))

def bisimpDiagIncl (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) :
    B.obj (op ⦋0⦌) ⟶ bisimpDiag B where
  app k := (B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op).app k
  naturality {k l} θ := ConcreteCategory.hom_ext _ _ fun x => by
    change (B.map (SimplexCategory.const l.unop ⦋0⦌ 0).op).app l ((B.obj (op ⦋0⦌)).map θ x) =
      (B.map θ).app l ((B.obj k).map θ ((B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op).app k x))
    have h1 := ConcreteCategory.congr_hom
      ((B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op).naturality θ) x
    change (B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op).app l ((B.obj (op ⦋0⦌)).map θ x) =
      (B.obj k).map θ ((B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op).app k x) at h1
    rw [← h1]
    have hcomp : SimplexCategory.const l.unop ⦋0⦌ 0 =
        θ.unop ≫ SimplexCategory.const k.unop ⦋0⦌ 0 := Subsingleton.elim _ _
    have hmap : B.map (SimplexCategory.const l.unop ⦋0⦌ 0).op =
        B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op ≫ B.map θ := by
      rw [hcomp, op_comp, B.map_comp]; rfl
    exact ConcreteCategory.congr_hom (congrArg (fun t => t.app l) hmap) _

def bisimpHSk (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) : ℕ →o (bisimpDiag B).Subcomplex where
  toFun q :=
    { obj := fun k => Set.ofPred fun x : (bisimpDiag B).obj k =>
        ∃ (q' : ℕ), q' ≤ q ∧ ∃ (α : k.unop ⟶ ⦋q'⦌) (y : (B.obj (op ⦋q'⦌)).obj k),
          (B.map α.op).app k y = x
      map := fun {k l} θ x hx => by
        rcases hx with ⟨q', hq', α, y, rfl⟩
        refine ⟨q', hq', θ.unop ≫ α, (B.obj (op ⦋q'⦌)).map θ y, ?_⟩
        change (B.map (θ.unop ≫ α).op).app l ((B.obj (op ⦋q'⦌)).map θ y) =
          (B.map θ).app l ((B.obj k).map θ ((B.map α.op).app k y))
        rw [op_comp, B.map_comp, NatTrans.comp_app, types_comp_apply]
        exact congrArg ((B.map θ).app l)
          (ConcreteCategory.congr_hom ((B.map α.op).naturality θ) y) }
  monotone' := fun q₁ q₂ hle k x ⟨q', hq', α, y, hy⟩ =>
    ⟨q', le_trans hq' hle, α, y, hy⟩

lemma bisimpHSk_iSup (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) :
    ⨆ q, bisimpHSk B q = ⊤ := by
  ext ⟨k⟩ x
  induction k using SimplexCategory.rec with | _ r =>
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  exact ⟨fun _ => trivial, fun _ => ⟨r, r, le_rfl, 𝟙 ⦋r⦌, x, by rw [op_id, B.map_id]; rfl⟩⟩

def bisimpS0ToHSk (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (q : ℕ) :
    B.obj (op ⦋0⦌) ⟶ (bisimpHSk B q : SSet.{0}) :=
  SSet.Subcomplex.lift (bisimpDiagIncl B) (by
    intro k _ hx
    rcases hx with ⟨x₀, rfl⟩
    exact ⟨0, Nat.zero_le q, SimplexCategory.const k.unop ⦋0⦌ 0, x₀, rfl⟩)

lemma isIso_bisimpS0ToHSk_zero (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) :
    IsIso (bisimpS0ToHSk B 0) :=
  ⟨⟨{ app := fun k => TypeCat.ofHom fun z =>
        (B.map (SimplexCategory.const ⦋0⦌ k.unop 0).op).app k z.1
      naturality := fun {k l} θ => ConcreteCategory.hom_ext _ _ fun z => by
        change (B.map (SimplexCategory.const ⦋0⦌ l.unop 0).op).app l
            ((B.map θ).app l ((B.obj k).map θ z.1)) =
          (B.obj (op ⦋0⦌)).map θ ((B.map (SimplexCategory.const ⦋0⦌ k.unop 0).op).app k z.1)
        have hnat := ConcreteCategory.congr_hom
          ((B.map (SimplexCategory.const ⦋0⦌ k.unop 0).op).naturality θ) z.1
        change (B.map (SimplexCategory.const ⦋0⦌ k.unop 0).op).app l ((B.obj k).map θ z.1) =
          (B.obj (op ⦋0⦌)).map θ ((B.map (SimplexCategory.const ⦋0⦌ k.unop 0).op).app k z.1) at hnat
        rw [← hnat]
        have h2 : (B.map (SimplexCategory.const ⦋0⦌ l.unop 0).op).app l
            ((B.map θ).app l ((B.obj k).map θ z.1)) =
            (B.map (SimplexCategory.const ⦋0⦌ l.unop 0 ≫ θ.unop).op).app l
              ((B.obj k).map θ z.1) := by
          rw [op_comp, B.map_comp]; rfl
        rcases z.2 with ⟨q', hq', α, y, hy⟩
        have hq0 : q' = 0 := Nat.eq_zero_of_le_zero hq'; subst hq0
        have hy' : (B.obj k).map θ z.1 =
            (B.map α.op).app l ((B.obj (op ⦋0⦌)).map θ y) := by
          rw [← hy]
          exact (ConcreteCategory.congr_hom ((B.map α.op).naturality θ) y).symm
        rw [h2, hy']
        have h3 : ∀ (φ : ⦋0⦌ ⟶ k.unop),
            (B.map φ.op).app l ((B.map α.op).app l ((B.obj (op ⦋0⦌)).map θ y)) =
            (B.obj (op ⦋0⦌)).map θ y := fun φ => by
          have : B.map α.op ≫ B.map φ.op = 𝟙 (B.obj (op ⦋0⦌)) := by
            rw [← B.map_comp, ← op_comp,
              show φ ≫ α = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id, B.map_id]
          exact ConcreteCategory.congr_hom (congrArg (fun t : _ ⟶ _ => NatTrans.app t l) this) _
        exact (h3 _).trans (h3 _).symm },
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun x₀ => by
      have hmap : B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op ≫
          B.map (SimplexCategory.const ⦋0⦌ k.unop 0).op = 𝟙 (B.obj (op ⦋0⦌)) := by
        rw [← B.map_comp, ← op_comp,
          show SimplexCategory.const ⦋0⦌ k.unop 0 ≫ SimplexCategory.const k.unop ⦋0⦌ 0 = 𝟙 ⦋0⦌ from
            Subsingleton.elim _ _, op_id, B.map_id]
      exact ConcreteCategory.congr_hom (congrArg (fun t : _ ⟶ _ => NatTrans.app t k) hmap) x₀),
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (by
      rcases z.2 with ⟨q', hq', α, y, hy⟩
      have hq0 : q' = 0 := Nat.eq_zero_of_le_zero hq'; subst hq0
      have hα : α = SimplexCategory.const k.unop ⦋0⦌ 0 := Subsingleton.elim _ _
      subst hα
      change (B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op).app k
        ((B.map (SimplexCategory.const ⦋0⦌ k.unop 0).op).app k z.1) = z.1
      rw [← hy]
      have hmap : B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op ≫
          B.map (SimplexCategory.const ⦋0⦌ k.unop 0).op = 𝟙 (B.obj (op ⦋0⦌)) := by
        rw [← B.map_comp, ← op_comp,
          show SimplexCategory.const ⦋0⦌ k.unop 0 ≫ SimplexCategory.const k.unop ⦋0⦌ 0 = 𝟙 ⦋0⦌ from
            Subsingleton.elim _ _, op_id, B.map_id]
      exact congrArg ((B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op).app k)
        (ConcreteCategory.congr_hom (congrArg (fun t : _ ⟶ _ => NatTrans.app t k) hmap) y)))⟩⟩

def bisimpAtt (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (d : ℕ) :
    B.obj (op ⦋d + 1⦌) ⊗ (Δ[d + 1] : SSet.{0}) ⟶ (bisimpHSk B (d + 1) : SSet.{0}) where
  app k := TypeCat.ofHom fun p =>
    let α : k.unop ⟶ ⦋d + 1⦌ := SSet.stdSimplex.objEquiv p.2
    ⟨(B.map α.op).app k p.1, ⟨d + 1, le_rfl, α, p.1, rfl⟩⟩
  naturality {k l} θ := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (by
    let α : k.unop ⟶ ⦋d + 1⦌ := SSet.stdSimplex.objEquiv p.2
    have hα' : SSet.stdSimplex.objEquiv ((Δ[d + 1] : SSet.{0}).map θ p.2) = θ.unop ≫ α := rfl
    change (B.map (θ.unop ≫ α).op).app l ((B.obj (op ⦋d + 1⦌)).map θ p.1) =
      (B.map θ).app l ((B.obj k).map θ ((B.map α.op).app k p.1))
    rw [op_comp, B.map_comp, NatTrans.comp_app, types_comp_apply]
    exact congrArg ((B.map θ).app l)
      (ConcreteCategory.congr_hom ((B.map α.op).naturality θ) p.1))

lemma stdSimplex_mem_boundary_iff {d : ℕ} {k : SimplexCategoryᵒᵖ}
    (s : (Δ[d + 1] : SSet.{0}).obj k) :
    s ∈ (SSet.boundary.{0} (d + 1)).obj k ↔
      ¬ Function.Surjective (SSet.stdSimplex.objEquiv s).toOrderHom := by
  rw [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩ hsurj
    obtain ⟨r, hr⟩ := hsurj j
    have hmem : j ∈ Finset.image (SSet.stdSimplex.objEquiv s).toOrderHom ⊤ :=
      Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
    exact Finset.notMem_singleton.mp (Finset.mem_compl.mp (hj hmem)) rfl
  · intro hns
    rw [Function.Surjective] at hns; push Not at hns
    obtain ⟨j, hj⟩ := hns
    refine ⟨j, fun a ha => ?_⟩
    rcases Finset.mem_image.mp ha with ⟨r, -, rfl⟩
    exact Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (hj r))

lemma factor_of_not_surjective {d : ℕ} {m : SimplexCategory} (α : m ⟶ ⦋d + 1⦌)
    (hns : ¬ Function.Surjective α.toOrderHom) :
    ∃ (j : Fin (d + 2)) (β : m ⟶ ⦋d⦌), β ≫ SimplexCategory.δ j = α := by
  rw [Function.Surjective] at hns; push Not at hns
  obtain ⟨j, hj⟩ := hns
  let βfun : Fin (m.len + 1) → Fin (d + 1) := fun r =>
    if hlt : (α.toOrderHom r).1 < j.1 then
      ⟨(α.toOrderHom r).1, by have : j.1 < d + 2 := j.2; omega⟩
    else ⟨(α.toOrderHom r).1 - 1, by
      have hne : (α.toOrderHom r).1 ≠ j.1 := fun h => hj r (Fin.ext h)
      have : (α.toOrderHom r).1 < d + 2 := (α.toOrderHom r).2
      omega⟩
  have hval : ∀ r, (βfun r).1 =
      if (α.toOrderHom r).1 < j.1 then (α.toOrderHom r).1 else (α.toOrderHom r).1 - 1 := by
    intro r; dsimp [βfun]; split_ifs <;> rfl
  have hmono : Monotone βfun := fun r₁ r₂ hr => by
    have hle : (α.toOrderHom r₁).1 ≤ (α.toOrderHom r₂).1 := α.toOrderHom.monotone hr
    rw [Fin.le_def, hval, hval]; split_ifs <;> omega
  refine ⟨j, SimplexCategory.Hom.mk ⟨βfun, hmono⟩, ?_⟩
  ext r : 3
  have hgoal : (j.succAbove (βfun r)).1 = (α.toOrderHom r).1 := by
    by_cases hlt : (α.toOrderHom r).1 < j.1
    · have hc : (βfun r).castSucc < j := Fin.lt_def.mpr (by
        change (βfun r).1 < j.1; rw [hval, if_pos hlt]; exact hlt)
      rw [Fin.succAbove_of_castSucc_lt _ _ hc]; change (βfun r).1 = _; rw [hval, if_pos hlt]
    · have hne : (α.toOrderHom r).1 ≠ j.1 := fun h => hj r (Fin.ext h)
      have hc : j ≤ (βfun r).castSucc := Fin.le_def.mpr (by
        change j.1 ≤ (βfun r).1; rw [hval, if_neg hlt]; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hc]; change (βfun r).1 + 1 = _
      rw [hval, if_neg hlt]; omega
  exact Fin.ext hgoal

def bisimpAttBdry (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (d : ℕ) :
    (bisimpPsub B d : SSet.{0}) ⟶ (bisimpHSk B d : SSet.{0}) :=
  SSet.Subcomplex.lift
    ((bisimpPsub B d).ι ≫ bisimpAtt B d ≫ (bisimpHSk B (d + 1)).ι) (by
      intro k _ hz
      rcases hz with ⟨⟨⟨y, s⟩, hP⟩, rfl⟩
      let α : k.unop ⟶ ⦋d + 1⦌ := SSet.stdSimplex.objEquiv s
      change (B.map α.op).app k y ∈ (bisimpHSk B d).obj k
      rcases (Set.mem_union (y, s) _ _).mp hP with ⟨-, hs⟩ | ⟨hy, -⟩
      · obtain ⟨j, β, hβ⟩ := factor_of_not_surjective α
          ((stdSimplex_mem_boundary_iff s).mp hs)
        refine ⟨d, le_rfl, β, (B.map (SimplexCategory.δ j).op).app k y, ?_⟩
        rw [← hβ, op_comp, B.map_comp]; rfl
      · rw [mem_bisimpLsub_iff] at hy
        rcases hy with ⟨j, -, y', rfl⟩
        refine ⟨d, le_rfl, α ≫ SimplexCategory.σ j, y', ?_⟩
        rw [op_comp, B.map_comp]; rfl)

lemma bisimpAtt_isPushout (B : SimplexCategoryᵒᵖ ⥤ SSet.{0}) (d : ℕ) :
    IsPushout
      (bisimpAttBdry B d)
      (bisimpPsub B d).ι
      (SSet.Subcomplex.homOfLE ((bisimpHSk B).monotone (Nat.le_succ d)))
      (bisimpAtt B d) := by
  have hcomm : bisimpAttBdry B d ≫
      SSet.Subcomplex.homOfLE ((bisimpHSk B).monotone (Nat.le_succ d)) =
      (bisimpPsub B d).ι ≫ bisimpAtt B d := by
    rw [← cancel_mono (bisimpHSk B (d + 1)).ι]; rfl
  let Hss (k : SimplexCategoryᵒᵖ) : SSet.{0} :=
    { obj := fun m => (B.obj m).obj k
      map := fun θ => (B.map θ).app k
      map_id := fun m => by simp
      map_comp := fun θ₁ θ₂ => by simp }
  have hnondeg_iff : ∀ (k : SimplexCategoryᵒᵖ) (y : (B.obj (op ⦋d + 1⦌)).obj k),
      y ∈ (Hss k).nonDegenerate (d + 1) ↔ y ∉ (bisimpLsub B d (d + 1)).obj k := by
    intro k y
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.mem_degenerate_iff]
    change ¬ (∃ (m : ℕ) (_ : m < d + 1) (f : ⦋d + 1⦌ ⟶ ⦋m⦌) (_ : Epi f),
        y ∈ Set.range ((B.map f.op).app k)) ↔ _
    rw [← SSet.mem_degenerate_iff (X := Hss k), SSet.degenerate_eq_iUnion_range_σ,
      Set.mem_iUnion, mem_bisimpLsub_iff]
    exact not_congr ⟨fun ⟨j, hj⟩ => ⟨j, j.2, hj⟩, fun ⟨j, _, hj⟩ => ⟨j, hj⟩⟩
  have houtside : ∀ (k : SimplexCategoryᵒᵖ)
      (p : (B.obj (op ⦋d + 1⦌)).obj k × (Δ[d + 1] : SSet.{0}).obj k),
      p ∉ (bisimpPsub B d).obj k →
      ((bisimpAtt B d).app k p).1 ∉ (bisimpHSk B d).obj k := by
    intro ⟨k⟩ ⟨y, s⟩ hnotP hmem
    induction k using SimplexCategory.rec with | _ r =>
    have hns : s ∉ (SSet.boundary.{0} (d + 1)).obj (op ⦋r⦌) :=
      fun hs => hnotP (Or.inl ⟨trivial, hs⟩)
    have hny : y ∉ (bisimpLsub B d (d + 1)).obj (op ⦋r⦌) :=
      fun hy => hnotP (Or.inr ⟨hy, trivial⟩)
    have hsurj : Function.Surjective (SSet.stdSimplex.objEquiv s).toOrderHom :=
      Classical.not_not.mp ((stdSimplex_mem_boundary_iff s).not.mp hns)
    have hepi : Epi (SSet.stdSimplex.objEquiv s) :=
      SimplexCategory.epi_iff_surjective.mpr hsurj
    have hynd : y ∈ (Hss (op ⦋r⦌)).nonDegenerate (d + 1) :=
      (hnondeg_iff (op ⦋r⦌) y).mpr hny
    rcases hmem with ⟨q', hq', β, z, hz⟩
    obtain ⟨q₀, π, hπ, z₀, hz₀⟩ := (Hss (op ⦋r⦌)).exists_nonDegenerate z
    have hle_q : q₀ ≤ q' := by
      have := Fintype.card_le_of_surjective _ (SimplexCategory.epi_iff_surjective.mp hπ)
      simp only [Fintype.card_fin] at this; omega
    have hrep2 : ((bisimpAtt B d).app (op ⦋r⦌) (y, s)).1 =
        (Hss (op ⦋r⦌)).map (β ≫ π).op z₀.1 := by
      rw [← hz, hz₀, op_comp, Functor.map_comp_apply]
    obtain ⟨q₁, π₁, hπ₁, w₁, hw₁⟩ :=
      (Hss (op ⦋r⦌)).exists_nonDegenerate (((bisimpAtt B d).app (op ⦋r⦌) (y, s)).1)
    have h1 : d + 1 = q₁ := (Hss (op ⦋r⦌)).unique_nonDegenerate_dim _
      (f₁ := SSet.stdSimplex.objEquiv s) (f₂ := π₁)
      (y₁ := ⟨y, hynd⟩) (y₂ := w₁) rfl hw₁
    subst h1
    have hfac : ∃ (m : ℕ) (_ : m < d + 1), ∃ (f : ⦋r⦌ ⟶ ⦋m⦌),
        ((bisimpAtt B d).app (op ⦋r⦌) (y, s)).1 ∈ Set.range ((Hss (op ⦋r⦌)).map f.op) :=
      ⟨q₀, by omega, β ≫ π, z₀.1, hrep2.symm⟩
    rcases hfac with ⟨m, hm, f, z', hz'⟩
    -- Factor f = e ≫ mono in SimplexCategory (image factorization):
    let img : Finset (Fin (m + 1)) := Finset.univ.image f.toOrderHom
    have hne : img.Nonempty := ⟨f.toOrderHom 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    have hpos : 0 < img.card := hne.card_pos
    have hcard_le : img.card ≤ m + 1 :=
      (Finset.card_le_card (Finset.subset_univ _)).trans (by rw [Finset.card_fin])
    have hc_eq : img.card = img.card - 1 + 1 := by omega
    let emb := img.orderEmbOfFin hc_eq
    let incl : ⦋img.card - 1⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk emb.toOrderHom
    have hmem_emb : ∀ a : Fin (r + 1), f.toOrderHom a ∈ Set.range emb := fun a => by
      rw [Finset.range_orderEmbOfFin img hc_eq]
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ a))
    let efun : Fin (r + 1) → Fin (img.card - 1 + 1) := fun a => (hmem_emb a).choose
    have hefun : ∀ a, emb (efun a) = f.toOrderHom a := fun a => (hmem_emb a).choose_spec
    let emor : ⦋r⦌ ⟶ ⦋img.card - 1⦌ := SimplexCategory.Hom.mk
      ⟨efun, fun a b hab => emb.le_iff_le.mp
        (by rw [hefun, hefun]; exact f.toOrderHom.monotone hab)⟩
    have he_epi : Epi emor := SimplexCategory.epi_iff_surjective.mpr fun c => by
      rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem img hc_eq c) with ⟨a, -, ha⟩
      exact ⟨a, emb.injective ((hefun a).trans ha)⟩
    have hfeq : emor ≫ incl = f := by ext a : 3; exact hefun a
    let z'' := (Hss (op ⦋r⦌)).map incl.op z'
    obtain ⟨q₂, π₂, hπ₂, w₂, hw₂⟩ := (Hss (op ⦋r⦌)).exists_nonDegenerate z''
    have hq2_le : q₂ ≤ img.card - 1 := by
      have := Fintype.card_le_of_surjective _ (SimplexCategory.epi_iff_surjective.mp hπ₂)
      simp only [Fintype.card_fin] at this; omega
    have : Epi (emor ≫ π₂) := epi_comp emor π₂
    have hrep3 : ((bisimpAtt B d).app (op ⦋r⦌) (y, s)).1 =
        (Hss (op ⦋r⦌)).map (emor ≫ π₂).op w₂.1 := by
      rw [← hz', ← hfeq, op_comp, Functor.map_comp_apply,
        show (Hss (op ⦋r⦌)).map incl.op z' = z'' from rfl, hw₂, op_comp, Functor.map_comp_apply]
    have hdim : d + 1 = q₂ := (Hss (op ⦋r⦌)).unique_nonDegenerate_dim _
      (f₁ := SSet.stdSimplex.objEquiv s) (f₂ := emor ≫ π₂)
      (y₁ := ⟨y, hynd⟩) (y₂ := w₂) rfl hrep3
    omega
  have hexists_unique : ∀ (k : SimplexCategoryᵒᵖ) (z : (bisimpHSk B (d + 1)).obj k),
      z.1 ∉ (bisimpHSk B d).obj k →
      ∃! p : (B.obj (op ⦋d + 1⦌)).obj k × (Δ[d + 1] : SSet.{0}).obj k,
        p ∉ (bisimpPsub B d).obj k ∧ (bisimpAtt B d).app k p = z := by
    intro ⟨k⟩ z hnot
    induction k using SimplexCategory.rec with | _ r =>
    have hex : ∃ p : (B.obj (op ⦋d + 1⦌)).obj (op ⦋r⦌) × (Δ[d + 1] : SSet.{0}).obj (op ⦋r⦌),
        p ∉ (bisimpPsub B d).obj (op ⦋r⦌) ∧ (bisimpAtt B d).app (op ⦋r⦌) p = z := by
      rcases z.2 with ⟨q', hq', α, y, hy⟩
      by_cases hle : q' ≤ d
      · exact absurd ⟨q', hle, α, y, hy⟩ hnot
      · have hqd : q' = d + 1 := by omega
        subst hqd
        let p : (B.obj (op ⦋d + 1⦌)).obj (op ⦋r⦌) × (Δ[d + 1] : SSet.{0}).obj (op ⦋r⦌) :=
          (y, SSet.stdSimplex.objEquiv.symm α)
        have hpz : (bisimpAtt B d).app (op ⦋r⦌) p = z := Subtype.ext (by
          change (B.map (SSet.stdSimplex.objEquiv.{0}
            (SSet.stdSimplex.objEquiv.{0}.symm α)).op).app _ y = z.1
          rwa [Equiv.apply_symm_apply])
        refine ⟨p, fun hP => hnot ?_, hpz⟩
        have := ((bisimpAttBdry B d).app (op ⦋r⦌) ⟨p, hP⟩).2
        have heq : ((bisimpAttBdry B d).app (op ⦋r⦌) ⟨p, hP⟩).1 = z.1 :=
          congrArg Subtype.val hpz
        rwa [← heq]
    obtain ⟨p₀, hp₀P, hp₀z⟩ := hex
    refine ⟨p₀, ⟨hp₀P, hp₀z⟩, fun p₁ ⟨hp₁P, hp₁z⟩ => ?_⟩
    have hnd : ∀ p : (B.obj (op ⦋d + 1⦌)).obj (op ⦋r⦌) × (Δ[d + 1] : SSet.{0}).obj (op ⦋r⦌),
        p ∉ (bisimpPsub B d).obj (op ⦋r⦌) →
        Epi (SSet.stdSimplex.objEquiv p.2) ∧ p.1 ∈ (Hss (op ⦋r⦌)).nonDegenerate (d + 1) := by
      intro ⟨y, s⟩ hnp
      exact ⟨SimplexCategory.epi_iff_surjective.mpr (Classical.not_not.mp
          ((stdSimplex_mem_boundary_iff s).not.mp fun hs => hnp (Or.inl ⟨trivial, hs⟩))),
        (hnondeg_iff (op ⦋r⦌) y).mpr fun hy => hnp (Or.inr ⟨hy, trivial⟩)⟩
    obtain ⟨he0, hy0⟩ := hnd p₀ hp₀P
    obtain ⟨he1, hy1⟩ := hnd p₁ hp₁P
    have hval0 : z.1 = (Hss (op ⦋r⦌)).map (SSet.stdSimplex.objEquiv p₀.2).op p₀.1 :=
      (congrArg Subtype.val hp₀z).symm
    have hval1 : z.1 = (Hss (op ⦋r⦌)).map (SSet.stdSimplex.objEquiv p₁.2).op p₁.1 :=
      (congrArg Subtype.val hp₁z).symm
    have hyeq : (⟨p₁.1, hy1⟩ : (Hss (op ⦋r⦌)).nonDegenerate (d + 1)) = ⟨p₀.1, hy0⟩ :=
      (Hss (op ⦋r⦌)).unique_nonDegenerate_simplex z.1
        (f₁ := SSet.stdSimplex.objEquiv p₁.2) (f₂ := SSet.stdSimplex.objEquiv p₀.2)
        (y₁ := ⟨p₁.1, hy1⟩) (y₂ := ⟨p₀.1, hy0⟩) hval1 hval0
    have hmeq : SSet.stdSimplex.objEquiv p₁.2 = SSet.stdSimplex.objEquiv p₀.2 :=
      (Hss (op ⦋r⦌)).unique_nonDegenerate_map z.1
        (f₁ := SSet.stdSimplex.objEquiv p₁.2) (f₂ := SSet.stdSimplex.objEquiv p₀.2)
        (y₁ := ⟨p₁.1, hy1⟩) (y₂ := ⟨p₀.1, hy0⟩) hval1 hval0
    exact Prod.ext (congrArg Subtype.val hyeq) (SSet.stdSimplex.objEquiv.injective hmeq)
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hcomm
    (fun s =>
      let fn : ∀ (k : SimplexCategoryᵒᵖ), (bisimpHSk B (d + 1)).obj k → s.pt.obj k := fun k z =>
        if hz : z.1 ∈ (bisimpHSk B d).obj k then s.inl.app k ⟨z.1, hz⟩
        else s.inr.app k (hexists_unique k z hz).choose
      have hfn_att : ∀ (k : SimplexCategoryᵒᵖ)
          (p : (B.obj (op ⦋d + 1⦌)).obj k × (Δ[d + 1] : SSet.{0}).obj k),
          fn k ((bisimpAtt B d).app k p) = s.inr.app k p := fun k p => by
        dsimp only [fn]
        by_cases hP : p ∈ (bisimpPsub B d).obj k
        · have hz : ((bisimpAtt B d).app k p).1 ∈ (bisimpHSk B d).obj k :=
            ((bisimpAttBdry B d).app k ⟨p, hP⟩).2
          rw [dif_pos hz]
          exact ConcreteCategory.congr_hom (congrArg (fun t => t.app k) s.condition) ⟨p, hP⟩
        · have hz : ((bisimpAtt B d).app k p).1 ∉ (bisimpHSk B d).obj k := houtside k p hP
          rw [dif_neg hz]
          have huniq := (hexists_unique k ((bisimpAtt B d).app k p) hz).unique
            (hexists_unique k ((bisimpAtt B d).app k p) hz).choose_spec.1 ⟨hP, rfl⟩
          rw [huniq]
      { app := fun k => TypeCat.ofHom (fn k)
        naturality := fun {k l} θ => ConcreteCategory.hom_ext _ _ fun z => by
          change fn l ((bisimpHSk B (d + 1) : SSet.{0}).map θ z) = s.pt.map θ (fn k z)
          by_cases hz : z.1 ∈ (bisimpHSk B d).obj k
          · have hzl : ((bisimpHSk B (d + 1) : SSet.{0}).map θ z).1 ∈ (bisimpHSk B d).obj l :=
              (bisimpHSk B d).map θ hz
            dsimp only [fn]; rw [dif_pos hzl, dif_pos hz]
            exact ConcreteCategory.congr_hom (s.inl.naturality θ) ⟨z.1, hz⟩
          · obtain ⟨p, ⟨_, hpz⟩, _⟩ := hexists_unique k z hz
            rw [← hpz]
            have hnat_att := ConcreteCategory.congr_hom ((bisimpAtt B d).naturality θ) p
            have hnat' : (bisimpHSk B (d + 1) : SSet.{0}).map θ ((bisimpAtt B d).app k p) =
                (bisimpAtt B d).app l ((B.obj (op ⦋d + 1⦌) ⊗ (Δ[d + 1] : SSet.{0})).map θ p) :=
              hnat_att.symm
            rw [hnat']
            exact (hfn_att l _).trans
              ((ConcreteCategory.congr_hom (s.inr.naturality θ) p).trans
                (congrArg (s.pt.map θ) (hfn_att k p).symm)) })
    (fun s => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z => dif_pos z.2))
    (fun s => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
      change (if hz : ((bisimpAtt B d).app k p).1 ∈ (bisimpHSk B d).obj k then
        s.inl.app k ⟨_, hz⟩ else _) = s.inr.app k p
      by_cases hP : p ∈ (bisimpPsub B d).obj k
      · have hz : ((bisimpAtt B d).app k p).1 ∈ (bisimpHSk B d).obj k :=
          ((bisimpAttBdry B d).app k ⟨p, hP⟩).2
        rw [dif_pos hz]
        exact ConcreteCategory.congr_hom (congrArg (fun t => t.app k) s.condition) ⟨p, hP⟩
      · have hz := houtside k p hP
        rw [dif_neg hz]
        rw [(hexists_unique k _ hz).unique (hexists_unique k _ hz).choose_spec.1 ⟨hP, rfl⟩]))
    (fun s m h1 h2 => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z => by
      change m.app k z = if hz : z.1 ∈ (bisimpHSk B d).obj k then s.inl.app k ⟨z.1, hz⟩ else _
      split_ifs with hz
      · exact ConcreteCategory.congr_hom (congrArg (fun t => t.app k) h1) ⟨z.1, hz⟩
      · have hspec : (bisimpAtt B d).app k (hexists_unique k z hz).choose = z :=
          (hexists_unique k z hz).choose_spec.1.2
        exact (congrArg (m.app k) hspec.symm).trans
          (ConcreteCategory.congr_hom (congrArg (fun t => t.app k) h2) _))))

lemma isTopHomotopyEquiv_bisimpS0ToHSk (B : SimplexCategoryᵒᵖ ⥤ SSet.{0})
    (hB : ∀ q : ℕ, IsTopHomotopyEquiv (SSet.toTop.map (bisimpS0 B q)).hom) :
    ∀ q : ℕ, IsTopHomotopyEquiv (SSet.toTop.map (bisimpS0ToHSk B q)).hom := by
  intro q
  induction q with
  | zero =>
    have : IsIso (bisimpS0ToHSk B 0) := isIso_bisimpS0ToHSk_zero B
    exact IsTopHomotopyEquiv.of_isIso (SSet.toTop.map (bisimpS0ToHSk B 0))
  | succ d ih =>
    have : T2Space |(Δ[d + 1] : SSet.{0})| := toTop_stdSimplex_t2 (d + 1)
    let B0 := B.obj (op ⦋0⦌)
    let pr : B0 ⊗ (Δ[d + 1] : SSet.{0}) ⟶ B0 := fst B0 (Δ[d + 1] : SSet.{0})
    have hpoX : IsPushout (SSet.toTop.map pr) (𝟙 |B0 ⊗ (Δ[d + 1] : SSet.{0})|)
        (𝟙 |B0|) (SSet.toTop.map pr) :=
      IsPushout.of_vert_isIso ⟨by simp⟩
    have hpoY := (bisimpAtt_isPushout B d).map SSet.toTop
    have hiY : HasHEP (SSet.toTop.map (bisimpPsub B d).ι) :=
      hasHEP_toTop_subcomplex (bisimpPsub B d)
    have hcomm_att : pr ≫ bisimpS0ToHSk B (d + 1) =
        (bisimpS0 B (d + 1) ▷ (Δ[d + 1] : SSet.{0})) ≫ bisimpAtt B d := by
      refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun ⟨x₀, s⟩ =>
        Subtype.ext ?_)
      let α : k.unop ⟶ ⦋d + 1⦌ := SSet.stdSimplex.objEquiv s
      change (B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op).app k x₀ =
        (B.map α.op).app k ((B.map (SimplexCategory.const ⦋d + 1⦌ ⦋0⦌ 0).op).app k x₀)
      have hmap : B.map (SimplexCategory.const ⦋d + 1⦌ ⦋0⦌ 0).op ≫ B.map α.op =
          B.map (SimplexCategory.const k.unop ⦋0⦌ 0).op := by
        rw [← B.map_comp, ← op_comp]
        exact congrArg (fun φ : k.unop ⟶ ⦋0⦌ => B.map φ.op) (Subsingleton.elim _ _)
      exact (ConcreteCategory.congr_hom
        (congrArg (fun t : _ ⟶ _ => NatTrans.app t k) hmap) x₀).symm
    have hcomm_bdry : pr ≫ bisimpS0ToHSk B d =
        bisimpS0ProdToPsub B d ≫ bisimpAttBdry B d := by
      rw [← cancel_mono (SSet.Subcomplex.homOfLE ((bisimpHSk B).monotone (Nat.le_succ d)))]
      have h1 : bisimpS0ToHSk B d ≫
          SSet.Subcomplex.homOfLE ((bisimpHSk B).monotone (Nat.le_succ d)) =
          bisimpS0ToHSk B (d + 1) := rfl
      have h2 : bisimpAttBdry B d ≫
          SSet.Subcomplex.homOfLE ((bisimpHSk B).monotone (Nat.le_succ d)) =
          (bisimpPsub B d).ι ≫ bisimpAtt B d := rfl
      rw [Category.assoc, h1, Category.assoc, h2, ← Category.assoc]
      exact hcomm_att
    exact gluing_isTopHomotopyEquiv hpoX hpoY (hasHEP_id _) hiY
      (SSet.toTop.map (bisimpS0ProdToPsub B d))
      (SSet.toTop.map (bisimpS0ToHSk B d))
      (SSet.toTop.map (bisimpS0 B (d + 1) ▷ (Δ[d + 1] : SSet.{0})))
      (SSet.toTop.map (bisimpS0ToHSk B (d + 1)))
      (by rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, hcomm_bdry])
      (by rw [Category.id_comp, ← SSet.toTop.map_comp]; rfl)
      (by rw [Category.id_comp, ← SSet.toTop.map_comp]; rfl)
      (by rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, hcomm_att])
      (isTopHomotopyEquiv_bisimpS0ProdToPsub B hB d)
      ih
      (isTopHomotopyEquiv_whiskerRight (bisimpS0 B (d + 1)) (Δ[d + 1] : SSet.{0}) (hB (d + 1)))

/-- Bisimplicial realization lemma: if `B : SimplexCategoryᵒᵖ ⥤ SSet.{0}` has every constant
degeneracy `bisimpS0 B q : B_0 ⟶ B_q` inducing a homotopy equivalence on geometric realizations,
then `bisimpDiagIncl B : B_0 ⟶ diag B` induces a bijection on `π_m` for every `m : ℕ` and every
basepoint `x₀ : |B_0|`. -/
theorem bisimplicial_diagIncl_topPiMap_bijective (B : SimplexCategoryᵒᵖ ⥤ SSet.{0})
    (hB : ∀ q : ℕ, IsTopHomotopyEquiv (SSet.toTop.map (bisimpS0 B q)).hom)
    (m : ℕ) (x₀ : |B.obj (op ⦋0⦌)|) :
    Function.Bijective
      (topPiMap m (SSet.toTop.map (bisimpDiagIncl B)).hom
        (rfl : SSet.toTop.map (bisimpDiagIncl B) x₀ =
          SSet.toTop.map (bisimpDiagIncl B) x₀)) := by
  let incl := SSet.toTop.map (bisimpDiagIncl B)
  let y₀ : |bisimpDiag B| := incl x₀
  have hsq : ∀ q : ℕ, bisimpS0ToHSk B q ≫ (bisimpHSk B q).ι = bisimpDiagIncl B := fun _ => rfl
  have hbij : ∀ q : ℕ, Function.Bijective
      (topPiMap m (SSet.toTop.map (bisimpS0ToHSk B q)).hom
        (rfl : SSet.toTop.map (bisimpS0ToHSk B q) x₀ =
          SSet.toTop.map (bisimpS0ToHSk B q) x₀)) :=
    fun q => topPiMap_bijective_of_isTopHomotopyEquiv m rfl
      (isTopHomotopyEquiv_bisimpS0ToHSk B hB q)
  have hinj_ι : ∀ q : ℕ, Function.Injective (SSet.toTop.map (bisimpHSk B q).ι) :=
    fun q => (isClosedEmbedding_toTop_subcomplex (bisimpHSk B q)).injective
  have hpt : ∀ q : ℕ,
      SSet.toTop.map (bisimpHSk B q).ι (SSet.toTop.map (bisimpS0ToHSk B q) x₀) = y₀ := fun q => by
    change (SSet.toTop.map (bisimpS0ToHSk B q) ≫ SSet.toTop.map (bisimpHSk B q).ι) x₀ = y₀
    rw [← SSet.toTop.map_comp, hsq]
  constructor
  · intro α₁ α₂ hα
    refine Quotient.inductionOn₂' α₁ α₂ (fun γ₁ γ₂ heq => ?_) hα
    obtain ⟨H⟩ := Quotient.exact' heq
    obtain ⟨q, H', hH'⟩ := toTop_compact_exhaustion (bisimpDiag B) (bisimpHSk B)
      (bisimpHSk_iSup B) H.toContinuousMap
    let zq := SSet.toTop.map (bisimpS0ToHSk B q) x₀
    let sq := (SSet.toTop.map (bisimpS0ToHSk B q)).hom
    let ιq := (SSet.toTop.map (bisimpHSk B q).ι).hom
    have hH'eq : ∀ p, ιq (H' p) = H p := fun p => ContinuousMap.congr_fun hH' p
    let l₁ : GenLoop (Fin m) |(bisimpHSk B q : SSet.{0})| zq :=
      ⟨sq.comp γ₁.1, fun u hu => congrArg sq (γ₁.2 u hu)⟩
    let l₂ : GenLoop (Fin m) |(bisimpHSk B q : SSet.{0})| zq :=
      ⟨sq.comp γ₂.1, fun u hu => congrArg sq (γ₂.2 u hu)⟩
    have hl_eq : (Quotient.mk'' l₁ : π_ m _ zq) = Quotient.mk'' l₂ :=
      Quotient.sound' ⟨{
        toFun := H'
        continuous_toFun := H'.continuous
        map_zero_left := fun u => hinj_ι q ((hH'eq (0, u)).trans
          ((H.map_zero_left u).trans (by
            change incl (γ₁ u) = ιq (sq (γ₁ u))
            change incl (γ₁ u) = (SSet.toTop.map _ ≫ SSet.toTop.map _) (γ₁ u)
            rw [← SSet.toTop.map_comp, hsq])))
        map_one_left := fun u => hinj_ι q ((hH'eq (1, u)).trans
          ((H.map_one_left u).trans (by
            change incl (γ₂ u) = (SSet.toTop.map _ ≫ SSet.toTop.map _) (γ₂ u)
            rw [← SSet.toTop.map_comp, hsq])))
        prop' := fun t u hu => hinj_ι q ((hH'eq (t, u)).trans
          ((H.prop' t u hu).trans
            ((congrArg incl (γ₁.2 u hu)).trans
              ((hpt q).symm.trans (congrArg ιq (l₁.2 u hu).symm))))) }⟩
    exact (hbij q).1 hl_eq
  · intro β
    refine Quotient.inductionOn' β (fun γ => ?_)
    obtain ⟨q, g', hg'⟩ := toTop_compact_exhaustion (bisimpDiag B) (bisimpHSk B)
      (bisimpHSk_iSup B) γ.1
    let zq := SSet.toTop.map (bisimpS0ToHSk B q) x₀
    have hg'eq : ∀ u, SSet.toTop.map (bisimpHSk B q).ι (g' u) = γ u :=
      fun u => ContinuousMap.congr_fun hg' u
    let lq : GenLoop (Fin m) |(bisimpHSk B q : SSet.{0})| zq :=
      ⟨g', fun u hu => hinj_ι q ((hg'eq u).trans ((γ.2 u hu).trans (hpt q).symm))⟩
    obtain ⟨α, hα⟩ := (hbij q).2 (Quotient.mk'' lq)
    refine ⟨α, ?_⟩
    refine Quotient.inductionOn' α (fun γ₀ hγ₀ => ?_) hα
    obtain ⟨H⟩ := Quotient.exact' hγ₀
    exact Quotient.sound' ⟨{
      toFun := fun p => SSet.toTop.map (bisimpHSk B q).ι (H p)
      continuous_toFun := (SSet.toTop.map (bisimpHSk B q).ι).hom.continuous.comp H.continuous
      map_zero_left := fun u => (congrArg (SSet.toTop.map (bisimpHSk B q).ι)
        (H.map_zero_left u)).trans (by
          change (SSet.toTop.map _ ≫ SSet.toTop.map _) (γ₀ u) = incl (γ₀ u)
          rw [← SSet.toTop.map_comp, hsq])
      map_one_left := fun u => (congrArg (SSet.toTop.map (bisimpHSk B q).ι)
        (H.map_one_left u)).trans (hg'eq u)
      prop' := fun t u hu => (congrArg (SSet.toTop.map (bisimpHSk B q).ι)
        ((H.prop' t u hu).trans (congrArg (SSet.toTop.map (bisimpS0ToHSk B q)) (γ₀.2 u hu)))).trans
          ((hpt q).trans (congrArg incl (γ₀.2 u hu).symm)) }⟩

end Bisimplicial

/-! ## Section 3: Bousfield-Friedlander fibrant Gamma-spaces and proof of main theorem -/

section GammaProof

open Classical

open OMA.S_mo_325692

lemma pointedPiMap_eq_topPiMap (m : ℕ) {K L : PointedSSet} (g : K ⟶ L) :
    ∃ hbp : (SSet.toTop.map g.1).hom K.realizedBasepoint = L.realizedBasepoint,
      pointedPiMap m g = topPiMap m (SSet.toTop.map g.1).hom hbp := by
  have hbp : (SSet.toTop.map g.1).hom K.realizedBasepoint = L.realizedBasepoint :=
    (ConcreteCategory.congr_hom (SSet.toTop.map_comp
      (SSet.const K.basepoint : (Δ[0] : SSet.{0}) ⟶ K.carrier) g.1).symm default).trans
      (congrArg (fun h : (Δ[0] : SSet.{0}) ⟶ L.carrier => SSet.toTop.map h default)
        ((SSet.const_comp K.basepoint g.1).trans (congrArg SSet.const g.2)))
  refine ⟨hbp, funext fun α => ?_⟩
  refine Quotient.inductionOn' α fun γ => rfl

noncomputable def prodHomeoDelta1Left (Z : SSet.{0}) :
    |((Δ[1] : SSet.{0}) ⊗ Z : SSet.{0})| ≃ₜ |(Δ[1] : SSet.{0})| × |Z| :=
  have : T2Space |(Δ[1] : SSet.{0})| := toTop_stdSimplex_t2 1
  ((TopCat.homeoOfIso (SSet.toTop.mapIso (β_ (Δ[1] : SSet.{0}) Z))).trans
    (toTopProdHomeo Z (Δ[1] : SSet.{0}))).trans (Homeomorph.prodComm |Z| |(Δ[1] : SSet.{0})|)

lemma prodHomeoDelta1Left_fst (Z : SSet.{0}) (w : |((Δ[1] : SSet.{0}) ⊗ Z : SSet.{0})|) :
    (prodHomeoDelta1Left Z w).1 = SSet.toTop.map (fst (Δ[1] : SSet.{0}) Z) w := by
  have : (prodHomeoDelta1Left Z w).1 =
      (SSet.toTop.map (β_ (Δ[1] : SSet.{0}) Z).hom ≫
        SSet.toTop.map (snd Z (Δ[1] : SSet.{0}))) w := rfl
  rw [this, ← SSet.toTop.map_comp, braiding_hom_snd]

lemma prodHomeoDelta1Left_snd (Z : SSet.{0}) (w : |((Δ[1] : SSet.{0}) ⊗ Z : SSet.{0})|) :
    (prodHomeoDelta1Left Z w).2 = SSet.toTop.map (snd (Δ[1] : SSet.{0}) Z) w := by
  have : (prodHomeoDelta1Left Z w).2 =
      (SSet.toTop.map (β_ (Δ[1] : SSet.{0}) Z).hom ≫
        SSet.toTop.map (fst Z (Δ[1] : SSet.{0}))) w := rfl
  rw [this, ← SSet.toTop.map_comp, braiding_hom_fst]

lemma spectrumBond_at_boundary (X : GammaSpace) (n : ℕ)
    (t : unitInterval) (z : |(evalSphere X n).carrier|)
    (h : t = 0 ∨ t = 1 ∨ z = (evalSphere X n).realizedBasepoint) :
    SSet.toTop.map (spectrumBondSSet X n)
      ((prodHomeoDelta1Left (evalSphere X n).carrier).symm
        (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t), z)) =
      (evalSphere X (n + 1)).realizedBasepoint := by
  let Z := (evalSphere X n).carrier
  let eL := prodHomeoDelta1Left Z
  let eI := TopCat.homeoOfIso SSet.stdSimplex.toTopObjIsoI
  let u0 : 𝟙_ SSet.{0} ⟶ (Δ[0] : SSet.{0}) := SSet.stdSimplex.isTerminalObj₀.from _
  have hconst_pt : ∀ {W : SSet.{0}} (φ : W ⟶ (evalSphere X (n + 1)).carrier),
      (∀ k : SimplexCategoryᵒᵖ, ∀ w : W.obj k,
        φ.app k w = (evalSphere X (n + 1)).ptSimplex k) →
      ∀ y : |W|, SSet.toTop.map φ y = (evalSphere X (n + 1)).realizedBasepoint := by
    intro W φ hφ y
    have hfeq : φ = (toUnit W ≫ u0) ≫
        (SSet.const (evalSphere X (n + 1)).basepoint : (Δ[0] : SSet.{0}) ⟶ _) := by
      ext k w; exact hφ k w
    rw [hfeq, SSet.toTop.map_comp]
    exact congrArg (SSet.toTop.map (SSet.const (evalSphere X (n + 1)).basepoint))
      (Subsingleton.elim _ default)
  rcases h with rfl | rfl | rfl
  · have heI0 : SSet.stdSimplex.toTopObjIsoI.inv (ULift.up (0 : unitInterval)) =
        SSet.toTop.map (SSet.stdSimplex.δ (1 : Fin 2)) default := by
      apply eI.injective
      change eI (eI.symm (ULift.up 0)) = eI _
      refine (eI.apply_symm_apply (ULift.up (0 : unitInterval))).trans ?_; ext; symm
      change ((stdSimplexHomeomorphUnitInterval ((⦋1⦌).toTopHomeo
        (SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ 1)) default)) :
          unitInterval) : ℝ) = ((0 : unitInterval) : ℝ)
      congr 1
      rw [← stdSimplexHomeomorphUnitInterval_zero, SimplexCategory.toTopHomeo_naturality_apply,
        Subsingleton.elim ((⦋0⦌).toTopHomeo default) (stdSimplex.vertex 0), stdSimplex.map_vertex]
      rfl
    let in0 : Z ⟶ (Δ[1] : SSet.{0}) ⊗ Z := SSet.ι₀ ≫ (β_ Z (Δ[1] : SSet.{0})).hom
    have hpt : eL.symm (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 0), z) =
        SSet.toTop.map in0 z := by
      apply eL.injective; rw [eL.apply_symm_apply, heI0]; symm
      apply Prod.ext
      · rw [prodHomeoDelta1Left_fst]
        change (SSet.toTop.map in0 ≫ SSet.toTop.map (fst _ _)) z = _
        rw [← SSet.toTop.map_comp]
        have hs : in0 ≫ fst (Δ[1] : SSet.{0}) Z =
            (toUnit Z ≫ u0) ≫ SSet.stdSimplex.δ (1 : Fin 2) := by
          ext ⟨m⟩ w; induction m using SimplexCategory.rec with | _ m =>
          apply SSet.stdSimplex.objEquiv.injective; ext r : 3
          simp [in0, SSet.ι₀, SSet.stdSimplex.δ_one_eq_const]
        rw [hs, SSet.toTop.map_comp]
        exact congrArg (SSet.toTop.map (SSet.stdSimplex.δ 1)) (Subsingleton.elim _ default)
      · rw [prodHomeoDelta1Left_snd]
        change (SSet.toTop.map in0 ≫ SSet.toTop.map (snd _ _)) z = z
        rw [← SSet.toTop.map_comp]; simp [in0]
    rw [hpt]
    change (SSet.toTop.map in0 ≫ SSet.toTop.map (spectrumBondSSet X n)) z = _
    rw [← SSet.toTop.map_comp]
    refine hconst_pt (in0 ≫ spectrumBondSSet X n) (fun k w => ?_) z
    have hnc : ¬ IsCircleCell
        (SSet.stdSimplex.objEquiv ((in0.app k w).1)) := by
      intro hc
      have h0 : (SSet.stdSimplex.objEquiv ((in0.app k w).1)).toOrderHom (Fin.last k.unop.len) =
          0 := by
        simp [in0, SSet.ι₀]; rfl
      exact Fin.zero_ne_one (h0.symm.trans hc.2)
    exact spectrumBondSSet_app_of_not_isCircleCell X n k (in0.app k w) hnc
  · have heI1 : SSet.stdSimplex.toTopObjIsoI.inv (ULift.up (1 : unitInterval)) =
        SSet.toTop.map (SSet.stdSimplex.δ (0 : Fin 2)) default := by
      apply eI.injective
      change eI (eI.symm (ULift.up 1)) = eI _
      refine (eI.apply_symm_apply (ULift.up (1 : unitInterval))).trans ?_; ext; symm
      change ((stdSimplexHomeomorphUnitInterval ((⦋1⦌).toTopHomeo
        (SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ 0)) default)) :
          unitInterval) : ℝ) = ((1 : unitInterval) : ℝ)
      congr 1
      rw [← stdSimplexHomeomorphUnitInterval_one, SimplexCategory.toTopHomeo_naturality_apply,
        Subsingleton.elim ((⦋0⦌).toTopHomeo default) (stdSimplex.vertex 0), stdSimplex.map_vertex]
      rfl
    let in1 : Z ⟶ (Δ[1] : SSet.{0}) ⊗ Z := SSet.ι₁ ≫ (β_ Z (Δ[1] : SSet.{0})).hom
    have hpt : eL.symm (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 1), z) =
        SSet.toTop.map in1 z := by
      apply eL.injective; rw [eL.apply_symm_apply, heI1]; symm
      apply Prod.ext
      · rw [prodHomeoDelta1Left_fst]
        change (SSet.toTop.map in1 ≫ SSet.toTop.map (fst _ _)) z = _
        rw [← SSet.toTop.map_comp]
        have hs : in1 ≫ fst (Δ[1] : SSet.{0}) Z =
            (toUnit Z ≫ u0) ≫ SSet.stdSimplex.δ (0 : Fin 2) := by
          ext ⟨m⟩ w; induction m using SimplexCategory.rec with | _ m =>
          apply SSet.stdSimplex.objEquiv.injective; ext r : 3
          simp [in1, SSet.ι₁, SSet.stdSimplex.δ_zero_eq_const]
        rw [hs, SSet.toTop.map_comp]
        exact congrArg (SSet.toTop.map (SSet.stdSimplex.δ 0)) (Subsingleton.elim _ default)
      · rw [prodHomeoDelta1Left_snd]
        change (SSet.toTop.map in1 ≫ SSet.toTop.map (snd _ _)) z = z
        rw [← SSet.toTop.map_comp]; simp [in1]
    rw [hpt]
    change (SSet.toTop.map in1 ≫ SSet.toTop.map (spectrumBondSSet X n)) z = _
    rw [← SSet.toTop.map_comp]
    refine hconst_pt (in1 ≫ spectrumBondSSet X n) (fun k w => ?_) z
    have hnc : ¬ IsCircleCell
        (SSet.stdSimplex.objEquiv ((in1.app k w).1)) := by
      intro hc
      have h1 : (SSet.stdSimplex.objEquiv ((in1.app k w).1)).toOrderHom 0 = 1 := by
        simp [in1, SSet.ι₁]; rfl
      exact Fin.zero_ne_one (hc.1.symm.trans h1)
    exact spectrumBondSSet_app_of_not_isCircleCell X n k (in1.app k w) hnc
  · let bpMap : (Δ[0] : SSet.{0}) ⟶ Z := SSet.const (evalSphere X n).basepoint
    let inBp : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) ⊗ Z :=
      (ρ_ (Δ[1] : SSet.{0})).inv ≫ ((Δ[1] : SSet.{0}) ◁ (u0 ≫ bpMap))
    let y : |(Δ[1] : SSet.{0})| := SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t)
    have hpt : eL.symm (y, (evalSphere X n).realizedBasepoint) = SSet.toTop.map inBp y := by
      apply eL.injective; rw [eL.apply_symm_apply]; symm
      apply Prod.ext
      · rw [prodHomeoDelta1Left_fst]
        change (SSet.toTop.map inBp ≫ SSet.toTop.map (fst _ _)) y = y
        rw [← SSet.toTop.map_comp]; simp [inBp]
      · rw [prodHomeoDelta1Left_snd]
        change (SSet.toTop.map inBp ≫ SSet.toTop.map (snd _ _)) y = SSet.toTop.map bpMap default
        rw [← SSet.toTop.map_comp]
        have hs : inBp ≫ snd (Δ[1] : SSet.{0}) Z = (toUnit _ ≫ u0) ≫ bpMap := by
          simp [inBp]
        rw [hs, SSet.toTop.map_comp]
        exact congrArg (SSet.toTop.map bpMap) (Subsingleton.elim _ default)
    rw [hpt]
    change (SSet.toTop.map inBp ≫ SSet.toTop.map (spectrumBondSSet X n)) y = _
    rw [← SSet.toTop.map_comp]
    refine hconst_pt (inBp ≫ spectrumBondSSet X n) (fun k s => ?_) y
    let p := inBp.app k s
    have hp2 : p.2 = (X.toFunctor.obj ((sphereFunctor n).obj k)).ptSimplex k := by
      have h2 : p.2 = (evalSphere X n).ptSimplex k := rfl
      rw [h2]
      change (X.toFunctor.map ((sphereFunctor n).map (SimplexCategory.const k.unop ⦋0⦌ 0).op)).1.app
          k ((X.toFunctor.obj ((sphereFunctor n).obj (op ⦋0⦌))).carrier.map
            (SimplexCategory.const k.unop ⦋0⦌ 0).op (evalSphere X n).basepoint) = _
      exact (ConcreteCategory.congr_hom
        ((X.toFunctor.map ((sphereFunctor n).map
          (SimplexCategory.const k.unop ⦋0⦌ 0).op)).1.naturality
          (SimplexCategory.const k.unop ⦋0⦌ 0).op) _).trans
        (congrArg ((X.toFunctor.obj ((sphereFunctor n).obj k)).carrier.map _)
          (X.toFunctor.map ((sphereFunctor n).map (SimplexCategory.const k.unop ⦋0⦌ 0).op)).2)
    have hpt1 : (X.toFunctor.obj ((sphereFunctor (n + 1)).obj k)).ptSimplex k =
        (evalSphere X (n + 1)).ptSimplex k := by
      symm
      exact (ConcreteCategory.congr_hom
        ((X.toFunctor.map ((sphereFunctor (n + 1)).map
          (SimplexCategory.const k.unop ⦋0⦌ 0).op)).1.naturality
          (SimplexCategory.const k.unop ⦋0⦌ 0).op) _).trans
        (congrArg ((X.toFunctor.obj ((sphereFunctor (n + 1)).obj k)).carrier.map _)
          (X.toFunctor.map
            ((sphereFunctor (n + 1)).map (SimplexCategory.const k.unop ⦋0⦌ 0).op)).2)
    change (if hc : IsCircleCell (SSet.stdSimplex.objEquiv p.1) then
      (X.toFunctor.map (sphereSlice n k ⟨_, hc⟩)).1.app k p.2 else _) = _
    split_ifs with hc
    · rw [hp2, ← hpt1]
      exact (ConcreteCategory.congr_hom
        ((X.toFunctor.map (sphereSlice n k ⟨_, hc⟩)).1.naturality
          (SimplexCategory.const k.unop ⦋0⦌ 0).op) _).trans
        (congrArg ((X.toFunctor.obj ((sphereFunctor (n + 1)).obj k)).carrier.map _)
          (X.toFunctor.map (sphereSlice n k ⟨_, hc⟩)).2)
    · exact hpt1

lemma suspStep_exists_unique (X : GammaSpace) (n m : ℕ)
    (α : π_ m |(evalSphere X n).carrier| (evalSphere X n).realizedBasepoint) :
    ∃! β, SuspStep X n m α β := by
  let eL := prodHomeoDelta1Left (evalSphere X n).carrier
  let mkLift (γ : GenLoop (Fin m) |(evalSphere X n).carrier|
      (evalSphere X n).realizedBasepoint) :
      C(unitInterval × (Fin m → unitInterval),
        |((Δ[1] : SSet.{0}) ⊗ (evalSphere X n).carrier : SSet.{0})|) :=
    ⟨fun p => eL.symm (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up p.1), γ p.2),
      eL.symm.continuous.comp
        ((SSet.stdSimplex.toTopObjIsoI.inv.hom.continuous.comp
          (continuous_uliftUp.comp continuous_fst)).prodMk
          (γ.1.continuous.comp continuous_snd))⟩
  have hbd_of : ∀ (t : unitInterval) (s : Fin m → unitInterval)
      (z : |(evalSphere X n).carrier|)
      (hz : s ∈ Cube.boundary (Fin m) → z = (evalSphere X n).realizedBasepoint)
      (u : Fin (m + 1) → unitInterval),
      u 0 = t → Fin.tail u = s → u ∈ Cube.boundary (Fin (m + 1)) →
      SSet.toTop.map (spectrumBondSSet X n)
        (eL.symm (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up t), z)) =
        (evalSphere X (n + 1)).realizedBasepoint := by
    intro t s z hz u ht hs ⟨i, hi⟩
    refine Fin.cases (fun h0 => ?_) (fun j hj => ?_) i hi
    · rw [ht] at h0
      rcases h0 with h0 | h1
      · exact spectrumBond_at_boundary X n t z (Or.inl h0)
      · exact spectrumBond_at_boundary X n t z (Or.inr (Or.inl h1))
    · refine spectrumBond_at_boundary X n t z (Or.inr (Or.inr (hz ⟨j, ?_⟩)))
      rw [← hs]; exact hj
  have hex : ∃ β, SuspStep X n m α β := by
    refine Quotient.inductionOn' α fun γ => ?_
    have hbd : ∀ u ∈ Cube.boundary (Fin (m + 1)),
        SSet.toTop.map (spectrumBondSSet X n) (mkLift γ (u 0, Fin.tail u)) =
          (evalSphere X (n + 1)).realizedBasepoint :=
      fun u hu => hbd_of (u 0) (Fin.tail u) (γ (Fin.tail u)) (γ.2 _) u rfl rfl hu
    refine ⟨_, γ, mkLift γ, hbd, rfl, fun t s => ?_, rfl⟩
    exact ⟨(prodHomeoDelta1Left_fst _ _).symm.trans
        (congrArg Prod.fst (eL.apply_symm_apply _)),
      (prodHomeoDelta1Left_snd _ _).symm.trans
        (congrArg Prod.snd (eL.apply_symm_apply _))⟩
  obtain ⟨β₀, hβ₀⟩ := hex
  refine ⟨β₀, hβ₀, fun β₁ hβ₁ => ?_⟩
  rcases hβ₀ with ⟨γ₀, lift₀, hbd₀, hγ₀, hlift₀, rfl⟩
  rcases hβ₁ with ⟨γ₁, lift₁, hbd₁, hγ₁, hlift₁, rfl⟩
  have hle₀ : ∀ t s, lift₀ (t, s) = mkLift γ₀ (t, s) := fun t s =>
    eL.injective ((Prod.ext
      ((prodHomeoDelta1Left_fst _ _).trans (hlift₀ t s).1)
      ((prodHomeoDelta1Left_snd _ _).trans (hlift₀ t s).2)).trans
      (eL.apply_symm_apply _).symm)
  have hle₁ : ∀ t s, lift₁ (t, s) = mkLift γ₁ (t, s) := fun t s =>
    eL.injective ((Prod.ext
      ((prodHomeoDelta1Left_fst _ _).trans (hlift₁ t s).1)
      ((prodHomeoDelta1Left_snd _ _).trans (hlift₁ t s).2)).trans
      (eL.apply_symm_apply _).symm)
  obtain ⟨H⟩ := Quotient.exact' (hγ₁.trans hγ₀.symm)
  exact Quotient.sound' ⟨{
    toFun := fun p => SSet.toTop.map (spectrumBondSSet X n)
      (eL.symm (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up (p.2 0)),
        H (p.1, Fin.tail p.2)))
    continuous_toFun := (SSet.toTop.map (spectrumBondSSet X n)).hom.continuous.comp
      (eL.symm.continuous.comp
        ((SSet.stdSimplex.toTopObjIsoI.inv.hom.continuous.comp
          (continuous_uliftUp.comp ((continuous_apply 0).comp continuous_snd))).prodMk
          (H.continuous.comp (continuous_fst.prodMk
            (continuous_pi fun j => (continuous_apply j.succ).comp continuous_snd)))))
    map_zero_left := fun u => by
      have h0 : H (0, Fin.tail u) = γ₁ (Fin.tail u) := H.map_zero_left (Fin.tail u)
      change SSet.toTop.map (spectrumBondSSet X n)
        (eL.symm (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up (u 0)), H (0, Fin.tail u))) =
        SSet.toTop.map (spectrumBondSSet X n) (lift₁ (u 0, Fin.tail u))
      rw [h0, hle₁]; rfl
    map_one_left := fun u => by
      have h1 : H (1, Fin.tail u) = γ₀ (Fin.tail u) := H.map_one_left (Fin.tail u)
      change SSet.toTop.map (spectrumBondSSet X n)
        (eL.symm (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up (u 0)), H (1, Fin.tail u))) =
        SSet.toTop.map (spectrumBondSSet X n) (lift₀ (u 0, Fin.tail u))
      rw [h1, hle₀]; rfl
    prop' := fun τ u hu =>
      (hbd_of (u 0) (Fin.tail u) (H (τ, Fin.tail u))
        (fun hs => (H.prop' τ (Fin.tail u) hs).trans (γ₁.2 (Fin.tail u) hs))
        u rfl rfl hu).trans (hbd₁ u hu).symm }⟩

lemma isStableEquivalence_of_levelwise_bijective {X Y : GammaSpace} (f : X ⟶ Y)
    (hf : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ, Function.Bijective (pointedPiMap m (evalSphereMap f n))) :
    IsStableEquivalence f := by
  intro k
  let St (Z : GammaSpace) (r : ℕ) : Type :=
    π_ (k.toNat + r) |(evalSphere Z ((-k).toNat + r)).carrier|
      (evalSphere Z ((-k).toNat + r)).realizedBasepoint
  let step (Z : GammaSpace) (r : ℕ) (a : St Z r) : St Z (r + 1) :=
    (suspStep_exists_unique Z ((-k).toNat + r) (k.toNat + r) a).choose
  have hstep_spec : ∀ (Z : GammaSpace) (r : ℕ) (a : St Z r),
      SuspStep Z ((-k).toNat + r) (k.toNat + r) a (step Z r a) :=
    fun Z r a => (suspStep_exists_unique Z _ _ a).choose_spec.1
  let iterD (Z : GammaSpace) (r : ℕ) : ∀ d : ℕ, St Z r → St Z (r + d) :=
    Nat.rec id (fun d prev a => step Z (r + d) (prev a))
  let iter (Z : GammaSpace) {r s : ℕ} (h : r ≤ s) (a : St Z r) : St Z s :=
    cast (congrArg (St Z) (Nat.add_sub_of_le h)) (iterD Z r (s - r) a)
  have hcast_iterD : ∀ (Z : GammaSpace) {r d₁ d₂ s : ℕ}
      (hd : d₁ = d₂) (h1 : r + d₁ = s) (h2 : r + d₂ = s) (a : St Z r),
      cast (congrArg (St Z) h1) (iterD Z r d₁ a) =
        cast (congrArg (St Z) h2) (iterD Z r d₂ a) := by
    intro Z r d₁ d₂ s hd h1 h2 a; subst hd; subst h1; rfl
  have hiter_refl : ∀ (Z : GammaSpace) (r : ℕ) (a : St Z r),
      iter Z (le_refl r) a = a := fun Z r a =>
    hcast_iterD Z (Nat.sub_self r) (Nat.add_sub_of_le (le_refl r)) (Nat.add_zero r) a
  have hiter_step : ∀ (Z : GammaSpace) {r s : ℕ} (h : r ≤ s) (a : St Z r),
      iter Z (Nat.le_succ_of_le h) a = step Z s (iter Z h a) := fun Z {r s} h a => by
    have h1 := hcast_iterD Z (Nat.succ_sub h)
      (Nat.add_sub_of_le (Nat.le_succ_of_le h))
      (show r + (s - r + 1) = s + 1 by omega) a
    refine h1.trans ?_
    have hadd : r + (s - r) = s := Nat.add_sub_of_le h
    change cast (congrArg (St Z) (congrArg (· + 1) hadd))
        (step Z (r + (s - r)) (iterD Z r (s - r) a)) =
      step Z s (cast (congrArg (St Z) hadd) (iterD Z r (s - r) a))
    generalize iterD Z r (s - r) a = b
    generalize r + (s - r) = u at hadd b
    subst hadd; rfl
  have hiter_comp : ∀ (Z : GammaSpace) {r s t : ℕ} (h1 : r ≤ s) (h2 : s ≤ t) (a : St Z r),
      iter Z h2 (iter Z h1 a) = iter Z (le_trans h1 h2) a := by
    intro Z r s t h1 h2 a
    induction h2 with
    | refl => exact hiter_refl Z s _
    | @step t' h2' ih =>
      rw [hiter_step Z h2', ih, hiter_step Z (le_trans h1 h2')]
  have hquot_step : ∀ (Z : GammaSpace) {r s : ℕ} (h : r ≤ s) (a : St Z r),
      (Quot.mk (StablePiRel k Z) ⟨r, a⟩ : StablePi k Z) =
        Quot.mk (StablePiRel k Z) ⟨s, iter Z h a⟩ := by
    intro Z r s h a
    induction h with
    | refl => rw [hiter_refl]
    | @step s' h' ih =>
      rw [hiter_step Z h']
      exact ih.trans (Quot.sound (StablePiRel.step s' _ _ (hstep_spec Z s' _)))
  have hquot_iff : ∀ (Z : GammaSpace) (u v : StablePiTerm k Z),
      (Quot.mk (StablePiRel k Z) u : StablePi k Z) = Quot.mk (StablePiRel k Z) v ↔
      ∃ (N : ℕ) (hu : u.1 ≤ N) (hv : v.1 ≤ N), iter Z hu u.2 = iter Z hv v.2 := by
    intro Z u v
    let R : StablePiTerm k Z → StablePiTerm k Z → Prop := fun a b =>
      ∃ (N : ℕ) (ha : a.1 ≤ N) (hb : b.1 ≤ N), iter Z ha a.2 = iter Z hb b.2
    have hR_eqv : Equivalence R :=
      { refl := fun a => ⟨a.1, le_refl _, le_refl _, rfl⟩
        symm := fun ⟨N, ha, hb, h⟩ => ⟨N, hb, ha, h.symm⟩
        trans := fun {a b c} ⟨N₁, ha₁, hb₁, h₁⟩ ⟨N₂, hb₂, hc₂, h₂⟩ => by
          let N := max N₁ N₂
          have hN₁ : N₁ ≤ N := le_max_left _ _
          have hN₂ : N₂ ≤ N := le_max_right _ _
          refine ⟨N, le_trans ha₁ hN₁, le_trans hc₂ hN₂, ?_⟩
          rw [← hiter_comp Z ha₁ hN₁, h₁, hiter_comp Z hb₁ hN₁,
            show iter Z (le_trans hb₁ hN₁) b.2 = iter Z (le_trans hb₂ hN₂) b.2 from rfl,
            ← hiter_comp Z hb₂ hN₂, h₂, hiter_comp Z hc₂ hN₂] }
    constructor
    · intro hq
      let sR : Setoid (StablePiTerm k Z) := ⟨R, hR_eqv⟩
      let qmap : StablePi k Z → Quotient sR := Quot.lift (Quotient.mk sR) (fun a b hr => by
        cases hr with
        | step r α β hs =>
          apply Quotient.sound
          have hβ : β = step Z r α :=
            (suspStep_exists_unique Z _ _ α).unique hs (hstep_spec Z r α)
          refine ⟨r + 1, Nat.le_succ r, le_refl (r + 1), ?_⟩
          change iter Z (Nat.le_succ_of_le (le_refl r)) α = iter Z (le_refl (r + 1)) β
          rw [hiter_step Z (le_refl r), hiter_refl, hiter_refl, hβ])
      exact Quotient.exact (congrArg qmap hq)
    · rintro ⟨N, hu, hv, h⟩
      exact (hquot_step Z hu u.2).trans (by rw [h]; exact (hquot_step Z hv v.2).symm)
  let φ (r : ℕ) : St X r → St Y r :=
    pointedPiMap (k.toNat + r) (evalSphereMap f ((-k).toNat + r))
  have hφ_step : ∀ (r : ℕ) (a : St X r), φ (r + 1) (step X r a) = step Y r (φ r a) := by
    intro r a
    have hmap : SuspStep Y ((-k).toNat + r) (k.toNat + r) (φ r a) (φ (r + 1) (step X r a)) := by
      let n := (-k).toNat + r
      let m := k.toNat + r
      rcases hstep_spec X r a with ⟨γ, lift, hbd, hγ, hlift, hβ⟩
      let fn := evalSphereMap f n
      let fn1 := evalSphereMap f (n + 1)
      let splitMap : C(Fin (m + 1) → unitInterval, unitInterval × (Fin m → unitInterval)) :=
        ⟨fun u => (u 0, Fin.tail u),
          (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)⟩
      have hbond : ((Δ[1] : SSet.{0}) ◁ fn.1) ≫ spectrumBondSSet Y n =
          spectrumBondSSet X n ≫ fn1.1 := by
        ext q pair
        let α : ⦋q.unop.len⦌ ⟶ ⦋1⦌ := SSet.stdSimplex.objEquiv pair.1
        change (if hα : IsCircleCell α then
            (Y.toFunctor.map (sphereSlice n q ⟨α, hα⟩)).1.app q
              ((f.app ((sphereFunctor n).obj q)).1.app q pair.2)
          else (Y.toFunctor.obj ((sphereFunctor (n + 1)).obj q)).ptSimplex q) =
          (f.app ((sphereFunctor (n + 1)).obj q)).1.app q
            (if hα : IsCircleCell α then
              (X.toFunctor.map (sphereSlice n q ⟨α, hα⟩)).1.app q pair.2
             else (X.toFunctor.obj ((sphereFunctor (n + 1)).obj q)).ptSimplex q)
        split_ifs with hα
        · exact (ConcreteCategory.congr_hom
            (congrArg (fun t : X.toFunctor.obj _ ⟶ Y.toFunctor.obj _ =>
              NatTrans.app (Subtype.val t) q)
              (f.naturality (sphereSlice n q ⟨α, hα⟩))) pair.2).symm
        · symm
          exact (ConcreteCategory.congr_hom
            ((f.app ((sphereFunctor (n + 1)).obj q)).1.naturality
              (SimplexCategory.const q.unop ⦋0⦌ 0).op) _).trans
            (congrArg ((Y.toFunctor.obj ((sphereFunctor (n + 1)).obj q)).carrier.map _)
              (f.app ((sphereFunctor (n + 1)).obj q)).2)
      let lift' := (SSet.toTop.map ((Δ[1] : SSet.{0}) ◁ fn.1)).hom.comp lift
      let loopX : GenLoop (Fin (m + 1)) |(evalSphere X (n + 1)).carrier|
          (evalSphere X (n + 1)).realizedBasepoint :=
        ⟨(SSet.toTop.map (spectrumBondSSet X n)).hom.comp (lift.comp splitMap), hbd⟩
      have hfun : (SSet.toTop.map (spectrumBondSSet Y n)).hom.comp (lift'.comp splitMap) =
          (mapGenLoop (m + 1) fn1 loopX).1 := by
        ext u : 1
        change (SSet.toTop.map ((Δ[1] : SSet.{0}) ◁ fn.1) ≫
            SSet.toTop.map (spectrumBondSSet Y n)) (lift (u 0, Fin.tail u)) =
          (SSet.toTop.map (spectrumBondSSet X n) ≫ SSet.toTop.map fn1.1) (lift (u 0, Fin.tail u))
        rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, hbond]
      have hbd' : ∀ u ∈ Cube.boundary (Fin (m + 1)),
          SSet.toTop.map (spectrumBondSSet Y n) (lift' (u 0, Fin.tail u)) =
            (evalSphere Y (n + 1)).realizedBasepoint := fun u hu =>
        (ContinuousMap.congr_fun hfun u).trans ((mapGenLoop (m + 1) fn1 loopX).2 u hu)
      refine ⟨mapGenLoop m fn γ, lift', hbd', by rw [← hγ]; rfl, fun t s => ⟨?_, ?_⟩, ?_⟩
      · change (SSet.toTop.map ((Δ[1] : SSet.{0}) ◁ fn.1) ≫ SSet.toTop.map (fst _ _)) _ = _
        rw [← SSet.toTop.map_comp, whiskerLeft_fst]; exact (hlift t s).1
      · change (SSet.toTop.map ((Δ[1] : SSet.{0}) ◁ fn.1) ≫ SSet.toTop.map (snd _ _)) _ = _
        rw [← SSet.toTop.map_comp, whiskerLeft_snd, SSet.toTop.map_comp]
        exact congrArg (SSet.toTop.map fn.1) (hlift t s).2
      · exact (congrArg Quotient.mk' (Subtype.ext hfun)).trans
          (congrArg (pointedPiMap (m + 1) fn1) hβ)
    exact (suspStep_exists_unique Y _ _ (φ r a)).unique hmap (hstep_spec Y r (φ r a))
  have hφ_iter : ∀ {r s : ℕ} (h : r ≤ s) (a : St X r),
      φ s (iter X h a) = iter Y h (φ r a) := by
    intro r s h a
    induction h with
    | refl => rw [hiter_refl, hiter_refl]
    | @step s' h' ih =>
      rw [hiter_step X h', hiter_step Y h', hφ_step, ih]
  constructor
  · intro q₁ q₂ hq
    refine Quot.inductionOn q₁ (fun u₁ => Quot.inductionOn q₂ (fun u₂ => ?_)) hq
    intro heq
    rcases (hquot_iff Y ⟨u₁.1, φ u₁.1 u₁.2⟩ ⟨u₂.1, φ u₂.1 u₂.2⟩).mp heq with
      ⟨N, h1, h2, hN⟩
    have h1' : u₁.1 ≤ N + 1 := Nat.le_succ_of_le h1
    have h2' : u₂.1 ≤ N + 1 := Nat.le_succ_of_le h2
    have hN' : φ (N + 1) (iter X h1' u₁.2) = φ (N + 1) (iter X h2' u₂.2) := by
      rw [hφ_iter h1', hφ_iter h2', hiter_step Y h1, hiter_step Y h2, hN]
    have heqX := (hf ((-k).toNat + (N + 1)) (by omega) (k.toNat + (N + 1))).1 hN'
    exact (hquot_iff X u₁ u₂).mpr ⟨N + 1, h1', h2', heqX⟩
  · intro qy
    refine Quot.inductionOn qy fun v => ?_
    obtain ⟨ax, hax⟩ := (hf ((-k).toNat + (v.1 + 1)) (by omega) (k.toNat + (v.1 + 1))).2
      (step Y v.1 v.2)
    refine ⟨Quot.mk _ ⟨v.1 + 1, ax⟩, ?_⟩
    have hax' : φ (v.1 + 1) ax = step Y v.1 v.2 := hax
    change Quot.mk _ ⟨v.1 + 1, φ (v.1 + 1) ax⟩ = Quot.mk _ v
    rw [hax']
    exact (Quot.sound (StablePiRel.step v.1 v.2 (step Y v.1 v.2) (hstep_spec Y v.1 v.2))).symm

def constPt (P S : GammaOp) : P ⟶ S := ⟨fun _ => S.basepoint, rfl⟩

lemma constPt_comp_right {P S T : GammaOp} (u : S ⟶ T) :
    constPt P S ≫ u = constPt P T :=
  Subtype.ext (funext fun _ => u.2)

lemma reduced_map_constPt (X : GammaSpace) {P S : GammaOp} (k : SimplexCategoryᵒᵖ)
    (z : (X.toFunctor.obj P).carrier.obj k) :
    (X.toFunctor.map (constPt P S)).1.app k z = (X.toFunctor.obj S).ptSimplex k := by
  let p1 : P ⟶ zeroGammaOp := ⟨fun _ => PUnit.unit, rfl⟩
  let p2 : zeroGammaOp ⟶ S := ⟨fun _ => S.basepoint, rfl⟩
  have hfac : constPt P S = p1 ≫ p2 := rfl
  rw [hfac, X.toFunctor.map_comp]
  change (X.toFunctor.map p2).1.app k ((X.toFunctor.map p1).1.app k z) = _
  rw [@Subsingleton.elim _ (X.reduced k) ((X.toFunctor.map p1).1.app k z)
    ((X.toFunctor.obj zeroGammaOp).ptSimplex k)]
  exact (ConcreteCategory.congr_hom
    ((X.toFunctor.map p2).1.naturality (SimplexCategory.const k.unop ⦋0⦌ 0).op) _).trans
    (congrArg ((X.toFunctor.obj S).carrier.map _) (X.toFunctor.map p2).2)

abbrev BoxBCell (q : ℕ) (P S : GammaOp) (k : SimplexCategoryᵒᵖ) : Type :=
  Option ((k.unop ⟶ ⦋q⦌) × { t : P ⟶ S // t ≠ constPt P S })

noncomputable def boxBMapGamma (q : ℕ) (P : GammaOp) {S T : GammaOp} (u : S ⟶ T)
    (k : SimplexCategoryᵒᵖ) (o : BoxBCell q P S k) : BoxBCell q P T k :=
  match o with
  | none => none
  | some (α, ⟨t, _⟩) =>
    if h : t ≫ u = constPt P T then none else some (α, ⟨t ≫ u, h⟩)

def boxBMapSimp (q : ℕ) (P S : GammaOp) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (o : BoxBCell q P S k) : BoxBCell q P S l :=
  match o with
  | none => none
  | some (α, th) => some (θ.unop ≫ α, th)

noncomputable abbrev testBoxB (q : ℕ) (P : GammaOp) : GammaSpace where
  toFunctor :=
    { obj := fun S =>
        { carrier :=
            { obj := fun k => BoxBCell q P S k
              map := fun θ => TypeCat.ofHom (boxBMapSimp q P S θ)
              map_id := fun _ => ConcreteCategory.hom_ext _ _ fun o => by
                cases o <;> simp [boxBMapSimp]
              map_comp := fun _ _ => ConcreteCategory.hom_ext _ _ fun o => by
                cases o <;> simp [boxBMapSimp, Category.assoc] }
          basepoint := none }
      map := fun u =>
        ⟨{ app := fun k => TypeCat.ofHom (boxBMapGamma q P u k)
           naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun (o : BoxBCell q P _ _) => by
             cases o with
             | none => rfl
             | some p =>
               rcases p with ⟨α, t, ht⟩
               dsimp [boxBMapGamma, boxBMapSimp]; split_ifs <;> rfl }, rfl⟩
      map_id := fun S => Subtype.ext (NatTrans.ext (funext fun k =>
        ConcreteCategory.hom_ext _ _ fun o => by
          cases o with
          | none => rfl
          | some p =>
            rcases p with ⟨α, t, ht⟩
            dsimp [boxBMapGamma]
            have hne : t ≫ 𝟙 S ≠ constPt P S := by rwa [Category.comp_id]
            rw [dif_neg hne]
            exact congrArg (fun x => some (α, x)) (Subtype.ext (Category.comp_id t))))
      map_comp := fun u v => Subtype.ext (NatTrans.ext (funext fun k =>
        ConcreteCategory.hom_ext _ _ fun (o : BoxBCell q P _ k) => by
          cases o with
          | none => rfl
          | some p =>
            rcases p with ⟨α, t, ht⟩
            change boxBMapGamma q P (u ≫ v) k (some (α, ⟨t, ht⟩)) =
              boxBMapGamma q P v k (boxBMapGamma q P u k (some (α, ⟨t, ht⟩)))
            dsimp [boxBMapGamma]
            by_cases h1 : t ≫ u = constPt P _
            · have h2 : t ≫ u ≫ v = constPt P _ := by
                rw [← Category.assoc, h1, constPt_comp_right]
              rw [dif_pos h2, dif_pos h1]
            · rw [dif_neg h1]; dsimp [boxBMapGamma]
              by_cases h2 : (t ≫ u) ≫ v = constPt P _
              · have h2' : t ≫ u ≫ v = constPt P _ := by rwa [← Category.assoc]
                rw [dif_pos h2', dif_pos h2]
              · have h2' : t ≫ u ≫ v ≠ constPt P _ := by rwa [← Category.assoc]
                rw [dif_neg h2', dif_neg h2]
                exact congrArg (fun x => some (α, x)) (Subtype.ext (Category.assoc t u v)))) }
  reduced := fun k =>
    ⟨fun a b => by
      have hnone : ∀ o : BoxBCell q P zeroGammaOp k, o = none := fun o => by
        cases o with
        | none => rfl
        | some p =>
          exact absurd (Subtype.ext (funext fun _ => rfl) : p.2.1 = constPt P zeroGammaOp) p.2.2
      rw [hnone a, hnone b]⟩

def IsInBoxA (q : ℕ) {P : GammaOp} (K : ∀ S : GammaOp, Set (P ⟶ S))
    (S : GammaOp) (k : SimplexCategoryᵒᵖ) (o : BoxBCell q P S k) : Prop :=
  match o with
  | none => True
  | some (α, ⟨t, _⟩) => t ∈ K S ∨ α = SimplexCategory.const k.unop ⦋q⦌ 0

abbrev BoxACell (q : ℕ) {P : GammaOp} (K : ∀ S : GammaOp, Set (P ⟶ S))
    (S : GammaOp) (k : SimplexCategoryᵒᵖ) : Type :=
  { o : BoxBCell q P S k // IsInBoxA q K S k o }

noncomputable abbrev testBoxA (q : ℕ) (P : GammaOp) (K : ∀ S : GammaOp, Set (P ⟶ S))
    (hKmap : ∀ {S T : GammaOp} (u : S ⟶ T) (t : P ⟶ S), t ∈ K S → t ≫ u ∈ K T) :
    GammaSpace where
  toFunctor :=
    { obj := fun S =>
        { carrier :=
            { obj := fun k => BoxACell q K S k
              map := fun {k l} θ => TypeCat.ofHom fun (a : BoxACell q K S k) =>
                ⟨boxBMapSimp q P S θ a.1, by
                  rcases a with ⟨o, ho⟩
                  cases o with
                  | none => trivial
                  | some p =>
                    rcases p with ⟨α, t, ht⟩
                    rcases ho with htK | rfl
                    · exact Or.inl htK
                    · exact Or.inr (by ext i : 3; rfl)⟩
              map_id := fun _ => ConcreteCategory.hom_ext _ _ fun (a : BoxACell q K S _) =>
                Subtype.ext (by rcases a with ⟨o, _⟩; cases o <;> simp [boxBMapSimp])
              map_comp := fun _ _ => ConcreteCategory.hom_ext _ _ fun (a : BoxACell q K S _) =>
                Subtype.ext (by
                  rcases a with ⟨o, _⟩; cases o <;> simp [boxBMapSimp, Category.assoc]) }
          basepoint := ⟨none, trivial⟩ }
      map := fun {S T} u =>
        ⟨{ app := fun k => TypeCat.ofHom fun (a : BoxACell q K S k) =>
             ⟨boxBMapGamma q P u k a.1, by
               rcases a with ⟨o, ho⟩
               cases o with
               | none => trivial
               | some p =>
                 rcases p with ⟨α, t, ht⟩
                 dsimp [boxBMapGamma]; split_ifs with h0
                 · trivial
                 · rcases ho with htK | hα
                   · exact Or.inl (hKmap u t htK)
                   · exact Or.inr hα⟩
           naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun (a : BoxACell q K S _) =>
             Subtype.ext (by
               rcases a with ⟨o, _⟩
               cases o with
               | none => rfl
               | some p =>
                 rcases p with ⟨α, t, ht⟩
                 dsimp [boxBMapSimp, boxBMapGamma]; split_ifs <;> rfl) }, rfl⟩
      map_id := fun S => Subtype.ext (NatTrans.ext (funext fun k =>
        ConcreteCategory.hom_ext _ _ fun (a : BoxACell q K S k) => Subtype.ext (by
          rcases a with ⟨o, _⟩
          cases o with
          | none => rfl
          | some p =>
            rcases p with ⟨α, t, ht⟩
            change boxBMapGamma q P (𝟙 S) k (some (α, ⟨t, ht⟩)) = some (α, ⟨t, ht⟩)
            dsimp [boxBMapGamma]
            have hne : t ≫ 𝟙 S ≠ constPt P S := by rwa [Category.comp_id]
            exact (dif_neg hne).trans
              (congrArg (fun x => some (α, x)) (Subtype.ext (Category.comp_id t))))))
      map_comp := fun {S T R} u v => Subtype.ext (NatTrans.ext (funext fun k =>
        ConcreteCategory.hom_ext _ _ fun (a : BoxACell q K S k) => Subtype.ext (by
          rcases a with ⟨o, _⟩
          cases o with
          | none => rfl
          | some p =>
            rcases p with ⟨α, t, ht⟩
            change boxBMapGamma q P (u ≫ v) k (some (α, ⟨t, ht⟩)) =
              boxBMapGamma q P v k (boxBMapGamma q P u k (some (α, ⟨t, ht⟩)))
            dsimp [boxBMapGamma]
            by_cases h1 : t ≫ u = constPt P T
            · have h2 : t ≫ u ≫ v = constPt P R := by
                rw [← Category.assoc, h1, constPt_comp_right]
              rw [dif_pos h1, dif_pos h2]
            · rw [dif_neg h1]; dsimp
              by_cases h2 : (t ≫ u) ≫ v = constPt P R
              · have h2' : t ≫ u ≫ v = constPt P R := by rwa [← Category.assoc]
                rw [dif_pos h2', dif_pos h2]
              · have h2' : t ≫ u ≫ v ≠ constPt P R := by rwa [← Category.assoc]
                rw [dif_neg h2', dif_neg h2]
                exact congrArg (fun x => some (α, x)) (Subtype.ext (Category.assoc t u v))))) }
  reduced := fun k =>
    ⟨fun (a b : BoxACell q K zeroGammaOp k) =>
      Subtype.ext (@Subsingleton.elim _ ((testBoxB q P).reduced k) a.1 b.1)⟩

noncomputable def testBoxIncl (q : ℕ) (P : GammaOp) (K : ∀ S : GammaOp, Set (P ⟶ S))
    (hKmap : ∀ {S T : GammaOp} (u : S ⟶ T) (t : P ⟶ S), t ∈ K S → t ≫ u ∈ K T) :
    testBoxA q P K hKmap ⟶ testBoxB q P where
  app S := ⟨{ app := fun k => TypeCat.ofHom (Subtype.val : BoxACell q K S k → BoxBCell q P S k)
              naturality := fun _ _ _ => rfl }, rfl⟩
  naturality := fun _ _ _ => rfl

lemma testBoxIncl_isBFCofibration (q : ℕ) (P : GammaOp) (K : ∀ S : GammaOp, Set (P ⟶ S))
    (hKmap : ∀ {S T : GammaOp} (u : S ⟶ T) (t : P ⟶ S), t ∈ K S → t ≫ u ∈ K T) :
    IsBFCofibration (testBoxIncl q P K hKmap) := by
  refine ⟨fun _ _ => Subtype.val_injective, fun S k (x : BoxBCell q P S k) hnr hnl τ hτ hfix => ?_⟩
  cases x with
  | none => exact absurd ⟨(⟨none, trivial⟩ : BoxACell q K S k), rfl⟩ hnr
  | some p =>
    rcases p with ⟨α, t, ht⟩
    have hsurj : Function.Surjective t.1 := by
      by_contra hns
      rw [Function.Surjective] at hns; push Not at hns
      obtain ⟨s₀, hs₀⟩ := hns
      let T : GammaOp :=
        { carrier := { s : S.carrier // s ∈ Set.range t.1 }
          fintype := Fintype.ofFinite _
          basepoint := ⟨S.basepoint, ⟨P.basepoint, t.2⟩⟩ }
      have hcard : @Fintype.card T.carrier T.fintype < Fintype.card S.carrier :=
        @Fintype.card_lt_of_injective_not_surjective T.carrier S.carrier T.fintype S.fintype
          (Subtype.val : T.carrier → S.carrier) Subtype.val_injective
          (fun hall => by obtain ⟨⟨_, p, hp⟩, hsp⟩ := hall s₀; exact hs₀ p (hp.trans hsp))
      let u : T ⟶ S := ⟨Subtype.val, rfl⟩
      let t₀ : P ⟶ T := ⟨fun x => ⟨t.1 x, ⟨x, rfl⟩⟩, Subtype.ext t.2⟩
      have htu : t₀ ≫ u = t := rfl
      have ht₀ : t₀ ≠ constPt P T := fun h0 =>
        ht (by rw [← htu, h0, constPt_comp_right])
      refine hnl ⟨T, hcard, u, some (α, ⟨t₀, ht₀⟩), ?_⟩
      change boxBMapGamma q P u k (some (α, ⟨t₀, ht₀⟩)) = some (α, ⟨t, ht⟩)
      dsimp [boxBMapGamma]
      exact (dif_neg (show t₀ ≫ u ≠ constPt P S by rwa [htu])).trans
        (congrArg (fun x => some (α, x)) (Subtype.ext htu))
    change boxBMapGamma q P ⟨τ, hτ⟩ k (some (α, ⟨t, ht⟩)) = some (α, ⟨t, ht⟩) at hfix
    dsimp [boxBMapGamma] at hfix
    by_cases h0 : t ≫ (⟨τ, hτ⟩ : S ⟶ S) = constPt P S
    · rw [dif_pos h0] at hfix; cases hfix
    · rw [dif_neg h0] at hfix
      have hteq : t ≫ (⟨τ, hτ⟩ : S ⟶ S) = t :=
        congrArg Subtype.val (Prod.mk.inj (Option.some.inj hfix)).2
      ext s
      obtain ⟨x, rfl⟩ := hsurj s
      exact congrFun (congrArg Subtype.val hteq) x

def homAlpha (q : ℕ) {m : SimplexCategory} (α : m ⟶ ⦋q⦌) (β : m ⟶ ⦋1⦌) : m ⟶ ⦋q⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i => if β.toOrderHom i = 0 then 0 else α.toOrderHom i,
     fun i₁ i₂ hle => by
       dsimp
       split_ifs with h1 h2 h2
       · exact le_rfl
       · exact Fin.zero_le _
       · have hleβ := β.toOrderHom.monotone hle
         rw [h2] at hleβ
         exact absurd (Fin.le_zero_iff.mp hleβ) h1
       · exact α.toOrderHom.monotone hle⟩

lemma homAlpha_nat (q : ℕ) {m l : SimplexCategory} (θ : l ⟶ m) (α : m ⟶ ⦋q⦌) (β : m ⟶ ⦋1⦌) :
    θ ≫ homAlpha q α β = homAlpha q (θ ≫ α) (θ ≫ β) := by
  ext i : 3; rfl

lemma testBoxIncl_isStableEquivalence (q : ℕ) (P : GammaOp) (K : ∀ S : GammaOp, Set (P ⟶ S))
    (hKmap : ∀ {S T : GammaOp} (u : S ⟶ T) (t : P ⟶ S), t ∈ K S → t ≫ u ∈ K T) :
    IsStableEquivalence (testBoxIncl q P K hKmap) := by
  refine isStableEquivalence_of_levelwise_bijective _ fun n _ m => ?_
  let A := testBoxA q P K hKmap
  let B := testBoxB q P
  let j : (evalSphere A n).carrier ⟶ (evalSphere B n).carrier :=
    (evalSphereMap (testBoxIncl q P K hKmap) n).1
  let ret : (evalSphere B n).carrier ⟶ (evalSphere A n).carrier :=
    { app := fun k => TypeCat.ofHom fun (o : BoxBCell q P ((sphereFunctor n).obj k) k) =>
        show (evalSphere A n).carrier.obj k from
        (match o with
         | none => ⟨none, trivial⟩
         | some (_, th) => ⟨some (SimplexCategory.const k.unop ⦋q⦌ 0, th), Or.inr rfl⟩ :
         BoxACell q K ((sphereFunctor n).obj k) k)
      naturality := fun {k l} θ => ConcreteCategory.hom_ext _ _
        fun (o : BoxBCell q P ((sphereFunctor n).obj k) k) => Subtype.ext (by
          cases o with
          | none => rfl
          | some p =>
            rcases p with ⟨α, t, ht⟩
            rw [types_comp_apply, types_comp_apply]
            dsimp [A, B, testBoxA, testBoxB, boxBMapSimp, boxBMapGamma]
            split_ifs with h0
            · rfl
            · congr 2) }
  let HB : (evalSphere B n).carrier ⊗ (Δ[1] : SSet.{0}) ⟶ (evalSphere B n).carrier :=
    { app := fun k => TypeCat.ofHom
        fun (pair : BoxBCell q P ((sphereFunctor n).obj k) k × (Δ[1] : SSet.{0}).obj k) =>
          (match pair.1 with
           | none => none
           | some (α, th) => some (homAlpha q α (SSet.stdSimplex.objEquiv pair.2), th) :
           BoxBCell q P ((sphereFunctor n).obj k) k)
      naturality := fun {k l} θ => ConcreteCategory.hom_ext _ _
        fun (pair : BoxBCell q P ((sphereFunctor n).obj k) k × (Δ[1] : SSet.{0}).obj k) => by
          rcases pair with ⟨o, s⟩
          cases o with
          | none => rfl
          | some p =>
            rcases p with ⟨α, t, ht⟩
            change (match boxBMapGamma q P ((sphereFunctor n).map θ) l
                  (some (θ.unop ≫ α, ⟨t, ht⟩)) with
                | none => none
                | some (α', th') =>
                  some (homAlpha q α' (θ.unop ≫ SSet.stdSimplex.objEquiv s), th')) =
              boxBMapGamma q P ((sphereFunctor n).map θ) l
                (some (θ.unop ≫ homAlpha q α (SSet.stdSimplex.objEquiv s), ⟨t, ht⟩))
            dsimp [boxBMapGamma]; split_ifs with h0
            · rfl
            · rw [homAlpha_nat] }
  have hHA_mem : ∀ (k : SimplexCategoryᵒᵖ)
      (a : BoxACell q K ((sphereFunctor n).obj k) k) (s : (Δ[1] : SSet.{0}).obj k),
      IsInBoxA q K ((sphereFunctor n).obj k) k (HB.app k (a.1, s)) := by
    intro k ⟨o, ho⟩ s
    cases o with
    | none => trivial
    | some p =>
      rcases p with ⟨α, t, ht⟩
      rcases ho with htK | rfl
      · exact Or.inl htK
      · refine Or.inr ?_
        ext i : 3; change (if _ = (0 : Fin 2) then (0 : Fin (q + 1)) else 0) = 0
        split_ifs <;> rfl
  let HA : (evalSphere A n).carrier ⊗ (Δ[1] : SSet.{0}) ⟶ (evalSphere A n).carrier :=
    { app := fun k => TypeCat.ofHom
        fun (pair : BoxACell q K ((sphereFunctor n).obj k) k × (Δ[1] : SSet.{0}).obj k) =>
          (⟨HB.app k (pair.1.1, pair.2), hHA_mem k pair.1 pair.2⟩ :
           BoxACell q K ((sphereFunctor n).obj k) k)
      naturality := fun {k l} θ => ConcreteCategory.hom_ext _ _
        fun (pair : BoxACell q K ((sphereFunctor n).obj k) k × (Δ[1] : SSet.{0}).obj k) =>
          Subtype.ext (congrArg (fun f : ((evalSphere B n).carrier ⊗ (Δ[1] : SSet.{0})).obj k ⟶
              (evalSphere B n).carrier.obj l => (ConcreteCategory.hom f)
              ((pair.1.1, pair.2) : ((evalSphere B n).carrier ⊗ (Δ[1] : SSet.{0})).obj k))
            (HB.naturality θ)) }
  have hHB0 : SSet.ι₀ ≫ HB = ret ≫ j := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
      fun (o : BoxBCell q P ((sphereFunctor n).obj k) k) => ?_)
    cases o with
    | none => rfl
    | some p =>
      rcases p with ⟨α, th⟩
      let s0 := ((SSet.ι₀ (X := (evalSphere B n).carrier)).app k (some (α, th))).2
      change some (homAlpha q α (SSet.stdSimplex.objEquiv s0), th) =
        some (SimplexCategory.const k.unop ⦋q⦌ 0, th)
      refine congrArg (fun β => some (β, th)) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => ?_)))
      have h0 : (SSet.stdSimplex.objEquiv s0).toOrderHom i = 0 := by
        simp [s0, SSet.ι₀]; rfl
      exact (if_pos h0 : (if (SSet.stdSimplex.objEquiv s0).toOrderHom i = 0 then
        (0 : Fin (q + 1)) else α.toOrderHom i) = 0)
  have hHB1 : SSet.ι₁ ≫ HB = 𝟙 _ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
      fun (o : BoxBCell q P ((sphereFunctor n).obj k) k) => ?_)
    cases o with
    | none => rfl
    | some p =>
      rcases p with ⟨α, th⟩
      let s1 := ((SSet.ι₁ (X := (evalSphere B n).carrier)).app k (some (α, th))).2
      change some (homAlpha q α (SSet.stdSimplex.objEquiv s1), th) = some (α, th)
      refine congrArg (fun β => some (β, th)) (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => ?_)))
      have h1 : (SSet.stdSimplex.objEquiv s1).toOrderHom i = 1 := by
        simp [s1, SSet.ι₁]; rfl
      have hne : (SSet.stdSimplex.objEquiv s1).toOrderHom i ≠ 0 := by
        rw [h1]; exact Fin.zero_ne_one.symm
      exact (if_neg hne : (if (SSet.stdSimplex.objEquiv s1).toOrderHom i = 0 then
        (0 : Fin (q + 1)) else α.toOrderHom i) = α.toOrderHom i)
  have hHA0 : SSet.ι₀ ≫ HA = j ≫ ret :=
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
      fun (a : BoxACell q K ((sphereFunctor n).obj k) k) =>
        Subtype.ext (congrArg (fun t : (evalSphere B n).carrier ⟶ (evalSphere B n).carrier =>
          (ConcreteCategory.hom (t.app k)) a.1) hHB0))
  have hHA1 : SSet.ι₁ ≫ HA = 𝟙 _ :=
    NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
      fun (a : BoxACell q K ((sphereFunctor n).obj k) k) =>
        Subtype.ext (congrArg (fun t : (evalSphere B n).carrier ⟶ (evalSphere B n).carrier =>
          (ConcreteCategory.hom (t.app k)) a.1) hHB1))
  have hL : ((SSet.toTop.map ret).hom.comp (SSet.toTop.map j).hom).Homotopy (.id _) := by
    have h0 := simplicialHomotopyToTop HA
    rw [hHA0, hHA1, SSet.toTop.map_comp, SSet.toTop.map_id] at h0
    exact h0
  have hR : ((SSet.toTop.map j).hom.comp (SSet.toTop.map ret).hom).Homotopy (.id _) := by
    have h0 := simplicialHomotopyToTop HB
    rw [hHB0, hHB1, SSet.toTop.map_comp, SSet.toTop.map_id] at h0
    exact h0
  obtain ⟨hbp, heq_pi⟩ := pointedPiMap_eq_topPiMap m (evalSphereMap (testBoxIncl q P K hKmap) n)
  rw [heq_pi]
  exact topPiMap_bijective_of_isTopHomotopyEquiv m hbp ⟨(SSet.toTop.map ret).hom, ⟨hL⟩, ⟨hR⟩⟩

lemma testBox_lift (X : GammaSpace) (hX : IsBFFibrant X) (q : ℕ) (P : GammaOp)
    (K : ∀ S : GammaOp, Set (P ⟶ S))
    (hKmap : ∀ {S T : GammaOp} (u : S ⟶ T) (t : P ⟶ S), t ∈ K S → t ≫ u ∈ K T)
    (Φ : ∀ (S : GammaOp) (t : P ⟶ S), t ∈ K S → (X.toFunctor.obj S).carrier _⦋q⦌)
    (hΦnat : ∀ {S T : GammaOp} (u : S ⟶ T) (t : P ⟶ S) (ht : t ∈ K S),
      (X.toFunctor.map u).1.app (op ⦋q⦌) (Φ S t ht) = Φ T (t ≫ u) (hKmap u t ht))
    (z₀ : (X.toFunctor.obj P).carrier _⦋0⦌)
    (hcompat : ∀ (S : GammaOp) (t : P ⟶ S) (ht : t ∈ K S),
      (X.toFunctor.obj S).carrier.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op (Φ S t ht) =
        (X.toFunctor.map t).1.app (op ⦋0⦌) z₀) :
    ∃ z : (X.toFunctor.obj P).carrier _⦋q⦌,
      (X.toFunctor.obj P).carrier.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op z = z₀ ∧
      ∀ (S : GammaOp) (t : P ⟶ S) (ht : t ∈ K S),
        (X.toFunctor.map t).1.app (op ⦋q⦌) z = Φ S t ht := by
  have hΦ_const : ∀ (S : GammaOp) (hc : constPt P S ∈ K S),
      Φ S (constPt P S) hc = (X.toFunctor.obj S).ptSimplex (op ⦋q⦌) := by
    intro S hc
    let p1 : P ⟶ zeroGammaOp := ⟨fun _ => PUnit.unit, rfl⟩
    let p2 : zeroGammaOp ⟶ S := ⟨fun _ => S.basepoint, rfl⟩
    have hc0 : constPt P zeroGammaOp ∈ K zeroGammaOp := by
      have : constPt P S ≫ (⟨fun _ => PUnit.unit, rfl⟩ : S ⟶ zeroGammaOp) =
          constPt P zeroGammaOp := rfl
      rw [← this]; exact hKmap _ _ hc
    have hfac : constPt P zeroGammaOp ≫ p2 = constPt P S := rfl
    have h1 := hΦnat p2 (constPt P zeroGammaOp) hc0
    have h2 : Φ S (constPt P zeroGammaOp ≫ p2) (hKmap p2 _ hc0) = Φ S (constPt P S) hc := by
      congr 1
    rw [← h2, ← h1,
      @Subsingleton.elim _ (X.reduced (op ⦋q⦌)) (Φ zeroGammaOp _ hc0)
        ((X.toFunctor.obj zeroGammaOp).ptSimplex (op ⦋q⦌))]
    exact (ConcreteCategory.congr_hom
      ((X.toFunctor.map p2).1.naturality (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op) _).trans
      (congrArg ((X.toFunctor.obj S).carrier.map _) (X.toFunctor.map p2).2)
  have hpt_nat : ∀ {S T : GammaOp} (u : S ⟶ T) (k : SimplexCategoryᵒᵖ),
      (X.toFunctor.map u).1.app k ((X.toFunctor.obj S).ptSimplex k) =
        (X.toFunctor.obj T).ptSimplex k := fun u k =>
    (ConcreteCategory.congr_hom
      ((X.toFunctor.map u).1.naturality (SimplexCategory.const k.unop ⦋0⦌ 0).op) _).trans
      (congrArg ((X.toFunctor.obj _).carrier.map _) (X.toFunctor.map u).2)
  let evalA (S : GammaOp) (k : SimplexCategoryᵒᵖ) (a : BoxACell q K S k) :
      (X.toFunctor.obj S).carrier.obj k :=
    match a.1 with
    | none => (X.toFunctor.obj S).ptSimplex k
    | some (α, ⟨t, _⟩) =>
      if ht : t ∈ K S then (X.toFunctor.obj S).carrier.map α.op (Φ S t ht)
      else (X.toFunctor.obj S).carrier.map (SimplexCategory.const k.unop ⦋0⦌ 0).op
        ((X.toFunctor.map t).1.app (op ⦋0⦌) z₀)
  have hevalA_const : ∀ (S : GammaOp) (k : SimplexCategoryᵒᵖ)
      (α : k.unop ⟶ ⦋q⦌) (t : P ⟶ S) (htne : t ≠ constPt P S)
      (hα : α = SimplexCategory.const k.unop ⦋q⦌ 0),
      evalA S k ⟨some (α, ⟨t, htne⟩), Or.inr hα⟩ =
        (X.toFunctor.obj S).carrier.map (SimplexCategory.const k.unop ⦋0⦌ 0).op
          ((X.toFunctor.map t).1.app (op ⦋0⦌) z₀) := by
    intro S k α t htne hα
    dsimp only [evalA]; split_ifs with ht
    · have hfac : α = SimplexCategory.const k.unop ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋q⦌ 0 := by
        rw [hα]; ext i : 3; rfl
      rw [hfac, op_comp, Functor.map_comp_apply, hcompat S t ht]
    · rfl
  let fMor : testBoxA q P K hKmap ⟶ X :=
    { app := fun S =>
        ⟨{ app := fun k => TypeCat.ofHom (evalA S k)
           naturality := fun {k l} θ => ConcreteCategory.hom_ext _ _
             fun (a : BoxACell q K S k) => by
               rcases a with ⟨o, ho⟩
               cases o with
             | none =>
               change (X.toFunctor.obj S).ptSimplex l =
                 (X.toFunctor.obj S).carrier.map θ ((X.toFunctor.obj S).ptSimplex k)
               dsimp [PointedSSet.ptSimplex]
               rw [← Functor.map_comp_apply]
               exact congrArg (fun φ : l.unop ⟶ ⦋0⦌ => (X.toFunctor.obj S).carrier.map φ.op _)
                 (Subsingleton.elim (SimplexCategory.const l.unop ⦋0⦌ 0)
                   (θ.unop ≫ SimplexCategory.const k.unop ⦋0⦌ 0))
             | some p =>
               rcases p with ⟨α, t, htne⟩
               dsimp only [evalA]
               change (if ht : t ∈ K S then
                   (X.toFunctor.obj S).carrier.map (θ.unop ≫ α).op (Φ S t ht) else _) =
                 (X.toFunctor.obj S).carrier.map θ (if ht : t ∈ K S then _ else _)
               by_cases ht : t ∈ K S
               · rw [dif_pos ht, dif_pos ht]
                 change (X.toFunctor.obj S).carrier.map (θ.unop ≫ α).op (Φ S t ht) =
                   (X.toFunctor.obj S).carrier.map θ
                     ((X.toFunctor.obj S).carrier.map α.op (Φ S t ht))
                 rw [op_comp, Functor.map_comp_apply]; rfl
               · rw [dif_neg ht, dif_neg ht]
                 change (X.toFunctor.obj S).carrier.map (SimplexCategory.const l.unop ⦋0⦌ 0).op _ =
                   (X.toFunctor.obj S).carrier.map θ
                     ((X.toFunctor.obj S).carrier.map (SimplexCategory.const k.unop ⦋0⦌ 0).op _)
                 rw [← Functor.map_comp_apply]
                 exact congrArg (fun φ : l.unop ⟶ ⦋0⦌ => (X.toFunctor.obj S).carrier.map φ.op _)
                   (Subsingleton.elim (SimplexCategory.const l.unop ⦋0⦌ 0)
                     (θ.unop ≫ SimplexCategory.const k.unop ⦋0⦌ 0)) },
         by change (X.toFunctor.obj S).carrier.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
              (X.toFunctor.obj S).basepoint = (X.toFunctor.obj S).basepoint
            rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _,
              op_id, Functor.map_id_apply]⟩
      naturality := fun {S T} u => Subtype.ext (NatTrans.ext (funext fun k =>
        ConcreteCategory.hom_ext _ _ fun (a : BoxACell q K S k) => by
          rcases a with ⟨o, ho⟩
          cases o with
          | none => exact (hpt_nat u k).symm
          | some p =>
            rcases p with ⟨α, t, htne⟩
            change evalA T k (((testBoxA q P K hKmap).toFunctor.map u).1.app k
                ⟨some (α, ⟨t, htne⟩), ho⟩) =
              (X.toFunctor.map u).1.app k (evalA S k ⟨some (α, ⟨t, htne⟩), ho⟩)
            by_cases h0 : t ≫ u = constPt P T
            · have hlhs : evalA T k
                  (((testBoxA q P K hKmap).toFunctor.map u).1.app k
                    ⟨some (α, ⟨t, htne⟩), ho⟩) = (X.toFunctor.obj T).ptSimplex k := by
                change evalA T k ⟨boxBMapGamma q P u k (some (α, ⟨t, htne⟩)), _⟩ = _
                have : boxBMapGamma q P u k (some (α, ⟨t, htne⟩)) = none := by
                  dsimp [boxBMapGamma]; exact dif_pos h0
                generalize_proofs hpf
                revert hpf; rw [this]; intro _; rfl
              rw [hlhs]; symm
              rcases ho with htK | hα
              · dsimp only [evalA]; rw [dif_pos htK]
                have hnat := ConcreteCategory.congr_hom ((X.toFunctor.map u).1.naturality α.op)
                  (Φ S t htK)
                change (X.toFunctor.map u).1.app k
                    ((X.toFunctor.obj S).carrier.map α.op (Φ S t htK)) =
                  (X.toFunctor.obj T).carrier.map α.op
                    ((X.toFunctor.map u).1.app (op ⦋q⦌) (Φ S t htK)) at hnat
                rw [hnat, hΦnat u t htK]
                have hcT : constPt P T ∈ K T := h0 ▸ hKmap u t htK
                have heq : Φ T (t ≫ u) (hKmap u t htK) = Φ T (constPt P T) hcT := by congr 1
                rw [heq, hΦ_const T hcT]
                dsimp [PointedSSet.ptSimplex]; rw [← Functor.map_comp_apply, ← op_comp]
                exact congrArg (fun φ : k.unop ⟶ ⦋0⦌ => (X.toFunctor.obj T).carrier.map φ.op _)
                  (Subsingleton.elim _ _)
              · rw [hevalA_const S k α t htne hα]
                have hnat := ConcreteCategory.congr_hom
                  ((X.toFunctor.map u).1.naturality (SimplexCategory.const k.unop ⦋0⦌ 0).op)
                  ((X.toFunctor.map t).1.app (op ⦋0⦌) z₀)
                change (X.toFunctor.map u).1.app k
                    ((X.toFunctor.obj S).carrier.map (SimplexCategory.const k.unop ⦋0⦌ 0).op
                      ((X.toFunctor.map t).1.app (op ⦋0⦌) z₀)) =
                  (X.toFunctor.obj T).carrier.map (SimplexCategory.const k.unop ⦋0⦌ 0).op
                    ((X.toFunctor.map u).1.app (op ⦋0⦌)
                      ((X.toFunctor.map t).1.app (op ⦋0⦌) z₀)) at hnat
                rw [hnat]
                have hcomp : (X.toFunctor.map u).1.app (op ⦋0⦌)
                    ((X.toFunctor.map t).1.app (op ⦋0⦌) z₀) =
                    (X.toFunctor.map (t ≫ u)).1.app (op ⦋0⦌) z₀ := by
                  rw [X.toFunctor.map_comp]; rfl
                rw [hcomp, h0, reduced_map_constPt X (op ⦋0⦌) z₀]
                dsimp [PointedSSet.ptSimplex]; rw [← Functor.map_comp_apply, ← op_comp]
                exact congrArg (fun φ : k.unop ⟶ ⦋0⦌ => (X.toFunctor.obj T).carrier.map φ.op _)
                  (Subsingleton.elim _ _)
            · have hlhs_cell : boxBMapGamma q P u k (some (α, ⟨t, htne⟩)) =
                  some (α, ⟨t ≫ u, h0⟩) := by dsimp [boxBMapGamma]; exact dif_neg h0
              rcases ho with htK | hα
              · have htuK : t ≫ u ∈ K T := hKmap u t htK
                have hl : evalA T k (((testBoxA q P K hKmap).toFunctor.map u).1.app k
                    ⟨some (α, ⟨t, htne⟩), Or.inl htK⟩) =
                    (X.toFunctor.obj T).carrier.map α.op (Φ T (t ≫ u) htuK) := by
                  change evalA T k ⟨boxBMapGamma q P u k (some (α, ⟨t, htne⟩)), _⟩ = _
                  generalize_proofs hpf; revert hpf; rw [hlhs_cell]; intro _
                  dsimp only [evalA]; exact dif_pos htuK
                rw [hl]; symm
                dsimp only [evalA]; rw [dif_pos htK]
                have hnat := ConcreteCategory.congr_hom ((X.toFunctor.map u).1.naturality α.op)
                  (Φ S t htK)
                change (X.toFunctor.map u).1.app k
                    ((X.toFunctor.obj S).carrier.map α.op (Φ S t htK)) =
                  (X.toFunctor.obj T).carrier.map α.op
                    ((X.toFunctor.map u).1.app (op ⦋q⦌) (Φ S t htK)) at hnat
                rw [hnat, hΦnat u t htK]
              · have hl : evalA T k (((testBoxA q P K hKmap).toFunctor.map u).1.app k
                    ⟨some (α, ⟨t, htne⟩), Or.inr hα⟩) =
                    (X.toFunctor.obj T).carrier.map (SimplexCategory.const k.unop ⦋0⦌ 0).op
                      ((X.toFunctor.map (t ≫ u)).1.app (op ⦋0⦌) z₀) := by
                  change evalA T k ⟨boxBMapGamma q P u k (some (α, ⟨t, htne⟩)), _⟩ = _
                  generalize_proofs hpf; revert hpf; rw [hlhs_cell]; intro _
                  exact hevalA_const T k α (t ≫ u) h0 hα
                rw [hl]; symm
                rw [hevalA_const S k α t htne hα]
                have hnat := ConcreteCategory.congr_hom
                  ((X.toFunctor.map u).1.naturality (SimplexCategory.const k.unop ⦋0⦌ 0).op)
                  ((X.toFunctor.map t).1.app (op ⦋0⦌) z₀)
                change (X.toFunctor.map u).1.app k
                    ((X.toFunctor.obj S).carrier.map (SimplexCategory.const k.unop ⦋0⦌ 0).op
                      ((X.toFunctor.map t).1.app (op ⦋0⦌) z₀)) =
                  (X.toFunctor.obj T).carrier.map (SimplexCategory.const k.unop ⦋0⦌ 0).op
                    ((X.toFunctor.map u).1.app (op ⦋0⦌)
                      ((X.toFunctor.map t).1.app (op ⦋0⦌) z₀)) at hnat
                rw [hnat, X.toFunctor.map_comp]; rfl)) }
  obtain ⟨g, hgf⟩ := hX (testBoxIncl q P K hKmap)
    (testBoxIncl_isBFCofibration q P K hKmap)
    (testBoxIncl_isStableEquivalence q P K hKmap) fMor
  have hgf_app : ∀ (S : GammaOp) (k : SimplexCategoryᵒᵖ) (a : BoxACell q K S k),
      (g.app S).1.app k a.1 = evalA S k a := fun S k a =>
    ConcreteCategory.congr_hom
      (congrArg (fun t : testBoxA q P K hKmap ⟶ X => NatTrans.app (Subtype.val (t.app S)) k) hgf) a
  by_cases hid : (𝟙 P : P ⟶ P) = constPt P P
  · refine ⟨(X.toFunctor.obj P).ptSimplex (op ⦋q⦌), ?_, ?_⟩
    · have hz0 : z₀ = (X.toFunctor.obj P).ptSimplex (op ⦋0⦌) := by
        have : (X.toFunctor.map (𝟙 P)).1.app (op ⦋0⦌) z₀ = z₀ := by
          rw [X.toFunctor.map_id]; rfl
        rw [← this, hid, reduced_map_constPt]
      rw [hz0]; dsimp [PointedSSet.ptSimplex]; rw [← Functor.map_comp_apply, ← op_comp]
      exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => (X.toFunctor.obj P).carrier.map φ.op _)
        (Subsingleton.elim _ _)
    · intro S t ht
      have ht0 : t = constPt P S := by
        rw [← Category.id_comp t, hid, constPt_comp_right]
      subst ht0; rw [hΦ_const S ht, hpt_nat]
  · let c0 : BoxBCell q P P (op ⦋q⦌) := some (𝟙 ⦋q⦌, ⟨𝟙 P, hid⟩)
    refine ⟨(g.app P).1.app (op ⦋q⦌) c0, ?_, ?_⟩
    · let v0 : ⦋0⦌ ⟶ ⦋q⦌ := SimplexCategory.const ⦋0⦌ ⦋q⦌ 0
      have hnat := (congrArg (fun f : ((testBoxB q P).toFunctor.obj P).carrier.obj (op ⦋q⦌) ⟶
          (X.toFunctor.obj P).carrier.obj (op ⦋0⦌) => (ConcreteCategory.hom f) c0)
        ((g.app P).1.naturality v0.op)).symm
      change (X.toFunctor.obj P).carrier.map v0.op ((g.app P).1.app (op ⦋q⦌) c0) =
        (g.app P).1.app (op ⦋0⦌) (some (v0 ≫ 𝟙 ⦋q⦌, ⟨𝟙 P, hid⟩)) at hnat
      rw [hnat, Category.comp_id]
      refine (hgf_app P (op ⦋0⦌) ⟨some (v0, ⟨𝟙 P, hid⟩), Or.inr rfl⟩).trans ?_
      rw [hevalA_const P (op ⦋0⦌) v0 (𝟙 P) hid rfl, X.toFunctor.map_id,
        show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _,
        op_id]
      exact Functor.map_id_apply (X.toFunctor.obj P).carrier (op ⦋0⦌) z₀
    · intro S t ht
      have hnat := (congrArg (fun r : (testBoxB q P).toFunctor.obj P ⟶ X.toFunctor.obj S =>
          (ConcreteCategory.hom (r.1.app (op ⦋q⦌))) c0) (g.naturality t)).symm
      change (X.toFunctor.map t).1.app (op ⦋q⦌) ((g.app P).1.app (op ⦋q⦌) c0) =
        (g.app S).1.app (op ⦋q⦌) (boxBMapGamma q P t (op ⦋q⦌) c0) at hnat
      rw [hnat]
      by_cases ht0 : t = constPt P S
      · subst ht0
        have hb : boxBMapGamma q P (constPt P S) (op ⦋q⦌) c0 = none := by
          dsimp [c0, boxBMapGamma]; exact dif_pos (Category.id_comp _)
        rw [hb, hgf_app S (op ⦋q⦌) ⟨none, trivial⟩, hΦ_const S ht]
      · have h1t : 𝟙 P ≫ t ≠ constPt P S := by rwa [Category.id_comp]
        have hb : boxBMapGamma q P t (op ⦋q⦌) c0 = some (𝟙 ⦋q⦌, ⟨t, ht0⟩) := by
          dsimp [c0, boxBMapGamma]; rw [dif_neg h1t]; simp
        rw [hb, hgf_app S (op ⦋q⦌) ⟨some (𝟙 ⦋q⦌, ⟨t, ht0⟩), Or.inl ht⟩]
        dsimp only [evalA]; rw [dif_pos ht, op_id, Functor.map_id_apply]

lemma sphereFace_surjective (n d : ℕ) (i : Fin (d + 2)) :
    Function.Surjective (((sphereFunctor n).map (SimplexCategory.δ i).op).1) := by
  obtain ⟨j, hj⟩ : ∃ j : Fin (d + 1), SimplexCategory.δ i ≫ SimplexCategory.σ j = 𝟙 ⦋d⦌ := by
    refine Fin.lastCases ⟨Fin.last d, ?_⟩ (fun k => ⟨k, SimplexCategory.δ_comp_σ_self⟩) i
    rw [show Fin.last (d + 1) = (Fin.last d).succ from rfl]
    exact SimplexCategory.δ_comp_σ_succ
  intro y
  refine ⟨((sphereFunctor n).map (SimplexCategory.σ j).op).1 y, ?_⟩
  have hcomp : (sphereFunctor n).map (SimplexCategory.σ j).op ≫
      (sphereFunctor n).map (SimplexCategory.δ i).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, hj, op_id, (sphereFunctor n).map_id]
  exact congrFun (congrArg Subtype.val hcomp) y

lemma sphereFace_factor (n e : ℕ) {S : GammaOp}
    (i' j' : Fin (e + 2)) (hij : i' ≤ j')
    (ti tj : (sphereFunctor n).obj (op ⦋e + 1⦌) ⟶ S)
    (heq : (sphereFunctor n).map (SimplexCategory.δ i'.castSucc).op ≫ ti =
      (sphereFunctor n).map (SimplexCategory.δ j'.succ).op ≫ tj) :
    ∃ u : (sphereFunctor n).obj (op ⦋e⦌) ⟶ S,
      ti = (sphereFunctor n).map (SimplexCategory.δ j').op ≫ u ∧
      tj = (sphereFunctor n).map (SimplexCategory.δ i').op ≫ u := by
  let di := (sphereFunctor n).map (SimplexCategory.δ i'.castSucc).op
  let dj := (sphereFunctor n).map (SimplexCategory.δ j'.succ).op
  let di' := (sphereFunctor n).map (SimplexCategory.δ i').op
  let dj' := (sphereFunctor n).map (SimplexCategory.δ j').op
  have hs_i : (sphereFunctor n).map (SimplexCategory.σ i').op ≫ di = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id,
      (sphereFunctor n).map_id]
  have hs_j : (sphereFunctor n).map (SimplexCategory.σ j').op ≫ dj = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id,
      (sphereFunctor n).map_id]
  by_cases hlt : i' < j'
  · let j₀ : Fin (e + 1) := ⟨j'.1 - 1, by have := j'.2; omega⟩
    have hj₀ : j₀.succ = j' := Fin.ext (by
      change j'.1 - 1 + 1 = j'.1; have := Fin.lt_def.mp hlt; omega)
    let i₀ : Fin (e + 1) := ⟨i'.1, by have := j'.2; have := Fin.lt_def.mp hlt; omega⟩
    have hi₀ : i₀.castSucc = i' := Fin.ext rfl
    have hle₀ : i₀ ≤ j₀ := Fin.le_def.mpr (by
      change i'.1 ≤ j'.1 - 1; have := Fin.lt_def.mp hlt; omega)
    have hds : SimplexCategory.δ i'.castSucc ≫ SimplexCategory.σ j' =
        SimplexCategory.σ j₀ ≫ SimplexCategory.δ i' := by
      rw [← hi₀, ← hj₀]; exact SimplexCategory.δ_comp_σ_of_le hle₀
    let u : (sphereFunctor n).obj (op ⦋e⦌) ⟶ S :=
      (sphereFunctor n).map (SimplexCategory.σ j₀).op ≫ ti
    have htj : tj = di' ≫ u := by
      calc tj = (𝟙 _) ≫ tj := (Category.id_comp _).symm
        _ = (sphereFunctor n).map (SimplexCategory.σ j').op ≫ dj ≫ tj := by
              rw [← hs_j, Category.assoc]
        _ = ((sphereFunctor n).map (SimplexCategory.σ j').op ≫ di) ≫ ti := by
              rw [← heq, Category.assoc]
        _ = (di' ≫ (sphereFunctor n).map (SimplexCategory.σ j₀).op) ≫ ti := by
              rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hds]
        _ = di' ≫ u := Category.assoc _ _ _
    have hdd : dj ≫ di' = di ≫ dj' := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
        SimplexCategory.δ_comp_δ hij]
    have hti : ti = dj' ≫ u := by
      calc ti = (𝟙 _) ≫ ti := (Category.id_comp _).symm
        _ = (sphereFunctor n).map (SimplexCategory.σ i').op ≫ di ≫ ti := by
              rw [← hs_i, Category.assoc]
        _ = (sphereFunctor n).map (SimplexCategory.σ i').op ≫ dj ≫ di' ≫ u := by
              rw [heq, htj]
        _ = (sphereFunctor n).map (SimplexCategory.σ i').op ≫ (dj ≫ di') ≫ u := by
              simp only [Category.assoc]
        _ = ((sphereFunctor n).map (SimplexCategory.σ i').op ≫ di) ≫ dj' ≫ u := by
              rw [hdd]; simp only [Category.assoc]
        _ = dj' ≫ u := by rw [hs_i, Category.id_comp]
    exact ⟨u, hti, htj⟩
  · have hij_eq : i' = j' := le_antisymm hij (not_lt.mp hlt)
    subst hij_eq
    have htitj : ti = tj := by
      calc ti = (sphereFunctor n).map (SimplexCategory.σ i').op ≫ di ≫ ti := by
              rw [← Category.assoc, hs_i, Category.id_comp]
        _ = (sphereFunctor n).map (SimplexCategory.σ i').op ≫ dj ≫ tj := by rw [heq]
        _ = tj := by rw [← Category.assoc, hs_j, Category.id_comp]
    subst htitj
    suffices hfac : ∃ u : (sphereFunctor n).obj (op ⦋e⦌) ⟶ S, ti = di' ≫ u by
      rcases hfac with ⟨u, hu⟩; exact ⟨u, hu, hu⟩
    by_cases hlast : i'.1 + 1 < e + 2
    · let k : Fin (e + 2) := ⟨i'.1 + 1, hlast⟩
      let i₀ : Fin (e + 1) := ⟨i'.1, by omega⟩
      have hi₀ : i₀.castSucc = i' := Fin.ext rfl
      have hk : i₀.succ = k := Fin.ext rfl
      have h1 : SimplexCategory.δ i'.succ ≫ SimplexCategory.σ k = 𝟙 ⦋e + 1⦌ := by
        have : i'.succ = k.castSucc := Fin.ext rfl
        rw [this]; exact SimplexCategory.δ_comp_σ_self
      have h2 : SimplexCategory.δ i'.castSucc ≫ SimplexCategory.σ k =
          SimplexCategory.σ i₀ ≫ SimplexCategory.δ i' := by
        rw [← hi₀, ← hk]; exact SimplexCategory.δ_comp_σ_of_le le_rfl
      refine ⟨(sphereFunctor n).map (SimplexCategory.σ i₀).op ≫ ti, ?_⟩
      calc ti = ((sphereFunctor n).map (SimplexCategory.σ k).op ≫ dj) ≫ ti := by
              rw [← Functor.map_comp, ← op_comp, h1, op_id, (sphereFunctor n).map_id,
                Category.id_comp]
        _ = ((sphereFunctor n).map (SimplexCategory.σ k).op ≫ di) ≫ ti := by
              rw [Category.assoc, ← heq, Category.assoc]
        _ = di' ≫ (sphereFunctor n).map (SimplexCategory.σ i₀).op ≫ ti := by
              rw [← Functor.map_comp, ← op_comp, h2, op_comp, Functor.map_comp, Category.assoc]
    · have hi_last : i' = Fin.last (e + 1) :=
        Fin.ext (by change i'.1 = e + 1; have : i'.1 < e + 2 := i'.2; omega)
      let extCell (c : CircleCell e) : CircleCell (e + 1) :=
        let fn : Fin (e + 2) → Fin 2 := fun x =>
          if hx : x.1 < e + 1 then c.1.toOrderHom ⟨x.1, hx⟩ else 1
        ⟨SimplexCategory.Hom.mk ⟨fn, fun x₁ x₂ hle => by
          have h12 : x₁.1 ≤ x₂.1 := Fin.le_def.mp hle
          dsimp [fn]; split_ifs with h1 h2 h2
          · exact c.1.toOrderHom.monotone (Fin.le_def.mpr h12)
          · exact Fin.le_last _
          · omega
          · exact le_rfl⟩,
         by change fn 0 = 0; exact c.2.1,
         by change fn (Fin.last (e + 1)) = 1; dsimp [fn]; exact dif_neg (lt_irrefl (e + 1))⟩
      let lastExt : (sphereFunctor n).obj (op ⦋e⦌) ⟶ (sphereFunctor n).obj (op ⦋e + 1⦌) :=
        ⟨fun o => Option.map (fun v a => extCell (v a)) o, rfl⟩
      refine ⟨lastExt ≫ ti,
        Subtype.ext (funext fun (o : Option (Fin n → CircleCell (e + 1))) => ?_)⟩
      cases o with
      | none => rfl
      | some v =>
        let liftCell (c : CircleCell (e + 1)) : CircleCell (e + 2) :=
          let fn : Fin (e + 3) → Fin 2 := fun x =>
            if x.1 = e + 2 then 1
            else if hx : x.1 ≤ e then
              c.1.toOrderHom ⟨x.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_le hx)⟩
            else c.1.toOrderHom ⟨e, Nat.lt_add_of_pos_right Nat.zero_lt_two⟩
          ⟨SimplexCategory.Hom.mk ⟨fn, fun x₁ x₂ hle => by
            have h12 : x₁.1 ≤ x₂.1 := Fin.le_def.mp hle
            have h1 : x₁.1 < e + 3 := x₁.2
            have h2 : x₂.1 < e + 3 := x₂.2
            dsimp [fn]
            by_cases a1 : x₁.1 = e + 2
            · have b1 : x₂.1 = e + 2 := by omega
              rw [if_pos a1, if_pos b1]
            · rw [if_neg a1]
              by_cases b1 : x₂.1 = e + 2
              · rw [if_pos b1]; exact Fin.le_last _
              · rw [if_neg b1]
                by_cases a2 : x₁.1 ≤ e
                · rw [dif_pos a2]
                  by_cases b2 : x₂.1 ≤ e
                  · rw [dif_pos b2]; exact c.1.toOrderHom.monotone (Fin.le_def.mpr h12)
                  · rw [dif_neg b2]; exact c.1.toOrderHom.monotone (Fin.le_def.mpr a2)
                · have b2 : ¬ x₂.1 ≤ e := by omega
                  rw [dif_neg a2, dif_neg b2]⟩,
           by change fn 0 = 0; exact c.2.1,
           by change fn (Fin.last (e + 2)) = 1; exact if_pos rfl⟩
        let w : Option (Fin n → CircleCell (e + 2)) := some (fun a => liftCell (v a))
        have hdi_w : di.1 w = some v := by
          have hcell : ∀ a : Fin n,
              SimplexCategory.δ i'.castSucc ≫ (liftCell (v a)).1 = (v a).1 := fun a => by
            ext x : 3
            change (liftCell (v a)).1.toOrderHom (i'.castSucc.succAbove x) =
              (v a).1.toOrderHom x
            by_cases hxe : x.1 ≤ e
            · have hlt' : x.castSucc < i'.castSucc := Fin.lt_def.mpr (by
                rw [hi_last]; change x.1 < e + 1; omega)
              rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
              dsimp [liftCell]
              have hne2 : (x.castSucc : Fin (e + 3)).1 ≠ e + 2 := by change x.1 ≠ e + 2; omega
              have hxe' : (x.castSucc : Fin (e + 3)).1 ≤ e := hxe
              exact (if_neg hne2).trans (dif_pos hxe')
            · have hxl : x = Fin.last (e + 1) := Fin.ext (by
                change x.1 = e + 1; have : x.1 < e + 2 := x.2; omega)
              subst hxl
              have hge : i'.castSucc ≤ (Fin.last (e + 1)).castSucc := Fin.le_def.mpr (by
                rw [hi_last])
              rw [Fin.succAbove_of_le_castSucc _ _ hge]
              exact (if_pos rfl).trans (v a).2.2.symm
          change sphereStep n (SimplexCategory.δ i'.castSucc) (some fun a => liftCell (v a)) =
            some v
          have hc : ∀ a : Fin n,
              IsCircleCell (SimplexCategory.δ i'.castSucc ≫ (liftCell (v a)).1) := by
            intro a; rw [hcell a]; exact (v a).2
          exact (dif_pos hc).trans (congrArg some (funext fun a => Subtype.ext (hcell a)))
        have hdj_w : dj.1 w = lastExt.1 (di'.1 (some v)) := by
          have hsucc_last : i'.succ = Fin.last (e + 2) :=
            Fin.ext (by rw [hi_last]; rfl)
          have hsub_val : ∀ (a : Fin n) (x : Fin (e + 2)),
              (SimplexCategory.δ i'.succ ≫ (liftCell (v a)).1).toOrderHom x =
              if hx : x.1 ≤ e then
                (v a).1.toOrderHom ⟨x.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_le hx)⟩
              else (v a).1.toOrderHom ⟨e, Nat.lt_add_of_pos_right Nat.zero_lt_two⟩ := fun a x => by
            have hx2 : x.1 < e + 2 := x.2
            have hlt' : x.castSucc < i'.succ := Fin.lt_def.mpr (by
              rw [hsucc_last]; exact hx2)
            change (liftCell (v a)).1.toOrderHom (i'.succ.succAbove x) = _
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt']
            dsimp [liftCell]
            have hne2 : (x.castSucc : Fin (e + 3)).1 ≠ e + 2 := by change x.1 ≠ e + 2; omega
            exact if_neg hne2
          have hdi'_val : ∀ (a : Fin n) (y : Fin (e + 1)),
              (SimplexCategory.δ i' ≫ (v a).1).toOrderHom y =
              (v a).1.toOrderHom ⟨y.1, Nat.lt_succ_of_lt y.2⟩ := fun a y => by
            have hy1 : y.1 < e + 1 := y.2
            have hlt' : y.castSucc < i' := Fin.lt_def.mpr (by rw [hi_last]; exact hy1)
            change (v a).1.toOrderHom (i'.succAbove y) = _
            rw [Fin.succAbove_of_castSucc_lt _ _ hlt']; rfl
          by_cases hall : ∀ a : Fin n, (v a).1.toOrderHom
              ⟨e, Nat.lt_add_of_pos_right Nat.zero_lt_two⟩ = 1
          · have hc1 : ∀ a : Fin n,
                IsCircleCell (SimplexCategory.δ i'.succ ≫ (liftCell (v a)).1) := fun a =>
              ⟨by rw [hsub_val]; exact (dif_pos (Nat.zero_le e)).trans (v a).2.1,
               by rw [hsub_val]; exact (dif_neg (show ¬ e + 1 ≤ e by omega)).trans (hall a)⟩
            have hc2 : ∀ a : Fin n,
                IsCircleCell (SimplexCategory.δ i' ≫ (v a).1) := fun a =>
              ⟨by rw [hdi'_val]; exact (v a).2.1,
               by rw [hdi'_val]; exact hall a⟩
            change sphereStep n (SimplexCategory.δ i'.succ) (some fun a => liftCell (v a)) =
              lastExt.1 (sphereStep n (SimplexCategory.δ i') (some v))
            dsimp only [sphereStep]; rw [dif_pos hc1, dif_pos hc2]
            refine congrArg some (funext fun a => Subtype.ext ?_)
            ext x : 3
            rw [hsub_val]
            change (if hx : x.1 ≤ e then _ else _) =
              if hx : x.1 < e + 1 then (SimplexCategory.δ i' ≫ (v a).1).toOrderHom ⟨x.1, hx⟩ else 1
            by_cases hxe : x.1 ≤ e
            · rw [dif_pos hxe, dif_pos (show x.1 < e + 1 by omega), hdi'_val]
            · rw [dif_neg hxe, dif_neg (show ¬ x.1 < e + 1 by omega), hall a]
          · push Not at hall
            obtain ⟨a₀, ha₀⟩ := hall
            have hnc1 : ¬ ∀ a : Fin n,
                IsCircleCell (SimplexCategory.δ i'.succ ≫ (liftCell (v a)).1) := fun hc => by
              have h2 := (hc a₀).2
              rw [hsub_val] at h2
              exact ha₀ ((dif_neg (show ¬ e + 1 ≤ e by omega)).symm.trans h2)
            have hnc2 : ¬ ∀ a : Fin n,
                IsCircleCell (SimplexCategory.δ i' ≫ (v a).1) := fun hc => by
              have h2 := (hc a₀).2; rw [hdi'_val] at h2; exact ha₀ h2
            change sphereStep n (SimplexCategory.δ i'.succ) (some fun a => liftCell (v a)) =
              lastExt.1 (sphereStep n (SimplexCategory.δ i') (some v))
            dsimp only [sphereStep]; rw [dif_neg hnc1, dif_neg hnc2]; rfl
        calc ti.1 (some v) = (di ≫ ti).1 w := by change ti.1 (some v) = ti.1 (di.1 w); rw [hdi_w]
          _ = (dj ≫ ti).1 w := congrFun (congrArg Subtype.val heq) w
          _ = ti.1 (lastExt.1 (di'.1 (some v))) := by
                change ti.1 (dj.1 w) = _; rw [hdj_w]

def evalHoriz (X : GammaSpace) (n : ℕ) : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj m :=
    { obj := fun k => (X.toFunctor.obj ((sphereFunctor n).obj k)).carrier.obj m
      map := fun θ => (X.toFunctor.map ((sphereFunctor n).map θ)).1.app m
      map_id := fun k => ConcreteCategory.hom_ext _ _ fun x =>
        ConcreteCategory.congr_hom (congrArg (fun t => t.1.app m)
          ((congrArg X.toFunctor.map ((sphereFunctor n).map_id k)).trans
            (X.toFunctor.map_id _))) x
      map_comp := fun θ₁ θ₂ => ConcreteCategory.hom_ext _ _ fun x =>
        ConcreteCategory.congr_hom (congrArg (fun t => t.1.app m)
          ((congrArg X.toFunctor.map ((sphereFunctor n).map_comp θ₁ θ₂)).trans
            (X.toFunctor.map_comp _ _))) x }
  map φ :=
    { app := fun k => (X.toFunctor.obj ((sphereFunctor n).obj k)).carrier.map φ
      naturality := fun _ _ θ => ((X.toFunctor.map ((sphereFunctor n).map θ)).1.naturality φ).symm }
  map_id m := NatTrans.ext (funext fun k =>
    (X.toFunctor.obj ((sphereFunctor n).obj k)).carrier.map_id m)
  map_comp φ₁ φ₂ := NatTrans.ext (funext fun k =>
    (X.toFunctor.obj ((sphereFunctor n).obj k)).carrier.map_comp φ₁ φ₂)

lemma evalSphere_zero_subsingleton (X : GammaSpace) {n : ℕ} (hn : 1 ≤ n)
    (m : SimplexCategoryᵒᵖ) :
    Subsingleton (((X.toFunctor.obj ((sphereFunctor n).obj (op ⦋0⦌))).carrier).obj m) := by
  have hnone : ∀ o : ((sphereFunctor n).obj (op ⦋0⦌)).carrier, o = none := fun o => by
    cases o with
    | none => rfl
    | some v =>
      have hc := (v ⟨0, hn⟩).2
      exact absurd (hc.1.symm.trans hc.2) Fin.zero_ne_one
  have hiso : (𝟙 ((sphereFunctor n).obj (op ⦋0⦌))) =
      constPt ((sphereFunctor n).obj (op ⦋0⦌)) ((sphereFunctor n).obj (op ⦋0⦌)) :=
    Subtype.ext (funext fun o => hnone o)
  refine ⟨fun a b => ?_⟩
  have ha : (X.toFunctor.map (𝟙 _)).1.app m a = a := by rw [X.toFunctor.map_id]; rfl
  have hb : (X.toFunctor.map (𝟙 _)).1.app m b = b := by rw [X.toFunctor.map_id]; rfl
  rw [← ha, ← hb, hiso, reduced_map_constPt, reduced_map_constPt]

lemma hasLiftingProperty_boundary_v0 (X : GammaSpace) (hX : IsBFFibrant X)
    {n : ℕ} (hn : 1 ≤ n) (q m : ℕ) :
    HasLiftingProperty (SSet.boundary.{0} m).ι (bisimpV0 (evalHoriz X n) q) := by
  let B := evalHoriz X n
  let p := bisimpV0 B q
  let liftFace {d : ℕ} (i : Fin (d + 2)) :
      (Δ[d] : SSet.{0}) ⟶ (SSet.boundary.{0} (d + 1) : SSet.{0}) :=
    SSet.Subcomplex.lift (SSet.stdSimplex.δ i) (by
      rw [SSet.boundary_eq_iSup]
      refine le_trans ?_ (le_iSup (fun j : Fin (d + 2) => SSet.stdSimplex.face {j}ᶜ) i)
      intro k _ hx; rcases hx with ⟨s, rfl⟩
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨r, -, rfl⟩
      exact Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (Fin.succAbove_ne i _)))
  have hsub0 : ∀ r : ℕ, Subsingleton ((B.obj (op ⦋r⦌)).obj (op ⦋0⦌)) :=
    fun r => evalSphere_zero_subsingleton X hn (op ⦋r⦌)
  refine ⟨fun {top bot} sq => ⟨?_⟩⟩
  cases m with
  | zero =>
    let ptq : (B.obj (op ⦋q⦌)).obj (op ⦋0⦌) :=
      (X.toFunctor.obj ((sphereFunctor n).obj (op ⦋0⦌))).ptSimplex (op ⦋q⦌)
    refine ⟨{ l := SSet.yonedaEquiv.symm ptq, fac_left := ?_, fac_right := ?_ }⟩
    · refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _
        fun (s : (SSet.boundary.{0} 0).obj k) => ?_)
      have hs : s.1 ∈ (⊥ : (Δ[0] : SSet.{0}).Subcomplex).obj k := by
        rw [← SSet.boundary_zero]; exact s.2
      exact False.elim hs
    · apply SSet.yonedaEquiv.injective
      exact @Subsingleton.elim _ (hsub0 0) _ _
  | succ d =>
    cases d with
    | zero =>
      let P := (sphereFunctor n).obj (op ⦋1⦌)
      let z₀ : (X.toFunctor.obj P).carrier _⦋0⦌ :=
        (SSet.yonedaEquiv (X := B.obj (op ⦋0⦌)) (n := ⦋1⦌) bot)
      let K : ∀ S : GammaOp, Set (P ⟶ S) := fun S => { constPt P S }
      have hKmap : ∀ {S T : GammaOp} (u : S ⟶ T) (t : P ⟶ S), t ∈ K S → t ≫ u ∈ K T := by
        intro S T u _ ht; rw [Set.mem_singleton_iff] at ht ⊢
        rw [ht, constPt_comp_right]
      obtain ⟨z, hz0, _⟩ := testBox_lift X hX q P K hKmap
        (fun S _ _ => (X.toFunctor.obj S).ptSimplex (op ⦋q⦌))
        (fun u _ _ => (ConcreteCategory.congr_hom
          ((X.toFunctor.map u).1.naturality (SimplexCategory.const ⦋q⦌ ⦋0⦌ 0).op) _).trans
          (congrArg ((X.toFunctor.obj _).carrier.map _) (X.toFunctor.map u).2))
        z₀
        (fun S t ht => by
          rw [Set.mem_singleton_iff.mp ht, reduced_map_constPt]
          dsimp [PointedSSet.ptSimplex]; rw [← Functor.map_comp_apply, ← op_comp]
          exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => (X.toFunctor.obj S).carrier.map φ.op _)
            (Subsingleton.elim _ _))
      refine ⟨{ l := SSet.yonedaEquiv (X := B.obj (op ⦋q⦌)) (n := ⦋1⦌) |>.symm z,
                fac_left := ?_, fac_right := ?_ }⟩
      · refine SSet.boundary.hom_ext fun i => ?_
        apply SSet.yonedaEquiv.injective
        exact @Subsingleton.elim _ (hsub0 q) _ _
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        exact (congrArg (p.app _)
          ((SSet.yonedaEquiv (X := B.obj (op ⦋q⦌)) (n := ⦋1⦌)).apply_symm_apply z)).trans hz0
    | succ e =>
      let P := (sphereFunctor n).obj (op ⦋e + 2⦌)
      let Pd := (sphereFunctor n).obj (op ⦋e + 1⦌)
      let di (i : Fin (e + 3)) : P ⟶ Pd := (sphereFunctor n).map (SimplexCategory.δ i).op
      let z₀ : (X.toFunctor.obj P).carrier _⦋0⦌ :=
        SSet.yonedaEquiv (X := B.obj (op ⦋0⦌)) (n := ⦋e + 2⦌) bot
      let xi (i : Fin (e + 3)) : (X.toFunctor.obj Pd).carrier _⦋q⦌ :=
        SSet.yonedaEquiv (X := B.obj (op ⦋q⦌)) (n := ⦋e + 1⦌) (liftFace i ≫ top)
      have hxi_bot : ∀ i : Fin (e + 3),
          (X.toFunctor.obj Pd).carrier.map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op (xi i) =
            (X.toFunctor.map (di i)).1.app (op ⦋0⦌) z₀ := fun i => by
        have h1 : (liftFace i ≫ top) ≫ p = SSet.stdSimplex.map (SimplexCategory.δ i) ≫ bot := by
          rw [Category.assoc, sq.w, ← Category.assoc]
          exact congrArg (· ≫ bot) (SSet.Subcomplex.lift_ι (SSet.stdSimplex.δ i) _)
        have h2 := congrArg SSet.yonedaEquiv h1
        rw [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality] at h2
        exact h2
      have hxi_compat : ∀ (i' j' : Fin (e + 2)) (hij : i' ≤ j'),
          (X.toFunctor.map ((sphereFunctor n).map (SimplexCategory.δ i').op)).1.app (op ⦋q⦌)
            (xi j'.succ) =
          (X.toFunctor.map ((sphereFunctor n).map (SimplexCategory.δ j').op)).1.app (op ⦋q⦌)
            (xi i'.castSucc) := fun i' j' hij => by
        have hface : SSet.stdSimplex.map (SimplexCategory.δ i') ≫ liftFace j'.succ =
            SSet.stdSimplex.map (SimplexCategory.δ j') ≫ liftFace i'.castSucc := by
          rw [← cancel_mono (SSet.boundary.{0} (e + 2)).ι, Category.assoc, Category.assoc]
          dsimp only [liftFace]
          rw [SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι]
          exact (SSet.stdSimplex.map_comp _ _).symm.trans
            ((congrArg SSet.stdSimplex.map (SimplexCategory.δ_comp_δ hij)).trans
              (SSet.stdSimplex.map_comp _ _))
        have h1 : SSet.yonedaEquiv
            (SSet.stdSimplex.map (SimplexCategory.δ i') ≫ liftFace j'.succ ≫ top) =
            SSet.yonedaEquiv
              (SSet.stdSimplex.map (SimplexCategory.δ j') ≫ liftFace i'.castSucc ≫ top) := by
          rw [← Category.assoc, ← Category.assoc, hface]
        rwa [← SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_naturality] at h1
      have hagree : ∀ (S : GammaOp) (i j : Fin (e + 3)) (ti tj : Pd ⟶ S),
          di i ≫ ti = di j ≫ tj →
          (X.toFunctor.map ti).1.app (op ⦋q⦌) (xi i) =
            (X.toFunctor.map tj).1.app (op ⦋q⦌) (xi j) := by
        have hlt_case : ∀ (S : GammaOp) (i j : Fin (e + 3)), i < j →
            ∀ (ti tj : Pd ⟶ S), di i ≫ ti = di j ≫ tj →
            (X.toFunctor.map ti).1.app (op ⦋q⦌) (xi i) =
              (X.toFunctor.map tj).1.app (op ⦋q⦌) (xi j) := by
          intro S i j hij ti tj heq
          have hjpos : 0 < j.1 := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hij)
          let i' : Fin (e + 2) := ⟨i.1, by have := j.2; have := Fin.lt_def.mp hij; omega⟩
          let j' : Fin (e + 2) := ⟨j.1 - 1, by have := j.2; omega⟩
          have hi' : i'.castSucc = i := Fin.ext rfl
          have hj' : j'.succ = j := Fin.ext (by change j.1 - 1 + 1 = j.1; omega)
          have hij' : i' ≤ j' := Fin.le_def.mpr (by
            change i.1 ≤ j.1 - 1; have := Fin.lt_def.mp hij; omega)
          rw [← hi', ← hj'] at heq ⊢
          obtain ⟨u, hti, htj⟩ := sphereFace_factor n e i' j' hij' ti tj heq
          rw [hti, htj, X.toFunctor.map_comp, X.toFunctor.map_comp]
          exact congrArg ((X.toFunctor.map u).1.app (op ⦋q⦌)) (hxi_compat i' j' hij').symm
        intro S i j ti tj heq
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hlt_case S i j hij ti tj heq
        · have hteq : ti = tj := Subtype.ext (funext fun y => by
            obtain ⟨x, rfl⟩ := sphereFace_surjective n (e + 1) i y
            exact congrFun (congrArg Subtype.val heq) x)
          rw [hteq]
        · exact (hlt_case S j i hji tj ti heq.symm).symm
      let K : ∀ S : GammaOp, Set (P ⟶ S) :=
        fun S => Set.ofPred fun t => ∃ (i : Fin (e + 3)) (ti : Pd ⟶ S), di i ≫ ti = t
      have hKmap : ∀ {S T : GammaOp} (u : S ⟶ T) (t : P ⟶ S), t ∈ K S → t ≫ u ∈ K T := by
        intro S T u _ ⟨i, ti, hti⟩
        rw [← hti]; exact ⟨i, ti ≫ u, (Category.assoc (di i) ti u).symm⟩
      let Φ (S : GammaOp) (t : P ⟶ S) (ht : t ∈ K S) : (X.toFunctor.obj S).carrier _⦋q⦌ :=
        (X.toFunctor.map ht.choose_spec.choose).1.app (op ⦋q⦌) (xi ht.choose)
      have hΦ_eq : ∀ (S : GammaOp) (t : P ⟶ S) (ht : t ∈ K S)
          (i : Fin (e + 3)) (ti : Pd ⟶ S), di i ≫ ti = t →
          Φ S t ht = (X.toFunctor.map ti).1.app (op ⦋q⦌) (xi i) :=
        fun S _ ht i ti hti =>
          hagree S ht.choose i ht.choose_spec.choose ti (ht.choose_spec.choose_spec.trans hti.symm)
      obtain ⟨z, hz0, hzK⟩ := testBox_lift X hX q P K hKmap Φ
        (fun {S T} u t ht => by
          have h1 := hΦ_eq T (t ≫ u) (hKmap u t ht) ht.choose (ht.choose_spec.choose ≫ u)
            (by rw [← Category.assoc, ht.choose_spec.choose_spec])
          rw [h1, X.toFunctor.map_comp]; rfl)
        z₀
        (fun S t ht => by
          let i := ht.choose
          let ti := ht.choose_spec.choose
          have hti : di i ≫ ti = t := ht.choose_spec.choose_spec
          have hnat := (ConcreteCategory.congr_hom
            ((X.toFunctor.map ti).1.naturality (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op)
            (xi i)).symm
          change (X.toFunctor.obj S).carrier.map _ (Φ S t ht) =
            (X.toFunctor.map ti).1.app (op ⦋0⦌) ((X.toFunctor.obj Pd).carrier.map _ (xi i)) at hnat
          rw [hnat, hxi_bot i, ← hti, X.toFunctor.map_comp]; rfl)
      refine ⟨{ l := SSet.yonedaEquiv (X := B.obj (op ⦋q⦌)) (n := ⦋e + 2⦌) |>.symm z,
                fac_left := ?_, fac_right := ?_ }⟩
      · refine SSet.boundary.hom_ext fun i => ?_
        apply SSet.yonedaEquiv.injective
        have hmem : di i ∈ K Pd := ⟨i, 𝟙 Pd, Category.comp_id _⟩
        have hzi := (hzK Pd (di i) hmem).trans (hΦ_eq Pd (di i) hmem i (𝟙 Pd) (Category.comp_id _))
        rw [X.toFunctor.map_id] at hzi
        change (X.toFunctor.map (di i)).1.app (op ⦋q⦌) z = xi i at hzi
        let lz := SSet.yonedaEquiv (X := B.obj (op ⦋q⦌)) (n := ⦋e + 2⦌) |>.symm z
        have hlhs : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ i) ≫ lz) =
            (X.toFunctor.map (di i)).1.app (op ⦋q⦌) z := by
          rw [← SSet.yonedaEquiv_naturality]
          exact congrArg ((X.toFunctor.map (di i)).1.app (op ⦋q⦌))
            ((SSet.yonedaEquiv (X := B.obj (op ⦋q⦌)) (n := ⦋e + 2⦌)).apply_symm_apply z)
        have hbi : SSet.boundary.ι i = liftFace i :=
          (cancel_mono (SSet.boundary.{0} (e + 2)).ι).mp
            ((SSet.boundary.ι_ι (i := i)).trans (SSet.Subcomplex.lift_ι _ _).symm)
        have hcomp_l : SSet.boundary.ι i ≫ (SSet.boundary.{0} (e + 2)).ι ≫ lz =
            SSet.stdSimplex.map (SimplexCategory.δ i) ≫ lz := by
          rw [← Category.assoc, SSet.boundary.ι_ι]; rfl
        exact (congrArg SSet.yonedaEquiv hcomp_l).trans
          (hlhs.trans (hzi.trans (congrArg (fun g => SSet.yonedaEquiv (g ≫ top)) hbi.symm)))
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp]
        exact (congrArg (p.app _)
          ((SSet.yonedaEquiv (X := B.obj (op ⦋q⦌)) (n := ⦋e + 2⦌)).apply_symm_apply z)).trans hz0

lemma hasLiftingProperty_subcomplex_of_boundary {E D : SSet.{0}} (p : E ⟶ D)
    (hp : ∀ m : ℕ, HasLiftingProperty (SSet.boundary.{0} m).ι p)
    {V : SSet.{0}} (A : V.Subcomplex) :
    HasLiftingProperty A.ι p := by
  refine ⟨fun {top bot} sq => ⟨⟨?_⟩⟩⟩
  let sk : ℕ →o V.Subcomplex := SSet.skeletonOfMono A.ι
  have hsk0 : sk 0 = SSet.Subcomplex.range A.ι := SSet.skeletonOfMono_zero A.ι
  have hstep : ∀ (d : ℕ) (gd : (sk d : SSet.{0}) ⟶ E),
      gd ≫ p = (sk d).ι ≫ bot →
      ∃ gd1 : (sk (d + 1) : SSet.{0}) ⟶ E,
        SSet.Subcomplex.homOfLE (sk.monotone (Nat.le_succ d)) ≫ gd1 = gd ∧
        gd1 ≫ p = (sk (d + 1)).ι ≫ bot := by
    intro d gd hgd
    have hpo := SSet.relativeCellComplexOfMono.isPushout A.ι d
    let ι := SSet.relativeCellComplexOfMono.Cell A.ι d
    have hcell : ∀ c : ι, ∃ lc : (Δ[d] : SSet.{0}) ⟶ E,
        (SSet.boundary.{0} d).ι ≫ lc =
          Sigma.ι (fun _ : ι => (SSet.boundary.{0} d : SSet.{0})) c ≫
            SSet.relativeCellComplexOfMono.t A.ι d ≫ gd ∧
        lc ≫ p = Sigma.ι (fun _ : ι => (Δ[d] : SSet.{0})) c ≫
          SSet.relativeCellComplexOfMono.b A.ι d ≫ (sk (d + 1)).ι ≫ bot := by
      intro c
      have hcomm : ((Sigma.ι (fun _ : ι => (SSet.boundary.{0} d : SSet.{0})) c ≫
          SSet.relativeCellComplexOfMono.t A.ι d ≫ gd) ≫ p) =
          (SSet.boundary.{0} d).ι ≫
            Sigma.ι (fun _ : ι => (Δ[d] : SSet.{0})) c ≫
              SSet.relativeCellComplexOfMono.b A.ι d ≫ (sk (d + 1)).ι ≫ bot := by
        rw [Category.assoc, Category.assoc, hgd,
          ← Category.assoc (SSet.relativeCellComplexOfMono.t _ _)]
        have h1 : SSet.relativeCellComplexOfMono.t A.ι d ≫ (sk d).ι =
            (SSet.relativeCellComplexOfMono.t A.ι d ≫ SSet.relativeCellComplexOfMono.r A.ι d) ≫
              (sk (d + 1)).ι := rfl
        have hcl : Sigma.ι (fun _ : ι => (SSet.boundary.{0} d : SSet.{0})) c ≫
            SSet.relativeCellComplexOfMono.l A.ι d =
            (SSet.boundary.{0} d).ι ≫ Sigma.ι (fun _ : ι => (Δ[d] : SSet.{0})) c :=
          SSet.relativeCellComplexOfMono.Cell.ι_l c
        rw [h1, hpo.w]
        simp only [Category.assoc]
        rw [← Category.assoc (Sigma.ι _ c) (SSet.relativeCellComplexOfMono.l A.ι d), hcl]
        simp only [Category.assoc]
      have hsq : CommSq _ (SSet.boundary.{0} d).ι p _ := ⟨hcomm⟩
      have := hp d
      exact ⟨hsq.lift, hsq.fac_left, hsq.fac_right⟩
    let cellMap : SSet.relativeCellComplexOfMono.sigmaStdSimplex A.ι d ⟶ E :=
      Sigma.desc fun c => (hcell c).choose
    have hpush_comm : SSet.relativeCellComplexOfMono.t A.ι d ≫ gd =
        SSet.relativeCellComplexOfMono.l A.ι d ≫ cellMap := by
      refine Sigma.hom_ext _ _ fun c => ?_
      have hcl : Sigma.ι (fun _ : ι => (SSet.boundary.{0} d : SSet.{0})) c ≫
          SSet.relativeCellComplexOfMono.l A.ι d =
          (SSet.boundary.{0} d).ι ≫ Sigma.ι (fun _ : ι => (Δ[d] : SSet.{0})) c :=
        SSet.relativeCellComplexOfMono.Cell.ι_l c
      have hdesc : Sigma.ι (fun _ : ι => (Δ[d] : SSet.{0})) c ≫ cellMap = (hcell c).choose :=
        colimit.ι_desc _ (Discrete.mk c)
      rw [← Category.assoc (Sigma.ι _ c) (SSet.relativeCellComplexOfMono.l _ _),
        hcl, Category.assoc, hdesc]
      exact ((hcell c).choose_spec.1).symm
    refine ⟨hpo.desc gd cellMap hpush_comm, hpo.inl_desc _ _ _, ?_⟩
    refine hpo.hom_ext ?_ ?_
    · rw [← Category.assoc, hpo.inl_desc, hgd]; rfl
    · rw [← Category.assoc, hpo.inr_desc]
      refine Sigma.hom_ext _ _ fun c => ?_
      have hdesc : Sigma.ι (fun _ : ι => (Δ[d] : SSet.{0})) c ≫ cellMap = (hcell c).choose :=
        colimit.ι_desc _ (Discrete.mk c)
      rw [← Category.assoc, hdesc]
      exact (hcell c).choose_spec.2
  have h0_exists : ∃ g0 : (sk 0 : SSet.{0}) ⟶ E,
      SSet.Subcomplex.lift A.ι (by rw [hsk0]) ≫ g0 = top ∧ g0 ≫ p = (sk 0).ι ≫ bot := by
    let g0 : (sk 0 : SSet.{0}) ⟶ E :=
      { app := fun k => TypeCat.ofHom fun z =>
          top.app k ⟨z.1, by
            have hz : z.1 ∈ (SSet.Subcomplex.range A.ι).obj k := hsk0 ▸ z.2
            rcases hz with ⟨a, ha⟩; rw [← ha]; exact a.2⟩
        naturality := fun _ _ θ => ConcreteCategory.hom_ext _ _ fun z =>
          ConcreteCategory.congr_hom (top.naturality θ) ⟨z.1, _⟩ }
    refine ⟨g0, rfl, NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_)⟩
    exact ConcreteCategory.congr_hom (congrArg (fun t => t.app k) sq.w) ⟨z.1, _⟩
  let seq : ∀ d : ℕ, { gd : (sk d : SSet.{0}) ⟶ E // gd ≫ p = (sk d).ι ≫ bot } :=
    Nat.rec ⟨h0_exists.choose, h0_exists.choose_spec.2⟩
      (fun d prev => ⟨(hstep d prev.1 prev.2).choose, (hstep d prev.1 prev.2).choose_spec.2⟩)
  have hseq_step : ∀ d : ℕ,
      SSet.Subcomplex.homOfLE (sk.monotone (Nat.le_succ d)) ≫ (seq (d + 1)).1 = (seq d).1 :=
    fun d => (hstep d (seq d).1 (seq d).2).choose_spec.1
  have hseq_le : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂),
      SSet.Subcomplex.homOfLE (sk.monotone h) ≫ (seq d₂).1 = (seq d₁).1 := by
    intro d₁ d₂ h
    induction h with
    | refl => exact Category.id_comp _
    | @step d' h' ih =>
      have : SSet.Subcomplex.homOfLE (sk.monotone (Nat.le_succ_of_le h')) =
          SSet.Subcomplex.homOfLE (sk.monotone h') ≫
            SSet.Subcomplex.homOfLE (sk.monotone (Nat.le_succ d')) := rfl
      rw [this, Category.assoc, hseq_step, ih]
  have hcov : ∀ (k : SimplexCategoryᵒᵖ) (v : V.obj k), ∃ d : ℕ, v ∈ (sk d).obj k := by
    intro k v
    have : v ∈ (⨆ d, sk d).obj k := by rw [SSet.iSup_skeletonOfMono]; trivial
    rwa [Subfunctor.iSup_obj, Set.mem_iUnion] at this
  have hseq_agree : ∀ (k : SimplexCategoryᵒᵖ) (v : V.obj k) (d₁ d₂ : ℕ)
      (h1 : v ∈ (sk d₁).obj k) (h2 : v ∈ (sk d₂).obj k),
      (seq d₁).1.app k ⟨v, h1⟩ = (seq d₂).1.app k ⟨v, h2⟩ := by
    intro k v d₁ d₂ h1 h2
    have hM1 := ConcreteCategory.congr_hom
      (congrArg (fun t => t.app k) (hseq_le (le_max_left d₁ d₂))) ⟨v, h1⟩
    have hM2 := ConcreteCategory.congr_hom
      (congrArg (fun t => t.app k) (hseq_le (le_max_right d₁ d₂))) ⟨v, h2⟩
    exact hM1.symm.trans hM2
  refine
    { l :=
        { app := fun k => TypeCat.ofHom fun v =>
            (seq (hcov k v).choose).1.app k ⟨v, (hcov k v).choose_spec⟩
          naturality := fun {k l} θ => ConcreteCategory.hom_ext _ _ fun v => by
            let d := (hcov k v).choose
            have hd : v ∈ (sk d).obj k := (hcov k v).choose_spec
            refine (hseq_agree l (V.map θ v) _ d _ ((sk d).map θ hd)).trans ?_
            exact ConcreteCategory.congr_hom ((seq d).1.naturality θ) ⟨v, hd⟩ }
      fac_left := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun a => by
        have ha0 : a.1 ∈ (sk 0).obj k := by rw [hsk0]; exact ⟨a, rfl⟩
        refine (hseq_agree k a.1 _ 0 _ ha0).trans ?_
        exact ConcreteCategory.congr_hom
          (congrArg (fun t : (A : SSet.{0}) ⟶ E => t.app k) h0_exists.choose_spec.1) a)
      fac_right := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun v => by
        let d := (hcov k v).choose
        exact ConcreteCategory.congr_hom (congrArg (fun t => t.app k) (seq d).2)
          ⟨v, (hcov k v).choose_spec⟩) }

lemma isTopHomotopyEquiv_evalHoriz_s0 (X : GammaSpace) (hX : IsBFFibrant X)
    {n : ℕ} (hn : 1 ≤ n) (q : ℕ) :
    IsTopHomotopyEquiv (SSet.toTop.map (bisimpS0 (evalHoriz X n) q)).hom := by
  let B := evalHoriz X n
  let s0 := bisimpS0 B q
  let v0 := bisimpV0 B q
  let Hq := B.obj (op ⦋q⦌)
  let A : (Hq ⊗ (Δ[1] : SSet.{0})).Subcomplex :=
    (⊤ : Hq.Subcomplex).prod (SSet.boundary.{0} 1)
  have hbd1_const : ∀ {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
      (s : (Δ[1] : SSet.{0}).obj k), s ∈ (SSet.boundary.{0} 1).obj k →
      (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map θ s)).toOrderHom 0 =
        (SSet.stdSimplex.objEquiv s).toOrderHom 0 := by
    intro k l θ s hs
    have hns := (stdSimplex_mem_boundary_iff s).mp hs
    rw [Function.Surjective] at hns; push Not at hns
    obtain ⟨j, hj⟩ := hns
    have hall : ∀ r, (SSet.stdSimplex.objEquiv s).toOrderHom r =
        (SSet.stdSimplex.objEquiv s).toOrderHom 0 := fun r => by
      have h1 : ((SSet.stdSimplex.objEquiv s).toOrderHom r).1 ≠ j.1 :=
        fun h => hj r (Fin.ext h)
      have h2 : ((SSet.stdSimplex.objEquiv s).toOrderHom 0).1 ≠ j.1 :=
        fun h => hj 0 (Fin.ext h)
      have hr : ((SSet.stdSimplex.objEquiv s).toOrderHom r).1 < 2 :=
        ((SSet.stdSimplex.objEquiv s).toOrderHom r).2
      have h0 : ((SSet.stdSimplex.objEquiv s).toOrderHom 0).1 < 2 :=
        ((SSet.stdSimplex.objEquiv s).toOrderHom 0).2
      have hj2 : j.1 < 2 := j.2
      exact Fin.ext (by omega)
    exact hall (θ.unop.toOrderHom 0)
  let topMap : (A : SSet.{0}) ⟶ Hq :=
    { app := fun k => TypeCat.ofHom fun z =>
        if (SSet.stdSimplex.objEquiv z.1.2).toOrderHom 0 = 0 then
          (v0 ≫ s0).app k z.1.1
        else z.1.1
      naturality := fun {k l} θ => ConcreteCategory.hom_ext _ _ fun z => by
        change (if (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map θ z.1.2)).toOrderHom 0 = 0
            then (v0 ≫ s0).app l (Hq.map θ z.1.1) else Hq.map θ z.1.1) =
          Hq.map θ (if (SSet.stdSimplex.objEquiv z.1.2).toOrderHom 0 = 0 then _ else _)
        rw [hbd1_const θ z.1.2 z.2.2]
        split_ifs with h0
        · exact ConcreteCategory.congr_hom ((v0 ≫ s0).naturality θ) z.1.1
        · rfl }
  let botMap : Hq ⊗ (Δ[1] : SSet.{0}) ⟶ B.obj (op ⦋0⦌) := fst Hq (Δ[1] : SSet.{0}) ≫ v0
  have hsq : CommSq topMap A.ι v0 botMap :=
    ⟨NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun z => by
      change v0.app k (if (SSet.stdSimplex.objEquiv z.1.2).toOrderHom 0 = 0 then
          (v0 ≫ s0).app k z.1.1 else z.1.1) = v0.app k z.1.1
      split_ifs with h0
      · change (v0 ≫ s0 ≫ v0).app k z.1.1 = v0.app k z.1.1
        rw [bisimpS0_v0 B q, Category.comp_id]
      · rfl)⟩
  have : HasLiftingProperty A.ι v0 :=
    hasLiftingProperty_subcomplex_of_boundary v0
      (fun m => hasLiftingProperty_boundary_v0 X hX hn q m) A
  let H : Hq ⊗ (Δ[1] : SSet.{0}) ⟶ Hq := hsq.lift
  have hι0_mem : ∀ (k : SimplexCategoryᵒᵖ) (x : Hq.obj k),
      SSet.ι₀.app k x ∈ A.obj k := fun k x =>
    ⟨trivial, (stdSimplex_mem_boundary_iff _).mpr fun hsurj => by
      obtain ⟨r, hr⟩ := hsurj 1
      have h0 : (SSet.stdSimplex.objEquiv ((SSet.ι₀.app k x).2)).toOrderHom r = 0 := by
        simp [SSet.ι₀]; rfl
      exact Fin.zero_ne_one (h0.symm.trans hr)⟩
  have hι1_mem : ∀ (k : SimplexCategoryᵒᵖ) (x : Hq.obj k),
      SSet.ι₁.app k x ∈ A.obj k := fun k x =>
    ⟨trivial, (stdSimplex_mem_boundary_iff _).mpr fun hsurj => by
      obtain ⟨r, hr⟩ := hsurj 0
      have h1 : (SSet.stdSimplex.objEquiv ((SSet.ι₁.app k x).2)).toOrderHom r = 1 := by
        simp [SSet.ι₁]; rfl
      exact Fin.zero_ne_one (hr.symm.trans h1)⟩
  have hH0 : SSet.ι₀ ≫ H = v0 ≫ s0 := by
    ext k x
    have hfac := ConcreteCategory.congr_hom (congrArg (fun t => t.app k) hsq.fac_left)
      ⟨SSet.ι₀.app k x, hι0_mem k x⟩
    refine hfac.trans ?_
    have h0 : (SSet.stdSimplex.objEquiv ((SSet.ι₀.app k x).2)).toOrderHom 0 = 0 := by
      simp [SSet.ι₀]; rfl
    change (if (SSet.stdSimplex.objEquiv ((SSet.ι₀.app k x).2)).toOrderHom 0 = 0 then
        (v0 ≫ s0).app k x else x) = (v0 ≫ s0).app k x
    exact if_pos h0
  have hH1 : SSet.ι₁ ≫ H = 𝟙 Hq := by
    ext k x
    have hfac := ConcreteCategory.congr_hom (congrArg (fun t => t.app k) hsq.fac_left)
      ⟨SSet.ι₁.app k x, hι1_mem k x⟩
    refine hfac.trans ?_
    have h1 : (SSet.stdSimplex.objEquiv ((SSet.ι₁.app k x).2)).toOrderHom 0 = 1 := by
      simp [SSet.ι₁]; rfl
    change (if (SSet.stdSimplex.objEquiv ((SSet.ι₁.app k x).2)).toOrderHom 0 = 0 then
        (v0 ≫ s0).app k x else x) = x
    exact if_neg (by rw [h1]; exact Fin.zero_ne_one.symm)
  have hR : ((SSet.toTop.map s0).hom.comp (SSet.toTop.map v0).hom).Homotopy (.id |Hq|) := by
    have h := simplicialHomotopyToTop H
    rw [hH0, hH1, SSet.toTop.map_comp, SSet.toTop.map_id] at h
    exact h
  have hL : (SSet.toTop.map v0).hom.comp (SSet.toTop.map s0).hom = .id _ := by
    ext x : 1
    change (SSet.toTop.map s0 ≫ SSet.toTop.map v0) x = x
    rw [← SSet.toTop.map_comp, bisimpS0_v0 B q, SSet.toTop.map_id]; rfl
  exact ⟨(SSet.toTop.map v0).hom, ⟨by rw [hL]; exact ContinuousMap.Homotopy.refl _⟩, ⟨hR⟩⟩

end GammaProof

end Mo325692Proof

theorem OMA.solution : type_of% @OMA.S_mo_325692.main := by
  intro X hX
  refine Mo325692Proof.isStableEquivalence_of_levelwise_bijective
    (OMA.S_mo_325692.verticesInclusion X) fun n hn m => ?_
  let B := Mo325692Proof.evalHoriz X n
  obtain ⟨hbp, heq⟩ := Mo325692Proof.pointedPiMap_eq_topPiMap m
    (OMA.S_mo_325692.evalSphereMap (OMA.S_mo_325692.verticesInclusion X) n)
  rw [heq]
  let eB0 : (OMA.S_mo_325692.evalSphere (OMA.S_mo_325692.verticesGammaSpace X) n).carrier ≅
      B.obj (op ⦋0⦌) :=
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  let eD : Mo325692Proof.bisimpDiag B ≅ (OMA.S_mo_325692.evalSphere X n).carrier :=
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun {k l} θ => ConcreteCategory.hom_ext _ _ fun x => by
        have hnat := congrArg (fun f : (X.toFunctor.obj
              ((OMA.S_mo_325692.sphereFunctor n).obj k)).carrier.obj k ⟶
              (X.toFunctor.obj ((OMA.S_mo_325692.sphereFunctor n).obj l)).carrier.obj l =>
            (ConcreteCategory.hom f) x)
          ((X.toFunctor.map ((OMA.S_mo_325692.sphereFunctor n).map θ)).1.naturality θ)
        exact hnat.symm)
  let f := OMA.S_mo_325692.evalSphereMap (OMA.S_mo_325692.verticesInclusion X) n
  have hf_eq : f.1 = eB0.hom ≫ Mo325692Proof.bisimpDiagIncl B ≫ eD.hom :=
    NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  let e0 := TopCat.homeoOfIso (SSet.toTop.mapIso eB0)
  let e1 := TopCat.homeoOfIso (SSet.toTop.mapIso eD)
  let x₁ : |B.obj (op ⦋0⦌)| := e0
    (OMA.S_mo_325692.evalSphere (OMA.S_mo_325692.verticesGammaSpace X) n).realizedBasepoint
  let y₁ : |Mo325692Proof.bisimpDiag B| :=
    SSet.toTop.map (Mo325692Proof.bisimpDiagIncl B) x₁
  have hy1 : e1 y₁ = (OMA.S_mo_325692.evalSphere X n).realizedBasepoint := by
    refine Eq.trans ?_ hbp
    change (SSet.toTop.map eB0.hom ≫ SSet.toTop.map (Mo325692Proof.bisimpDiagIncl B) ≫
      SSet.toTop.map eD.hom) _ = SSet.toTop.map f.1 _
    rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, ← hf_eq]
  have hbij₁ := Mo325692Proof.bisimplicial_diagIncl_topPiMap_bijective B
    (fun q => Mo325692Proof.isTopHomotopyEquiv_evalHoriz_s0 X hX hn q) m x₁
  have hcomp_pi : Mo325692Proof.topPiMap m (SSet.toTop.map f.1).hom hbp =
      (Mo325692Proof.topPiMap m ⟨e1, e1.continuous⟩ hy1).comp
        ((Mo325692Proof.topPiMap m (SSet.toTop.map (Mo325692Proof.bisimpDiagIncl B)).hom
          (rfl : SSet.toTop.map (Mo325692Proof.bisimpDiagIncl B) x₁ = y₁)).comp
          (Mo325692Proof.topPiMap m ⟨e0, e0.continuous⟩ (rfl : e0 _ = x₁))) := by
    funext α; refine Quotient.inductionOn' α fun γ => ?_
    apply congrArg Quotient.mk''
    apply Subtype.ext; ext u : 1
    change SSet.toTop.map f.1 (γ u) =
      (SSet.toTop.map eB0.hom ≫ SSet.toTop.map (Mo325692Proof.bisimpDiagIncl B) ≫
        SSet.toTop.map eD.hom) (γ u)
    rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, ← hf_eq]
  rw [hcomp_pi]
  exact ((Mo325692Proof.topPiMap_bijective_of_isTopHomotopyEquiv m hy1
      (Mo325692Proof.IsTopHomotopyEquiv.of_homeomorph e1)).comp hbij₁).comp
    (Mo325692Proof.topPiMap_bijective_of_isTopHomotopyEquiv m rfl
      (Mo325692Proof.IsTopHomotopyEquiv.of_homeomorph e0))
