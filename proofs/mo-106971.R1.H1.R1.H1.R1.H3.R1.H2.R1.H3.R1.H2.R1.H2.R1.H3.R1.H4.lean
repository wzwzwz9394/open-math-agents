import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Tactic

-- Credit: @bigdegenenergy

open CategoryTheory Opposite

noncomputable section

namespace OMA.AcyclicRectangles

variable {J : Type} [SmallCategory J]

private structure Shapes (J : Type) where
  index : ℕ → Type
  obj : ∀ n, index n → J

private abbrev Presheaf (J : Type) [SmallCategory J] := Jᵒᵖ ⥤ Type

private abbrev Points (B : Shapes J) (X : Presheaf J) (n : ℕ) :=
  Σ i : B.index n, X.obj (op (B.obj n i))

private abbrev Chains (B : Shapes J) (X : Presheaf J) (n : ℕ) :=
  Points B X n →₀ ℤ

private def gen {B : Shapes J} {X : Presheaf J} {n : ℕ} (a : Points B X n) :
    Chains B X n := Finsupp.single a 1

private theorem chains_ext {B : Shapes J} {X : Presheaf J} {n : ℕ}
    {M : Type} [AddCommGroup M] [Module ℤ M] {f g : Chains B X n →ₗ[ℤ] M}
    (h : ∀ a, f (gen a) = g (gen a)) : f = g := by
  apply Finsupp.lhom_ext
  intro a b
  have e : Finsupp.single a b = b • (gen a : Chains B X n) := by
    simp [gen, Finsupp.smul_single]
  rw [e, f.map_smul, g.map_smul, h]

private def chainMap (B : Shapes J) (n : ℕ) {X Y : Presheaf J} (f : X ⟶ Y) :
    Chains B X n →ₗ[ℤ] Chains B Y n :=
  Finsupp.lmapDomain ℤ ℤ fun a => ⟨a.1, f.app _ a.2⟩

@[simp] private theorem chainMap_gen (B : Shapes J) (n : ℕ) {X Y : Presheaf J}
    (f : X ⟶ Y) (a : Points B X n) :
    chainMap B n f (gen a) = gen ⟨a.1, f.app _ a.2⟩ := by
  simp [chainMap, gen]

private structure Op (B : Shapes J) (n : ℕ) (D : Shapes J) (m : ℕ) where
  app : ∀ X : Presheaf J, Chains B X n →ₗ[ℤ] Chains D X m
  natural : ∀ {X Y : Presheaf J} (f : X ⟶ Y) (z : Chains B X n),
    app Y (chainMap B n f z) = chainMap D m f (app X z)

private def universal (B : Shapes J) (n : ℕ) (i : B.index n) :
    Chains B (yoneda.obj (B.obj n i)) n :=
  gen ⟨i, 𝟙 _⟩

private def pointMap {a : J} {X : Presheaf J} (x : X.obj (op a)) :
    yoneda.obj a ⟶ X := yonedaEquiv.symm x

private theorem pointMap_id {a : J} {X : Presheaf J} (x : X.obj (op a)) :
    (pointMap x).app (op a) (𝟙 a) = x :=
  yonedaEquiv.apply_symm_apply x

private theorem pointMap_comp {a : J} {X Y : Presheaf J} (x : X.obj (op a))
    (f : X ⟶ Y) : pointMap (f.app _ x) = pointMap x ≫ f := by
  apply yonedaEquiv.injective
  change (pointMap (f.app _ x)).app _ (𝟙 a) = f.app _ ((pointMap x).app _ (𝟙 a))
  rw [pointMap_id, pointMap_id]

private theorem chainMap_comp {B : Shapes J} {n : ℕ} {X Y Z : Presheaf J}
    (f : X ⟶ Y) (g : Y ⟶ Z) (z : Chains B X n) :
    chainMap B n (f ≫ g) z = chainMap B n g (chainMap B n f z) := by
  apply LinearMap.congr_fun (g := (chainMap B n g).comp (chainMap B n f)) _ z
  apply chains_ext
  intro a
  simp only [chainMap_gen, LinearMap.comp_apply]
  rfl

private def fromModel {B D : Shapes J} {n m : ℕ}
    (w : ∀ i : B.index n, Chains D (yoneda.obj (B.obj n i)) m) : Op B n D m where
  app X := Finsupp.linearCombination ℤ fun a => chainMap D m (pointMap a.2) (w a.1)
  natural f z := by
    apply LinearMap.congr_fun (f := (Finsupp.linearCombination ℤ _).comp (chainMap B n f))
      (g := (chainMap D m f).comp (Finsupp.linearCombination ℤ _)) _ z
    apply chains_ext
    rintro ⟨i, x⟩
    simp only [LinearMap.comp_apply, chainMap_gen]
    simp only [gen, Finsupp.linearCombination_single, one_smul]
    rw [pointMap_comp, chainMap_comp]

private theorem fromModel_gen {B D : Shapes J} {n m : ℕ}
    (w : ∀ i : B.index n, Chains D (yoneda.obj (B.obj n i)) m)
    {X : Presheaf J} (i : B.index n) (x : X.obj (op (B.obj n i))) :
    (fromModel w).app X (gen ⟨i,x⟩) = chainMap D m (pointMap x) (w i) := by
  simp [fromModel, gen]

@[simp] private theorem pointMap_app {a b : J} {X : Presheaf J}
    (x : X.obj (op a)) (f : b ⟶ a) :
    (pointMap x).app (op b) f = X.map f.op x :=
  yonedaEquiv_symm_app_apply x (op b) f

private theorem on_generator {B D : Shapes J} {n m : ℕ} (f : Op B n D m)
    {X : Presheaf J} (a : Points B X n) :
    f.app X (gen a) =
      chainMap D m (pointMap a.2) (f.app _ (universal B n a.1)) := by
  obtain ⟨i, x⟩ := a
  simpa only [universal, chainMap_gen, pointMap_id] using
    f.natural (pointMap x) (universal B n i)

private theorem liftModel {B D E : Shapes J} {n m k : ℕ}
    (d : Op D m E k) (z : Op B n E k)
    (h : ∀ i : B.index n, ∃ w, d.app _ w = z.app _ (universal B n i)) :
    ∃ f : Op B n D m, ∀ X u, d.app X (f.app X u) = z.app X u := by
  choose w hw using h
  refine ⟨fromModel w, fun X u => ?_⟩
  apply LinearMap.congr_fun (f := (d.app X).comp ((fromModel w).app X)) (g := z.app X) _ u
  apply chains_ext
  rintro ⟨i, x⟩
  simp only [LinearMap.comp_apply, fromModel, gen, Finsupp.linearCombination_single, one_smul]
  rw [d.natural, hw]
  exact (on_generator z ⟨i, x⟩).symm

private def aug (B : Shapes J) (X : Presheaf J) : Chains B X 0 →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun _ => 1

@[simp] private theorem aug_gen {B : Shapes J} {X : Presheaf J} (a : Points B X 0) :
    aug B X (gen a) = 1 := by simp [gen, aug]

private structure Complex (B : Shapes J) where
  d : ∀ n, Op B (n + 1) B n
  sq : ∀ n X u, (d n).app X ((d (n + 1)).app X u) = 0
  aug_d : ∀ X u, aug B X ((d 0).app X u) = 0

private def ExactOnModel {B : Shapes J} (C : Complex B) (a : J) : Prop :=
  let X := yoneda.obj a
  (∀ z, aug B X z = 0 → ∃ w, (C.d 0).app X w = z) ∧
    ∀ n z, (C.d n).app X z = 0 → ∃ w, (C.d (n + 1)).app X w = z


private def opComp {B D E : Shapes J} {n m k : ℕ}
    (g : Op D m E k) (f : Op B n D m) : Op B n E k where
  app X := (g.app X).comp (f.app X)
  natural φ z := by simp only [LinearMap.comp_apply, f.natural, g.natural]

private def opSub {B D : Shapes J} {n m : ℕ} (f g : Op B n D m) : Op B n D m where
  app X := f.app X - g.app X
  natural φ z := by simp only [LinearMap.sub_apply, f.natural, g.natural, map_sub]

private def opZero (B D : Shapes J) (n m : ℕ) : Op B n D m where
  app _ := 0
  natural φ z := by simp

private def opId (B : Shapes J) (n : ℕ) : Op B n B n where
  app _ := LinearMap.id
  natural _ _ := rfl

private structure ChainHom {B D : Shapes J} (C : Complex B) (E : Complex D) where
  f : ∀ n, Op B n D n
  comm : ∀ n X z, (E.d n).app X ((f (n + 1)).app X z) = (f n).app X ((C.d n).app X z)

private structure MapPrefix {B D : Shapes J} (C : Complex B) (E : Complex D) (n : ℕ) where
  f : ∀ k, k ≤ n → Op B k D k
  aug_eq : ∀ X z, aug D X ((f 0 (Nat.zero_le n)).app X z) = aug B X z
  comm : ∀ k (hk : k + 1 ≤ n) X z,
    (E.d k).app X ((f (k + 1) hk).app X z) =
      (f k (by omega)).app X ((C.d k).app X z)

private theorem appendMap {B D : Shapes J} {C : Complex B} {E : Complex D} {n : ℕ}
    (p : MapPrefix C E n) (ex : ∀ i : B.index (n + 1), ExactOnModel E (B.obj _ i)) :
    ∃ f : Op B (n + 1) D (n + 1), ∀ X z,
      (E.d n).app X (f.app X z) = (p.f n le_rfl).app X ((C.d n).app X z) := by
  apply liftModel (E.d n) (opComp (p.f n le_rfl) (C.d n))
  intro i
  have h := ex i
  change ∃ w, (E.d n).app _ w = (p.f n le_rfl).app _ ((C.d n).app _ (universal B _ i))
  cases n with
  | zero =>
    apply h.1
    rw [p.aug_eq, C.aug_d]
  | succ k =>
    apply h.2 k
    rw [p.comm k le_rfl, C.sq, map_zero]

private def extendMap {B D : Shapes J} {C : Complex B} {E : Complex D} {n : ℕ}
    (p : MapPrefix C E n) (ex : ∀ i : B.index (n + 1), ExactOnModel E (B.obj _ i)) :
    MapPrefix C E (n + 1) where
  f k hk := if h : k ≤ n then p.f k h else
    have he : k = n + 1 := by omega
    he ▸ (appendMap p ex).choose
  aug_eq X z := by simpa only [dif_pos (Nat.zero_le n)] using p.aug_eq X z
  comm k hk X z := by
    have hkn : k ≤ n := by omega
    by_cases h : k + 1 ≤ n
    · simpa only [dif_pos h, dif_pos hkn] using p.comm k h X z
    have he : k = n := by omega
    subst k
    simpa only [dif_neg (Nat.not_succ_le_self n), dif_pos (Nat.le_refl n)] using
      (appendMap p ex).choose_spec X z

private def mapPrefix {B D : Shapes J} (C : Complex B) (E : Complex D)
    (f₀ : Op B 0 D 0) (aug₀ : ∀ X z, aug D X (f₀.app X z) = aug B X z)
    (ex : ∀ n (i : B.index (n + 1)), ExactOnModel E (B.obj _ i)) :
    (n : ℕ) → MapPrefix C E n
  | 0 =>
    { f := fun k hk =>
        have he : k = 0 := by omega
        he ▸ f₀
      aug_eq := aug₀
      comm := fun _ hk => False.elim (by omega) }
  | n + 1 => extendMap (mapPrefix C E f₀ aug₀ ex n) (ex n)

private def buildMap {B D : Shapes J} (C : Complex B) (E : Complex D)
    (f₀ : Op B 0 D 0) (aug₀ : ∀ X z, aug D X (f₀.app X z) = aug B X z)
    (ex : ∀ n (i : B.index (n + 1)), ExactOnModel E (B.obj _ i)) : ChainHom C E where
  f n := (mapPrefix C E f₀ aug₀ ex n).f n le_rfl
  comm n X z := by
    have h := (mapPrefix C E f₀ aug₀ ex (n + 1)).comm n le_rfl X z
    have eq : (mapPrefix C E f₀ aug₀ ex (n + 1)).f n (by omega) =
        (mapPrefix C E f₀ aug₀ ex n).f n le_rfl := by
      simp only [mapPrefix, extendMap, dif_pos (Nat.le_refl n)]
    rw [eq] at h
    exact h

private def composeHom {B D E : Shapes J} {C : Complex B} {D₁ : Complex D} {E₁ : Complex E}
    (g : ChainHom D₁ E₁) (f : ChainHom C D₁) : ChainHom C E₁ where
  f n := opComp (g.f n) (f.f n)
  comm n X z := by simp only [opComp, LinearMap.comp_apply, g.comm, f.comm]

private def idHom {B : Shapes J} (C : Complex B) : ChainHom C C where
  f n := opId B n
  comm _ _ _ := rfl

private structure HomotopyPrefix {B D : Shapes J} {C : Complex B} {E : Complex D}
    (f g : ChainHom C E) (n : ℕ) where
  h : ∀ k, k ≤ n → Op B k D (k + 1)
  zero_eq : ∀ X z, (E.d 0).app X ((h 0 (Nat.zero_le n)).app X z) =
    (f.f 0).app X z - (g.f 0).app X z
  eq : ∀ k (hk : k + 1 ≤ n) X z,
    (E.d (k + 1)).app X ((h (k + 1) hk).app X z) =
      (f.f (k + 1)).app X z - (g.f (k + 1)).app X z -
        (h k (by omega)).app X ((C.d k).app X z)

private theorem appendHomotopy {B D : Shapes J} {C : Complex B} {E : Complex D}
    {f g : ChainHom C E} {n : ℕ} (p : HomotopyPrefix f g n)
    (ex : ∀ i : B.index (n + 1), ExactOnModel E (B.obj _ i)) :
    ∃ h : Op B (n + 1) D (n + 2), ∀ X z,
      (E.d (n + 1)).app X (h.app X z) =
        (f.f (n + 1)).app X z - (g.f (n + 1)).app X z -
          (p.h n le_rfl).app X ((C.d n).app X z) := by
  apply liftModel (E.d (n + 1)) (opSub (opSub (f.f (n + 1)) (g.f (n + 1)))
    (opComp (p.h n le_rfl) (C.d n)))
  intro i
  apply (ex i).2 n
  simp only [opSub, opComp, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, f.comm, g.comm]
  cases n with
  | zero => rw [p.zero_eq, sub_self]
  | succ k => rw [p.eq k le_rfl, C.sq, map_zero, sub_zero, sub_self]

private def extendHomotopy {B D : Shapes J} {C : Complex B} {E : Complex D}
    {f g : ChainHom C E} {n : ℕ} (p : HomotopyPrefix f g n)
    (ex : ∀ i : B.index (n + 1), ExactOnModel E (B.obj _ i)) :
    HomotopyPrefix f g (n + 1) where
  h k hk := if h : k ≤ n then p.h k h else
    have he : k = n + 1 := by omega
    he ▸ (appendHomotopy p ex).choose
  zero_eq X z := by simpa only [dif_pos (Nat.zero_le n)] using p.zero_eq X z
  eq k hk X z := by
    have hkn : k ≤ n := by omega
    by_cases h : k + 1 ≤ n
    · simpa only [dif_pos h, dif_pos hkn] using p.eq k h X z
    have he : k = n := by omega
    subst k
    simpa only [dif_neg (Nat.not_succ_le_self n), dif_pos (Nat.le_refl n)] using
      (appendHomotopy p ex).choose_spec X z

private def homotopyPrefix {B D : Shapes J} {C : Complex B} {E : Complex D}
    (f g : ChainHom C E) (eq₀ : ∀ X z, (f.f 0).app X z = (g.f 0).app X z)
    (ex : ∀ n (i : B.index (n + 1)), ExactOnModel E (B.obj _ i)) :
    (n : ℕ) → HomotopyPrefix f g n
  | 0 =>
    { h := fun k _ => opZero B D k (k + 1)
      zero_eq := fun X z => by simp [opZero, eq₀ X z]
      eq := fun _ hk => False.elim (by omega) }
  | n + 1 => extendHomotopy (homotopyPrefix f g eq₀ ex n) (ex n)

private theorem homotopy_on_cycles {B D : Shapes J} {C : Complex B} {E : Complex D}
    (f g : ChainHom C E) (eq₀ : ∀ X z, (f.f 0).app X z = (g.f 0).app X z)
    (ex : ∀ n (i : B.index (n + 1)), ExactOnModel E (B.obj _ i))
    (n : ℕ) (X : Presheaf J) (z : Chains B X (n + 1)) (hz : (C.d n).app X z = 0) :
    ∃ w, (E.d (n + 1)).app X w = (f.f (n + 1)).app X z - (g.f (n + 1)).app X z := by
  let p := homotopyPrefix f g eq₀ ex (n + 1)
  refine ⟨(p.h (n + 1) le_rfl).app X z, ?_⟩
  simpa only [hz, map_zero, sub_zero] using p.eq n le_rfl X z


private def cycleSpace {B : Shapes J} (C : Complex B) (X : Presheaf J) (n : ℕ) :=
  LinearMap.ker ((C.d n).app X)

private def boundarySpace {B : Shapes J} (C : Complex B) (X : Presheaf J) (n : ℕ) :
    Submodule ℤ (cycleSpace C X n) :=
  (LinearMap.range ((C.d (n + 1)).app X)).comap (cycleSpace C X n).subtype

private abbrev Homology {B : Shapes J} (C : Complex B) (X : Presheaf J) (n : ℕ) :=
  ↥(cycleSpace C X n) ⧸ boundarySpace C X n

private def cycleMap {B D : Shapes J} {C : Complex B} {E : Complex D}
    (f : ChainHom C E) (X : Presheaf J) (n : ℕ) :
    cycleSpace C X n →ₗ[ℤ] cycleSpace E X n :=
  ((f.f (n + 1)).app X |>.comp (cycleSpace C X n).subtype).codRestrict
    (cycleSpace E X n) fun z => by
      change (E.d n).app X ((f.f (n + 1)).app X z.val) = 0
      rw [f.comm, show (C.d n).app X z.val = 0 from z.property, map_zero]

private def homMap {B D : Shapes J} {C : Complex B} {E : Complex D}
    (f : ChainHom C E) (X : Presheaf J) (n : ℕ) :
    Homology C X n →ₗ[ℤ] Homology E X n :=
  (boundarySpace C X n).mapQ (boundarySpace E X n) (cycleMap f X n) (by
    intro z hz
    change ∃ w, (C.d (n + 1)).app X w = z.val at hz
    obtain ⟨w, hw⟩ := hz
    change ∃ v, (E.d (n + 1)).app X v = (f.f (n + 1)).app X z.val
    refine ⟨(f.f (n + 2)).app X w, ?_⟩
    rw [f.comm, hw])

private theorem comparisonIso {B D : Shapes J} (C : Complex B) (E : Complex D)
    (f₀ : Op B 0 D 0) (g₀ : Op D 0 B 0)
    (augF : ∀ X z, aug D X (f₀.app X z) = aug B X z)
    (augG : ∀ X z, aug B X (g₀.app X z) = aug D X z)
    (gf₀ : ∀ X z, g₀.app X (f₀.app X z) = z)
    (fg₀ : ∀ X z, f₀.app X (g₀.app X z) = z)
    (exC : ∀ a, ExactOnModel C a) (exE : ∀ a, ExactOnModel E a)
    (X : Presheaf J) (n : ℕ) : Nonempty (Homology C X n ≃+ Homology E X n) := by
  let f := buildMap C E f₀ augF fun _ _ => exE _
  let g := buildMap E C g₀ augG fun _ _ => exC _
  refine ⟨{ toFun := homMap f X n
            invFun := homMap g X n
            map_add' := map_add (homMap f X n)
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (cycleMap g X n (cycleMap f X n z)) = Submodule.Quotient.mk z
    apply (Submodule.Quotient.eq _).mpr
    change ∃ w, (C.d (n + 1)).app X w =
      (g.f (n + 1)).app X ((f.f (n + 1)).app X z.val) - z.val
    exact homotopy_on_cycles (composeHom g f) (idHom C) gf₀
      (fun _ _ => exC _) n X z.val z.property
  · intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (cycleMap f X n (cycleMap g X n z)) = Submodule.Quotient.mk z
    apply (Submodule.Quotient.eq _).mpr
    change ∃ w, (E.d (n + 1)).app X w =
      (f.f (n + 1)).app X ((g.f (n + 1)).app X z.val) - z.val
    exact homotopy_on_cycles (composeHom f g) (idHom E) fg₀
      (fun _ _ => exE _) n X z.val z.property

end OMA.AcyclicRectangles
open CategoryTheory Opposite Simplicial
open scoped BigOperators

namespace OMA.AcyclicRectangles

private abbrev Rect := SimplexCategory × SimplexCategory × SimplexCategory

private abbrev rect (p q r : ℕ) : Rect := (⦋p⦌, ⦋q⦌, ⦋r⦌)

private abbrev DiagShapes : Shapes Rect :=
  ⟨fun _ => Unit, fun n _ => rect n n n⟩

private abbrev TotalShapes : Shapes Rect :=
  ⟨fun n => { a : ℕ × ℕ × ℕ // a.1 + a.2.1 + a.2.2 = n },
    fun _ a => rect a.val.1 a.val.2.1 a.val.2.2⟩

private abbrev tIndex {n : ℕ} (p q r : ℕ) (h : p + q + r = n) : TotalShapes.index n :=
  ⟨(p,q,r), h⟩

private abbrev diagFace {n : ℕ} (i : Fin (n + 2)) : rect n n n ⟶ rect (n+1) (n+1) (n+1) :=
  (SimplexCategory.δ i, SimplexCategory.δ i, SimplexCategory.δ i)

private def diagonalDiff (n : ℕ) : Op DiagShapes (n + 1) DiagShapes n :=
  fromModel fun _ => ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • gen ⟨(), diagFace i⟩

private theorem diagonalDiff_gen (X : Presheaf Rect) (n : ℕ)
    (x : X.obj (op (rect (n+1) (n+1) (n+1)))) :
    (diagonalDiff n).app X (gen ⟨(), x⟩) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • gen ⟨(), X.map (diagFace i).op x⟩ := by
  unfold diagonalDiff
  rw [fromModel_gen, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, chainMap_gen]
  change (-1 : ℤ)^i.val • gen (B := DiagShapes) (X := X) (n := n) ⟨(), (pointMap x).app _ (diagFace i)⟩ = _
  rw [pointMap_app]

private def firstFace {p q r : ℕ} (i : Fin (p + 2)) : rect p q r ⟶ rect (p+1) q r :=
  (SimplexCategory.δ i, 𝟙 _, 𝟙 _)

private def secondFace {p q r : ℕ} (i : Fin (q + 2)) : rect p q r ⟶ rect p (q+1) r :=
  (𝟙 _, SimplexCategory.δ i, 𝟙 _)

private def thirdFace {p q r : ℕ} (i : Fin (r + 2)) : rect p q r ⟶ rect p q (r+1) :=
  (𝟙 _, 𝟙 _, SimplexCategory.δ i)

private def firstTerm (X : Presheaf Rect) (n p q r : ℕ) (h : p + q + r = n + 1)
    (x : X.obj (op (rect p q r))) : Chains TotalShapes X n := by
  cases p with
  | zero => exact 0
  | succ p =>
    exact ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
      gen ⟨tIndex p q r (by omega), X.map (firstFace i).op x⟩

private def secondTerm (X : Presheaf Rect) (n p q r : ℕ) (h : p + q + r = n + 1)
    (x : X.obj (op (rect p q r))) : Chains TotalShapes X n := by
  cases q with
  | zero => exact 0
  | succ q =>
    exact ∑ i : Fin (q + 2), (-1 : ℤ) ^ (p + i.val) •
      gen ⟨tIndex p q r (by omega), X.map (secondFace i).op x⟩

private def thirdTerm (X : Presheaf Rect) (n p q r : ℕ) (h : p + q + r = n + 1)
    (x : X.obj (op (rect p q r))) : Chains TotalShapes X n := by
  cases r with
  | zero => exact 0
  | succ r =>
    exact ∑ i : Fin (r + 2), (-1 : ℤ) ^ (p + q + i.val) •
      gen ⟨tIndex p q r (by omega), X.map (thirdFace i).op x⟩

private def totalDiffOp (n : ℕ) : Op TotalShapes (n + 1) TotalShapes n :=
  fromModel fun ⟨⟨p,q,r⟩, h⟩ =>
    firstTerm _ n p q r h (𝟙 _) + secondTerm _ n p q r h (𝟙 _) +
      thirdTerm _ n p q r h (𝟙 _)

private theorem firstTerm_succ (X : Presheaf Rect) (n p q r : ℕ)
    (h : (p+1)+q+r = n+1) (x : X.obj (op (rect (p+1) q r))) :
    firstTerm X n (p+1) q r h x =
      ∑ i : Fin (p+2), (-1 : ℤ)^(i.val) •
        gen ⟨tIndex p q r (by omega), X.map (firstFace i).op x⟩ := rfl

private theorem secondTerm_succ (X : Presheaf Rect) (n p q r : ℕ)
    (h : p+(q+1)+r = n+1) (x : X.obj (op (rect p (q+1) r))) :
    secondTerm X n p (q+1) r h x =
      ∑ i : Fin (q+2), (-1 : ℤ)^(p + i.val) •
        gen ⟨tIndex p q r (by omega), X.map (secondFace i).op x⟩ := rfl

private theorem thirdTerm_succ (X : Presheaf Rect) (n p q r : ℕ)
    (h : p+q+(r+1) = n+1) (x : X.obj (op (rect p q (r+1)))) :
    thirdTerm X n p q (r+1) h x =
      ∑ i : Fin (r+2), (-1 : ℤ)^(p + q + i.val) •
        gen ⟨tIndex p q r (by omega), X.map (thirdFace i).op x⟩ := rfl


private theorem evalFace {a : Rect} {X : Presheaf Rect} (x : X.obj (op a))
    {n : ℕ} (i : TotalShapes.index n) (f : TotalShapes.obj n i ⟶ a) :
    chainMap TotalShapes n (pointMap x) (gen ⟨i, (yoneda.obj a).map f.op (𝟙 a)⟩) =
      gen ⟨i, X.map f.op x⟩ := by
  rw [chainMap_gen]
  change gen (B := TotalShapes) (X := X) (n := n) ⟨i, (pointMap x).app _ (f ≫ 𝟙 a)⟩ = _
  rw [Category.comp_id, pointMap_app]

private theorem totalDiffOp_gen (X : Presheaf Rect) (n p q r : ℕ) (h : p+q+r = n+1)
    (x : X.obj (op (rect p q r))) :
    (totalDiffOp n).app X (gen ⟨tIndex p q r h, x⟩) =
      firstTerm X n p q r h x + secondTerm X n p q r h x + thirdTerm X n p q r h x := by
  unfold totalDiffOp
  rw [fromModel_gen]
  change chainMap TotalShapes n (pointMap x)
      (firstTerm _ n p q r h (𝟙 _) + secondTerm _ n p q r h (𝟙 _) +
        thirdTerm _ n p q r h (𝟙 _)) = _
  have first : chainMap TotalShapes n (pointMap x) (firstTerm _ n p q r h (𝟙 _)) =
      firstTerm X n p q r h x := by
    cases p with
    | zero => exact map_zero _
    | succ p =>
      simp only [firstTerm_succ, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, evalFace x (tIndex p q r (by omega)) (firstFace i)]
  have second : chainMap TotalShapes n (pointMap x) (secondTerm _ n p q r h (𝟙 _)) =
      secondTerm X n p q r h x := by
    cases q with
    | zero => exact map_zero _
    | succ q =>
      simp only [secondTerm_succ, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, evalFace x (tIndex p q r (by omega)) (secondFace i)]
  have third : chainMap TotalShapes n (pointMap x) (thirdTerm _ n p q r h (𝟙 _)) =
      thirdTerm X n p q r h x := by
    cases r with
    | zero => exact map_zero _
    | succ r =>
      simp only [thirdTerm_succ, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, evalFace x (tIndex p q r (by omega)) (thirdFace i)]
  rw [map_add, map_add, first, second, third]

private def diagToTotal₀ : Op DiagShapes 0 TotalShapes 0 :=
  fromModel fun _ => gen ⟨tIndex 0 0 0 rfl, 𝟙 _⟩

private theorem totalZeroShape (i : TotalShapes.index 0) : TotalShapes.obj 0 i = rect 0 0 0 := by
  obtain ⟨⟨p,q,r⟩, h⟩ := i
  change p + q + r = 0 at h
  obtain rfl : p = 0 := by omega
  obtain rfl : q = 0 := by omega
  obtain rfl : r = 0 := by omega
  rfl

private def totalToDiag₀ : Op TotalShapes 0 DiagShapes 0 :=
  fromModel fun i => gen ⟨(), eqToHom (totalZeroShape i).symm⟩

private theorem diagToTotal₀_gen (X : Presheaf Rect) (x : X.obj (op (rect 0 0 0))) :
    diagToTotal₀.app X (gen ⟨(), x⟩) = gen ⟨tIndex 0 0 0 rfl, x⟩ := by
  unfold diagToTotal₀
  rw [fromModel_gen, chainMap_gen]
  exact congrArg (fun y => gen (X := X) ⟨tIndex 0 0 0 rfl, y⟩) (pointMap_id x)

private theorem totalToDiag₀_gen (X : Presheaf Rect) (x : X.obj (op (rect 0 0 0))) :
    totalToDiag₀.app X (gen ⟨tIndex 0 0 0 rfl, x⟩) = gen ⟨(), x⟩ := by
  unfold totalToDiag₀
  rw [fromModel_gen, chainMap_gen]
  exact congrArg (fun y => gen (B := DiagShapes) (X := X) (n := 0) ⟨(), y⟩) (pointMap_id x)

private theorem diag_aug₀ (X : Presheaf Rect) (z : Chains DiagShapes X 0) :
    aug TotalShapes X (diagToTotal₀.app X z) = aug DiagShapes X z := by
  apply LinearMap.congr_fun (f := (aug TotalShapes X).comp (diagToTotal₀.app X))
    (g := aug DiagShapes X) _ z
  apply chains_ext
  rintro ⟨⟨⟩, x⟩
  change aug TotalShapes X (diagToTotal₀.app X (gen ⟨(), x⟩)) = aug DiagShapes X (gen ⟨(), x⟩)
  rw [diagToTotal₀_gen, aug_gen, aug_gen]

private theorem total_aug₀ (X : Presheaf Rect) (z : Chains TotalShapes X 0) :
    aug DiagShapes X (totalToDiag₀.app X z) = aug TotalShapes X z := by
  apply LinearMap.congr_fun (f := (aug DiagShapes X).comp (totalToDiag₀.app X))
    (g := aug TotalShapes X) _ z
  apply chains_ext
  rintro ⟨⟨⟨p,q,r⟩, h⟩, x⟩
  change p + q + r = 0 at h
  obtain rfl : p = 0 := by omega
  obtain rfl : q = 0 := by omega
  obtain rfl : r = 0 := by omega
  change aug DiagShapes X (totalToDiag₀.app X (gen ⟨tIndex 0 0 0 rfl, x⟩)) =
    aug TotalShapes X (gen ⟨tIndex 0 0 0 rfl, x⟩)
  rw [totalToDiag₀_gen, aug_gen, aug_gen]

private theorem diag₀_inv (X : Presheaf Rect) (z : Chains DiagShapes X 0) :
    totalToDiag₀.app X (diagToTotal₀.app X z) = z := by
  apply LinearMap.congr_fun (f := (totalToDiag₀.app X).comp (diagToTotal₀.app X))
    (g := LinearMap.id) _ z
  apply chains_ext
  rintro ⟨⟨⟩, x⟩
  change totalToDiag₀.app X (diagToTotal₀.app X (gen ⟨(), x⟩)) = gen ⟨(), x⟩
  rw [diagToTotal₀_gen, totalToDiag₀_gen]

private theorem total₀_inv (X : Presheaf Rect) (z : Chains TotalShapes X 0) :
    diagToTotal₀.app X (totalToDiag₀.app X z) = z := by
  apply LinearMap.congr_fun (f := (diagToTotal₀.app X).comp (totalToDiag₀.app X))
    (g := LinearMap.id) _ z
  apply chains_ext
  rintro ⟨⟨⟨p,q,r⟩, h⟩, x⟩
  change p + q + r = 0 at h
  obtain rfl : p = 0 := by omega
  obtain rfl : q = 0 := by omega
  obtain rfl : r = 0 := by omega
  change diagToTotal₀.app X (totalToDiag₀.app X (gen ⟨tIndex 0 0 0 rfl, x⟩)) =
    gen ⟨tIndex 0 0 0 rfl, x⟩
  rw [totalToDiag₀_gen, diagToTotal₀_gen]

end OMA.AcyclicRectangles
namespace OMA.AcyclicRectangles
private abbrev ParentCube (p q r : ℕ) :=
  { a : Fin (p + 1) → Fin (q + 1) → Fin (r + 1) → ℤ //
    (∀ j k, a 0 j k = 0) ∧ (∀ i k, a i 0 k = 0) ∧ (∀ i j, a i j 0 = 0) }

private def parentBox {P Q R : Type} (a : P → Q → R → ℤ)
    (i₀ i₁ : P) (j₀ j₁ : Q) (k₀ k₁ : R) : ℤ :=
  a i₁ j₁ k₁ - a i₀ j₁ k₁ - a i₁ j₀ k₁ - a i₁ j₁ k₀ +
    a i₀ j₀ k₁ + a i₀ j₁ k₀ + a i₁ j₀ k₀ - a i₀ j₀ k₀

private def parentPull {p q r p' q' r' : ℕ} (a : ParentCube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1)) : ParentCube p' q' r' :=
  ⟨fun i j k => parentBox a.val (f 0) (f i) (g 0) (g j) (h 0) (h k),
    fun _ _ => by unfold parentBox; ring,
    fun _ _ => by unfold parentBox; ring,
    fun _ _ => by unfold parentBox; ring⟩

private theorem parentPull_id {p q r : ℕ} (a : ParentCube p q r) : parentPull a id id id = a := by
  apply Subtype.ext
  funext i j k
  simp [parentPull, parentBox, a.property.1, a.property.2.1, a.property.2.2]

private theorem parentBox_pull {p q r p' q' r' : ℕ} (a : ParentCube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1)) (i₀ i₁ : Fin (p' + 1)) (j₀ j₁ : Fin (q' + 1))
    (k₀ k₁ : Fin (r' + 1)) :
    parentBox (parentPull a f g h).val i₀ i₁ j₀ j₁ k₀ k₁ =
      parentBox a.val (f i₀) (f i₁) (g j₀) (g j₁) (h k₀) (h k₁) := by
  simp only [parentPull, parentBox]
  ring

private theorem parentPull_comp {p q r p' q' r' p'' q'' r'' : ℕ} (a : ParentCube p q r)
    (f : Fin (p' + 1) → Fin (p + 1)) (g : Fin (q' + 1) → Fin (q + 1))
    (h : Fin (r' + 1) → Fin (r + 1))
    (f' : Fin (p'' + 1) → Fin (p' + 1)) (g' : Fin (q'' + 1) → Fin (q' + 1))
    (h' : Fin (r'' + 1) → Fin (r' + 1)) :
    parentPull (parentPull a f g h) f' g' h' = parentPull a (f ∘ f') (g ∘ g') (h ∘ h') := by
  apply Subtype.ext
  funext i j k
  apply parentBox_pull

private def ParentDiagonal : SSet.{0} where
  obj n := ParentCube n.unop.len n.unop.len n.unop.len
  map f := TypeCat.ofHom fun a => parentPull a f.unop.toOrderHom f.unop.toOrderHom f.unop.toOrderHom
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro a
    apply parentPull_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    symm
    apply parentPull_comp

private def parentDiagDiff (n : ℕ) :
    (ParentDiagonal _⦋n + 1⦌ →₀ ℤ) →ₗ[ℤ] (ParentDiagonal _⦋n⦌ →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x =>
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • Finsupp.single (ParentDiagonal.δ i x) 1

private def parentDiagCycles (n : ℕ) := LinearMap.ker (parentDiagDiff n)

private def parentDiagBoundaries (n : ℕ) : Submodule ℤ (parentDiagCycles n) :=
  (LinearMap.range (parentDiagDiff (n + 1))).comap (parentDiagCycles n).subtype

private abbrev ParentDiagH (n : ℕ) := ↥(parentDiagCycles n) ⧸ parentDiagBoundaries n

/-- A cell of the three simplicial bar directions. The three degrees are
    independent. The array records the cumulative sum in all directions. -/
private abbrev ParentCell := Σ p : ℕ, Σ q : ℕ, Σ r : ℕ, ParentCube p q r

private def parentCellDegree (x : ParentCell) : ℕ := x.1 + x.2.1 + x.2.2.1

private def parentFirstFaces (x : ParentCell) : ParentCell →₀ ℤ := match x with
  | ⟨0, _, _, _⟩ => 0
  | ⟨p + 1, q, r, a⟩ =>
      ∑ i : Fin (p + 2), Finsupp.single ⟨p, q, r, parentPull a i.succAbove id id⟩ ((-1) ^ i.val)

private def parentSecondFaces (x : ParentCell) : ParentCell →₀ ℤ := match x with
  | ⟨_, 0, _, _⟩ => 0
  | ⟨p, q + 1, r, a⟩ =>
      ∑ i : Fin (q + 2), Finsupp.single ⟨p, q, r, parentPull a id i.succAbove id⟩ ((-1) ^ (p + i.val))

private def parentThirdFaces (x : ParentCell) : ParentCell →₀ ℤ := match x with
  | ⟨_, _, 0, _⟩ => 0
  | ⟨p, q, r + 1, a⟩ =>
      ∑ i : Fin (r + 2), Finsupp.single ⟨p, q, r, parentPull a id id i.succAbove⟩ ((-1) ^ (p + q + i.val))

private def parentTotalDiff : (ParentCell →₀ ℤ) →ₗ[ℤ] (ParentCell →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => parentFirstFaces x + parentSecondFaces x + parentThirdFaces x

private def parentTotalDeg (k : ℕ) : Submodule ℤ (ParentCell →₀ ℤ) :=
  Finsupp.supported ℤ ℤ { x | parentCellDegree x = k }


private def parentTotalCycles (k : ℕ) : Submodule ℤ (ParentCell →₀ ℤ) :=
  LinearMap.ker parentTotalDiff ⊓ parentTotalDeg k

private def parentTotalBoundaries (k : ℕ) : Submodule ℤ (parentTotalCycles k) :=
  ((parentTotalDeg (k + 1)).map parentTotalDiff).comap (parentTotalCycles k).subtype

private abbrev ParentTotalH (k : ℕ) := ↥(parentTotalCycles k) ⧸ parentTotalBoundaries k

private abbrev cubePresheaf : Presheaf Rect where
  obj a := ParentCube a.unop.1.len a.unop.2.1.len a.unop.2.2.len
  map f := TypeCat.ofHom fun a =>
    parentPull a f.unop.1.toOrderHom f.unop.2.1.toOrderHom f.unop.2.2.toOrderHom
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro x
    apply parentPull_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    symm
    apply parentPull_comp

private def diagBasisEquiv (n : ℕ) :
    Points DiagShapes cubePresheaf n ≃ ParentDiagonal _⦋n⦌ where
  toFun x := x.2
  invFun x := ⟨(), x⟩
  left_inv := by rintro ⟨⟨⟩, _⟩; rfl
  right_inv _ := rfl

private def diagChainsEquiv (n : ℕ) :
    Chains DiagShapes cubePresheaf n ≃ₗ[ℤ] (ParentDiagonal _⦋n⦌ →₀ ℤ) :=
  Finsupp.domLCongr (diagBasisEquiv n)

private theorem diagChainsComm (n : ℕ) (z : Chains DiagShapes cubePresheaf (n+1)) :
    parentDiagDiff n (diagChainsEquiv (n+1) z) =
      diagChainsEquiv n ((diagonalDiff n).app cubePresheaf z) := by
  apply LinearMap.congr_fun (f := (parentDiagDiff n).comp (diagChainsEquiv (n+1)).toLinearMap)
    (g := (diagChainsEquiv n).toLinearMap.comp ((diagonalDiff n).app cubePresheaf)) _ z
  apply chains_ext
  rintro ⟨⟨⟩, x⟩
  change parentDiagDiff n (diagChainsEquiv (n+1) (gen ⟨(), x⟩)) =
    diagChainsEquiv n ((diagonalDiff n).app cubePresheaf (gen ⟨(), x⟩))
  rw [diagonalDiff_gen]
  simp only [map_sum, map_smul,
    diagChainsEquiv, gen, Finsupp.domLCongr_single, parentDiagDiff,
    Finsupp.linearCombination_single, one_smul]
  rfl

private def totalBasisEquiv (n : ℕ) :
    Points TotalShapes cubePresheaf n ≃ { x : ParentCell // parentCellDegree x = n } where
  toFun := fun ⟨⟨⟨p,q,r⟩, h⟩, x⟩ => ⟨⟨p,q,r,x⟩, h⟩
  invFun := fun ⟨⟨p,q,r,x⟩, h⟩ => ⟨tIndex p q r h, x⟩
  left_inv := by rintro ⟨⟨⟨p,q,r⟩, h⟩, x⟩; rfl
  right_inv := by rintro ⟨⟨p,q,r,x⟩, h⟩; rfl

private def totalChainsEquiv (n : ℕ) :
    Chains TotalShapes cubePresheaf n ≃ₗ[ℤ] parentTotalDeg n :=
  (Finsupp.domLCongr (R := ℤ) (M := ℤ) (totalBasisEquiv n)).trans (Finsupp.supportedEquivFinsupp (R := ℤ) (M := ℤ) (fun x : ParentCell => parentCellDegree x = n)).symm

private def totalChainsIn (n : ℕ) : Chains TotalShapes cubePresheaf n →ₗ[ℤ] (ParentCell →₀ ℤ) :=
  (parentTotalDeg n).subtype.comp (totalChainsEquiv n).toLinearMap

private theorem totalChainsIn_gen (n p q r : ℕ) (h : p+q+r = n) (x : ParentCube p q r) :
    totalChainsIn n (gen ⟨tIndex p q r h, x⟩) = Finsupp.single ⟨p,q,r,x⟩ 1 := by
  change Subtype.val ((Finsupp.supportedEquivFinsupp (R := ℤ) (M := ℤ) (fun x : ParentCell => parentCellDegree x = n)).symm
    (Finsupp.domLCongr (R := ℤ) (M := ℤ) (totalBasisEquiv n) (Finsupp.single ⟨tIndex p q r h, x⟩ 1))) = _
  rw [Finsupp.domLCongr_single]
  exact Finsupp.supportedEquivFinsupp_symm_single (R := ℤ)
    (fun y : ParentCell => parentCellDegree y = n)
    (totalBasisEquiv n ⟨tIndex p q r h, x⟩) (1 : ℤ)

private theorem totalChainsComm (n : ℕ) (z : Chains TotalShapes cubePresheaf (n+1)) :
    parentTotalDiff (totalChainsIn (n+1) z) =
      totalChainsIn n ((totalDiffOp n).app cubePresheaf z) := by
  apply LinearMap.congr_fun (f := parentTotalDiff.comp (totalChainsIn (n+1)))
    (g := (totalChainsIn n).comp ((totalDiffOp n).app cubePresheaf)) _ z
  apply chains_ext
  rintro ⟨⟨⟨p,q,r⟩, h⟩, x⟩
  change p+q+r = n+1 at h
  change parentTotalDiff (totalChainsIn (n+1) (gen ⟨tIndex p q r h, x⟩)) =
    totalChainsIn n ((totalDiffOp n).app cubePresheaf (gen ⟨tIndex p q r h, x⟩))
  change ParentCube p q r at x
  rw [totalChainsIn_gen (n+1) p q r h x, totalDiffOp_gen cubePresheaf n p q r h x]
  simp only [parentTotalDiff, Finsupp.linearCombination_single, one_smul, map_add]
  have hp : parentFirstFaces ⟨p,q,r,x⟩ =
      totalChainsIn n (firstTerm cubePresheaf n p q r h x) := by
    cases p with
    | zero => exact (map_zero _).symm
    | succ p =>
      simp only [parentFirstFaces, firstTerm_succ, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, totalChainsIn_gen]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one] <;> rfl
  have hq : parentSecondFaces ⟨p,q,r,x⟩ =
      totalChainsIn n (secondTerm cubePresheaf n p q r h x) := by
    cases q with
    | zero => exact (map_zero _).symm
    | succ q =>
      simp only [parentSecondFaces, secondTerm_succ, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, totalChainsIn_gen]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one] <;> rfl
  have hr : parentThirdFaces ⟨p,q,r,x⟩ =
      totalChainsIn n (thirdTerm cubePresheaf n p q r h x) := by
    cases r with
    | zero => exact (map_zero _).symm
    | succ r =>
      simp only [parentThirdFaces, thirdTerm_succ, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, totalChainsIn_gen]
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one] <;> rfl
  rw [hp,hq,hr]


end OMA.AcyclicRectangles

open OMA.AcyclicRectangles

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := totalChainsComm
