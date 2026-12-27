import OMAStatements.S_mo_272441
import Mathlib

import Mathlib

namespace OMA.P272441

open OMA.S_mo_272441

lemma sgn (n : ℤ) : n.negOnePow = 1 ∨ n.negOnePow = -1 := Int.units_eq_one_or _

section Homs

variable {A : CDGA} {M N K : DGMod A}

lemma ext_app {n : ℤ} {f g : homs M N n}
    (H : ∀ (i j : ℤ) (h : i + n = j) (x : M.C i), homs.app f h x = homs.app g h x) : f = g :=
  Subtype.ext <| funext fun ⟨⟨i, j⟩, h⟩ => AddMonoidHom.ext (H i j h)

lemma app_lin {n : ℤ} (f : homs M N n) {a i j i' j' : ℤ} (h : i + n = j) (h' : i' + n = j')
    (ha : a + i = i') (r : A.C a) (x : M.C i) :
    homs.app f h' (M.smul ha r x) = (n * a).negOnePow • N.smul (by omega) r (homs.app f h x) :=
  f.2 h h' ha _ r x

lemma app_add {n : ℤ} (f g : homs M N n) {i j : ℤ} (h : i + n = j) (x : M.C i) :
    homs.app (f + g) h x = homs.app f h x + homs.app g h x := rfl

lemma app_neg {n : ℤ} (f : homs M N n) {i j : ℤ} (h : i + n = j) (x : M.C i) :
    homs.app (-f) h x = - homs.app f h x := rfl

lemma app_sgn {n : ℤ} (u : ℤˣ) (f : homs M N n) {i j : ℤ} (h : i + n = j) (x : M.C i) :
    homs.app (u • f) h x = u • homs.app f h x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [app_neg]

/-- a map of degree `n` from its components -/
def mk {n : ℤ} (F : ∀ i j : ℤ, i + n = j → M.C i →+ N.C j)
    (H : ∀ {a i j i' j' : ℤ} (h : i + n = j) (h' : i' + n = j') (ha : a + i = i')
      (hb : a + j = j') (r : A.C a) (x : M.C i),
      F i' j' h' (M.smul ha r x) = (n * a).negOnePow • N.smul hb r (F i j h x)) : homs M N n :=
  ⟨fun q => F q.1.1 q.1.2 q.2, @H⟩

variable (M) in
/-- the identity -/
def idH : homs M M 0 :=
  mk (fun i j h => (by omega : i = j) ▸ AddMonoidHom.id _) (by
    intro a i j i' j' h h' ha hb r x
    obtain rfl : i = j := by omega
    obtain rfl : i' = j' := by omega
    simp)

/-- the composition -/
def compH {m n p : ℤ} (h : m + n = p) (g : homs N K m) (f : homs M N n) : homs M K p :=
  mk (fun i l hl => (homs.app g (i := i + n) (j := l) (by omega)).comp (homs.app f rfl)) (by
    intro a i j i' j' h1 h' ha hb r x
    subst h
    simp only [AddMonoidHom.comp_apply]
    rw [app_lin f rfl rfl ha, map_zsmul_unit, app_lin g (by omega : i + n + m = j) (by omega)
      (by omega : a + (i + n) = i' + n), add_mul, Int.negOnePow_add, mul_smul, smul_comm])

lemma app_comp {m n p i j l : ℤ} (h : m + n = p) (hi : i + n = j) (hl : i + p = l)
    (g : homs N K m) (f : homs M N n) (x : M.C i) :
    homs.app (compH h g f) hl x = homs.app g (by omega) (homs.app f hi x) := by
  subst hi; rfl

/-- the differential -/
def dH {n n' : ℤ} (h : n + 1 = n') (f : homs M N n) : homs M N n' :=
  mk (fun i l hl => (N.d (m := i + n) (n := l) (by omega)).comp (homs.app f rfl) -
      n.negOnePow • (homs.app f (i := i + 1) (j := l) (by omega)).comp (M.d rfl)) (by
    intro a i j i' j' h1 h' ha hb r x
    subst h
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.comp_apply]
    rw [app_lin f rfl rfl ha, M.leibniz ha rfl rfl rfl (by omega) (by omega)]
    have e1 := N.leibniz (by omega : a + (i + n) = i' + n) rfl (by omega : i + n + 1 = j)
      (by omega : i' + n + 1 = j') (by omega) (by omega) r (homs.app f rfl x)
    have e2 := app_lin f rfl (by omega : i' + 1 + n = j') (by omega : a + 1 + i = i' + 1) (A.d rfl r) x
    have e3 := app_lin f (by omega : i + 1 + n = j) (by omega : i' + 1 + n = j')
      (by omega : a + (i + 1) = i' + 1) r (M.d rfl x)
    rw [mul_add, mul_one, Int.negOnePow_add] at e2
    rw [add_mul, one_mul, Int.negOnePow_add]
    rcases sgn (n * a) with h | h <;> rcases sgn a with h' | h' <;> rcases sgn n with h'' | h'' <;>
      simp only [h, h', h'', Units.neg_smul, one_smul, map_neg, smul_neg, map_add, map_sub, mul_one, one_mul,
        mul_neg, neg_mul, neg_neg] at e1 e2 e3 ⊢ <;> rw [e1, e2, e3] <;> abel)

lemma app_d {n n' i i' j l : ℤ} (h : n + 1 = n') (hi : i + 1 = i') (hj : i + n = j) (hl : i + n' = l)
    (f : homs M N n) (x : M.C i) :
    homs.app (dH h f) hl x = N.d (by omega) (homs.app f hj x) - n.negOnePow • homs.app f (by omega) (M.d hi x) := by
  subst hi hj; rfl

end Homs

/-- the full DG-subcategory of DG-modules on a class of objects -/
abbrev cat {A : CDGA} (P : DGMod A → Prop) : DGCat where
  Obj := {M : DGMod A // P M}
  Hom M N n := homs M.1 N.1 n
  d h := AddMonoidHom.mk' (dH h) (by
    intro f g
    refine ext_app fun i j hj x => ?_
    rw [app_add, app_d h rfl rfl, app_d h rfl rfl, app_d h rfl rfl, app_add, app_add, map_add, smul_add]
    abel)
  comp h := AddMonoidHom.mk' (fun g => AddMonoidHom.mk' (compH h g) (by
      intro f f'
      refine ext_app fun i j hj x => ?_
      rw [app_add, app_comp h rfl, app_comp h rfl, app_comp h rfl, app_add, map_add])) fun _ _ => rfl
  id M := idH M.1
  d_d {M N m n p} h h' f := by
    have hs : n.negOnePow = -m.negOnePow := by rw [← h, Int.negOnePow_succ]
    refine ext_app fun i j hj x => ?_
    change homs.app (dH h' (dH h f)) hj x = 0
    rw [app_d h' rfl rfl, app_d h rfl rfl, app_d h rfl (by omega : i + 1 + m = i + n), map_sub, N.1.d_d,
      M.1.d_d, map_zero, hs]
    rcases sgn m with h | h <;> simp [h]
  id_comp h f := ext_app fun i j hj x => by subst hj; rfl
  comp_id h f := ext_app fun i j hj x => app_comp h (add_zero i) hj f (idH _) x
  assoc {W X Y Z a b c ab bc abc} h₁ h₂ h₃ h₄ h g f := ext_app fun i j hj x =>
    (app_comp h₄ (by omega : i + bc = i + c + b) hj h (compH h₃ g f) x).symm
  leibniz {X Y Z m n p m' n' p'} h hm hn hp h₁ h₂ g f := by
    have hs : p.negOnePow = m.negOnePow * n.negOnePow := by rw [← h, Int.negOnePow_add]
    refine ext_app fun i j hj x => ?_
    change homs.app (dH hp (compH h g f)) hj x =
      homs.app (compH h₁ (dH hm g) f + m.negOnePow • compH h₂ g (dH hn f)) hj x
    rw [app_add, app_sgn, app_d hp rfl rfl, app_comp h rfl, app_comp h (by omega : i + 1 + n = i + n'),
      app_comp h₁ rfl, app_comp h₂ rfl, app_d hm (by omega : i + n + 1 = i + n') (by omega : i + n + m = i + p),
      app_d hn rfl rfl, hs, map_sub, map_zsmul_unit, smul_sub, smul_smul]
    abel

/-- it is the full subcategory -/
def full {A : CDGA} (P : DGMod A → Prop) : FullSubcategory P (cat P) where
  obj := .refl _
  hom M N n := .refl _
  hom_id M i h x := rfl
  hom_comp M N K m n p i j l h hi hj hl := app_comp h hi hl
  hom_d M N n n' i i' j l h hi hj hl hl' hl'' := app_d h hi hj hl''

section Centre

variable {A : CDGA}

lemma d_one (A : CDGA) {n : ℤ} (h : 0 + 1 = n) : A.self.d h A.one = 0 := by
  have := A.leibniz (zero_add 0) h h h (by omega) (by omega) A.one A.one
  rw [A.one_mul, A.mul_one, A.one_mul, Int.negOnePow_zero, one_smul] at this
  exact left_eq_add.mp this

/-- the map `a ↦ ± a x` of degree `j` from `A` to `M` -/
def point {M : DGMod A} {j : ℤ} (x : M.C j) : homs A.self M j :=
  mk (fun i l hl => (j * i).negOnePow • (M.smul hl).flip x) (by
    intro a i l i' l' h h' ha hb r y
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.flip_apply]
    rw [M.mul_smul ha h' h hb, ← ha, mul_add, Int.negOnePow_add, mul_smul, map_zsmul_unit])

lemma point_one {M : DGMod A} {j : ℤ} (x : M.C j) : homs.app (point x) (zero_add j) A.one = x := by
  change (j * 0).negOnePow • M.smul _ A.one x = x
  simp [M.one_smul]

/-- multiplication by an element of `A` -/
def mulH (M : DGMod A) (n : ℤ) : A.C n →+ homs M M n :=
  AddMonoidHom.mk' (fun r => mk (fun i j h => M.smul (by omega : n + i = j) r) (by
      intro a i j i' j' h h' ha hb s x
      rw [← M.mul_smul rfl (by omega) ha (by omega), A.mul_comm rfl (by omega),
        ← M.mul_smul (by omega : a + n = n + a) (by omega) (by omega) hb]
      rcases sgn (n * a) with h | h <;> simp [h])) fun r s =>
    ext_app fun i j hj x => DFunLike.congr_fun (map_add (M.smul _) r s) x

lemma app_mulH {M : DGMod A} {n i j : ℤ} (h : i + n = j) (r : A.C n) (x : M.C i) :
    homs.app (mulH M n r) h x = M.smul (by omega) r x := rfl

/-- A natural family is the multiplication by its value at the unit. -/
lemma key {n j p : ℤ} {M : DGMod A} (η : homs A.self A.self n) (θ : homs M M n) (x : M.C j)
    (hp : n + j = p) (hp' : j + n = p)
    (H : compH hp θ (point x) = (n * j).negOnePow • compH hp' (point x) η) :
    homs.app θ hp' x = M.smul hp (homs.app η (zero_add n) A.one) x := by
  have h := congrArg (homs.app · (zero_add p) A.one) H
  rw [app_comp hp (zero_add j), point_one, app_sgn, app_comp hp' (zero_add n)] at h
  rw [h]
  change (n * j).negOnePow • (j * n).negOnePow • M.smul hp _ x = _
  rw [smul_smul, mul_comm j n, Int.units_mul_self, one_smul]

/-- the value of an endomorphism of `A` at the unit -/
def ev (n : ℤ) : homs A.self A.self n →+ A.C n :=
  AddMonoidHom.mk' (fun f => homs.app f (zero_add n) A.one) fun _ _ => rfl

lemma linear_ext {R 𝒜} {L L' : DGCat.Linear R 𝒜} (h : ∀ X n r, L.act X n r = L'.act X n r) : L = L' := by
  cases L; cases L'; congr; funext X n; exact AddMonoidHom.ext (h X n)

lemma ordinary_ext {k 𝒜} [CommRing k] {L L' : DGCat.OrdinaryLinear k 𝒜} (h : ∀ X r, L.act X r = L'.act X r) :
    L = L' := by
  cases L; cases L'; congr; funext X; exact AddMonoidHom.ext (h X)

lemma hom_ext {R A} {φ ψ : CDGA.Hom R A} (h : ∀ n r, φ.map n r = ψ.map n r) : φ = ψ := by
  cases φ; cases ψ; congr; funext n; exact AddMonoidHom.ext (h n)

lemma pt_ext {k A} [CommRing k] {φ ψ : CDGA.Point k A} (h : ∀ r, φ.map r = ψ.map r) : φ = ψ := by
  cases φ; cases ψ; congr; exact AddMonoidHom.ext h

variable {P : DGMod A → Prop} (hA : P A.self)

include hA in
lemma act_eq {R : CDGA} (L : (cat P).Linear R) (M : {M : DGMod A // P M}) {n i j : ℤ} (h : i + n = j)
    (h' : n + i = j) (r : R.C n) (x : M.1.C i) :
    homs.app (L.act M n r : homs M.1 M.1 n) h x = M.1.smul h' (ev n (L.act ⟨A.self, hA⟩ n r)) x :=
  key _ _ x h' h (L.natural (X := ⟨A.self, hA⟩) (Y := M) h' h r (point x))

include hA in
lemma act_eq' {k} [CommRing k] (L : (cat P).OrdinaryLinear k) (M : {M : DGMod A // P M}) {i : ℤ}
    (h : i + 0 = i) (h' : 0 + i = i) (r : k) (x : M.1.C i) :
    homs.app (L.act M r : homs M.1 M.1 0) h x = M.1.smul h' (ev 0 (L.act ⟨A.self, hA⟩ r)) x :=
  key _ _ x h' h (by rw [zero_mul, Int.negOnePow_zero, one_smul]; exact L.natural (X := ⟨A.self, hA⟩) (Y := M) r (point x))

/-- linear structures over a commutative DG-ring -/
def equivHom (R : CDGA) : (cat P).Linear R ≃ R.Hom A where
  toFun L :=
    { map := fun n => (ev n).comp (L.act ⟨A.self, hA⟩ n)
      map_one := by rw [AddMonoidHom.comp_apply, L.act_one]; rfl
      map_mul h x y := by
        rw [AddMonoidHom.comp_apply, L.act_mul _ h]
        change homs.app (compH h _ _) (zero_add _) _ = _
        rw [app_comp h (zero_add _)]
        exact act_eq hA L _ (by omega) h x _
      map_d h x := by
        rw [AddMonoidHom.comp_apply, L.act_d _ h]
        change homs.app (dH h _) (zero_add _) _ = _
        rw [app_d h rfl (zero_add _), d_one, map_zero, smul_zero, sub_zero]
        rfl }
  invFun φ :=
    { act := fun X n => (mulH X.1 n).comp (φ.map n)
      act_one X := ext_app fun i j hj x => by
        obtain rfl : i = j := by omega
        change X.1.smul _ (φ.map 0 R.one) x = x
        rw [φ.map_one, X.1.one_smul]
      act_mul X _ _ _ h r s := ext_app fun i j hj x => by
        change X.1.smul _ (φ.map _ (R.mul h r s)) x = homs.app (compH h (mulH X.1 _ _) (mulH X.1 _ _)) hj x
        rw [φ.map_mul, app_comp h rfl, app_mulH, app_mulH]
        exact X.1.mul_smul _ _ _ _ _ _ _
      act_d X _ _ h r := ext_app fun i j hj x => by
        change X.1.smul _ (φ.map _ (R.d h r)) x = homs.app (dH h (mulH X.1 _ _)) hj x
        rw [φ.map_d, app_d h rfl rfl, app_mulH, app_mulH, X.1.leibniz _ h rfl _ (by omega) (by omega)]
        abel
      natural {X Y m n p} h h' r f := ext_app fun i j hj x => by
        change homs.app (compH h (mulH Y.1 m _) f) hj x =
          homs.app ((m * n).negOnePow • compH h' f (mulH X.1 m _)) hj x
        rw [app_sgn, app_comp h rfl, app_comp h' rfl, app_mulH, app_mulH, app_lin f rfl (by omega) _, smul_smul,
          mul_comm n m, Int.units_mul_self, one_smul] }
  left_inv L := linear_ext fun X n r => ext_app fun i j hj x => (act_eq hA L X hj (by omega) r x).symm
  right_inv φ := hom_ext fun n r => A.mul_one _ _

/-- linear structures over an ordinary commutative ring -/
def equivPoint (k : Type) [CommRing k] : (cat P).OrdinaryLinear k ≃ A.Point k where
  toFun L :=
    { map := (ev 0).comp (L.act ⟨A.self, hA⟩)
      map_one := by rw [AddMonoidHom.comp_apply, L.act_one]; rfl
      map_mul x y := by
        rw [AddMonoidHom.comp_apply, L.act_mul]
        change homs.app (compH (add_zero 0) _ _) (zero_add 0) _ = _
        rw [app_comp _ (zero_add 0)]
        exact act_eq' hA L _ (by omega) (by omega) x _
      closed h x := by
        have e := congrArg (ev _) (L.closed ⟨A.self, hA⟩ h x)
        change homs.app (dH h _) (zero_add _) _ = 0 at e
        rw [app_d h rfl (zero_add 0), d_one, map_zero, smul_zero, sub_zero] at e
        exact e }
  invFun φ :=
    { act X := (mulH X.1 0).comp φ.map
      act_one X := ext_app fun i j hj x => by
        obtain rfl : i = j := by omega
        change X.1.smul _ (φ.map 1) x = x
        rw [φ.map_one, X.1.one_smul]
      act_mul X r s := ext_app fun i j hj x => by
        change X.1.smul _ (φ.map (r * s)) x = homs.app (compH (add_zero 0) (mulH X.1 0 _) (mulH X.1 0 _)) hj x
        rw [φ.map_mul, app_comp _ rfl, app_mulH, app_mulH]
        exact X.1.mul_smul _ _ _ _ _ _ _
      closed X _ h r := ext_app fun i j hj x => by
        change homs.app (dH h (mulH X.1 0 _)) hj x = 0
        rw [app_d h rfl rfl, app_mulH, app_mulH, X.1.leibniz _ h rfl _ (by omega) (by omega), φ.closed h, map_zero,
          AddMonoidHom.zero_apply, zero_add, sub_self]
      natural r f := by
        refine ext_app fun i j hj x => ?_
        change homs.app (compH (zero_add _) (mulH _ 0 _) f) hj x = homs.app (compH (add_zero _) f (mulH _ 0 _)) hj x
        rw [app_comp _ rfl, app_comp _ (add_zero i), app_mulH, app_mulH, app_lin f hj hj _, mul_zero,
          Int.negOnePow_zero, one_smul]
        subst hj; rfl }
  left_inv L := ordinary_ext fun X r => ext_app fun i j hj x => by
    obtain rfl : i = j := by omega
    exact (act_eq' hA L X hj (by omega) r x).symm
  right_inv φ := pt_ext fun r => A.mul_one _ _

end Centre

/-- On a cone of `f : E → E`, an endomorphism which restricts to `f` is homotopic to zero. -/
lemma cone_null (𝒜 : DGCat) {E C : 𝒜.Obj} {f : 𝒜.Hom E E 0} (K : 𝒜.Cone f C) (ρ : 𝒜.Hom C C 0)
    (h1 : 𝒜.comp (zero_add (-1)) ρ K.inl = 𝒜.comp (add_zero (-1)) K.inl f)
    (h2 : 𝒜.comp (zero_add 0) ρ K.inr = 𝒜.comp (add_zero 0) K.inr f) :
    ∃ h : 𝒜.Hom C C (-1), 𝒜.d (by omega) h = ρ := by
  refine ⟨𝒜.comp (add_zero (-1)) K.inl K.snd, ?_⟩
  rw [𝒜.leibniz (add_zero (-1)) (by omega : (-1 : ℤ) + 1 = 0) (zero_add 1) (by omega) (zero_add 0) (by omega),
    K.d_inl, K.d_snd, ← 𝒜.comp_id (add_zero 0) ρ, ← K.sum, map_add,
    ← 𝒜.assoc (zero_add (-1)) (by omega) (by omega) (add_zero 0),
    ← 𝒜.assoc (zero_add 0) (by omega) (by omega) (add_zero 0), h1, h2, map_neg,
    ← 𝒜.assoc (add_zero (-1)) (by omega) (zero_add 1) (by omega), Int.negOnePow_neg, Int.negOnePow_one,
    Units.neg_smul, one_smul, neg_neg, add_comm]

end OMA.P272441

open OMA.S_mo_272441 OMA.P272441 in
theorem OMA.solution : type_of% @OMA.S_mo_272441.main := by
  refine ⟨fun A P hA => ⟨cat P, full P, fun R => ⟨equivHom hA R, act_eq hA⟩, fun k _ => ⟨equivPoint hA k, act_eq' hA⟩⟩,
    fun 𝒜 E C n K => cone_null 𝒜 K _ ?_ ?_, fun 𝒜 R L E C r K => cone_null 𝒜 K _ ?_ ?_⟩
  all_goals first
    | rw [map_zsmul, map_zsmul, AddMonoidHom.zsmul_apply, 𝒜.id_comp, 𝒜.comp_id]
    | rw [L.natural _ (add_zero _), zero_mul, Int.negOnePow_zero, one_smul]
