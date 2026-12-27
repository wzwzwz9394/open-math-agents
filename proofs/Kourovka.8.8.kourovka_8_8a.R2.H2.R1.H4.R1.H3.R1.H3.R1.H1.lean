import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-! Peripheral charge bounds give ordered matches of alternating cosets. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H3_R1_H1
open Monoid.Coprod

def TF (G : Type) [Group G] : Prop :=
  ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1

def word {W A : Type} [Group W] (letter : A → W) (l : List (A × Bool)) : W :=
  (l.map fun (s, b) => cond b (letter s) (letter s)⁻¹).prod

def area {W G A : Type} [Group W] [Group G] (p : W →* G) (letter : A → W) : Prop :=
  ∃ (R : Set W) (C : ℕ), Function.Surjective p ∧ R.Finite ∧ (∀ r ∈ R, p r = 1) ∧
    ∀ l : List (A × Bool), p (word letter l) = 1 →
      ∃ L : List (W × W), L.length ≤ C * l.length ∧
        (∀ q ∈ L, q.2 ∈ R ∨ q.2⁻¹ ∈ R) ∧
        word letter l = (L.map fun (u, r) => u * r * u⁻¹).prod

abbrev W (m : ℕ) {G : Type} [Group G] (H : Subgroup G) :=
  Monoid.Coprod (FreeGroup (Fin m)) H

def baseLetter (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (s : Fin m ⊕ H) : W m H :=
  s.elim (fun i => inl (FreeGroup.of i)) inr
abbrev W₂ (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x : G) :=
  Monoid.Coprod (W m H) (Subgroup.zpowers x)

abbrev W₃ (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G) :=
  Monoid.Coprod (W₂ m H x) (Subgroup.zpowers y)

def tripleLetter (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (s : ((Fin m ⊕ H) ⊕ Subgroup.zpowers x) ⊕ Subgroup.zpowers y) : W₃ m H x y :=
  s.elim (fun z => inl (z.elim (fun a => inl (baseLetter m H a)) inr)) inr

abbrev Letters (m : ℕ) {G : Type} [Group G] (H : Subgroup G) (x y : G) :=
  ((Fin m ⊕ H) ⊕ Subgroup.zpowers x) ⊕ Subgroup.zpowers y

abbrev SignedWord (A : Type) := List (A × Bool)

def presentation {m : ℕ} {G : Type} [Group G] (H : Subgroup G) (x y : G)
    (X : Fin m → G) : W₃ m H x y →* G :=
  lift (lift (lift (FreeGroup.lift X) H.subtype) (Subgroup.zpowers x).subtype)
    (Subgroup.zpowers y).subtype

abbrev Weight {G : Type} [Group G] (C : Subgroup G) :=
  {f : G → ℤ // (∀ g, |f g| ≤ 1) ∧ ∀ g c, c ∈ C → f (g * c) = f g}

theorem weight_small {G : Type} [Group G] {C : Subgroup G} (w : Weight C) (g : G) :
    |w.val g| ≤ 1 := w.property.1 g

theorem weight_invariant {G : Type} [Group G] {C : Subgroup G} (w : Weight C) (g c : G)
    (hc : c ∈ C) : w.val (g * c) = w.val g := w.property.2 g c hc

def signed {G A : Type} [Group G] (f : A → G) (a : A × Bool) : G :=
  cond a.2 (f a.1) (f a.1)⁻¹

def signedExp {A : Type} (e : A → ℤ) (a : A × Bool) : ℤ :=
  cond a.2 (e a.1) (-e a.1)

def charge {G A : Type} [Group G] (f : A → G) (e : A → ℤ)
    (w : G → ℤ) (g : G) (l : List (A × Bool)) : ℤ :=
  List.rec (motive := fun _ => G → ℤ) (fun _ => 0)
    (fun a _ ih h => w h * signedExp e a + ih (h * signed f a)) l g

theorem charge_cons {G A : Type} [Group G] (f : A → G) (e : A → ℤ)
    (w : G → ℤ) (g : G) (a : A × Bool) (l : List (A × Bool)) :
    charge f e w g (a :: l) = w g * signedExp e a + charge f e w (g * signed f a) l := rfl

def BoundedCharge {G A : Type} [Group G] (C : Subgroup G) (f : A → G) (e : A → ℤ) : Prop :=
  ∃ B : ℕ, ∀ v q : List (A × Bool), word f v = word f q →
    ∀ (w : Weight C) (g : G),
      |charge f e w.val g v - charge f e w.val g q| ≤ (B : ℤ) * (v.length + q.length)

-- Keep the bound uniform over the starting vertex and the coset weight.
private def bounded (D : Type) : AddSubgroup (D → ℤ) where
  carrier := {f | ∃ B : ℕ, ∀ d, |f d| ≤ B}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro f g ⟨B, hB⟩ ⟨C, hC⟩
    exact ⟨B + C, fun d => (abs_add_le (f d) (g d)).trans (by push_cast; exact add_le_add (hB d) (hC d))⟩
  neg_mem' := by
    rintro f ⟨B, hB⟩
    exact ⟨B, fun d => by simpa using hB d⟩

private abbrev N {G : Type} [Group G] (C : Subgroup G) :=
  Multiplicative (bounded (Weight C × G))

private def value {G : Type} [Group G] {C : Subgroup G} (u : N C) (w : Weight C) (g : G) : ℤ :=
  u.toAdd.val (w, g)

private def shift {G : Type} [Group G] (C : Subgroup G) (g : G) : MulAut (N C) where
  toFun u := Multiplicative.ofAdd ⟨fun d => value (C := C) u d.1 (d.2 * g), by
    obtain ⟨B, hB⟩ := u.toAdd.property
    exact ⟨B, fun d => hB (d.1, d.2 * g)⟩⟩
  invFun u := Multiplicative.ofAdd ⟨fun d => value (C := C) u d.1 (d.2 * g⁻¹), by
    obtain ⟨B, hB⟩ := u.toAdd.property
    exact ⟨B, fun d => hB (d.1, d.2 * g⁻¹)⟩⟩
  left_inv u := by
    apply Subtype.ext
    funext d
    change value (C := C) u d.1 (d.2 * g⁻¹ * g) = value (C := C) u d.1 d.2
    rw [inv_mul_cancel_right]
  right_inv u := by
    apply Subtype.ext
    funext d
    change value (C := C) u d.1 (d.2 * g * g⁻¹) = value (C := C) u d.1 d.2
    rw [mul_inv_cancel_right]
  map_mul' _ _ := rfl

private def shiftHom {G : Type} [Group G] (C : Subgroup G) : G →* MulAut (N C) where
  toFun := shift C
  map_one' := by
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    funext d
    change value (C := C) u d.1 (d.2 * 1) = value (C := C) u d.1 d.2
    rw [mul_one]
  map_mul' g h := by
    apply MulEquiv.ext
    intro u
    apply Subtype.ext
    funext d
    change value (C := C) u d.1 (d.2 * (g * h)) = value (C := C) u d.1 (d.2 * g * h)
    rw [mul_assoc]

private abbrev Target {G : Type} [Group G] (C : Subgroup G) := SemidirectProduct (N C) G (shiftHom C)

private theorem value_product {G : Type} [Group G] {C : Subgroup G}
    (u v : Target C) (w : Weight C) (g : G) :
    value (C := C) (u * v).left w g = value (C := C) u.left w g + value (C := C) v.left w (g * u.right) := rfl

private def weighted {G : Type} [Group G] (C : Subgroup G)
    (k : ℤ) : N C :=
  Multiplicative.ofAdd ⟨fun d => d.1.val d.2 * k, ⟨k.natAbs, fun d => by
    rw [abs_mul, Int.natCast_natAbs]
    exact mul_le_of_le_one_left (abs_nonneg _) (weight_small d.1 _)⟩⟩

private def scored {G K : Type} [Group G] [Group K] {C : Subgroup G}
    (q : K →* C) (e : K →* Multiplicative ℤ) : K →* Target C where
  toFun k := ⟨weighted C (e k).toAdd, q k⟩
  map_one' := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      funext d
      change d.1.val d.2 * (e 1).toAdd = 0
      rw [map_one]
      exact mul_zero _
    · simp
  map_mul' a b := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      funext d
      change d.1.val d.2 * (e (a * b)).toAdd =
        d.1.val d.2 * (e a).toAdd + d.1.val (d.2 * (q a : G)) * (e b).toAdd
      rw [weight_invariant d.1 _ _ (q a).property, map_mul]
      exact mul_add _ _ _
    · simp

-- When the relator has trivial image, the conjugator only translates the starting vertex.
private theorem kernel_product {G : Type} [Group G] {C : Subgroup G}
    (u r : Target C) (hr : r.right = 1) (w : Weight C) (g : G) :
    value (C := C) (u * r * u⁻¹).left w g = value (C := C) r.left w (g * u.right) := by
  rw [value_product, value_product, SemidirectProduct.mul_right, hr, mul_one]
  change value (C := C) u.left w g + value (C := C) r.left w (g * u.right) +
    -value (C := C) u.left w ((g * u.right) * u.right⁻¹) = _
  rw [mul_inv_cancel_right]
  omega

private theorem eval_score {W G A : Type} [Group W] [Group G] {C : Subgroup G}
    (p : W →* G) (a : A → W) (f : W →* Target C) (e : A → ℤ)
    (hp : ∀ v, (f v).right = p v)
    (he : ∀ (i : A) (w : Weight C) (g : G), value (C := C) (f (a i)).left w g = w.val g * e i)
    (hc : ∀ i, e i ≠ 0 → p (a i) ∈ C)
    (l : List (A × Bool)) (w : Weight C) (g : G) :
    value (C := C) (f (word a l)).left w g = charge (p ∘ a) e w.val g l := by
  induction l generalizing g with
  | nil => simp [word, charge, value]
  | cons i l ih =>
    have hl : word a (i :: l) = signed a i * word a l := rfl
    have hr : p (signed a i) = signed (p ∘ a) i := by
      rcases i with ⟨i, b⟩
      cases b <;> simp [signed]
    rw [hl, map_mul, value_product, hp, hr, ih]
    congr 1
    rcases i with ⟨i, b⟩
    cases b
    · change value (C := C) (f (a i)⁻¹).left w g = w.val g * (-e i)
      rw [map_inv]
      change -value (C := C) (f (a i)).left w (g * (f (a i)).right⁻¹) = _
      rw [he, hp]
      by_cases hz : e i = 0
      · simp [hz]
      · rw [weight_invariant w _ _ (C.inv_mem (hc i hz))]
        exact (mul_neg _ _).symm
    · exact he i w g

def invWord {A : Type} (w : List (A × Bool)) : List (A × Bool) :=
  w.reverse.map fun a => (a.1, !a.2)

theorem word_append {A G : Type} [Group G] (f : A → G) (u v : List (A × Bool)) :
    word f (u ++ v) = word f u * word f v := by
  simp [word, List.map_append, List.prod_append]

theorem word_inv {A G : Type} [Group G] (f : A → G) (u : List (A × Bool)) :
    word f (invWord u) = (word f u)⁻¹ := by
  induction u with
  | nil => simp [invWord, word]
  | cons a u ih =>
    have h : invWord (a :: u) = invWord u ++ [(a.1, !a.2)] := by simp [invWord]
    rw [h, word_append, ih]
    rcases a with ⟨a, b⟩
    cases b <;> simp [word]

private theorem area_charge {W G A : Type} [Group W] [Group G] {C : Subgroup G}
    (p : W →* G) (a : A → W) (f : W →* Target C) (e : A → ℤ)
    (hp : ∀ v, (f v).right = p v)
    (he : ∀ (i : A) (w : Weight C) (g : G), value (C := C) (f (a i)).left w g = w.val g * e i)
    (hc : ∀ i, e i ≠ 0 → p (a i) ∈ C)
    (ha : area p a) : BoundedCharge C (p ∘ a) e := by
  classical
  obtain ⟨R, K, _, hR, hrel, hfill⟩ := ha
  have hex (r : W) : ∃ B : ℕ, ∀ (w : Weight C) (g : G), |value (C := C) (f r).left w g| ≤ B := by
    obtain ⟨B, hB⟩ := (f r).left.toAdd.property
    exact ⟨B, fun w g => hB (w, g)⟩
  let bound (r : W) := (hex r).choose
  let B := ∑ r ∈ hR.toFinset, bound r
  have hbound (r : W) (hr : r ∈ R) (w : Weight C) (g : G) :
      |value (C := C) (f r).left w g| ≤ (B : ℤ) := by
    apply ((hex r).choose_spec w g).trans
    exact_mod_cast (Finset.single_le_sum (f := bound) (fun _ _ => Nat.zero_le _) (hR.mem_toFinset.mpr hr) :
      bound r ≤ B)
  have hpow (r : W) (hr : r ∈ R ∨ r⁻¹ ∈ R) :
      p r = 1 ∧ ∀ (w : Weight C) (g : G), |value (C := C) (f r).left w g| ≤ (B : ℤ) := by
    rcases hr with hr | hr
    · exact ⟨hrel _ hr, hbound _ hr⟩
    · have hi : p r = 1 := by simpa using hrel _ hr
      have hi' : (f r).right = 1 := (hp _).trans hi
      refine ⟨hi, fun w g => ?_⟩
      have hb := hbound _ hr w g
      rw [map_inv] at hb
      change |(-value (C := C) (f r).left w (g * (f r).right⁻¹))| ≤ _ at hb
      simpa [hi'] using hb
  have hprod (L : List (W × W)) (hmem : ∀ z ∈ L, z.2 ∈ R ∨ z.2⁻¹ ∈ R)
      (w : Weight C) (g : G) :
      |value (C := C) (f ((L.map fun (u, r) => u * r * u⁻¹).prod)).left w g| ≤ (B : ℤ) * L.length := by
    induction L generalizing g with
    | nil => simp [value]
    | cons z L ih =>
      rcases z with ⟨u, r⟩
      obtain ⟨hp', hb⟩ := hpow r (hmem _ (List.mem_cons_self))
      simp only [List.map_cons, List.prod_cons, map_mul, map_inv, List.length_cons]
      rw [value_product, kernel_product _ _ ((hp _).trans hp')]
      refine (abs_add_le _ _).trans ?_
      have hi := ih (fun z hz => hmem z (List.mem_cons_of_mem _ hz)) (g * (f u * f r * (f u)⁻¹).right)
      have hsum := add_le_add (hb w (g * (f u).right)) hi
      convert hsum using 1 <;> push_cast <;> ring
  refine ⟨B * K, fun v q heq w g => ?_⟩
  have hmap (l : List (A × Bool)) : p (word a l) = word (p ∘ a) l := by
    simp only [word, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨i, b⟩ _
    cases b <;> simp
  have hvq : p (word a v) = p (word a q) := by simpa only [hmap] using heq
  let l := v ++ invWord q
  have hl : p (word a l) = 1 := by
    rw [word_append, word_inv, map_mul, map_inv, hvq, mul_inv_cancel]
  obtain ⟨L, hL, hmem, hEq⟩ := hfill l hl
  have hc' :
      value (C := C) (f (word a l)).left w g = charge (p ∘ a) e w.val g v - charge (p ∘ a) e w.val g q := by
    rw [word_append, word_inv, map_mul, map_inv, value_product]
    change value (C := C) (f (word a v)).left w g +
      -value (C := C) (f (word a q)).left w ((g * (f (word a v)).right) * (f (word a q)).right⁻¹) = _
    rw [hp, hp, hvq, mul_inv_cancel_right, eval_score p a f e hp he hc, eval_score p a f e hp he hc]
    rfl
  rw [← hc', hEq]
  have hb := (hprod L hmem w g).trans (mul_le_mul_of_nonneg_left
    (show (L.length : ℤ) ≤ K * l.length by exact_mod_cast hL) (by positivity : 0 ≤ (B : ℤ)))
  simpa [l, invWord, Nat.cast_mul, mul_assoc] using hb

noncomputable def exponents {G : Type} [Group G] (ht : TF G) (x : G) (hx : x ≠ 1) :
    Subgroup.zpowers x ≃* Multiplicative ℤ := by
  have hinj : Function.Injective (fun i : ℤ => x ^ i) := by
    rw [injective_zpow_iff_not_isOfFinOrder, isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, hpow⟩
    exact hx (ht x n hn.ne' hpow)
  have hk : Function.Injective ((zpowersHom G x).rangeRestrict) := by
    intro a b h
    show a.toAdd = b.toAdd
    exact hinj (congrArg Subtype.val h)
  let e : Multiplicative ℤ ≃* Subgroup.zpowers x :=
    MulEquiv.ofBijective (zpowersHom G x).rangeRestrict
      ⟨hk, MonoidHom.rangeRestrict_surjective _⟩
  exact e.symm

theorem exponents_zpow {G : Type} [Group G] (ht : TF G) (x : G) (hx : x ≠ 1) (n : ℤ) :
    (exponents ht x hx ⟨x ^ n, Subgroup.zpow_mem_zpowers x n⟩).toAdd = n := by
  change exponents ht x hx _ = Multiplicative.ofAdd n
  apply (exponents ht x hx).symm.injective
  rw [MulEquiv.symm_apply_apply] <;> rfl

def expX {G : Type} [Group G] {m : ℕ} {H : Subgroup G} {x y : G}
    (ex : Subgroup.zpowers x →* Multiplicative ℤ) : Letters m H x y → ℤ
  | .inl (.inr u) => (ex u).toAdd
  | _ => 0

def expY {G : Type} [Group G] {m : ℕ} {H : Subgroup G} {x y : G}
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) : Letters m H x y → ℤ
  | .inr u => (ey u).toAdd
  | _ => 0

def SignedBounds {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) : Prop :=
  BoundedCharge (Subgroup.zpowers x) (presentation H x y X ∘ tripleLetter m H x y) (expX ex) ∧
  BoundedCharge (Subgroup.zpowers y) (presentation H x y X ∘ tripleLetter m H x y) (expY ey)

theorem signedBounds_of_area {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ)
    (ha : area (presentation H x y X) (tripleLetter m H x y)) : SignedBounds H x y X ex ey := by
  let P := presentation H x y X
  let a := tripleLetter m H x y
  let p₀ := lift (FreeGroup.lift X) H.subtype
  let zx := Subgroup.zpowers x
  let zy := Subgroup.zpowers y
  let fx : W₃ m H x y →* Target zx :=
    lift (lift (SemidirectProduct.inr.comp p₀) (scored (MonoidHom.id zx) ex))
      (SemidirectProduct.inr.comp zy.subtype)
  let fy : W₃ m H x y →* Target zy :=
    lift (SemidirectProduct.inr.comp (lift p₀ zx.subtype)) (scored (MonoidHom.id zy) ey)
  have hx : SemidirectProduct.rightHom.comp fx = P := by
    ext i <;> simp [fx, scored, P, p₀, zx, zy, presentation]
  have hy : SemidirectProduct.rightHom.comp fy = P := by
    ext i <;> simp [fy, scored, P, p₀, zx, zy, presentation]
  constructor
  · apply area_charge P a fx (expX ex) (DFunLike.congr_fun hx) _ _ ha
    · intro i w g
      rcases i with (((i | i) | i) | i)
      all_goals simp [a, tripleLetter, baseLetter, fx, scored, p₀, expX, value, weighted]
      all_goals rfl
    · rintro (((i | i) | i) | i) hi
      · exact (hi rfl).elim
      · exact (hi rfl).elim
      · simpa [P, a, presentation, tripleLetter] using i.property
      · exact (hi rfl).elim
  · apply area_charge P a fy (expY ey) (DFunLike.congr_fun hy) _ _ ha
    · intro i w g
      rcases i with (((i | i) | i) | i)
      all_goals simp [a, tripleLetter, baseLetter, fy, scored, p₀, expY, value, weighted]
      all_goals rfl
    · rintro (((i | i) | i) | i) hi
      · exact (hi rfl).elim
      · exact (hi rfl).elim
      · exact (hi rfl).elim
      · simpa [P, a, presentation, tripleLetter] using i.property

section Geometry

open scoped Classical

variable {G A : Type} [Group G]

structure PeripheralData (G A : Type) [Group G] where
  eval : A → G
  tag : A → Option Bool
  subgroup : Bool → Subgroup G
  exponent : Bool → A → ℤ
  zero_of_not_tag : ∀ b a, tag a ≠ some b → exponent b a = 0
  encode : ∀ b (c : G), c ∈ subgroup b → ∃ a : A × Bool, tag a.1 = some b ∧ signed eval a = c

namespace PeripheralData

variable (D : PeripheralData G A)

def tally (b : Bool) (l : SignedWord A) : ℕ :=
  (l.filter fun a => D.tag a.1 == some b).length

def Regular (l : SignedWord A) : Prop :=
  (∀ v : SignedWord A, v <:+: l → ∀ b, v.length ≤ 2 * D.tally b v + 2) ∧
  (∀ (u : SignedWord A) a c b, (a :: u ++ [c]) <:+: l →
    D.tag a.1 = some b → D.tag c.1 = some b → 0 < D.tally (!b) u)

theorem regular_infix {u l : SignedWord A} (h : D.Regular l) (hu : u <:+: l) : D.Regular u :=
  ⟨fun v hv => h.1 v (hv.trans hu), fun v a c b hv => h.2 v a c b (hv.trans hu)⟩

def Large (l : SignedWord A) (M : ℕ) (forward : Bool) : Prop :=
  ∀ a ∈ l, ∀ b, D.tag a.1 = some b →
    (M : ℤ) ≤ (if forward then 1 else -1) * signedExp (D.exponent b) a

private def cls (b : Bool) (g : G) : G ⧸ D.subgroup b := QuotientGroup.mk g

private theorem cls_eq {b : Bool} {g h : G} :
    D.cls b g = D.cls b h ↔ g⁻¹ * h ∈ D.subgroup b :=
  QuotientGroup.eq

private def footprints (b : Bool) : G → SignedWord A → List ((G ⧸ D.subgroup b) × ℤ)
  | _, [] => []
  | g, a :: l =>
    let t := footprints b (g * signed D.eval a) l
    if D.tag a.1 = some b then (D.cls b g, signedExp (D.exponent b) a) :: t else t

private def keys (b : Bool) (g : G) (l : SignedWord A) : List (G ⧸ D.subgroup b) :=
  (D.footprints b g l).map Prod.fst

private theorem footprint_length (b : Bool) (g : G) (l : SignedWord A) :
    (D.footprints b g l).length = D.tally b l := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    by_cases h : D.tag a.1 = some b
    · simpa [footprints, tally, h] using ih (g * signed D.eval a)
    · simpa [footprints, tally, h] using ih (g * signed D.eval a)

private theorem keys_length (b : Bool) (g : G) (l : SignedWord A) :
    (D.keys b g l).length = D.tally b l := by
  simp [keys, footprint_length]

private theorem footprint_mem (b : Bool) (g : G) (l : SignedWord A)
    (z : (G ⧸ D.subgroup b) × ℤ) (hz : z ∈ D.footprints b g l) :
    ∃ a ∈ l, D.tag a.1 = some b ∧ z.2 = signedExp (D.exponent b) a := by
  induction l generalizing g with
  | nil => simp [footprints] at hz
  | cons a l ih =>
    by_cases h : D.tag a.1 = some b
    · simp only [footprints, h, if_true, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨a, List.mem_cons_self, h, rfl⟩
      · obtain ⟨c, hc, ht, he⟩ := ih (g * signed D.eval a) hz
        exact ⟨c, List.mem_cons_of_mem _ hc, ht, he⟩
    · simp only [footprints, h, if_false] at hz
      obtain ⟨c, hc, ht, he⟩ := ih (g * signed D.eval a) hz
      exact ⟨c, List.mem_cons_of_mem _ hc, ht, he⟩

private theorem key_occurs (b : Bool) (g : G) (l : SignedWord A)
    (k : G ⧸ D.subgroup b) (hk : k ∈ D.keys b g l) :
    ∃ u a v, l = u ++ a :: v ∧ D.tag a.1 = some b ∧
      D.cls b (g * word D.eval u) = k := by
  induction l generalizing g with
  | nil => simp [keys, footprints] at hk
  | cons a l ih =>
    have htail (h : k ∈ D.keys b (g * signed D.eval a) l) :
        ∃ u c v, a :: l = u ++ c :: v ∧ D.tag c.1 = some b ∧
          D.cls b (g * word D.eval u) = k := by
      obtain ⟨u, c, v, rfl, ht, he⟩ := ih _ h
      exact ⟨a :: u, c, v, rfl, ht, by
        change D.cls b (g * (signed D.eval a * word D.eval u)) = k
        simpa only [mul_assoc] using he⟩
    by_cases h : D.tag a.1 = some b
    · simp only [keys, footprints, h, if_true, List.map_cons, List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact ⟨[], a, l, rfl, h, by simp [word]⟩
      · exact htail hk
    · apply htail
      simpa only [keys, footprints, h, if_false] using hk

private noncomputable def indicator (b : Bool) (S : Finset (G ⧸ D.subgroup b)) :
    Weight (D.subgroup b) := by
  classical
  refine ⟨fun g => if D.cls b g ∈ S then 1 else 0, ?_, ?_⟩
  · intro g
    by_cases h : D.cls b g ∈ S <;> simp [h]
  · intro g c hc
    have he : D.cls b (g * c) = D.cls b g := (D.cls_eq.mpr (by simpa using hc)).symm
    simp only [he]

private theorem charge_indicator (b : Bool) (S : Finset (G ⧸ D.subgroup b))
    (g : G) (l : SignedWord A) :
    charge D.eval (D.exponent b) (D.indicator b S).val g l =
      (((D.footprints b g l).filter fun a => decide (a.1 ∈ S)).map Prod.snd).sum := by
  classical
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    rw [charge_cons, ih]
    by_cases h : D.tag a.1 = some b
    · by_cases hs : D.cls b g ∈ S <;> simp [footprints, h, hs, indicator]
    · simp [footprints, h, signedExp, D.zero_of_not_tag _ _ h]

private theorem large_sum (m : ℕ) (ε : ℤ) (L : List ℤ)
    (h : ∀ z ∈ L, (m : ℤ) ≤ ε * z) : (m : ℤ) * L.length ≤ ε * L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact add_le_add (ih fun z hz => h z (List.mem_cons_of_mem _ hz)) (h a List.mem_cons_self)
      |>.trans_eq (add_comm _ _)

-- Count only cosets visited by the first path and missed by its competitor.
private theorem estimate (b : Bool) (B M : ℕ) (forward : Bool)
    (hb : ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (v q : SignedWord A) (g : G) (he : word D.eval v = word D.eval q)
    (hv : D.Large v M forward) (hn : (D.keys b g v).Nodup) :
    ∃ k : ℕ, D.tally b v ≤ k + D.tally b q ∧
      (M : ℤ) * k ≤ (B : ℤ) * (v.length + q.length) := by
  classical
  let V := D.footprints b g v
  let Q := D.footprints b g q
  let S := (V.map Prod.fst).toFinset \ (Q.map Prod.fst).toFinset
  let V' := V.filter fun a => decide (a.1 ∈ S)
  have hkeys : V'.map Prod.fst = (V.map Prod.fst).filter (fun i => decide (i ∈ S)) := by
    dsimp [V']
    simp only [List.filter_map, Function.comp_def]
  have hcard : V'.length = S.card := by
    have hN : (V'.map Prod.fst).Nodup := by
      rw [hkeys]
      exact hn.filter _
    have hset : (V'.map Prod.fst).toFinset = S := by
      rw [hkeys]
      ext i
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun hi => ⟨List.mem_toFinset.mp (Finset.mem_sdiff.mp hi).1, hi⟩⟩
    rw [← hset, List.toFinset_card_of_nodup hN, List.length_map]
  refine ⟨V'.length, ?_, ?_⟩
  · have hsub : (V.map Prod.fst).toFinset ⊆ S ∪ (Q.map Prod.fst).toFinset := by
      intro i hi
      by_cases hq : i ∈ (Q.map Prod.fst).toFinset
      · exact Finset.mem_union_right _ hq
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hq⟩)
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hn' : (V.map Prod.fst).Nodup := hn
    have hq : (Q.map Prod.fst).toFinset.card ≤ D.tally b q := by
      simpa [Q, D.footprint_length] using (List.toFinset_card_le (l := Q.map Prod.fst))
    calc
      D.tally b v = (V.map Prod.fst).length := by simp [V, D.footprint_length]
      _ = (V.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hn').symm
      _ ≤ S.card + (Q.map Prod.fst).toFinset.card := h
      _ ≤ V'.length + D.tally b q := add_le_add (le_of_eq hcard.symm) hq
  · have hzero : (Q.filter fun a => decide (a.1 ∈ S)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro a ha
      have hm : a.1 ∈ (Q.map Prod.fst).toFinset := List.mem_toFinset.mpr (List.mem_map_of_mem ha)
      simp only [decide_eq_true_eq]
      exact fun h => (Finset.mem_sdiff.mp h).2 hm
    have h := hb v q he (D.indicator b S) g
    rw [D.charge_indicator, D.charge_indicator] at h
    change |(V'.map Prod.snd).sum - ((Q.filter fun a => decide (a.1 ∈ S)).map Prod.snd).sum| ≤ _ at h
    simp only [hzero, List.map_nil, List.sum_nil, sub_zero] at h
    have hm := large_sum M (if forward then 1 else -1) (V'.map Prod.snd) (by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      obtain ⟨c, hc, ht, he'⟩ := D.footprint_mem b g v a (List.mem_filter.mp ha).1
      rw [he']
      exact hv c hc b ht)
    simp only [List.length_map] at hm
    exact hm.trans ((show (if forward then 1 else -1) * (V'.map Prod.snd).sum ≤
      |(V'.map Prod.snd).sum| by cases forward <;> simp [le_abs_self, neg_le_abs]).trans h)

-- A first repeated coset closes a shorter interval with one peripheral letter.
-- The opposite colour on that interval has distinct cosets by induction.
private theorem nodup_of_regular (B : ℕ)
    (hb : ∀ b, ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (v : SignedWord A) (hr : D.Regular v) (forward : Bool) (hl : D.Large v (8 * B + 1) forward) :
    ∀ b g, (D.keys b g v).Nodup := by
  classical
  induction v using (measure List.length).wf.induction with
  | h v ih =>
    obtain _ | ⟨a, l⟩ := v
    · simp [keys, footprints]
    intro b g
    have hl' : D.Large l (8 * B + 1) forward := fun c hc => hl c (List.mem_cons_of_mem _ hc)
    have ht := ih l (show l.length < (a :: l).length by simp) (D.regular_infix hr ⟨[a], [], by simp⟩) hl' b (g * signed D.eval a)
    by_cases htag : D.tag a.1 = some b
    · simp only [keys, footprints, htag, if_true, List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, ht⟩
      obtain ⟨u, c, rest, rfl, htag', he⟩ := D.key_occurs b _ l _ h
      let w := a :: u
      have hw : word D.eval w ∈ D.subgroup b := by
        have he' := D.cls_eq.mp he.symm
        change g⁻¹ * (g * signed D.eval a * word D.eval u) ∈ D.subgroup b at he'
        simpa only [w, show word D.eval (a :: u) = signed D.eval a * word D.eval u from rfl,
          mul_assoc, inv_mul_cancel_left] using he'
      obtain ⟨c', hc', he'⟩ := D.encode b _ hw
      have hpre : w <:+: (a :: u ++ c :: rest) := ⟨[], c :: rest, rfl⟩
      have hlen : w.length < (a :: u ++ c :: rest).length := by simp [w]
      have hw' : D.Large w (8 * B + 1) forward := fun x hx => hl x (hpre.sublist.subset hx)
      obtain ⟨k, hcnt, hcost⟩ := D.estimate (!b) B (8 * B + 1) forward (hb (!b))
        w [c'] g (by simpa [word, signed] using he'.symm) hw'
        (ih w hlen (D.regular_infix hr hpre) hw' (!b) g)
      have hz : D.tally (!b) [c'] = 0 := by cases b <;> simp [tally, hc']
      rw [hz, add_zero] at hcnt
      have hpos := hr.2 u a c b ⟨[], rest, by simp [List.append_assoc]⟩ htag htag'
      have heOpp : D.tally (!b) w = D.tally (!b) u := by cases b <;> simp [tally, w, htag]
      have hbal := hr.1 w hpre (!b)
      have hbudget : w.length + [c'].length ≤ 5 * k := by
        simp only [List.length_singleton]
        omega
      have hkp : 0 < k := by omega
      have hh := hcost.trans (mul_le_mul_of_nonneg_left
        (show (w.length : ℤ) + [c'].length ≤ 5 * k by exact_mod_cast hbudget) (by positivity : 0 ≤ (B : ℤ)))
      push_cast at hh
      have hk' : (0 : ℤ) < k := by exact_mod_cast hkp
      have hp : 0 ≤ (B : ℤ) * k := by positivity
      nlinarith
    · simpa only [keys, footprints, htag, if_false] using ht

theorem regular_quasigeodesic (B : ℕ)
    (hb : ∀ b, ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (v q : SignedWord A) (hr : D.Regular v) (forward : Bool) (hl : D.Large v (8 * B + 1) forward)
    (he : word D.eval v = word D.eval q) : v.length ≤ 3 * (q.length + 2) := by
  by_contra! hn
  obtain ⟨k, hcnt, hcost⟩ := D.estimate false B (8 * B + 1) forward (hb false) v q 1 he hl
    (D.nodup_of_regular B hb v hr forward hl false 1)
  have hq : D.tally false q ≤ q.length := List.length_filter_le _ _
  have hbal := hr.1 v ⟨[], [], by simp⟩ false
  have hbudget : v.length + q.length ≤ 8 * k := by omega
  have hkp : 0 < k := by omega
  have hh := hcost.trans (mul_le_mul_of_nonneg_left
    (show (v.length : ℤ) + q.length ≤ 8 * k by exact_mod_cast hbudget) (by positivity : 0 ≤ (B : ℤ)))
  push_cast at hh
  have hk' : (0 : ℤ) < k := by exact_mod_cast hkp
  nlinarith

private theorem footprints_append (b : Bool) (g : G) (l m : SignedWord A) :
    D.footprints b g (l ++ m) =
      D.footprints b g l ++ D.footprints b (g * word D.eval l) m := by
  induction l generalizing g with
  | nil => simp [word, footprints]
  | cons a l ih =>
    by_cases h : D.tag a.1 = some b <;>
      simp [footprints, h, ih, show word D.eval (a :: l) = signed D.eval a * word D.eval l from rfl,
        mul_assoc]

private theorem keys_append (b : Bool) (g : G) (l m : SignedWord A) :
    D.keys b g (l ++ m) = D.keys b g l ++ D.keys b (g * word D.eval l) m := by
  simp [keys, D.footprints_append]

private noncomputable def selected (b : Bool) (S : Finset (G ⧸ D.subgroup b)) (g : G)
    (l : SignedWord A) : List ((G ⧸ D.subgroup b) × ℤ) :=
  (D.footprints b g l).filter fun a => decide (a.1 ∈ S)

private theorem selected_append (b : Bool) (S : Finset (G ⧸ D.subgroup b)) (g : G)
    (l m : SignedWord A) :
    D.selected b S g (l ++ m) =
      D.selected b S g l ++ D.selected b S (g * word D.eval l) m := by
  simp [selected, D.footprints_append, List.filter_append]

private theorem selected_empty (b : Bool) (S : Finset (G ⧸ D.subgroup b)) (g : G)
    (l : SignedWord A) (h : ∀ z ∈ D.keys b g l, z ∉ S) : D.selected b S g l = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro z hz
  simp only [decide_eq_true_eq]
  exact h z.1 (List.mem_map_of_mem hz)

private theorem selected_mass (b : Bool) (S : Finset (G ⧸ D.subgroup b)) (g : G)
    (l : SignedWord A) {M : ℕ} {forward : Bool} (hl : D.Large l M forward) :
    (M : ℤ) * (D.selected b S g l).length ≤
      (if forward then 1 else -1) * ((D.selected b S g l).map Prod.snd).sum := by
  simpa only [List.length_map] using
    (large_sum M (if forward then 1 else -1) ((D.selected b S g l).map Prod.snd) (by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      obtain ⟨c, hc, ht, he⟩ := D.footprint_mem b g l a (List.mem_filter.mp ha).1
      rw [he]
      exact hl c hc b ht))

private theorem selected_compare (b : Bool) (S : Finset (G ⧸ D.subgroup b))
    (B : ℕ)
    (hb : ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (g : G) (l a q z : SignedWord A)
    (he : word D.eval l = word D.eval (a ++ q ++ z))
    (ha : ∀ t ∈ D.keys b g a, t ∉ S)
    (hz : ∀ t ∈ D.keys b (g * word D.eval (a ++ q)) z, t ∉ S) :
    |((D.selected b S g l).map Prod.snd).sum -
      ((D.selected b S (g * word D.eval a) q).map Prod.snd).sum| ≤
      (B : ℤ) * (l.length + a.length + q.length + z.length) := by
  have h := hb l (a ++ q ++ z) he (D.indicator b S) g
  rw [D.charge_indicator, D.charge_indicator] at h
  change |((D.selected b S g l).map Prod.snd).sum -
    ((D.selected b S g (a ++ q ++ z)).map Prod.snd).sum| ≤ _ at h
  rw [D.selected_append, D.selected_append, D.selected_empty b S g a ha,
    D.selected_empty b S _ z hz] at h
  simpa [add_assoc] using h

private theorem opposite_or_missed (b : Bool) (S : Finset (G ⧸ D.subgroup b))
    (g g' : G) (l q : SignedWord A) (M : ℕ) (forward : Bool) (C : ℤ)
    (hl : D.Large l M forward)
    (hq : D.Large q M (!forward) ∨ D.selected b S g' q = [])
    (hc : |((D.selected b S g l).map Prod.snd).sum -
      ((D.selected b S g' q).map Prod.snd).sum| ≤ C) :
    (M : ℤ) * (D.selected b S g l).length ≤ C := by
  have hL := D.selected_mass b S g l hl
  have hQ : (if forward then 1 else -1) * ((D.selected b S g' q).map Prod.snd).sum ≤ 0 := by
    rcases hq with hq | hq
    · have hx := D.selected_mass b S g' q hq
      have hnon : (0 : ℤ) ≤ (M : ℤ) * (D.selected b S g' q).length := by positivity
      have hy := hnon.trans hx
      cases forward <;> simp at hy ⊢ <;> omega
    · simp [hq]
  refine hL.trans (?_ : _ ≤ C)
  cases forward
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hQ ⊢
    exact (show -((D.selected b S g l).map Prod.snd).sum ≤
      -(((D.selected b S g l).map Prod.snd).sum -
        ((D.selected b S g' q).map Prod.snd).sum) by omega).trans ((neg_le_abs _).trans hc)
  · simp only [↓reduceIte, one_mul] at hQ ⊢
    exact (show ((D.selected b S g l).map Prod.snd).sum ≤
      ((D.selected b S g l).map Prod.snd).sum -
        ((D.selected b S g' q).map Prod.snd).sum by omega).trans ((le_abs_self _).trans hc)

private theorem selected_card (b : Bool) (S : Finset (G ⧸ D.subgroup b))
    (g : G) (l : SignedWord A) (hn : (D.keys b g l).Nodup) :
    (D.selected b S g l).length = ((D.keys b g l).toFinset ∩ S).card := by
  have hkeys : (D.selected b S g l).map Prod.fst =
      (D.keys b g l).filter (fun t => decide (t ∈ S)) := by
    simp only [keys, selected, List.filter_map, Function.comp_def]
  have heq : ((D.selected b S g l).map Prod.fst).toFinset =
      (D.keys b g l).toFinset ∩ S := by
    rw [hkeys]
    ext t
    simp
  have hnodup : ((D.selected b S g l).map Prod.fst).Nodup := by
    rw [hkeys]
    exact hn.filter _
  rw [← heq, List.toFinset_card_of_nodup hnodup, List.length_map]

private theorem excluded_card (b : Bool) (g : G) (l a z : SignedWord A)
    (gz : G) (hn : (D.keys b g l).Nodup) :
    D.tally b l ≤
      (D.selected b ((D.keys b g l).toFinset \ ((D.keys b g a).toFinset ∪
        (D.keys b gz z).toFinset)) g l).length + a.length + z.length := by
  classical
  let U := (D.keys b g l).toFinset
  let A₀ := (D.keys b g a).toFinset
  let Z₀ := (D.keys b gz z).toFinset
  have hsel : (D.selected b (U \ (A₀ ∪ Z₀)) g l).length = (U \ (A₀ ∪ Z₀)).card := by
    rw [D.selected_card b _ g l hn, show (D.keys b g l).toFinset = U from rfl]
    exact congrArg Finset.card (Finset.inter_eq_right.mpr Finset.sdiff_subset)
  have hcover : U ⊆ U \ (A₀ ∪ Z₀) ∪ (A₀ ∪ Z₀) := by
    intro t ht
    by_cases hm : t ∈ A₀ ∪ Z₀
    · exact Finset.mem_union_right _ hm
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, hm⟩)
  have hU : U.card = D.tally b l := by
    simpa [U, D.keys_length] using List.toFinset_card_of_nodup hn
  have hA : A₀.card ≤ a.length :=
    (List.toFinset_card_le (l := D.keys b g a)).trans
      (by rw [D.keys_length]; exact List.length_filter_le _ _)
  have hZ : Z₀.card ≤ z.length :=
    (List.toFinset_card_le (l := D.keys b gz z)).trans
      (by rw [D.keys_length]; exact List.length_filter_le _ _)
  have union₁ := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have union₂ := Finset.card_union_le A₀ Z₀
  change D.tally b l ≤ (D.selected b (U \ (A₀ ∪ Z₀)) g l).length + a.length + z.length
  rw [hsel, ← hU]
  omega

private theorem equal_direction (b : Bool) (B M : ℕ) (g : G) (l a q z : SignedWord A)
    (forward forward' : Bool)
    (hb : ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (hl : D.Large l M forward) (hq : D.Large q M forward')
    (hn : (D.keys b g l).Nodup) (he : word D.eval l = word D.eval (a ++ q ++ z))
    (hbudget : B * (l.length + a.length + q.length + z.length) <
      M * (D.tally b l - (a.length + z.length))) :
    forward = forward' := by
  classical
  by_contra hne
  have hsign : forward' = !forward := by cases forward <;> cases forward' <;> simp_all
  subst forward'
  let gz := g * word D.eval (a ++ q)
  let S := (D.keys b g l).toFinset \ ((D.keys b g a).toFinset ∪ (D.keys b gz z).toFinset)
  have ha : ∀ t ∈ D.keys b g a, t ∉ S := by
    intro t ht hs
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ (List.mem_toFinset.mpr ht))
  have hz : ∀ t ∈ D.keys b gz z, t ∉ S := by
    intro t ht hs
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr ht))
  have hcount := D.excluded_card b g l a z gz hn
  have hbound := D.opposite_or_missed b S g (g * word D.eval a) l q M forward _
    hl (Or.inl hq) (D.selected_compare b S B hb g l a q z he ha hz)
  have hn' : D.tally b l - (a.length + z.length) ≤ (D.selected b S g l).length := by
    change D.tally b l ≤ (D.selected b S g l).length + a.length + z.length at hcount
    omega
  have hbound' : M * (D.selected b S g l).length ≤
    B * (l.length + a.length + q.length + z.length) := by exact_mod_cast hbound
  exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_left M hn').trans hbound')) hbudget

private theorem short_gap_keys (B M : ℕ) (hM : 14 * B + 1 ≤ M)
    (hb : ∀ b, ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (g : G) (l q : SignedWord A) (hl : D.Regular l) {forward : Bool}
    (hL : D.Large l M forward) (hq : q.length ≤ 2) (he : word D.eval l = word D.eval q) :
    ∀ b, ∀ t ∈ D.keys b g l, t ∈ D.keys b g q := by
  classical
  have hsmall : l.length ≤ 12 := by
    have hL' : D.Large l (8 * B + 1) forward := by
      intro a ha b htag
      exact (show ((8 * B + 1 : ℕ) : ℤ) ≤ (M : ℤ) by exact_mod_cast (show 8 * B + 1 ≤ M by omega)).trans
        (hL a ha b htag)
    have h := D.regular_quasigeodesic B hb l q hl forward hL' he
    omega
  intro b t ht
  by_contra hnot
  let S : Finset (G ⧸ D.subgroup b) := {t}
  have hmiss : ∀ k ∈ D.keys b g q, k ∉ S := by
    intro k hk
    simpa [S] using (show k ≠ t by rintro rfl; exact hnot hk)
  have hq0 := D.selected_empty b S g q hmiss
  obtain ⟨e, he₀, he₁⟩ := List.mem_map.mp ht
  have hmem : e ∈ D.selected b S g l := by
    simp [selected, he₀, he₁, S]
  have hpos : 1 ≤ (D.selected b S g l).length := List.length_pos_of_mem hmem
  have hcmp := hb b l q he (D.indicator b S) g
  rw [D.charge_indicator, D.charge_indicator] at hcmp
  have hbound := D.opposite_or_missed b S g g l q M forward _ hL (Or.inr hq0) hcmp
  have hbound' : M * (D.selected b S g l).length ≤ B * (l.length + q.length) := by
    exact_mod_cast hbound
  have hlo := Nat.mul_le_mul_left M hpos
  have hhi := Nat.mul_le_mul_left B (show l.length + q.length ≤ 14 by omega)
  rw [Nat.mul_comm B 14] at hhi
  omega

private def marked (g : G) : SignedWord A → List (G × (A × Bool))
  | [] => []
  | e :: l => (g, e) :: marked (g * signed D.eval e) l

private theorem marked_length (g : G) (l : SignedWord A) : (D.marked g l).length = l.length := by
  induction l generalizing g with
  | nil => rfl
  | cons e l ih => simp [marked, ih]

private theorem marked_append (g : G) (l q : SignedWord A) :
    D.marked g (l ++ q) = D.marked g l ++ D.marked (g * word D.eval l) q := by
  induction l generalizing g with
  | nil => simp [marked, word]
  | cons e l ih => simp [marked, ih, show word D.eval (e :: l) = signed D.eval e * word D.eval l from rfl, mul_assoc]

private theorem marked_mem (g : G) (l : SignedWord A) {e : G × (A × Bool)}
    (he : e ∈ D.marked g l) :
    ∃ p q : SignedWord A, l = p ++ e.2 :: q ∧ e.1 = g * word D.eval p := by
  induction l generalizing g with
  | nil => simp [marked] at he
  | cons a l ih =>
    simp only [marked, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨[], l, rfl, by simp [word]⟩
    · obtain ⟨p, q, h, hg⟩ := ih _ he
      refine ⟨a :: p, q, by simp [h], ?_⟩
      change e.1 = g * (signed D.eval a * word D.eval p)
      simpa only [mul_assoc] using hg

private theorem marked_keys (b : Bool) (g : G) (l : SignedWord A) :
    (D.marked g l).filterMap (fun a => if D.tag a.2.1 = some b then some (D.cls b a.1) else none) =
      D.keys b g l := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih => by_cases h : D.tag a.1 = some b <;> simp [marked, keys, footprints, h, ih]

private noncomputable def badMark (Sf : Finset (G ⧸ D.subgroup false))
    (St : Finset (G ⧸ D.subgroup true)) (e : G × (A × Bool)) : Bool :=
  match D.tag e.2.1 with
  | none => true
  | some false => decide (D.cls false e.1 ∈ Sf)
  | some true => decide (D.cls true e.1 ∈ St)

private theorem badMark_count (Sf : Finset (G ⧸ D.subgroup false))
    (St : Finset (G ⧸ D.subgroup true)) (g : G) (l : SignedWord A) :
    ((D.marked g l).filter (D.badMark Sf St)).length + D.tally false l + D.tally true l =
      l.length + (D.selected false Sf g l).length + (D.selected true St g l).length := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih =>
    have h := ih (g * signed D.eval a)
    rcases htag : D.tag a.1 with _ | (_ | _)
    · simp only [marked, List.filter_cons, badMark, htag, ↓reduceIte, List.length_cons,
        tally, beq_iff_eq, reduceCtorEq, decide_false, selected, footprints] at h ⊢
      omega
    · by_cases hm : D.cls false g ∈ Sf <;>
        simp [marked, badMark, htag, hm, tally, selected, footprints] at h ⊢ <;> omega
    · by_cases hm : D.cls true g ∈ St <;>
        simp [marked, badMark, htag, hm, tally, selected, footprints] at h ⊢ <;> omega

private theorem missing_count (b : Bool) (B M : ℕ) (g : G) (l a q z : SignedWord A)
    (forward : Bool)
    (hb : ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (hl : D.Large l M forward) (hn : (D.keys b g l).Nodup)
    (he : word D.eval l = word D.eval (a ++ q ++ z)) :
    let S₀ := (D.keys b g l).toFinset \ (D.keys b (g * word D.eval a) q).toFinset
    ∃ m : ℕ, (D.selected b S₀ g l).length ≤ m + a.length + z.length ∧
      M * m ≤ B * (l.length + a.length + q.length + z.length) := by
  classical
  intro S₀
  let gz := g * word D.eval (a ++ q)
  let A₀ := (D.keys b g a).toFinset
  let Z₀ := (D.keys b gz z).toFinset
  let S := S₀ \ (A₀ ∪ Z₀)
  have ha : ∀ t ∈ D.keys b g a, t ∉ S := by
    intro t ht hs
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ (List.mem_toFinset.mpr ht))
  have hz : ∀ t ∈ D.keys b gz z, t ∉ S := by
    intro t ht hs
    exact (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr ht))
  have hq : ∀ t ∈ D.keys b (g * word D.eval a) q, t ∉ S := by
    intro t ht hs
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hs).1).2 (List.mem_toFinset.mpr ht)
  have hq0 := D.selected_empty b S _ q hq
  have hc := D.opposite_or_missed b S g (g * word D.eval a) l q M forward _
    hl (Or.inr hq0) (D.selected_compare b S B hb g l a q z he ha hz)
  refine ⟨(D.selected b S g l).length, ?_, by exact_mod_cast hc⟩
  have hbound (T : Finset (G ⧸ D.subgroup b)) (hT : T ⊆ (D.keys b g l).toFinset) :
      (D.selected b T g l).length = T.card := by
    rw [D.selected_card b T g l hn, Finset.inter_eq_right.mpr hT]
  rw [hbound S₀ Finset.sdiff_subset, hbound S (Finset.sdiff_subset.trans Finset.sdiff_subset)]
  have hcover : S₀ ⊆ S ∪ (A₀ ∪ Z₀) := by
    intro t ht
    by_cases ht₀ : t ∈ A₀ ∪ Z₀
    · exact Finset.mem_union_right _ ht₀
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ht, ht₀⟩)
  have hsub := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have hAZ := Finset.card_union_le A₀ Z₀
  have hA : A₀.card ≤ a.length :=
    (List.toFinset_card_le (l := D.keys b g a)).trans
      (by rw [D.keys_length]; exact List.length_filter_le _ _)
  have hZ : Z₀.card ≤ z.length :=
    (List.toFinset_card_le (l := D.keys b gz z)).trans
      (by rw [D.keys_length]; exact List.length_filter_le _ _)
  omega

private theorem large_multiplier (B M p m : ℕ) (hM : 200 * B + 1 ≤ M)
    (h : M * m ≤ B * (3 * p)) : 200 * m ≤ 3 * p := by
  by_cases hB : B = 0
  · subst B
    simp only [zero_mul, Nat.le_zero, Nat.mul_eq_zero] at h
    rcases h with rfl | rfl <;> omega
  · have hh := (Nat.mul_le_mul_right m (show 200 * B ≤ M by omega)).trans h
    rw [Nat.mul_comm 200 B, Nat.mul_assoc] at hh
    exact Nat.le_of_mul_le_mul_left hh (Nat.pos_of_ne_zero hB)

private theorem long_matching_budget (B M : ℕ) (g : G) (l a q z : SignedWord A)
    (forward : Bool)
    (hb : ∀ b, ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (hr : D.Regular l) (hl : D.Large l M forward)
    (hM : 200 * B + 1 ≤ M) (he : word D.eval l = word D.eval (a ++ q ++ z))
    (hq : q.length ≤ l.length) (hbig : 100 * (a.length + z.length + 1) ≤ l.length) :
    let S (b : Bool) := (D.keys b g l).toFinset \ (D.keys b (g * word D.eval a) q).toFinset
    7 * (((D.marked g l).filter (D.badMark (S false) (S true))).length + 1) ≤ l.length := by
  classical
  intro S
  have hl' : D.Large l (8 * B + 1) forward := by
    intro e he b ht
    exact (show ((8 * B + 1 : ℕ) : ℤ) ≤ (M : ℤ) by exact_mod_cast (show 8 * B + 1 ≤ M by omega)).trans
      (hl e he b ht)
  have hN := D.nodup_of_regular B hb l hr forward hl'
  have hbudget : l.length + a.length + q.length + z.length ≤ 3 * l.length := by omega
  have hbound (b : Bool) := D.missing_count b B M g l a q z forward (hb b) hl (hN b g) he
  obtain ⟨m₀, hm₀, hc₀⟩ := hbound false
  obtain ⟨m₁, hm₁, hc₁⟩ := hbound true
  have hp₀ := large_multiplier B M l.length m₀ hM (hc₀.trans (Nat.mul_le_mul_left B hbudget))
  have hp₁ := large_multiplier B M l.length m₁ hM (hc₁.trans (Nat.mul_le_mul_left B hbudget))
  have hh := D.badMark_count (S false) (S true) g l
  have hreg₀ := hr.1 l (List.infix_refl l) false
  have hreg₁ := hr.1 l (List.infix_refl l) true
  change (D.selected false (S false) g l).length ≤ m₀ + a.length + z.length at hm₀
  change (D.selected true (S true) g l).length ≤ m₁ + a.length + z.length at hm₁
  omega

private theorem exists_good_run {A : Type} (ok : A → Bool) (d : ℕ) (hd : 0 < d)
    (l : List A) (hlen : d * ((l.filter fun a => !(ok a)).length + 1) ≤ l.length) :
    ∃ p w q : List A, l = p ++ w ++ q ∧ w.length = d ∧ ∀ a ∈ w, ok a = true := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    let w := l.take d
    let q := l.drop d
    have hle : d ≤ l.length := by
      calc
        d ≤ d * ((l.filter fun a => !(ok a)).length + 1) := by
          simpa using Nat.mul_le_mul_left d (Nat.succ_le_succ (Nat.zero_le _))
        _ ≤ l.length := hlen
    have hw : w.length = d := by simp [w, hle]
    have hsplit : w ++ q = l := List.take_append_drop d l
    by_cases hg : ∀ a ∈ w, ok a = true
    · exact ⟨[], w, q, by simp [hsplit], hw, hg⟩
    · push Not at hg
      obtain ⟨a, ha, hbad⟩ := hg
      have hbad' : a ∈ w.filter (fun a => !(ok a)) := by simp [ha, hbad]
      have hbadw : 1 ≤ (w.filter (fun a => !(ok a))).length :=
        List.length_pos_of_mem hbad'
      have hq : q.length < l.length := by
        have he := congrArg List.length hsplit
        simp only [List.length_append, hw] at he
        omega
      have hlen' : d * ((q.filter fun a => !(ok a)).length + 1) ≤ q.length := by
        rw [← hsplit, List.filter_append, List.length_append, List.length_append,
          hw, show (w.filter (fun a => !(ok a))).length +
            (q.filter (fun a => !(ok a))).length + 1 =
            ((q.filter (fun a => !(ok a))).length + 1) +
              (w.filter (fun a => !(ok a))).length by omega, Nat.mul_add] at hlen
        have hbase : d ≤ d * (w.filter (fun a => !(ok a))).length := by
          simpa using Nat.mul_le_mul_left d hbadw
        omega
      obtain ⟨p, u, r, hsplit', hlen', hgood⟩ := ih q hq hlen'
      exact ⟨w ++ p, u, r, by rw [← hsplit, hsplit']; simp [List.append_assoc], hlen', hgood⟩

private theorem marked_map (g : G) (l : SignedWord A) :
    (D.marked g l).map Prod.snd = l := by
  induction l generalizing g with
  | nil => rfl
  | cons e l ih => simp [marked, ih]

private theorem matched_run (g g' : G) (l q : SignedWord A)
    (d : ℕ) (hd : 0 < d)
    (hbudget : let S (b : Bool) := (D.keys b g l).toFinset \ (D.keys b g' q).toFinset
      d * (((D.marked g l).filter (D.badMark (S false) (S true))).length + 1) ≤ l.length) :
    ∃ p w r : SignedWord A, l = p ++ w ++ r ∧ w.length = d ∧
      ∀ a e z, w = a ++ e :: z →
        ∃ b, D.tag e.1 = some b ∧ D.cls b (g * word D.eval (p ++ a)) ∈ D.keys b g' q := by
  classical
  let S (b : Bool) := (D.keys b g l).toFinset \ (D.keys b g' q).toFinset
  have hbudget' : d * (((D.marked g l).filter fun e => !(!D.badMark (S false) (S true) e)).length + 1) ≤
      (D.marked g l).length := by
    simpa [D.marked_length] using hbudget
  obtain ⟨p, w, r, hsplit, hwlen, hgood⟩ :=
    exists_good_run (fun e => !D.badMark (S false) (S true) e) d hd (D.marked g l) hbudget'
  let p₀ := p.map Prod.snd
  let w₀ := w.map Prod.snd
  let r₀ := r.map Prod.snd
  have hl : l = p₀ ++ w₀ ++ r₀ := by
    simpa [D.marked_map, p₀, w₀, r₀] using congrArg (List.map Prod.snd) hsplit
  refine ⟨p₀, w₀, r₀, hl, by simpa [w₀] using hwlen, ?_⟩
  have hh : D.marked g (p₀ ++ (w₀ ++ r₀)) = p ++ (w ++ r) := by
    rw [← List.append_assoc, ← hl, hsplit, List.append_assoc]
  rw [D.marked_append, D.marked_append] at hh
  have hmid := List.append_inj_right hh (by simp [D.marked_length, p₀])
  have hw : D.marked (g * word D.eval p₀) w₀ = w :=
    List.append_inj_left hmid (by simp [D.marked_length, w₀])
  intro a e z ha
  let x := g * word D.eval (p₀ ++ a)
  have hx : (x, e) ∈ w := by
    rw [← hw, ha, D.marked_append]
    simp [x, word_append, mul_assoc, marked]
  have hgoodx := hgood (x, e) hx
  rcases htag : D.tag e.1 with _ | b
  · simp [badMark, htag] at hgoodx
  refine ⟨b, rfl, ?_⟩
  have hx₀ : (x, e) ∈ D.marked g l := hsplit.symm ▸ List.mem_append.mpr
    (Or.inl (List.mem_append.mpr (Or.inr hx)))
  have hxk : D.cls b x ∈ D.keys b g l := by
    rw [← D.marked_keys]
    exact List.mem_filterMap.mpr ⟨(x, e), hx₀, by simp [htag]⟩
  have hbad : D.cls b x ∉ S b := by cases b <;> simpa [badMark, htag] using hgoodx
  by_contra hmiss
  apply hbad
  exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hxk, by simpa using hmiss⟩

private theorem bridge_gap (B M : ℕ) (hM : 14 * B + 1 ≤ M)
    (hb : ∀ b, ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (g o : G) (e f : A × Bool) (q : SignedWord A) (c : Bool)
    (he : D.tag e.1 = some c) (hf : D.tag f.1 = some (!c)) (hem : signed D.eval e ∈ D.subgroup c)
    (hreg : D.Regular q) {forward : Bool} (hL : D.Large q M forward)
    (hN : ∀ b, (D.keys b g (e :: q ++ [f])).Nodup)
    (hleft : (g * signed D.eval e)⁻¹ * o ∈ D.subgroup c)
    (hright : o⁻¹ * (g * signed D.eval e * word D.eval q) ∈ D.subgroup (!c)) :
    ∀ a ∈ q, D.tag a.1 = none := by
  let l := g * signed D.eval e
  let r := l * word D.eval q
  obtain ⟨s, hs, hsval⟩ := D.encode c (l⁻¹ * o) hleft
  obtain ⟨t, ht, htval⟩ := D.encode (!c) (o⁻¹ * r) hright
  have hlo : l * signed D.eval s = o := by rw [hsval]; group
  have heq : word D.eval q = word D.eval [s, t] := by
    change word D.eval q = signed D.eval s * (signed D.eval t * 1)
    rw [mul_one, hsval, htval]
    dsimp [r]
    group
  have hkeys := D.short_gap_keys B M hM hb l q [s, t] hreg hL (by simp) heq
  have hd : (!c) ≠ c := by cases c <;> simp
  have hd' : c ≠ !c := Ne.symm hd
  have hls : D.cls c l = D.cls c g :=
    (D.cls_eq.mpr (by change g⁻¹ * (g * signed D.eval e) ∈ _; simpa using hem)).symm
  have hrs : D.cls (!c) o = D.cls (!c) r := D.cls_eq.mpr hright
  have hsingle (b : Bool) (p : G) (a : A × Bool) :
      D.keys b p [a] = if D.tag a.1 = some b then [D.cls b p] else [] := by
    by_cases h : D.tag a.1 = some b <;> simp [keys, footprints, h]
  have hqleft : D.keys c g (e :: q ++ [f]) = D.cls c g :: D.keys c l q := by
    change D.keys c g ([e] ++ q ++ [f]) = _
    rw [D.keys_append c g ([e] ++ q) [f], D.keys_append c g [e] q, hsingle, hsingle]
    simp [he, hf, hd, l, show word D.eval [e] = signed D.eval e * 1 from rfl]
  have hqright : D.keys (!c) g (e :: q ++ [f]) = D.keys (!c) l q ++ [D.cls (!c) r] := by
    change D.keys (!c) g ([e] ++ q ++ [f]) = _
    rw [D.keys_append (!c) g ([e] ++ q) [f], D.keys_append (!c) g [e] q,
      hsingle, hsingle, word_append]
    simp [he, hf, hd', l, r, mul_assoc, show word D.eval [e] = signed D.eval e * 1 from rfl]
  have hsleft : D.keys c l [s, t] = [D.cls c g] := by
    change D.keys c l ([s] ++ [t]) = _
    rw [D.keys_append, hsingle, hsingle]
    simp [hs, ht, hd, hls]
  have hsright : D.keys (!c) l [s, t] = [D.cls (!c) r] := by
    change D.keys (!c) l ([s] ++ [t]) = _
    rw [D.keys_append, hsingle, hsingle]
    simp [hs, ht, hd', hrs, hlo, show word D.eval [s] = signed D.eval s * 1 from rfl]
  have hnleft : D.keys c l q = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have h := hN c
    rw [hqleft, List.nodup_cons] at h
    have hk' := hkeys c k hk
    simp [hsleft] at hk'
    exact h.1 (hk' ▸ hk)
  have hnright : D.keys (!c) l q = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k hk
    have h := hN (!c)
    rw [hqright] at h
    have hk' := hkeys (!c) k hk
    rw [hsright] at hk'
    exact List.disjoint_left.mp h.disjoint hk hk'
  have hn (b : Bool) : D.keys b l q = [] := by
    cases c <;> cases b <;> first | exact hnleft | exact hnright
  intro a ha
  rcases htag : D.tag a.1 with _ | b
  · rfl
  · have h : 0 < D.tally b q :=
      List.length_pos_of_mem (show a ∈ q.filter (fun a => D.tag a.1 == some b) by simp [ha, htag])
    have hs := D.keys_length b l q
    rw [hn b] at hs
    simp at hs
    omega

private theorem marked_get (g : G) (l : SignedWord A) (i : ℕ) (hi : i < l.length) :
    (D.marked g l)[i]'(by rw [D.marked_length]; exact hi) =
      (g * word D.eval (l.take i), l[i]) := by
  induction l generalizing g i with
  | nil => simp at hi
  | cons e l ih =>
    cases i with
    | zero => simp [marked, word]
    | succ i =>
      have h := ih (g * signed D.eval e) i (by simpa using hi)
      simpa [marked, mul_assoc, List.take_succ_cons,
        show word D.eval (e :: l.take i) =
          signed D.eval e * word D.eval (l.take i) from rfl] using h

private theorem key_position_mem (b : Bool) (g : G) (l : SignedWord A)
    (i : ℕ) (hi : i < l.length) (ht : D.tag l[i].1 = some b) :
    D.cls b (g * word D.eval (l.take i)) ∈ D.keys b g l := by
  rw [← D.marked_keys]
  exact List.mem_filterMap.mpr ⟨_, List.getElem_mem (by rw [D.marked_length]; exact hi),
    by rw [D.marked_get g l i hi]; simp [ht]⟩

private theorem key_position_inj (b : Bool) (g : G) (l : SignedWord A)
    (hn : (D.keys b g l).Nodup)
    (i j : ℕ) (hi : i < l.length) (hj : j < l.length)
    (hti : D.tag l[i].1 = some b) (htj : D.tag l[j].1 = some b)
    (he : D.cls b (g * word D.eval (l.take i)) = D.cls b (g * word D.eval (l.take j))) :
    i = j := by
  rw [← D.marked_keys] at hn
  have hp := List.pairwise_filterMap.mp hn
  have hdiff (i j : ℕ) (hi : i < l.length) (hj : j < l.length) (hlt : i < j)
      (hti : D.tag l[i].1 = some b) (htj : D.tag l[j].1 = some b) :
      D.cls b (g * word D.eval (l.take i)) ≠ D.cls b (g * word D.eval (l.take j)) := by
    have hh := List.pairwise_iff_getElem.mp hp i j
      (by rw [D.marked_length]; exact hi) (by rw [D.marked_length]; exact hj) hlt
    rw [D.marked_get g l i hi, D.marked_get g l j hj] at hh
    exact hh _ (by simp [hti]) _ (by simp [htj])
  rcases lt_trichotomy i j with h | h | h
  · exact (hdiff i j hi hj h hti htj he).elim
  · exact h
  · exact (hdiff j i hj hi h htj hti he.symm).elim

private theorem key_position_exists (b : Bool) (g : G) (l : SignedWord A)
    (k : G ⧸ D.subgroup b) (h : k ∈ D.keys b g l) :
    ∃ (i : ℕ) (hi : i < l.length), D.tag l[i].1 = some b ∧
      D.cls b (g * word D.eval (l.take i)) = k := by
  obtain ⟨p, e, q, rfl, htag, he⟩ := D.key_occurs b g l k h
  refine ⟨p.length, by simp, ?_, ?_⟩
  · simpa using htag
  · simpa using he

private theorem take_index_gap (l : List A) {i j : ℕ}
    (hij : i < j) (hj : j < l.length) :
    l.take j = l.take i ++ l[i]'(hij.trans hj) :: ((l.take j).drop (i + 1)) := by
  calc
    l.take j = ((l.take j).take (i + 1)) ++ ((l.take j).drop (i + 1)) :=
      (List.take_append_drop _ _).symm
    _ = _ := by
      rw [List.take_take, min_eq_left (show i + 1 ≤ j by omega)]
      rw [← List.take_append_getElem (hij.trans hj), List.append_assoc, List.singleton_append]

private theorem bridge_gap_index (B M : ℕ) (hM : 14 * B + 1 ≤ M)
    (hb : ∀ b, ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (g o : G) (l : SignedWord A) (c : Bool) (i j : ℕ)
    (hij : i < j) (hj : j < l.length) (ht₁ : D.tag (l[i]'(hij.trans hj)).1 = some c)
    (ht₂ : D.tag l[j].1 = some (!c))
    (hmem : signed D.eval (l[i]'(hij.trans hj)) ∈ D.subgroup c)
    (hr : D.Regular l) {forward : Bool} (hL : D.Large l M forward)
    (hN : ∀ (b : Bool) (g : G), (D.keys b g l).Nodup)
    (hleft : (g * word D.eval (l.take (i + 1)))⁻¹ * o ∈ D.subgroup c)
    (hright : o⁻¹ * (g * word D.eval (l.take j)) ∈ D.subgroup (!c)) :
    ∀ a ∈ ((l.take j).drop (i + 1)), D.tag a.1 = none := by
  let q := (l.take j).drop (i + 1)
  have hi := hij.trans hj
  let p := l.take i
  let e := l[i]
  let f := l[j]
  let r := l.drop (j + 1)
  have htake : l.take j = p ++ e :: q := take_index_gap l hij hj
  have hsplit : l = p ++ (e :: q ++ [f]) ++ r := by
    calc
      l = l.take (j + 1) ++ r := (List.take_append_drop _ _).symm
      _ = _ := by rw [← List.take_append_getElem hj, htake]; simp [List.append_assoc, f]
  have hsub : q <:+: l := ⟨p ++ [e], [f] ++ r, by simpa [List.append_assoc] using hsplit.symm⟩
  apply D.bridge_gap B M hM hb (g * word D.eval p) o e f q c ht₁ ht₂ hmem
    (D.regular_infix hr hsub) (fun a ha => hL a (hsub.sublist.subset ha)) _ _ _
  · intro b
    have h := hN b g
    rw [hsplit, D.keys_append b g (p ++ (e :: q ++ [f])) r, D.keys_append b g p] at h
    exact h.of_append_left.of_append_right
  · rw [← List.take_append_getElem hi, word_append] at hleft
    simpa [p, e, show word D.eval [e] = signed D.eval e * 1 from rfl, ← mul_assoc] using hleft
  · rw [htake, word_append] at hright
    simpa [show word D.eval (e :: q) = signed D.eval e * word D.eval q from rfl,
      mul_assoc] using hright

private def Near (none : ℕ → Prop) (i j : ℕ) : Prop :=
  ∀ k, min i j < k → k < max i j → none k

private theorem Near.symm {none : ℕ → Prop} {i j : ℕ} (h : Near none i j) : Near none j i := by
  simpa [Near, min_comm, max_comm] using h

private theorem no_turn {none : ℕ → Prop} {a b c : ℕ} (hab : a < b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : ¬ none a) (hc : ¬ none c)
    (hnab : Near none a b) (hnbc : Near none b c) : b < c := by
  by_contra h
  have hcb : c < b := by omega
  rcases lt_or_gt_of_ne hac with h | h
  · exact hc (hnab c (by omega) (by omega))
  · exact ha (hnbc a (by omega) (by omega))

private theorem increasing_six {none : ℕ → Prop} {a b c d e f : ℕ}
    (hab : a < b) (hbc : b ≠ c) (hcd : c ≠ d) (hde : d ≠ e) (hef : e ≠ f)
    (hac : a ≠ c) (hbd : b ≠ d) (hce : c ≠ e) (hdf : d ≠ f)
    (ha : ¬ none a) (hb : ¬ none b) (hc : ¬ none c) (hd : ¬ none d)
    (he : ¬ none e) (hf : ¬ none f)
    (hnab : Near none a b) (hnbc : Near none b c) (hncd : Near none c d)
    (hnde : Near none d e) (hnef : Near none e f) :
    b < c ∧ c < d ∧ d < e ∧ e < f := by
  have h₁ := no_turn hab hac hbc ha hc hnab hnbc
  have h₂ := no_turn h₁ hbd hcd hb hd hnbc hncd
  have h₃ := no_turn h₂ hce hde hc he hncd hnde
  exact ⟨h₁, h₂, h₃, no_turn h₃ hdf hef hd hf hnde hnef⟩

private theorem no_two_gaps {none : ℕ → Prop} {a b c d e f : ℕ}
    (h : ∀ i j, none i → none j → i = j)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (hnab : Near none a b) (hnbc : Near none b c) (hnde : Near none d e) (hnef : Near none e f) :
    (b = a + 1 ∧ c = b + 1) ∨ (e = d + 1 ∧ f = e + 1) := by
  by_contra hn
  have h₁ : ∃ i, a < i ∧ i < c ∧ none i := by
    by_cases hgap : b = a + 1
    · refine ⟨b + 1, by omega, by omega, hnbc _ (by omega) (by omega)⟩
    · exact ⟨a + 1, by omega, by omega, hnab _ (by omega) (by omega)⟩
  have h₂ : ∃ i, d < i ∧ i < f ∧ none i := by
    by_cases hgap : e = d + 1
    · refine ⟨e + 1, by omega, by omega, hnef _ (by omega) (by omega)⟩
    · exact ⟨d + 1, by omega, by omega, hnde _ (by omega) (by omega)⟩
  obtain ⟨i, _, hi, hni⟩ := h₁
  obtain ⟨j, hj, _, hnj⟩ := h₂
  have hij := h i j hni hnj
  omega

private theorem no_turn_rev {none : ℕ → Prop} {a b c : ℕ} (hab : b < a) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : ¬ none a) (hc : ¬ none c)
    (hnab : Near none a b) (hnbc : Near none b c) : c < b := by
  by_contra h
  have hcb : b < c := by omega
  rcases lt_or_gt_of_ne hac with h | h
  · exact ha (hnbc a (by omega) (by omega))
  · exact hc (hnab c (by omega) (by omega))

private theorem six_window {none : ℕ → Prop} (f : Fin 6 → ℕ)
    (hf : Function.Injective f) (hno : ∀ k, ¬ none (f k))
    (hn : ∀ i j, none i → none j → i = j)
    (ha : ∀ k : Fin 5, Near none (f k.castSucc) (f k.succ)) :
    ∃ t : Fin 4,
      (f ⟨t + 1, by omega⟩ = f ⟨t, by omega⟩ + 1 ∧
        f ⟨t + 2, by omega⟩ = f ⟨t + 1, by omega⟩ + 1) ∨
      (f ⟨t, by omega⟩ = f ⟨t + 1, by omega⟩ + 1 ∧
        f ⟨t + 1, by omega⟩ = f ⟨t + 2, by omega⟩ + 1) := by
  have hne (a b : Fin 6) (h : a ≠ b) : f a ≠ f b := fun hf' => h (hf hf')
  have h₀ : Near none (f 0) (f 1) := ha 0
  have h₁ : Near none (f 1) (f 2) := ha 1
  have h₂ : Near none (f 2) (f 3) := ha 2
  have h₃ : Near none (f 3) (f 4) := ha 3
  have h₄ : Near none (f 4) (f 5) := ha 4
  rcases lt_or_gt_of_ne (hne 0 1 (by decide)) with h | h
  · obtain ⟨hbc, hcd, hde, hef⟩ :=
      increasing_six h (hne 1 2 (by decide)) (hne 2 3 (by decide)) (hne 3 4 (by decide))
        (hne 4 5 (by decide)) (hne 0 2 (by decide)) (hne 1 3 (by decide)) (hne 2 4 (by decide))
        (hne 3 5 (by decide)) (hno 0) (hno 1) (hno 2) (hno 3) (hno 4) (hno 5) h₀ h₁ h₂ h₃ h₄
    rcases no_two_gaps hn h hbc hcd hde hef h₀ h₁ h₃ h₄ with h | h
    · exact ⟨0, Or.inl h⟩
    · exact ⟨3, Or.inl h⟩
  · have hbc := no_turn_rev h (hne 0 2 (by decide)) (hne 1 2 (by decide)) (hno 0) (hno 2) h₀ h₁
    have hcd := no_turn_rev hbc (hne 1 3 (by decide)) (hne 2 3 (by decide)) (hno 1) (hno 3) h₁ h₂
    have hde := no_turn_rev hcd (hne 2 4 (by decide)) (hne 3 4 (by decide)) (hno 2) (hno 4) h₂ h₃
    have hef := no_turn_rev hde (hne 3 5 (by decide)) (hne 4 5 (by decide)) (hno 3) (hno 5) h₃ h₄
    rcases no_two_gaps hn hef hde hcd hbc h h₄.symm h₃.symm h₁.symm h₀.symm with h | h
    · exact ⟨3, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨0, Or.inr ⟨h.2, h.1⟩⟩

private def Location (g h : G) (l r : SignedWord A) (i j : ℕ) : Prop :=
  ∃ (hi : i < l.length) (hj : j < r.length) (b : Bool),
    D.tag l[i].1 = some b ∧ D.tag r[j].1 = some b ∧
    D.cls b (g * word D.eval (l.take i)) = D.cls b (h * word D.eval (r.take j))

private theorem location_inj {g h : G} {l r : SignedWord A} {i i' j : ℕ}
    (hn : ∀ b, (D.keys b g l).Nodup)
    (ha : D.Location g h l r i j) (ha' : D.Location g h l r i' j) : i = i' := by
  obtain ⟨hi, hj, b, ht, hq, hkey⟩ := ha
  obtain ⟨hi', _, b', ht', hq', hkey'⟩ := ha'
  have he : b = b' := Option.some.inj (hq.symm.trans hq')
  subst b'
  exact D.key_position_inj b g l (hn b) i i' hi hi' ht ht' (hkey.trans hkey'.symm)

private theorem adjacent_colour {l : SignedWord A} (hr : D.Regular l)
    {i : ℕ} (hi : i + 1 < l.length) {b b' : Bool}
    (h₀ : D.tag (l[i]'(by omega)).1 = some b) (h₁ : D.tag l[i + 1].1 = some b') :
    b' = !b := by
  have hinf : ([l[i]'(by omega), l[i+1]] : SignedWord A) <:+: l := by
    refine ⟨l.take i, l.drop (i + 2), ?_⟩
    have ht : l.take (i + 2) = l.take i ++ [l[i]'(by omega), l[i+1]] :=
      ((List.take_append_getElem hi).symm.trans
        (congrArg (· ++ [l[i+1]]) (List.take_append_getElem (show i < l.length by omega)).symm)).trans
        (by simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append])
    rw [← ht, List.take_append_drop]
  have hne : b' ≠ b := by
    intro hh
    subst b'
    have hi' := hr.2 [] (l[i]'(by omega)) l[i + 1] b (by simpa using hinf) h₀ h₁
    simp [tally] at hi'
  cases b <;> cases b' <;> simp_all

private theorem cls_advance (g : G) (l : SignedWord A) (b : Bool) (i : ℕ) (hi : i < l.length)
    (h : signed D.eval l[i] ∈ D.subgroup b) :
    D.cls b (g * word D.eval (l.take i)) =
      D.cls b (g * word D.eval (l.take (i + 1))) := by
  apply D.cls_eq.mpr
  rw [← List.take_append_getElem hi, word_append]
  change (g * word D.eval (l.take i))⁻¹ *
    (g * (word D.eval (l.take i) * (signed D.eval l[i] * 1))) ∈ _
  simpa [← mul_assoc] using h

private def NeutralAt (l : SignedWord A) (i : ℕ) : Prop :=
  ∃ hi : i < l.length, D.tag l[i].1 = none

private theorem gap_near (l : SignedWord A) {i j : ℕ} (hij : i < j) (hj : j < l.length)
    (hgap : ∀ a ∈ (l.take j).drop (i + 1), D.tag a.1 = none) :
    Near (D.NeutralAt l) i j := by
  intro k h₁ h₂
  rw [min_eq_left hij.le] at h₁
  rw [max_eq_right hij.le] at h₂
  have hk : k < l.length := h₂.trans hj
  refine ⟨hk, hgap l[k] ?_⟩
  let d := k - (i + 1)
  have hd : d < ((l.take j).drop (i + 1)).length := by
    simp [d, min_eq_left hj.le]
    omega
  have hmem : (((l.take j).drop (i + 1))[d]'hd) ∈ (l.take j).drop (i + 1) := List.getElem_mem hd
  rw [List.getElem_drop, List.getElem_take] at hmem
  have hdk : i + 1 + d = k := by dsimp [d]; omega
  simpa only [hdk] using hmem

private theorem location_near (B M : ℕ) (hM : 14 * B + 1 ≤ M)
    (hb : ∀ b, ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (hmem : ∀ a b, D.tag a.1 = some b → signed D.eval a ∈ D.subgroup b)
    {g h : G} {l r : SignedWord A} {i j j' : ℕ}
    (hreg : D.Regular l) (hreg' : D.Regular r) {forward : Bool}
    (hL : D.Large r M forward)
    (hN : ∀ b k, (D.keys b k r).Nodup)
    (hneq : j ≠ j')
    (ha : D.Location g h l r i j) (ha' : D.Location g h l r (i + 1) j') :
    Near (D.NeutralAt r) j j' := by
  obtain ⟨hi, hj, b, ht, hq, hkey⟩ := ha
  obtain ⟨hi', hj', b', ht', hq', hkey'⟩ := ha'
  have he := D.adjacent_colour hreg hi' ht ht'
  subst b'
  let o := g * word D.eval (l.take (i + 1))
  have hl_step := D.cls_advance g l b i hi (hmem _ b ht)
  have hr_step := D.cls_advance h r b j hj (hmem _ b hq)
  have hr_step' := D.cls_advance h r (!b) j' hj' (hmem _ (!b) hq')
  have hleft₀ : (h * word D.eval (r.take (j + 1)))⁻¹ * o ∈ D.subgroup b :=
    D.cls_eq.mp (hr_step.symm.trans (hkey.symm.trans hl_step))
  have hright₀ : o⁻¹ * (h * word D.eval (r.take j')) ∈ D.subgroup (!b) := D.cls_eq.mp hkey'
  have hleft₁ : (h * word D.eval (r.take (j' + 1)))⁻¹ * o ∈ D.subgroup (!b) :=
    D.cls_eq.mp (hr_step'.symm.trans hkey'.symm)
  have hright₁ : o⁻¹ * (h * word D.eval (r.take j)) ∈ D.subgroup b :=
    D.cls_eq.mp (hl_step.symm.trans hkey)
  rcases lt_or_gt_of_ne hneq with hlt | hgt
  · exact D.gap_near r hlt hj'
      (D.bridge_gap_index B M hM hb h o r b j j' hlt hj' hq hq' (hmem _ b hq)
        hreg' hL hN hleft₀ hright₀)
  · apply Near.symm (D.gap_near r hgt hj ?_)
    apply D.bridge_gap_index B M hM hb h o r (!b) j' j hgt hj hq' (by simpa using hq)
      (hmem _ (!b) hq') hreg' hL hN hleft₁
    simpa using hright₁

private theorem neutral_unique (r : SignedWord A)
    (hn : (r.filter fun e => D.tag e.1 == none).length ≤ 1) :
    ∀ i j, D.NeutralAt r i → D.NeutralAt r j → i = j := by
  have impossible (i j : ℕ) (hij : i < j) (hi : D.NeutralAt r i) (hj : D.NeutralAt r j) : False := by
    obtain ⟨hi, htag⟩ := hi
    obtain ⟨hj, htag'⟩ := hj
    let gap := (r.take j).drop (i + 1)
    have ht : r.take j = r.take i ++ r[i] :: gap := take_index_gap r hij hj
    have hs : r = (r.take i ++ [r[i]] ++ gap) ++ ([r[j]] ++ r.drop (j + 1)) := by
      calc
        r = r.take (j + 1) ++ r.drop (j + 1) := (List.take_append_drop _ _).symm
        _ = _ := by
          calc
            _ = (r.take j ++ [r[j]]) ++ r.drop (j + 1) :=
              congrArg (· ++ r.drop (j + 1)) (List.take_append_getElem hj).symm
            _ = _ := by
              rw [ht]
              simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
    have hA : List.Sublist [r[i]] (r.take i ++ [r[i]] ++ gap) :=
      (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
    have hB : List.Sublist [r[j]] ([r[j]] ++ r.drop (j + 1)) := List.sublist_append_left _ _
    have hsub : List.Sublist [r[i], r[j]] r := by
      change List.Sublist ([r[i]] ++ [r[j]]) r
      exact (congrArg (List.Sublist ([r[i]] ++ [r[j]])) hs).mpr (hA.append hB)
    have hlen := (hsub.filter (fun e => D.tag e.1 == none)).length_le
    have htwo : ([r[i], r[j]].filter fun e => D.tag e.1 == none).length = 2 := by
      simp [htag, htag']
    rw [htwo] at hlen
    omega
  intro i j hi hj
  rcases lt_trichotomy i j with h | h | h
  · exact (impossible i j h hi hj).elim
  · exact h
  · exact (impossible j i h hj hi).elim

private theorem location_run (g h : G) (l r : SignedWord A) {d : ℕ} (hd : 0 < d)
    (hbudget : let S (b : Bool) := (D.keys b g l).toFinset \ (D.keys b h r).toFinset
      d * (((D.marked g l).filter (D.badMark (S false) (S true))).length + 1) ≤ l.length) :
    ∃ i, ∃ f : Fin d → ℕ, ∀ k : Fin d, D.Location g h l r (i + k) (f k) := by
  obtain ⟨p, w, q, hl, hw, hmatch⟩ := D.matched_run g h l r d hd hbudget
  have hloc (k : Fin d) : ∃ j, D.Location g h l r (p.length + k) j := by
    have hk : (k : ℕ) < w.length := hw.symm ▸ k.isLt
    have hh : w = w.take k ++ w[(k : ℕ)] :: w.drop (k + 1) := by
      calc
        w = w.take (k + 1) ++ w.drop (k + 1) := (List.take_append_drop _ _).symm
        _ = _ := by
          rw [← List.take_append_getElem hk]
          simp only [List.append_assoc, List.singleton_append]
    obtain ⟨b, htag, hm⟩ := hmatch (w.take k) (w[k]) (w.drop (k + 1)) hh
    obtain ⟨j, hj, hjtag, hjkey⟩ := D.key_position_exists b h r _ hm
    have hi : p.length + (k : ℕ) < l.length := by
      rw [hl]
      simp
      omega
    have htake : l.take (p.length + k) = p ++ w.take k := by
      rw [hl, List.append_assoc, List.take_length_add_append,
        List.take_append_of_le_length hk.le]
    have helem : l[p.length + k] = w[k] := by
      rw [List.getElem_of_eq hl, List.getElem_of_eq (List.append_assoc p w q),
        List.getElem_append_right (by omega)]
      simpa [List.getElem_append_left hk]
    exact ⟨j, hi, hj, b, by simpa only [helem] using htag, hjtag, htake.symm ▸ hjkey.symm⟩
  choose f hf using hloc
  exact ⟨p.length, f, hf⟩

private theorem location_window (B M : ℕ) (hM : 14 * B + 1 ≤ M)
    (hb : ∀ b, ∀ v q : SignedWord A, word D.eval v = word D.eval q →
      ∀ (w : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
          (B : ℤ) * (v.length + q.length))
    (hmem : ∀ a b, D.tag a.1 = some b → signed D.eval a ∈ D.subgroup b)
    {g h : G} {l r : SignedWord A} {i : ℕ} {f : Fin 6 → ℕ}
    (hreg : D.Regular l) (hreg' : D.Regular r) {forward : Bool} (hL : D.Large r M forward)
    (hN : ∀ b, (D.keys b g l).Nodup) (hN' : ∀ b k, (D.keys b k r).Nodup)
    (hunique : ∀ a b, D.NeutralAt r a → D.NeutralAt r b → a = b)
    (hloc : ∀ k : Fin 6, D.Location g h l r (i + k) (f k)) :
    ∃ p q : ℕ,
      (D.Location g h l r p q ∧ D.Location g h l r (p + 1) (q + 1) ∧
        D.Location g h l r (p + 2) (q + 2)) ∨
      (D.Location g h l r p (q + 2) ∧ D.Location g h l r (p + 1) (q + 1) ∧
        D.Location g h l r (p + 2) q) := by
  have hf : Function.Injective f := by
    intro a b he
    apply Fin.ext
    have hloc' := hloc b
    rw [← he] at hloc'
    exact Nat.add_left_cancel (D.location_inj hN (hloc a) hloc')
  have hno (k : Fin 6) : ¬ D.NeutralAt r (f k) := by
    obtain ⟨_, hj, b, _, htag, _⟩ := hloc k
    rintro ⟨_, hnil⟩
    simp_all
  have ha (k : Fin 5) : Near (D.NeutralAt r) (f k.castSucc) (f k.succ) := by
    refine D.location_near B M hM hb hmem hreg hreg' hL hN' (fun h => ?_) (hloc k.castSucc) ?_
    · have he := congrArg Fin.val (hf h)
      simp at he
    · simpa [Nat.add_assoc] using hloc k.succ
  obtain ⟨t, ⟨ht₁, ht₂⟩ | ⟨ht₁, ht₂⟩⟩ := six_window f hf hno hunique ha
  · let j := f ⟨t, by omega⟩
    have h₀ := hloc ⟨t, by omega⟩
    have h₁ := hloc ⟨t + 1, by omega⟩
    have h₂ := hloc ⟨t + 2, by omega⟩
    change f ⟨t + 1, by omega⟩ = j + 1 at ht₁
    rw [ht₁, show j + 1 + 1 = j + 2 by omega] at ht₂
    rw [ht₁] at h₁
    rw [ht₂] at h₂
    exact ⟨i + t, j, Or.inl ⟨h₀, by simpa [Nat.add_assoc] using h₁, by simpa [Nat.add_assoc] using h₂⟩⟩
  · let j := f ⟨t + 2, by omega⟩
    have h₀ := hloc ⟨t, by omega⟩
    have h₁ := hloc ⟨t + 1, by omega⟩
    have h₂ := hloc ⟨t + 2, by omega⟩
    change f ⟨t + 1, by omega⟩ = j + 1 at ht₂
    rw [ht₂, show j + 1 + 1 = j + 2 by omega] at ht₁
    rw [ht₁] at h₀
    rw [ht₂] at h₁
    exact ⟨i + t, j, Or.inr ⟨h₀, by simpa [Nat.add_assoc] using h₁, by simpa [Nat.add_assoc] using h₂⟩⟩

private theorem location_reversed_value
    (hmem : ∀ a b, D.tag a.1 = some b → signed D.eval a ∈ D.subgroup b)
    (hdis : ∀ b a, a ∈ D.subgroup b → a ∈ D.subgroup (!b) → a = 1)
    {g h : G} {l r : SignedWord A} {i j : ℕ} (hreg : D.Regular l)
    (ha : D.Location g h l r i (j + 2)) (hb : D.Location g h l r (i + 1) (j + 1))
    (hc : D.Location g h l r (i + 2) j) :
    ∃ (hi : i + 1 < l.length) (hj : j + 1 < r.length),
      signed D.eval l[i + 1] = (signed D.eval r[j + 1])⁻¹ := by
  obtain ⟨hi₀, hj₂, b₀, ht₀, hq₂, hkey₀⟩ := ha
  obtain ⟨hi₁, hj₁, b₁, ht₁, hq₁, hkey₁⟩ := hb
  obtain ⟨hi₂, hj₀, b₂, ht₂, hq₀, hkey₂⟩ := hc
  have hb₁ := D.adjacent_colour hreg hi₁ ht₀ ht₁
  have hb₂ := D.adjacent_colour hreg hi₂ ht₁ ht₂
  subst b₁
  simp only [Bool.not_not] at hb₂
  subst b₂
  let P k := g * word D.eval (l.take k)
  let Q k := h * word D.eval (r.take k)
  have hp₀ : D.cls b₀ (P i) = D.cls b₀ (P (i + 1)) :=
    D.cls_advance g l b₀ i hi₀ (hmem _ b₀ ht₀)
  have hp₁ : D.cls (!b₀) (P (i + 1)) = D.cls (!b₀) (P (i + 2)) :=
    D.cls_advance g l (!b₀) (i + 1) hi₁ (hmem _ (!b₀) ht₁)
  have hq₀' : D.cls b₀ (Q j) = D.cls b₀ (Q (j + 1)) :=
    D.cls_advance h r b₀ j hj₀ (hmem _ b₀ hq₀)
  have hq₁' : D.cls (!b₀) (Q (j + 1)) = D.cls (!b₀) (Q (j + 2)) :=
    D.cls_advance h r (!b₀) (j + 1) hj₁ (hmem _ (!b₀) hq₁)
  have hm (x y : G) (h₀ : D.cls b₀ x = D.cls b₀ y)
      (h₁ : D.cls (!b₀) x = D.cls (!b₀) y) : x = y := by
    have he := hdis b₀ _ (D.cls_eq.mp h₀) (D.cls_eq.mp h₁)
    calc
      x = x * (x⁻¹ * y) := by rw [he, mul_one]
      _ = y := by group
  have hstart : P (i + 1) = Q (j + 2) :=
    hm _ _ (hp₀.symm.trans hkey₀) (hkey₁.trans hq₁')
  have hend : P (i + 2) = Q (j + 1) :=
    hm _ _ (hkey₂.trans hq₀') (hp₁.symm.trans hkey₁)
  have hp : P (i + 2) = P (i + 1) * signed D.eval l[i + 1] := by
    simp only [P, ← List.take_append_getElem hi₁, word_append]
    change _ * (_ * (signed D.eval l[i + 1] * 1)) = _
    simp [mul_assoc]
  have hq : Q (j + 2) = Q (j + 1) * signed D.eval r[j + 1] := by
    simp only [Q, ← List.take_append_getElem hj₁, word_append]
    change _ * (_ * (signed D.eval r[j + 1] * 1)) = _
    simp [mul_assoc]
  refine ⟨hi₁, hj₁, eq_inv_of_mul_eq_one_left ?_⟩
  have hh : P (i + 1) * (signed D.eval l[i + 1] * signed D.eval r[j + 1]) =
      P (i + 1) * 1 := by rw [← mul_assoc, ← hp, hend, ← hq, ← hstart, mul_one]
  exact mul_left_cancel hh

end PeripheralData

end Geometry
def cyclicWords {A : Type} (r : SignedWord A) : Set (SignedWord A) :=
  {s | ∃ u v, (u ++ v = r ∨ u ++ v = invWord r) ∧ s = v ++ u}

def RelativeQuasigeodesic {G A : Type} [Group G] (eval : SignedWord A → G)
    (r : SignedWord A) : Prop :=
  ∀ s ∈ cyclicWords r,
    ∀ u v w q, s = u ++ v ++ w → eval v = eval q → v.length ≤ 3 * (q.length + 2)

def CyclicDisjoint {G : Type} [Group G] (x y : G) : Prop :=
  ∀ u ∈ Subgroup.zpowers x, u ∈ Subgroup.zpowers y → u = 1

def TailDistinct {G : Type} [Group G] (x : G) (n : ℕ) : Prop :=
  ∀ i j : ℕ, i < n → j < n →
    (x ^ (n + i) = x ^ (n + j) → i = j) ∧ x ^ (n + i) ≠ (x ^ (n + j))⁻¹

def CleanTail {G : Type} [Group G] (x y : G) (F : Set G) (n : ℕ) : Prop :=
  (∀ j < n, x ^ (n + j) ∉ F ∧ y ^ (n + j) ∉ F) ∧
    0 < n ∧ TailDistinct x n ∧ TailDistinct y n


def tailRelator {G : Type} [Group G] {m : ℕ}
    (H : Subgroup G) (x y : G) (j : Fin m) (n : ℕ) : SignedWord (Letters m H x y) :=
  (Sum.inl (Sum.inl (Sum.inl j)), true) ::
    ((List.range n).flatMap fun i =>
      [(Sum.inl (Sum.inr ⟨x ^ (n + i),
        (Subgroup.zpowers x).pow_mem (Subgroup.mem_zpowers x) _⟩), true),
       (Sum.inr ⟨y ^ (n + i),
        (Subgroup.zpowers y).pow_mem (Subgroup.mem_zpowers y) _⟩, true)])

section Tail

open PeripheralData

variable {G : Type} [Group G] {m : ℕ} (H : Subgroup G) (x y : G) (X : Fin m → G)

def tagOf : Letters m H x y → Option Bool
  | .inl (.inl _) => none
  | .inl (.inr _) => some false
  | .inr _ => some true

def dataOf (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) : PeripheralData G (Letters m H x y) where
  eval := presentation H x y X ∘ tripleLetter m H x y
  tag := tagOf H x y
  subgroup b := cond b (Subgroup.zpowers y) (Subgroup.zpowers x)
  exponent b := cond b (expY ey) (expX ex)
  zero_of_not_tag := by
    rintro b (((i | i) | i) | i) h
    all_goals cases b <;> first | rfl | exact (h rfl).elim
  encode := by
    rintro (_ | _) c hc
    · exact ⟨(.inl (.inr ⟨c, hc⟩), true), rfl, by
        simp [signed, presentation, tripleLetter]⟩
    · exact ⟨(.inr ⟨c, hc⟩, true), rfl, by
        simp [signed, presentation, tripleLetter]⟩

private def colours (l : SignedWord (Letters m H x y)) : List Bool :=
  l.filterMap fun a => tagOf H x y a.1

private theorem colours_append (u v : SignedWord (Letters m H x y)) :
    colours H x y (u ++ v) = colours H x y u ++ colours H x y v :=
  List.filterMap_append

private theorem colours_inv (u : SignedWord (Letters m H x y)) :
    colours H x y (invWord u) = (colours H x y u).reverse := by
  simp [colours, invWord, List.filterMap_map, List.filterMap_reverse, Function.comp_def]

private theorem colours_tally (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) (l : SignedWord (Letters m H x y)) (b : Bool) :
    ((colours H x y l).filter (· == b)).length = (dataOf H x y X ex ey).tally b l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases ht : tagOf H x y a.1 with
    | none => simpa [colours, tally, dataOf, ht] using ih
    | some c =>
      by_cases hc : c = b
      · subst c
        simp [colours, tally, dataOf, ht, colours, tally] at ih ⊢
        exact ih
      · simp [colours, tally, dataOf, ht, hc] at ih ⊢
        exact ih

private theorem colours_infix {v l : SignedWord (Letters m H x y)} (hv : v <:+: l) :
    colours H x y v <:+: colours H x y l := by
  obtain ⟨u, w, rfl⟩ := hv
  exact ⟨colours H x y u, colours H x y w, by simp [colours_append]⟩

private theorem colours_len (v : SignedWord (Letters m H x y)) :
    (colours H x y v).length ≤ v.length := List.length_filterMap_le _ _

private theorem chain_subword {u v : List Bool} (h : v.IsChain (· ≠ ·))
    (hu : u <:+: v) : u.IsChain (· ≠ ·) := by
  obtain ⟨p, q, rfl⟩ := hu
  exact h.left_of_append.right_of_append

private theorem chain_length (l : List Bool) (h : l.IsChain (· ≠ ·)) (b : Bool) :
    l.length ≤ 2 * (l.filter (· == b)).length + 1 := by
  induction l using (measure List.length).wf.induction with
  | h l ih =>
    obtain _ | ⟨a, _ | ⟨c, l⟩⟩ := l
    · simp
    · simp
    have hac := h.rel
    have hh := ih l (show l.length < (a :: c :: l).length by simp) h.tail.tail
    cases a <;> cases c <;> cases b <;> simp_all <;> omega

private theorem regular_of_colours (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) (l : SignedWord (Letters m H x y))
    (hc : (colours H x y l).IsChain (· ≠ ·)) (hcount : l.length ≤ (colours H x y l).length + 1) :
    (dataOf H x y X ex ey).Regular l := by
  constructor
  · intro v hv b
    have hchain := chain_length _ (chain_subword hc (colours_infix H x y hv)) b
    rw [colours_tally H x y X ex ey] at hchain
    obtain ⟨u, w, rfl⟩ := hv
    simp only [colours_append, List.length_append] at hcount
    have hu := colours_len H x y u
    have hw := colours_len H x y w
    omega
  · intro u a c b hu ha hct
    have hh := chain_subword hc (colours_infix H x y hu)
    change tagOf H x y a.1 = some b at ha
    change tagOf H x y c.1 = some b at hct
    rw [← colours_tally]
    change (colours H x y (a :: (u ++ [c]))).IsChain (· ≠ ·) at hh
    have hc' : colours H x y (a :: (u ++ [c])) = b :: (colours H x y u ++ [b]) := by
      simp [colours, ha, hct, List.filterMap_append]
    rw [hc'] at hh
    cases h : colours H x y u with
    | nil => simp [h] at hh
    | cons p P =>
      rw [h] at hh
      have hp : b ≠ p := hh.rel
      cases b <;> cases p <;> simp_all

private def pairColours (b : Bool) (l : List ℕ) : List Bool :=
  l.flatMap fun _ => [b, !b]

private theorem pair_chain' (b : Bool) (l : List ℕ) :
    (pairColours b l).IsChain (· ≠ ·) := by
  induction l with
  | nil => simp [pairColours]
  | cons i l ih =>
    cases l <;> cases b <;> simp_all [pairColours, List.isChain_cons_cons]

private theorem pair_reverse (b : Bool) (l : List ℕ) :
    (pairColours b l).reverse = pairColours (!b) l.reverse := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp [pairColours, List.reverse_cons, List.flatMap_append] at ih ⊢
    simp [ih]

private theorem tail_colours (j : Fin m) (n : ℕ) :
    colours H x y (tailRelator H x y j n) = pairColours false (List.range n) := by
  change (_ :: _).filterMap _ = _
  simp only [List.filterMap_cons, tagOf, List.filterMap_flatMap]
  congr 1

private theorem tail_lengths (j : Fin m) (n : ℕ) :
    (tailRelator H x y j n).length = (colours H x y (tailRelator H x y j n)).length + 1 := by
  rw [tail_colours]
  simp [tailRelator, pairColours, List.length_flatMap, List.sum_replicate, Nat.mul_comm]

-- Every rotation lies inside two copies of the original signed word.
-- Deleting the ordinary letter leaves complete alternating pairs.
private theorem rotated_regular (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) (j : Fin m) (n : ℕ)
    (s : SignedWord (Letters m H x y)) (hs : s ∈ cyclicWords (tailRelator H x y j n)) :
    (dataOf H x y X ex ey).Regular s := by
  obtain ⟨u, v, hbase, rfl⟩ := hs
  have hlen : (u ++ v).length = (colours H x y (u ++ v)).length + 1 := by
    rcases hbase with h | h
    · rw [h, tail_lengths]
    · rw [h, colours_inv]
      simpa [invWord] using tail_lengths H x y j n
  have hd : (colours H x y ((u ++ v) ++ (u ++ v))).IsChain (· ≠ ·) := by
    rw [colours_append]
    rcases hbase with h | h
    · rw [h, tail_colours]
      simp only [pairColours, ← List.flatMap_append]
      exact pair_chain' _ _
    · rw [h, colours_inv, tail_colours, pair_reverse]
      simp only [pairColours, ← List.flatMap_append]
      exact pair_chain' _ _
  apply regular_of_colours H x y X ex ey
  · exact chain_subword hd (colours_infix H x y ⟨u, v, by simp [List.append_assoc]⟩)
  · simp only [colours_append, List.length_append] at hlen ⊢
    omega

private theorem tail_large (ht : TF G) (hx : x ≠ 1) (hy : y ≠ 1)
    (j : Fin m) (n M : ℕ) (hn : M ≤ n) :
    (dataOf H x y X (exponents ht x hx).toMonoidHom (exponents ht y hy).toMonoidHom).Large
      (tailRelator H x y j n) M true := by
  intro a ha b htag
  simp only [tailRelator, List.mem_cons, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | ⟨i, _, rfl | rfl⟩
  · cases b <;> simp [dataOf, tagOf] at htag
  · cases b
    · change (M : ℤ) ≤ 1 * ((exponents ht x hx) ⟨x ^ (n + i), _⟩).toAdd
      have he := exponents_zpow ht x hx ((n + i : ℕ) : ℤ)
      simp only [zpow_natCast] at he
      rw [he, one_mul]
      omega
    · simp [dataOf, tagOf] at htag
  · cases b
    · simp [dataOf, tagOf] at htag
    · change (M : ℤ) ≤ 1 * ((exponents ht y hy) ⟨y ^ (n + i), _⟩).toAdd
      have he := exponents_zpow ht y hy ((n + i : ℕ) : ℤ)
      simp only [zpow_natCast] at he
      rw [he, one_mul]
      omega

private theorem large_inv (D : PeripheralData G (Letters m H x y))
    (l : SignedWord (Letters m H x y)) (M : ℕ) (hl : D.Large l M true) :
    D.Large (invWord l) M false := by
  intro a ha b ht
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  have hh := hl c (List.mem_reverse.mp hc) b ht
  rcases c with ⟨c, sign⟩
  cases sign <;> simpa [signedExp] using hh

theorem tail_quasigeodesic (ht : TF G) (hx : x ≠ 1) (hy : y ≠ 1)
    (j : Fin m)
    (hb : SignedBounds H x y X (exponents ht x hx).toMonoidHom (exponents ht y hy).toMonoidHom) :
    ∃ (F : Set G), F.Finite ∧ ∀ n, CleanTail x y F n →
      RelativeQuasigeodesic (fun w => presentation H x y X (word (tripleLetter m H x y) w))
        (tailRelator H x y j n) := by
  let D := dataOf H x y X (exponents ht x hx).toMonoidHom (exponents ht y hy).toMonoidHom
  obtain ⟨⟨Bx, hBx⟩, ⟨By, hBy⟩⟩ := hb
  let B := max Bx By
  let M := 8 * B + 1
  let F : Set G := (fun i : ℕ => x ^ i) '' ↑(Finset.range M)
  refine ⟨F, (Finset.range M).finite_toSet.image _, fun n hn s hs u v w q he heq => ?_⟩
  have hM : M ≤ n := by
    by_contra! hh
    apply (hn.1 0 hn.2.1).1
    exact ⟨n, Finset.mem_range.mpr hh, by simp⟩
  have hb b : ∀ v q : SignedWord (Letters m H x y), word D.eval v = word D.eval q →
      ∀ (z : Weight (D.subgroup b)) (g : G),
        |charge D.eval (D.exponent b) z.val g v - charge D.eval (D.exponent b) z.val g q| ≤
          (B : ℤ) * (v.length + q.length) := by
    intro v q heq z g
    cases b
    · exact (hBx v q heq z g).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_left Bx By) (by positivity))
    · exact (hBy v q heq z g).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_right Bx By) (by positivity))
  have hv : v <:+: s := ⟨u, w, he.symm⟩
  have hregular := D.regular_infix (rotated_regular H x y X _ _ j n s hs) hv
  have hl := tail_large H x y X ht hx hy j n M hM
  have heval (l : SignedWord (Letters m H x y)) :
      word D.eval l = presentation H x y X (word (tripleLetter m H x y) l) := by
    simp only [word, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    rintro ⟨a, b⟩ _
    cases b <;> simp [D, dataOf]
  have hcompare : word D.eval v = word D.eval q := by simpa only [heval] using heq
  obtain ⟨p, z, hr | hr, rfl⟩ := hs
  · apply D.regular_quasigeodesic B hb v q hregular true _ hcompare
    intro a ha b htag
    apply hl a _ b htag
    rw [← hr, List.mem_append, or_comm, ← List.mem_append]
    exact hv.sublist.subset ha
  · apply D.regular_quasigeodesic B hb v q hregular false _ hcompare
    intro a ha b htag
    apply large_inv H x y D _ M hl a _ b htag
    rw [← hr, List.mem_append, or_comm, ← List.mem_append]
    exact hv.sublist.subset ha

private def Eval {G : Type} [Group G] (H : Subgroup G) (x y : G) {m : ℕ}
    (X : Fin m → G) (w : SignedWord (Letters m H x y)) : G :=
  presentation H x y X (word (tripleLetter m H x y) w)

private theorem eval_append {G : Type} [Group G] (H : Subgroup G) (x y : G) {m : ℕ}
    (X : Fin m → G) (u v : SignedWord (Letters m H x y)) :
    Eval H x y X (u ++ v) = Eval H x y X u * Eval H x y X v := by
  simp [Eval, word, List.prod_append]

private def colour {G : Type} [Group G] {H : Subgroup G} {x y : G} {m : ℕ}
    (e : Letters m H x y × Bool) : Option Bool :=
  match e.1 with
  | .inl (.inr _) => some true
  | .inr _ => some false
  | _ => none

private def gen {G : Type} [Group G] (x y : G) (c : Bool) : G :=
  if c then x else y

private theorem coset_step {G : Type} [Group G] (S : Subgroup G)
    {g g' z z' : G} (h : g⁻¹ * g' ∈ S) (hz : z ∈ S) (hz' : z' ∈ S) :
    (g * z)⁻¹ * (g' * z') ∈ S := by
  have hi := S.mul_mem (S.mul_mem (S.inv_mem hz) h) hz'
  rwa [show (g * z)⁻¹ * (g' * z') = z⁻¹ * (g⁻¹ * g') * z' by group]

private theorem colour_mem {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (e : Letters m H x y × Bool) (c : Bool)
    (hc : colour e = some c) : Eval H x y X [e] ∈ Subgroup.zpowers (gen x y c) := by
  rcases e with ⟨((j | h) | a) | b, s⟩ <;> cases c <;> cases s <;>
    simp_all [colour, gen, Eval, presentation, tripleLetter, word,
      Subgroup.inv_mem_iff]

private theorem colour_same_sign {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (e e' : Letters m H x y × Bool) (c : Bool)
    (hc : colour e = some c) (hc' : colour e' = some c) (hs : e.2 = e'.2)
    (he : Eval H x y X [e] = Eval H x y X [e']) : e = e' := by
  rcases e with ⟨((j | h) | a) | b, s⟩ <;> rcases e' with ⟨((j' | h') | a') | b', s'⟩ <;>
    cases c <;> cases s <;> cases s' <;> simp_all [colour, Eval, presentation, tripleLetter, word]

private theorem cyclic_letter_base {A : Type} {r s : SignedWord A} (hs : s ∈ cyclicWords r)
    {e : A × Bool} (he : e ∈ s) : ∃ z ∈ r, z.1 = e.1 := by
  obtain ⟨u, v, hr | hr, rfl⟩ := hs
  · exact ⟨e, hr ▸ ((List.perm_append_comm : (v ++ u).Perm (u ++ v)).mem_iff.mp he), rfl⟩
  · have h : e ∈ invWord r :=
      hr ▸ ((List.perm_append_comm : (v ++ u).Perm (u ++ v)).mem_iff.mp he)
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
    exact ⟨z, List.mem_reverse.mp hz, rfl⟩

private theorem tail_colour_power {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (j : Fin m) (n : ℕ) (c : Bool)
    {e : Letters m H x y × Bool} {s : SignedWord (Letters m H x y)}
    (hs : s ∈ cyclicWords (tailRelator H x y j n)) (he : e ∈ s)
    (hc : colour e = some c) :
    ∃ i < n, Eval H x y X [(e.1, true)] = (gen x y c) ^ (n + i) := by
  obtain ⟨z, hz, hze⟩ := cyclic_letter_base hs he
  have hzc : colour z = some c := by
    unfold colour at hc ⊢
    simpa [hze] using hc
  rw [← hze]
  simp only [tailRelator, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | ⟨i, hi, rfl | rfl⟩
  · simp [colour] at hzc
  · obtain rfl : c = true := by simpa [colour] using hzc.symm
    exact ⟨i, List.mem_range.mp hi, by simp [gen, Eval, word, tripleLetter, presentation]⟩
  · obtain rfl : c = false := by simpa [colour] using hzc.symm
    exact ⟨i, List.mem_range.mp hi, by simp [gen, Eval, word, tripleLetter, presentation]⟩

private theorem eval_signed_letter {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (e : Letters m H x y × Bool) :
    Eval H x y X [e] =
      if e.2 then Eval H x y X [(e.1, true)] else (Eval H x y X [(e.1, true)])⁻¹ := by
  rcases e with ⟨e, b⟩
  cases b <;> simp [Eval, word]

private theorem cyclic_colour_injective {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (j : Fin m) {n : ℕ} (c : Bool)
    {e e' : Letters m H x y × Bool} {s s' : SignedWord (Letters m H x y)}
    (hs : s ∈ cyclicWords (tailRelator H x y j n))
    (hs' : s' ∈ cyclicWords (tailRelator H x y j n)) (h : e ∈ s) (h' : e' ∈ s')
    (hx : TailDistinct x n) (hy : TailDistinct y n)
    (hc : colour e = some c) (hc' : colour e' = some c)
    (he : Eval H x y X [e] = Eval H x y X [e']) : e = e' := by
  apply colour_same_sign H x y X e e' c hc hc' _ he
  have hd : TailDistinct (gen x y c) n := by cases c <;> assumption
  obtain ⟨i, hi, hei⟩ := tail_colour_power H x y X j n c hs h hc
  obtain ⟨i', hi', hei'⟩ := tail_colour_power H x y X j n c hs' h' hc'
  rw [eval_signed_letter H x y X e, eval_signed_letter H x y X e', hei, hei'] at he
  cases he₁ : e.2 <;> cases he₂ : e'.2 <;> simp_all
  · exact False.elim ((hd i' i hi' hi).2 he.symm)
  · exact False.elim ((hd i i' hi hi').2 he)

private theorem coset_intersection {G : Type} [Group G] {x y : G}
    (hd : CyclicDisjoint x y) (c : Bool) {u v : G}
    (h : u⁻¹ * v ∈ Subgroup.zpowers (gen x y c))
    (h' : u⁻¹ * v ∈ Subgroup.zpowers (gen x y (!c))) : v = u := by
  have hz : u⁻¹ * v = 1 := by cases c <;> first | exact hd _ h h' | exact hd _ h' h
  calc
    v = u * (u⁻¹ * v) := by group
    _ = u := by simp [hz]

private def ConnectedTriple {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (g : G) (u u' : SignedWord (Letters m H x y)) : Prop :=
  ∃ p q p' q' e₁ e₂ e₃ e₁' e₂' e₃', ∃ c : Bool,
    u = p ++ [e₁, e₂, e₃] ++ q ∧ u' = p' ++ [e₁', e₂', e₃'] ++ q' ∧
    colour e₁ = some c ∧ colour e₁' = some c ∧
    colour e₂ = some (!c) ∧ colour e₂' = some (!c) ∧
    colour e₃ = some c ∧ colour e₃' = some c ∧
    let E := Eval H x y X
    ((g * E p)⁻¹ * E p') ∈ Subgroup.zpowers (gen x y c) ∧
    ((g * E (p ++ [e₁]))⁻¹ * E (p' ++ [e₁'])) ∈ Subgroup.zpowers (gen x y (!c)) ∧
    ((g * E (p ++ [e₁, e₂]))⁻¹ * E (p' ++ [e₁', e₂'])) ∈ Subgroup.zpowers (gen x y c)

private theorem neutral_append (H : Subgroup G) (x y : G) (l r : SignedWord (Letters m H x y)) :
    ((l ++ r).filter fun a => tagOf H x y a.1 == none).length =
      (l.filter fun a => tagOf H x y a.1 == none).length +
      (r.filter fun a => tagOf H x y a.1 == none).length := by
  simp [List.filter_append]

private theorem neutral_cyclic (H : Subgroup G) (x y : G)
    (j : Fin m) (n : ℕ) (s : SignedWord (Letters m H x y))
    (hs : s ∈ cyclicWords (tailRelator H x y j n)) :
    (s.filter fun a => tagOf H x y a.1 == none).length = 1 := by
  have ht : ((tailRelator H x y j n).filter fun a => tagOf H x y a.1 == none).length = 1 := by
    simp [tailRelator, List.filter_flatMap, tagOf]
  have hi : ((invWord (tailRelator H x y j n)).filter fun a => tagOf H x y a.1 == none).length = 1 := by
    simpa [invWord, List.filter_map, Function.comp_def, List.filter_reverse] using ht
  obtain ⟨p, q, h | h, rfl⟩ := hs
  · rw [← h, neutral_append, Nat.add_comm] at ht
    simpa [neutral_append] using ht
  · rw [← h, neutral_append, Nat.add_comm] at hi
    simpa [neutral_append] using hi

private theorem connectedTriple_swap {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) {g : G} {u u' : SignedWord (Letters m H x y)}
    (h : ConnectedTriple H x y X g u u') : ConnectedTriple H x y X g⁻¹ u' u := by
  obtain ⟨p, q, p', q', e₁, e₂, e₃, e₁', e₂', e₃', c, hu, hu', h₁, h₁', h₂, h₂', h₃, h₃',
    hcos₀, hcos₁, hcos₂⟩ := h
  have hs (S : Subgroup G) (p p' : SignedWord (Letters m H x y))
      (hh : (g * Eval H x y X p)⁻¹ * Eval H x y X p' ∈ S) :
      (g⁻¹ * Eval H x y X p')⁻¹ * Eval H x y X p ∈ S := by
    convert S.inv_mem hh using 1
    group
  refine ⟨p', q', p, q, e₁', e₂', e₃', e₁, e₂, e₃, c, hu', hu, h₁', h₁, h₂', h₂,
    h₃', h₃, ?_, ?_, ?_⟩
  · exact hs _ _ _ hcos₀
  · exact hs _ _ _ hcos₁
  · exact hs _ _ _ hcos₂

private theorem cyclic_colour_not_inverse {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (j : Fin m) {n : ℕ} (c : Bool)
    {e e' : Letters m H x y × Bool} {s s' : SignedWord (Letters m H x y)}
    (hs : s ∈ cyclicWords (tailRelator H x y j n))
    (hs' : s' ∈ cyclicWords (tailRelator H x y j n)) (h : e ∈ s) (h' : e' ∈ s')
    (hx : TailDistinct x n) (hy : TailDistinct y n)
    (hc : colour e = some c) (hc' : colour e' = some c) (hsign : e.2 = e'.2) :
    Eval H x y X [e] ≠ (Eval H x y X [e'])⁻¹ := by
  obtain ⟨i, hi, hei⟩ := tail_colour_power H x y X j n c hs h hc
  obtain ⟨i', hi', hei'⟩ := tail_colour_power H x y X j n c hs' h' hc'
  have hd : TailDistinct (gen x y c) n := by cases c <;> assumption
  rw [eval_signed_letter H x y X e, eval_signed_letter H x y X e', hei, hei', hsign]
  cases he : e'.2
  · simpa [he, eq_comm] using (hd i' i hi' hi).2
  · simpa [he] using (hd i i' hi hi').2

private theorem take_two {A : Type} (u : List A) (i : ℕ) (hi : i + 1 < u.length) :
    u.take (i + 2) = u.take i ++ [u[i]'(by omega), u[i + 1]] := by
  rw [← List.take_append_getElem hi, ← List.take_append_getElem (show i < u.length by omega)]
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

private theorem take_three {A : Type} (u : List A) (i : ℕ) (hi : i + 2 < u.length) :
    u.take (i + 3) = u.take i ++ [u[i]'(by omega), u[i + 1]'(by omega), u[i + 2]] := by
  rw [← List.take_append_getElem hi, take_two u i (by omega)]
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]

private theorem connectedTriple_of_positions {G : Type} [Group G] (H : Subgroup G) (x y : G)
    {m : ℕ} (X : Fin m → G) (g : G) (u u' : SignedWord (Letters m H x y))
    (c : Bool) (i i' : ℕ) (h : i + 2 < u.length) (h' : i' + 2 < u'.length)
    (h₁ : colour (u[i]'(by omega)) = some c) (h₁' : colour (u'[i']'(by omega)) = some c)
    (h₂ : colour (u[i + 1]'(by omega)) = some (!c)) (h₂' : colour (u'[i' + 1]'(by omega)) = some (!c))
    (h₃ : colour u[i + 2] = some c) (h₃' : colour u'[i' + 2] = some c)
    (hcos₀ : (g * Eval H x y X (u.take i))⁻¹ * Eval H x y X (u'.take i') ∈ Subgroup.zpowers (gen x y c))
    (hcos₁ : (g * Eval H x y X (u.take (i + 1)))⁻¹ * Eval H x y X (u'.take (i' + 1)) ∈
      Subgroup.zpowers (gen x y (!c)))
    (hcos₂ : (g * Eval H x y X (u.take (i + 2)))⁻¹ * Eval H x y X (u'.take (i' + 2)) ∈
      Subgroup.zpowers (gen x y c)) :
    ConnectedTriple H x y X g u u' := by
  have hi : i < u.length := by omega
  have hi' : i' < u'.length := by omega
  refine ⟨u.take i, u.drop (i + 3), u'.take i', u'.drop (i' + 3),
    u[i], u[i + 1]'(by omega), u[i + 2], u'[i'], u'[i' + 1]'(by omega), u'[i' + 2],
    c, ?_, ?_, h₁, h₁', h₂, h₂', h₃, h₃', hcos₀, ?_, ?_⟩
  · rw [← take_three u i h, List.take_append_drop]
  · rw [← take_three u' i' h', List.take_append_drop]
  · simpa only [List.take_append_getElem hi, List.take_append_getElem hi'] using hcos₁
  · simpa only [← take_two u i (show i + 1 < u.length by omega),
      ← take_two u' i' (show i' + 1 < u'.length by omega)] using hcos₂

private theorem eval_data (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ)
    (w : SignedWord (Letters m H x y)) :
    word (dataOf H x y X ex ey).eval w = Eval H x y X w := by
  simp only [word, Eval, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨a, b⟩ _
  cases b <;> simp [dataOf]

private theorem colour_tag (e : Letters m H x y × Bool) (b : Bool)
    (he : tagOf H x y e.1 = some b) : colour e = some (!b) := by
  rcases e with ⟨((i | a) | a) | a, s⟩ <;> cases b <;> simp_all [tagOf, colour]

private theorem data_subgroup (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) (b : Bool) :
    (dataOf H x y X ex ey).subgroup b = Subgroup.zpowers (gen x y (!b)) := by
  cases b <;> rfl

private theorem data_signed (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ) (e : Letters m H x y × Bool) :
    signed (dataOf H x y X ex ey).eval e = Eval H x y X [e] := by
  rw [← eval_data H x y X ex ey]
  change signed _ e = signed _ e * 1
  rw [mul_one]

private theorem positive_letters (j : Fin m) (n : ℕ) :
    ∀ a ∈ tailRelator H x y j n, a.2 = true := by
  intro e he
  simp only [tailRelator, List.mem_cons, List.mem_flatMap] at he
  rcases he with he | ⟨i, _, hi | hi⟩ <;> simp_all

private theorem cycle_access (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ)
    (ht : TF G) (hx : x ≠ 1) (hy : y ≠ 1)
    (hex : ex = (exponents ht x hx).toMonoidHom) (hey : ey = (exponents ht y hy).toMonoidHom)
    (j : Fin m) {n : ℕ} {s u : SignedWord (Letters m H x y)}
    (hs : s ∈ cyclicWords (tailRelator H x y j n)) (hu : u <:+: s) :
    ∃ b, (dataOf H x y X ex ey).Large u n b ∧ ∀ e ∈ u, e.2 = b := by
  subst ex
  subst ey
  have hL := tail_large H x y X ht hx hy j n n (le_refl n)
  have hT := positive_letters H x y j n
  obtain ⟨p, q, hr | hr, rfl⟩ := hs
  · refine ⟨true, ?_, ?_⟩
    · intro a ha b htag
      apply hL a _ b htag
      rw [← hr, List.mem_append, or_comm, ← List.mem_append]
      exact hu.sublist.subset ha
    · intro a ha
      apply hT a
      rw [← hr, List.mem_append, or_comm, ← List.mem_append]
      exact hu.sublist.subset ha
  · refine ⟨false, ?_, ?_⟩
    · intro a ha b htag
      apply large_inv H x y _ _ n hL a _ b htag
      rw [← hr, List.mem_append, or_comm, ← List.mem_append]
      exact hu.sublist.subset ha
    · intro a ha
      have h : a ∈ invWord (tailRelator H x y j n) := by
        rw [← hr, List.mem_append, or_comm, ← List.mem_append]
        exact hu.sublist.subset ha
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      simp [hT e (List.mem_reverse.mp he)]

private theorem connected_forward (ex : Subgroup.zpowers x →* Multiplicative ℤ)
    (ey : Subgroup.zpowers y →* Multiplicative ℤ)
    {g : G} {l r : SignedWord (Letters m H x y)} {i j : ℕ}
    (hr : (dataOf H x y X ex ey).Regular l)
    (ha : (dataOf H x y X ex ey).Location g 1 l r i j)
    (hb : (dataOf H x y X ex ey).Location g 1 l r (i + 1) (j + 1))
    (hc : (dataOf H x y X ex ey).Location g 1 l r (i + 2) (j + 2)) :
    ConnectedTriple H x y X g l r := by
  let D := dataOf H x y X ex ey
  obtain ⟨hi₀, hj₀, b, ht₀, hq₀, hkey₀⟩ := ha
  obtain ⟨hi₁, hj₁, b₁, ht₁, hq₁, hkey₁⟩ := hb
  obtain ⟨hi₂, hj₂, b₂, ht₂, hq₂, hkey₂⟩ := hc
  have hb₁ := D.adjacent_colour hr hi₁ ht₀ ht₁
  have hb₂ := D.adjacent_colour hr hi₂ ht₁ ht₂
  subst b₁
  simp only [Bool.not_not] at hb₂
  subst b₂
  have hconvert (c : Bool) (i j : ℕ)
      (hh : D.cls c (g * word D.eval (l.take i)) = D.cls c (1 * word D.eval (r.take j))) :
      (g * Eval H x y X (l.take i))⁻¹ * Eval H x y X (r.take j) ∈
        Subgroup.zpowers (gen x y (!c)) := by
    have h := D.cls_eq.mp hh
    change (g * word (dataOf H x y X ex ey).eval (l.take i))⁻¹ *
      (1 * word (dataOf H x y X ex ey).eval (r.take j)) ∈ (dataOf H x y X ex ey).subgroup c at h
    rw [eval_data H x y X ex ey, eval_data H x y X ex ey, one_mul, data_subgroup] at h
    exact h
  refine connectedTriple_of_positions H x y X g l r (!b) i j hi₂ hj₂
    (colour_tag H x y _ b ht₀) (colour_tag H x y _ b hq₀) ?_ ?_
    (colour_tag H x y _ b ht₂) (colour_tag H x y _ b hq₂)
    (hconvert b _ _ hkey₀) (hconvert (!b) _ _ hkey₁) (hconvert b _ _ hkey₂)
  · exact colour_tag H x y _ (!b) ht₁
  · exact colour_tag H x y _ (!b) hq₁

private theorem long_triangle_ordered
    (ht : TF G) (hx : x ≠ 1) (hy : y ≠ 1) (hd : CyclicDisjoint x y)
    (j : Fin m) {n : ℕ} (B : ℕ) (hn : 200 * B + 1 ≤ n)
    {s s' l r a z : SignedWord (Letters m H x y)}
    (hs : s ∈ cyclicWords (tailRelator H x y j n))
    (hs' : s' ∈ cyclicWords (tailRelator H x y j n))
    (hl : l <:+: s) (hr : r <:+: s')
    (hdx : TailDistinct x n) (hdy : TailDistinct y n)
    (hsize : r.length ≤ l.length) (hbig : 100 * (a.length + z.length + 1) ≤ l.length)
    (he : Eval H x y X r = Eval H x y X a * Eval H x y X l * Eval H x y X z)
    (hcharge : let D := dataOf H x y X (exponents ht x hx).toMonoidHom (exponents ht y hy).toMonoidHom
      ∀ b, ∀ v q : SignedWord (Letters m H x y), word D.eval v = word D.eval q →
        ∀ (w : Weight (D.subgroup b)) (g : G),
          |charge D.eval (D.exponent b) w.val g v - charge D.eval (D.exponent b) w.val g q| ≤
            (B : ℤ) * (v.length + q.length)) :
    ConnectedTriple H x y X (Eval H x y X a) l r := by
  let ex := (exponents ht x hx).toMonoidHom
  let ey := (exponents ht y hy).toMonoidHom
  let D := dataOf H x y X ex ey
  let E := Eval H x y X
  let g := E a
  have heval (w) : word D.eval w = E w := eval_data H x y X ex ey w
  have helem (a) : signed D.eval a = E [a] := data_signed H x y X ex ey a
  have hmem (a b) (ha : D.tag a.1 = some b) : signed D.eval a ∈ D.subgroup b := by
    rw [helem, data_subgroup]
    exact colour_mem H x y X a (!b) (colour_tag H x y a b ha)
  have hdis b u (hb : u ∈ D.subgroup b) (hc : u ∈ D.subgroup (!b)) : u = 1 := by
    cases b <;> first | exact hd _ hb hc | exact hd _ hc hb
  have hreg := D.regular_infix (rotated_regular H x y X ex ey j n s hs) hl
  have hreg' := D.regular_infix (rotated_regular H x y X ex ey j n s' hs') hr
  obtain ⟨dir, hL, hsign⟩ :=
    cycle_access H x y X ex ey ht hx hy rfl rfl j hs hl
  obtain ⟨dir', hL', hsign'⟩ :=
    cycle_access H x y X ex ey ht hx hy rfl rfl j hs' hr
  let a' := invWord a
  let z' := invWord z
  have hea : word D.eval a' = g⁻¹ := by
    change word D.eval (invWord a) = (E a)⁻¹
    rw [word_inv, heval]
  have hez : word D.eval z' = (E z)⁻¹ := by
    change word D.eval (invWord z) = (E z)⁻¹
    rw [word_inv, heval]
  have hsmall (dir) (w) (hw : D.Large w n dir) : D.Large w (8 * B + 1) dir := by
    intro e he b htag
    exact (show ((8 * B + 1 : ℕ) : ℤ) ≤ (n : ℤ) by exact_mod_cast (show 8 * B + 1 ≤ n by omega)).trans
      (hw e he b htag)
  have hN := D.nodup_of_regular B hcharge l hreg dir (hsmall dir l hL)
  have hN' := D.nodup_of_regular B hcharge r hreg' dir' (hsmall dir' r hL')
  have hcomp : word D.eval l = word D.eval (a' ++ r ++ z') := by
    change E r = E a * E l * E z at he
    rw [word_append, word_append, hea, hez, heval, heval, he]
    dsimp [g]
    group
  have ha' : a'.length = a.length := by simp [a', invWord]
  have hz' : z'.length = z.length := by simp [z', invWord]
  have hcost : B * (l.length + a'.length + r.length + z'.length) <
      n * (D.tally false l - (a'.length + z'.length)) := by
    have hl' := hreg.1 l (List.infix_refl l) false
    let t := D.tally false l - (a'.length + z'.length)
    have ht : 0 < t := by dsimp [t]; omega
    have hsize' : l.length + a'.length + r.length + z'.length ≤ 9 * t := by
      dsimp [t]
      omega
    calc
      _ ≤ B * (9 * t) := Nat.mul_le_mul_left B hsize'
      _ = (9 * B) * t := by ring
      _ < n * t := Nat.mul_lt_mul_of_pos_right (by omega) ht
  have hdir := D.equal_direction false B n g l a' r z' dir dir' (hcharge false)
    hL hL' (hN false g) hcomp hcost
  have hbudget := D.long_matching_budget B n g l a' r z' dir hcharge hreg hL hn hcomp hsize
    (by simpa [ha', hz'] using hbig)
  have hqstart : g * word D.eval a' = 1 := by rw [hea, mul_inv_cancel]
  rw [hqstart] at hbudget
  obtain ⟨i, f, hloc⟩ := D.location_run g 1 l r (by decide : 0 < 7) hbudget
  have hnf : (r.filter fun e => D.tag e.1 == none).length ≤ 1 := by
    have hsub := hr.sublist.filter (fun e => D.tag e.1 == none)
    exact hsub.length_le.trans (le_of_eq (neutral_cyclic H x y j n s' hs'))
  obtain ⟨p, q, hw | hw⟩ :=
    D.location_window B n (by omega) hcharge hmem hreg hreg' hL' (fun b => hN b g) hN'
      (D.neutral_unique r hnf) (f := fun k => f (k.castLE (by decide))) (fun k => hloc (k.castLE (by decide)))
  · exact connected_forward H x y X ex ey hreg hw.1 hw.2.1 hw.2.2
  · obtain ⟨hp, hq, hinv⟩ := D.location_reversed_value hmem hdis hreg hw.1 hw.2.1 hw.2.2
    obtain ⟨_, _, b, hb, hb', _⟩ := hw.2.1
    rw [helem, helem] at hinv
    have hp' : l[p + 1] ∈ s := hl.sublist.subset (List.getElem_mem hp)
    have hq' : r[q + 1] ∈ s' := hr.sublist.subset (List.getElem_mem hq)
    have hsg : l[p + 1].2 = r[q + 1].2 :=
      (hsign _ (List.getElem_mem hp)).trans (hdir.trans (hsign' _ (List.getElem_mem hq)).symm)
    exact (cyclic_colour_not_inverse H x y X j (!b) hs hs' hp' hq' hdx hdy
      (colour_tag H x y _ b hb) (colour_tag H x y _ b hb') hsg hinv).elim

theorem cover_adjacent_cosets :
    OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
  intro G inst H x y m X j ht hx hy hd ha ε
  let ex := (exponents ht x hx).toMonoidHom
  let ey := (exponents ht y hy).toMonoidHom
  let D := dataOf H x y X ex ey
  obtain ⟨⟨Bx, hBx⟩, ⟨By, hBy⟩⟩ := signedBounds_of_area H x y X ex ey ha
  let B := max Bx By
  let M := 200 * B + 1
  let F : Set G := (fun i : ℕ => x ^ i) '' ↑(Finset.range M)
  let L := 100 * (2 * ε + 1)
  refine ⟨L, F, (Finset.range M).finite_toSet.image _, fun n hn s hs s' hs' u v u' v' a b h h' ha hb he hh => ?_⟩
  have hMn : M ≤ n := by
    by_contra! hh
    apply (hn.1 0 hn.2.1).1
    exact ⟨n, Finset.mem_range.mpr hh, by simp⟩
  have hcharge c : ∀ v q : SignedWord (Letters m H x y), word D.eval v = word D.eval q →
      ∀ (z : Weight (D.subgroup c)) (g : G),
        |charge D.eval (D.exponent c) z.val g v - charge D.eval (D.exponent c) z.val g q| ≤
          (B : ℤ) * (v.length + q.length) := by
    intro v q heq z g
    cases c
    · exact (hBx v q heq z g).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_left Bx By) (by positivity))
    · exact (hBy v q heq z g).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast le_max_right Bx By) (by positivity))
  have huv : u <:+: s := ⟨[], v, by simpa using h.symm⟩
  have huv' : u' <:+: s' := ⟨[], v', by simpa using h'.symm⟩
  have hLa : 100 * (a.length + b.length + 1) ≤ L := Nat.mul_le_mul_left _ (by omega)
  change Eval H x y X u' = Eval H x y X a * Eval H x y X u * Eval H x y X b at he
  change ConnectedTriple H x y X (Eval H x y X a) u u'
  by_cases hsize : u'.length ≤ u.length
  · apply long_triangle_ordered H x y X ht hx hy hd j B hMn hs hs' huv huv' hn.2.2.1 hn.2.2.2
      hsize (hLa.trans ?_) he hcharge
    simpa [max_eq_left hsize] using hh
  · have hsize' : u.length ≤ u'.length := by omega
    have hLL : L ≤ u'.length := by simpa [max_eq_right hsize'] using hh
    have heval_inv (l) : Eval H x y X (invWord l) = (Eval H x y X l)⁻¹ := by
      rw [← eval_data H x y X ex ey, word_inv, eval_data]
    have hrev : Eval H x y X u =
      Eval H x y X (invWord a) * Eval H x y X u' * Eval H x y X (invWord b) := by
      rw [heval_inv, heval_inv, he]
      group
    have hbig : 100 * ((invWord a).length + (invWord b).length + 1) ≤ u'.length := by
      simpa [invWord] using hLa.trans hLL
    have htri := long_triangle_ordered H x y X ht hx hy hd j B hMn hs' hs huv' huv
      hn.2.2.1 hn.2.2.2 hsize' hbig hrev hcharge
    simpa [heval_inv] using connectedTriple_swap H x y X htri

end Tail

end OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H3_R1.H1 := OMA.P_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H3_R1_H1.cover_adjacent_cosets
