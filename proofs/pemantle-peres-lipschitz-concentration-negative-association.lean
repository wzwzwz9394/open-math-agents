import OMAStatements.S_pemantle_peres_lipschitz_concentration_negative_association

/-!
# Negative association does not imply concentration of Lipschitz functions

Source: https://arxiv.org/abs/1108.0687 (Conjecture 1.2, question of E. Mossel)
Credit: @Cameron-Lyons

For a fixed b and every positive q the example has 10000 b q bits.
A function of Hamming Lipschitz constant one exceeds its mean by at least q
with probability at least 1/2000. All probability calculations are finite.

Two negatively associated laws correspond to a linear space and a distant
translate. One can recover an approximate word by looking at all b bits
of each block. The test is the distance of that word to the first space.
A single distinguished bit in each block is necessary for reading its
sign. No two disjoint families of distinguished bits can both tell the
two laws apart. Hence the equal mixture is negatively associated.

Two local constructions are important. First a system of pairwise
transfers permits the sharing of a common random sign among several
marked levels, with a small chance of erasure. Second a sampling scheme
near the middle rank encodes each marked level by a block of bits. The
proof controls all ways of splitting those bits between two observers.
-/

/-! ## 1. Finite laws, products, and negative association -/

namespace Mossel
open Real Finset
noncomputable section

variable {A B C I : Type}

structure Law (A : Type) where
  E : (A → ℝ) → ℝ
  const : ∀ c, E (fun _ => c) = c
  add : ∀ f g, E (fun x => f x + g x) = E f + E g
  mul : ∀ c f, E (fun x => c * f x) = c * E f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → E f ≤ E g
  fin : ∃ s : Finset A, ∀ f g, (∀ x ∈ s, f x = g x) → E f = E g

namespace Law
variable (P : Law A) (Q : Law B)

lemma congr {f g : A → ℝ} (h : ∀ x, f x = g x) : P.E f = P.E g :=
  congrArg P.E (funext h)

lemma mul' (f : A → ℝ) (c : ℝ) : P.E (fun x => f x * c) = P.E f * c := by
  simp only [mul_comm _ c, mul]

lemma sub (f g : A → ℝ) : P.E (fun x => f x - g x) = P.E f - P.E g := by
  simpa [sub_eq_add_neg] using P.add f (fun x => -1 * g x) |>.trans
    (congrArg (P.E f + ·) (P.mul (-1) g))

lemma sum (s : Finset I) (f : A → I → ℝ) :
    P.E (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, P.E (fun x => f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [const]
  | @insert i s hi ih => simp only [sum_insert hi, add, ih]

lemma le {f : A → ℝ} {c : ℝ} (h : ∀ x, f x ≤ c) : P.E f ≤ c :=
  (P.mono h).trans_eq (P.const c)

lemma ge {f : A → ℝ} {c : ℝ} (h : ∀ x, c ≤ f x) : c ≤ P.E f :=
  (P.const c).symm.trans_le (P.mono h)

def weight (a : A) : ℝ := by
  classical
  exact P.E (fun x => if a = x then 1 else 0)

lemma weight_ge (a : A) : 0 ≤ P.weight a := by
  classical
  exact P.ge (fun x => by split <;> norm_num)

lemma expand (s : Finset A) (f : A → ℝ)
    (h : ∀ g, (∀ x ∈ s, f x = g x) → P.E f = P.E g) :
    P.E f = ∑ i ∈ s, P.weight i * f i := by
  classical
  rw [h (fun x => ∑ i ∈ s, (if i = x then 1 else 0) * f i) (by
    intro x hx; simp [ite_mul, hx]), P.sum]
  exact sum_congr rfl fun i _ => P.mul' _ _

lemma total [Fintype A] (f : A → ℝ) : P.E f = ∑ i, P.weight i * f i :=
  P.expand _ _ fun g h => P.congr fun i => h i (mem_univ _)

lemma swap (f : A → B → ℝ) :
    P.E (fun x => Q.E (f x)) = Q.E (fun y => P.E (fun x => f x y)) := by
  obtain ⟨s, h⟩ := P.fin
  simp only [P.expand s _ (h _), Q.sum, Q.mul]

lemma ext {P Q : Law A} (h : ∀ f, P.E f = Q.E f) : P = Q := by
  cases P; cases Q; congr; exact funext h

def sure (a : A) : Law A where
  E f := f a
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono h := h a
  fin := ⟨{a}, fun _ _ h => h a (mem_singleton_self _)⟩

def bind (K : A → Law B) : Law B where
  E f := P.E (fun x => (K x).E f)
  const c := by simp only [const]
  add f g := by simp only [add]
  mul c f := by simp only [mul]
  mono h := P.mono fun x => (K x).mono h
  fin := by
    classical
    obtain ⟨s, h⟩ := P.fin
    choose t ht using fun x => (K x).fin
    exact ⟨s.biUnion t, fun f g hfg => h _ _ fun x hx => ht x _ _ fun y hy =>
      hfg y (mem_biUnion.mpr ⟨x, hx, hy⟩)⟩

def map (v : A → B) : Law B := P.bind fun x => sure (v x)

lemma mapE (v : A → B) (f : B → ℝ) : (P.map v).E f = P.E (fun x => f (v x)) := rfl
lemma bindE (K : A → Law B) (f : B → ℝ) :
    (P.bind K).E f = P.E (fun x => (K x).E f) := rfl

def pm (s : Finset A) (p : A → ℝ) (hp : ∀ a ∈ s, 0 ≤ p a) (hs : ∑ a ∈ s, p a = 1) :
    Law A where
  E f := ∑ a ∈ s, p a * f a
  const c := by rw [← Finset.sum_mul, hs, one_mul]
  add f g := by simp only [mul_add, sum_add_distrib]
  mul c f := by simp only [Finset.mul_sum, mul_left_comm c]
  mono h := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i) (hp i hi)
  fin := ⟨s, fun f g h => sum_congr rfl fun i hi => by rw [h i hi]⟩

def uni (A : Type) [Fintype A] [Nonempty A] : Law A :=
  pm univ (fun _ => (Fintype.card A : ℝ)⁻¹) (by intros; positivity) (by
    simp [Fintype.card_ne_zero])

lemma uniE [Fintype A] [Nonempty A] (f : A → ℝ) :
    (uni A).E f = (∑ a, f a) / Fintype.card A := by
  unfold uni pm
  simp only [← Finset.mul_sum, div_eq_inv_mul]

def coin (p : ℝ) (l : 0 ≤ p) (u : p ≤ 1) : Law Bool where
  E f := (1-p) * f false + p * f true
  const c := by ring
  add f g := by ring
  mul c f := by ring
  mono h := add_le_add (mul_le_mul_of_nonneg_left (h _) (by linarith))
    (mul_le_mul_of_nonneg_left (h _) l)
  fin := ⟨univ, fun f g h => by rw [show f = g from funext fun a => h a (mem_univ _)]⟩

def fair := coin (1/2) (by norm_num) (by norm_num)
lemma fairE (f : Bool → ℝ) : fair.E f = (f false + f true) / 2 := by
  unfold fair coin
  dsimp
  ring

lemma uni_equiv [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (e : A ≃ B) (f : B → ℝ) : (uni A).E (fun a => f (e a)) = (uni B).E f := by
  rw [uniE, uniE, Fintype.card_congr e, Equiv.sum_comp]

lemma bilinear (f g : A → ℝ) :
    P.E (fun x => P.E fun y => (f x - f y) * (g y - g x)) =
    2 * (P.E f * P.E g - P.E (fun x => f x * g x)) := by
  simp only [sub_mul, mul_sub, sub, const, mul, mul']
  ring

lemma reverse {f g : A → ℝ} (h : ∀ x y, 0 ≤ (f x - f y) * (g y - g x)) :
    P.E (fun x => f x * g x) ≤ P.E f * P.E g := by
  have aux := P.ge (fun x => P.ge (h x))
  rw [bilinear] at aux
  linarith

lemma opp [LinearOrder A] {f g : A → ℝ} (hf : Monotone f) (hg : Antitone g) :
    P.E (fun x => f x * g x) ≤ P.E f * P.E g := by
  apply P.reverse
  intro x y
  rcases le_total x y with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
  · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))

section
open Function
variable [DecidableEq I] (K : I → Law A)

def step (i : I) (L : Law (I → A)) : Law (I → A) :=
  (K i).bind fun a => L.map fun x => update x i a

instance stepsComm : LeftCommutative (step K) where
  left_comm i j L := by
    by_cases h : i = j
    · rw [h]
    apply ext
    intro f
    simp only [step, bindE, mapE]
    rw [swap (K i) (K j)]
    simp only [update_comm h]

def draw (s : Finset I) (x : I → A) : Law (I → A) :=
  s.val.foldr (step K) (sure x)

lemma draw0 (x : I → A) (f : (I → A) → ℝ) : (draw K ∅ x).E f = f x := rfl

lemma draw1 {i : I} {s : Finset I} (hi : i ∉ s) (x : I → A) (f : (I → A) → ℝ) :
    (draw K (insert i s) x).E f =
      (K i).E (fun a => (draw K s x).E fun y => f (update y i a)) := by
  unfold draw
  rw [insert_val_of_notMem hi, Multiset.foldr_cons]
  rfl

lemma draw1' {i : I} {s : Finset I} (hi : i ∉ s) (x : I → A) (f : (I → A) → ℝ) :
    (draw K (insert i s) x).E f =
      (draw K s x).E (fun y => (K i).E fun a => f (update y i a)) := by
  rw [draw1 K hi, swap]

lemma fixed {s : Finset I} (x : I → A) {f g : (I → A) → ℝ}
    (h : ∀ y, (∀ i ∉ s, y i = x i) → f y = g y) :
    (draw K s x).E f = (draw K s x).E g := by
  induction s using Finset.induction_on generalizing f g with
  | empty => exact h x fun _ _ => rfl
  | @insert i s hi ih =>
    rw [draw1 K hi, draw1 K hi]
    refine (K i).congr fun a => ih fun y hy => h _ fun j hj => ?_
    simp only [mem_insert, not_or] at hj
    rw [update_of_ne hj.1, hy _ hj.2]

lemma draw_prod (s : Finset I) (x : I → A) (f : I → A → ℝ) :
    (draw K s x).E (fun w => ∏ i ∈ s, f i (w i)) = ∏ i ∈ s, (K i).E (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [const]
  | @insert i s hi ih =>
    rw [draw1 K hi, prod_insert hi]
    simp only [prod_insert hi, update_self, mul]
    have e (a : A) : (draw K s x).E (fun w => ∏ j ∈ s, f j (update w i a j)) =
        ∏ j ∈ s, (K j).E (f j) := by
      rw [← ih]
      exact congr _ fun w => prod_congr rfl fun j hj => by
        rw [update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    simp only [e, mul']

variable [Fintype I]

lemma ext_prod {R T : Law (I → A)}
    (h : ∀ f : I → A → ℝ,
      R.E (fun x => ∏ i, f i (x i)) = T.E (fun x => ∏ i, f i (x i))) : R = T := by
  classical
  obtain ⟨s, hs⟩ := R.fin
  obtain ⟨t, ht⟩ := T.fin
  apply ext
  intro f
  rw [R.expand (s ∪ t) f (fun g y => hs f g fun a ha => y _ (mem_union_left _ ha)),
      T.expand (s ∪ t) f (fun g y => ht f g fun a ha => y _ (mem_union_right _ ha))]
  refine sum_congr rfl fun x _ => congrArg (· * f x) ?_
  have e : (fun w : I → A => if x = w then (1:ℝ) else 0) =
      fun w => ∏ i, (if x i = w i then (1 : ℝ) else 0) := by
    funext w
    by_cases h' : x = w
    · simp [h']
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h'
    rw [if_neg h', Finset.prod_eq_zero (mem_univ i) (by simp [hi])]
  unfold weight
  refine Eq.trans ?_ ((h (fun i a => if x i = a then 1 else 0)).trans ?_)
  · apply R.congr
    intro w
    refine Eq.trans ?_ (congrFun e w)
    by_cases hw : x = w <;> simp [hw]
  · apply T.congr
    intro w
    refine (congrFun e w).symm.trans ?_
    by_cases hw : x = w <;> simp [hw]

variable [Nonempty A]
def tensor : Law (I → A) := draw K univ (fun _ => Classical.arbitrary A)

lemma tensor_prod (f : I → A → ℝ) :
    (tensor K).E (fun w => ∏ i, f i (w i)) = ∏ i, (K i).E (f i) :=
  draw_prod _ _ _ _

lemma renew (i : I) (f : (I → A) → ℝ) :
    (tensor K).E f = (K i).E (fun a => (tensor K).E fun y => f (update y i a)) := by
  unfold tensor
  conv => lhs; arg 1; arg 2; rw [← insert_erase (mem_univ i)]
  rw [draw1 K (notMem_erase _ _)]
  apply (K i).congr
  intro a
  conv => rhs; arg 1; arg 2; rw [← insert_erase (mem_univ i)]
  rw [draw1 K (notMem_erase _ _)]
  simp only [update_idem, const]

lemma marginal (i : I) (f : A → ℝ) : (tensor K).E (fun w => f (w i)) = (K i).E f := by
  rw [renew K i]
  simp only [update_self, const]

lemma tensor_map [Nonempty B] (v : I → A → B) :
    (tensor K).map (fun w i => v i (w i)) = tensor (fun i => (K i).map (v i)) := by
  apply ext_prod
  intro f
  simp only [mapE, tensor_prod]
  exact tensor_prod K (fun i a => f i (v i a))

lemma tensor_bind [Nonempty B] (v : I → A → Law B) :
    (tensor K).bind (fun w => tensor fun i => v i (w i)) =
      tensor (fun i => (K i).bind (v i)) := by
  apply ext_prod
  intro f
  simp only [bindE, tensor_prod]
  exact tensor_prod K (fun i a => (v i a).E (f i))

lemma tensor_eq (L : I → Law A) (s : Set I) {f : (I → A) → ℝ}
    (h : DependsOn f s) (he : ∀ i ∈ s, K i = L i) : (tensor K).E f = (tensor L).E f := by
  classical
  let v := fun i a => if i ∈ s then a else Classical.arbitrary A
  have hh (M : I → Law A) : (tensor M).E f =
      (tensor fun i => (M i).map (v i)).E f := by
    rw [← tensor_map, mapE]
    exact congr _ fun x => h fun i hi => by simp [v, hi]
  rw [hh, hh L]
  congr 2
  funext i
  by_cases hi : i ∈ s
  · rw [he i hi]
  apply ext
  intro g
  simp [mapE, v, hi, const]

end

open Function
section
variable [DecidableEq I] (K : I → Law A) {f g : (I → A) → ℝ}

def Opposed (f g : (I → A) → ℝ) : Prop := ∀ (i : I) (x y : I → A) (a b : A),
    0 ≤ (f (update x i a) - f (update x i b)) * (g (update y i b) - g (update y i a))

lemma Opposed.freeze (h : Opposed f g) (i : I) (v : A) :
    Opposed (fun x => f (update x i v)) (fun x => g (update x i v)) := by
  intro j x y a b
  by_cases he : j = i
  · simp [he]
  · simp only [update_comm he]
    exact h _ _ _ _ _

lemma cov (R : Law (I → A)) (h : Opposed f g) (i : I) :
    (K i).E (fun a => R.E (fun x => f (update x i a)) * R.E (fun x => g (update x i a))) ≤
      (K i).E (fun a => R.E fun x => f (update x i a)) *
        (K i).E (fun a => R.E fun x => g (update x i a)) := by
  apply reverse
  intro a b
  rw [← sub, ← sub, ← mul']
  apply R.ge
  intro x
  rw [← mul]
  exact R.ge fun y => h i x y a b

lemma draw_cov (s : Finset I) (z : I → A) (h : Opposed f g) :
    (draw K s z).E (fun x => f x * g x) ≤ (draw K s z).E f * (draw K s z).E g := by
  induction s using Finset.induction_on generalizing f g with
  | empty => exact le_rfl
  | @insert i s hi ih =>
    rw [draw1 K hi, draw1 K hi, draw1 K hi]
    exact ((K i).mono fun a => ih (h.freeze i a)).trans (cov K _ h i)

lemma upd_le [Preorder A] {x y : I → A} (h : x ≤ y) (i : I) {a b : A} (hab : a ≤ b) :
    update x i a ≤ update y i b := by
  intro j
  by_cases e : j = i
  · simpa [e]
  · simpa [update_of_ne e] using h j

variable [Fintype I] [Nonempty A]

lemma tensor_cov (h : Opposed f g) :
    (tensor K).E (fun x => f x * g x) ≤ (tensor K).E f * (tensor K).E g :=
  draw_cov _ _ _ h

lemma harris [LinearOrder A] (hf : Monotone f) (hg : Antitone g) :
    (tensor K).E (fun x => f x * g x) ≤ (tensor K).E f * (tensor K).E g := by
  apply tensor_cov
  intro i x y a b
  rcases le_total a b with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf (upd_le le_rfl i h)))
      (sub_nonpos.mpr (hg (upd_le le_rfl i h)))
  · exact mul_nonneg (sub_nonneg.mpr (hf (upd_le le_rfl i h)))
      (sub_nonneg.mpr (hg (upd_le le_rfl i h)))

end

def NA [Preorder A] (R : Law (I → A)) : Prop :=
  ∀ {s t : Set I} {f g : (I → A) → ℝ}, Disjoint s t → DependsOn f s → DependsOn g t →
    Monotone f → Monotone g → R.E (fun w => f w * g w) ≤ R.E f * R.E g

variable {J : Type}

lemma NA.image [Preorder A] [Preorder B] {R : Law (I → A)} (h : NA R)
    (v : (I → A) → J → B) (hv : Monotone v) (p : I → J)
    (hp : ∀ j x y, (∀ i, p i = j → x i = y i) → v x j = v y j) : NA (R.map v) := by
  intro s t f g hst hf hg mf mg
  exact h (hst.preimage p) (f := fun w => f (v w)) (g := fun w => g (v w))
    (fun _ _ e => hf fun j hj => hp j _ _ fun i hi => e i (by simpa [Set.mem_preimage, hi]))
    (fun _ _ e => hg fun j hj => hp j _ _ fun i hi => e i (by simpa [Set.mem_preimage, hi]))
    (mf.comp hv) (mg.comp hv)

def On (f : (I → J → A) → ℝ) (s : Set (I × J)) :=
  ∀ ⦃x y : I → J → A⦄, (∀ i j, (i,j) ∈ s → x i j = y i j) → f x = f y

def Blocks [Preorder A] (R : Law (I → J → A)) : Prop :=
  ∀ {s t : Set (I × J)} {f g : (I → J → A) → ℝ}, Disjoint s t → On f s → On g t →
    Monotone f → Monotone g → R.E (fun w => f w * g w) ≤ R.E f * R.E g

lemma Blocks.flat [Preorder A] {R : Law (I → J → A)} (h : Blocks R) :
    NA (R.map (fun w (p : I × J) => w p.1 p.2)) := by
  intro s t f g hst hf hg mf mg
  exact h (f := fun w => f fun p => w p.1 p.2) (g := fun w => g fun p => w p.1 p.2)
    hst (fun _ _ e => hf fun _ hp => e _ _ hp) (fun _ _ e => hg fun _ hp => e _ _ hp)
    (fun _ _ H => mf fun _ => H _ _) (fun _ _ H => mg fun _ => H _ _)

section
variable [DecidableEq I] {s t : Set (I × J)} {f g : (I → J → A) → ℝ}

lemma On.part (hf : On f s) (x : I → J → A) (i : I) :
    DependsOn (fun a => f (update x i a)) {j | (i,j) ∈ s} := by
  intro a b hab
  refine hf fun k j hkj => ?_
  by_cases hk : k = i
  · subst k; simpa using hab j hkj
  · simp [update_of_ne hk]

lemma On.freeze (hf : On f s) (i : I) (a : J → A) :
    On (fun x => f (update x i a)) s := by
  intro x y h
  apply hf
  intro k j hk
  by_cases e : k = i
  · simp [e]
  · simpa [update_of_ne e] using h k j hk

lemma On.mean (hf : On f s) (i : I) (L : Law (J → A)) :
    On (fun x => L.E (fun a => f (update x i a))) s :=
  fun _ _ h => L.congr fun a => (hf.freeze i a) h

lemma draw_blocks [Preorder A] (K : I → Law (J → A)) (h : ∀ i, NA (K i))
    (u : Finset I) (z : I → J → A) : Blocks (draw K u z) := by
  induction u using Finset.induction_on with
  | empty => intro _ _ _ _ _ _ _ _ _; exact le_rfl
  | @insert i u hi ih =>
    intro s t f g hst hf hg mf mg
    rw [draw1' K hi, draw1' K hi, draw1' K hi]
    refine le_trans ((draw K u z).mono fun w =>
      h i (hst.preimage (Prod.mk i)) (hf.part w i) (hg.part w i)
        (fun _ _ he => mf (upd_le le_rfl i he)) (fun _ _ he => mg (upd_le le_rfl i he))) ?_
    exact ih hst (hf.mean i _) (hg.mean i _)
      (fun _ _ he => (K i).mono fun _ => mf (upd_le he i le_rfl))
      (fun _ _ he => (K i).mono fun _ => mg (upd_le he i le_rfl))

lemma tensor_blocks [Preorder A] [Fintype I] [Nonempty A]
    (K : I → Law (J → A)) (h : ∀ i, NA (K i)) : Blocks (tensor K) := draw_blocks _ h _ _

end

end Law
end
end Mossel

/-! ## 2. Expanding negatively associated inputs into blocks -/

namespace Mossel
open Real Finset
noncomputable section

open Law Function
variable {A I J : Type} [Preorder A]

-- A common comparison law on a block. Reconstruction of either marginal
-- after the split only needs positivity on its own set of coordinates.
structure Channel (J A : Type) [Preorder A] where
  K : A → Law (J → Bool)
  B : Law (J → Bool)
  up : ∀ {a b}, a ≤ b → ∀ {f}, Monotone f → (K a).E f ≤ (K b).E f
  dom : ∀ a {f}, Monotone f → B.E f ≤ (K a).E f
  localCov : ∀ a {s t : Set J} {f g : (J → Bool) → ℝ}, Disjoint s t →
    DependsOn f s → DependsOn g t → Monotone f → Monotone g →
    (K a).E (fun u => f u * g u) ≤
      (K a).E f * B.E g + B.E f * (K a).E g - B.E f * B.E g
  split : ∀ s t : Set J, Disjoint s t → ∃ p : ℝ, 0 < p ∧ 0 < 1-p ∧
    (∀ a {f}, DependsOn f s → (∀ b, 0 ≤ f b) → (1-p) * B.E f ≤ (K a).E f) ∧
    (∀ a {g}, DependsOn g t → (∀ b, 0 ≤ g b) → p * B.E g ≤ (K a).E g)

namespace Channel
variable (C : Channel J A)
variable {S T : Set I} {s t : Set (I × J)} [DecidableEq I]
abbrev Test (I J A : Type) := (I → A) → (I → J → Bool) → ℝ

structure Good (S : Set I) (s : Set (I × J)) (f : Test I J A) : Prop where
  dep : ∀ y, DependsOn (fun x => f x y) S
  supp : ∀ x, On (f x) s
  mf : ∀ y, Monotone fun x => f x y
  mg : ∀ x, Monotone (f x)

variable {f g : Test I J A} (i : I)

def ref (f : Test I J A) : Test I J A :=
  fun x y => C.B.E fun v => f x (update y i v)
def mix (f : Test I J A) : Test I J A :=
  fun x y => (C.K (x i)).E fun v => f x (update y i v)
def boost (p : ℝ) (f : Test I J A) : Test I J A :=
  fun x y => C.mix i f x y - p * C.ref i f x y

lemma Good.refg (h : Good S s f) : Good S s (C.ref i f) where
  dep y := fun _ _ he => C.B.congr fun v => h.dep _ he
  supp x := (h.supp x).mean i _
  mf y := fun _ _ he => C.B.mono fun v => h.mf _ he
  mg x := fun _ _ he => C.B.mono fun v => h.mg _ (upd_le he i le_rfl)

lemma Good.boostg (h : Good S s f) {p : ℝ}
    (hm : ∀ a {l}, DependsOn l {j | (i,j) ∈ s} → (∀ b, 0 ≤ l b) →
      p * C.B.E l ≤ (C.K a).E l) : Good (insert i S) s (C.boost i p f) where
  dep y := by
    intro x z hxz
    have he : x i = z i := hxz _ (Set.mem_insert _ _)
    have hu : f x = f z := funext fun w => h.dep _ fun j hj => hxz j (Set.mem_insert_of_mem _ hj)
    simp only [boost, mix, ref, hu, he]
  supp x := by
    intro y z e
    simp only [boost, mix, ref, (h.supp x).mean i _ e]
  mf y := by
    intro x z he
    let l := fun v => f z (update y i v) - f x (update y i v)
    have hh := hm (x i) (l := l)
      (fun a b e => congrArg₂ (· - ·) ((h.supp z).part y i e) ((h.supp x).part y i e))
      (fun v => sub_nonneg.mpr (h.mf _ he))
    have hh' := C.up (he i) (f := fun v => f z (update y i v))
      (fun _ _ e => h.mg _ (upd_le le_rfl _ e))
    simp only [l, Law.sub] at hh
    unfold boost mix ref
    linarith
  mg x := by
    intro y z he
    let l := fun v => f x (update z i v) - f x (update y i v)
    have hh := hm (x i) (l := l)
      (fun a b e => congrArg₂ (· - ·) ((h.supp x).part z i e) ((h.supp x).part y i e))
      (fun v => sub_nonneg.mpr (h.mg _ (upd_le he _ le_rfl)))
    simp only [l, Law.sub] at hh
    unfold boost mix ref
    linarith

variable (P : Law (I → A)) (z : I → J → Bool)
def avg (u : Finset I) : Law ((I → A) × (I → J → Bool)) :=
  P.bind fun x => (draw (fun j => C.K (x j)) u z).map (Prod.mk x)

lemma next {u : Finset I} (hi : i ∉ u) (f : Test I J A) :
    (C.avg P z (insert i u)).E (uncurry f) = (C.avg P z u).E (uncurry (C.mix i f)) := by
  apply P.congr
  intro x
  exact draw1' _ hi z (f x)

lemma boost_avg (u : Finset I) (p : ℝ) (f : Test I J A) :
    (C.avg P z u).E (uncurry (C.boost i p f)) =
    (C.avg P z u).E (uncurry (C.mix i f)) - p * (C.avg P z u).E (uncurry (C.ref i f)) := by
  rw [← Law.mul, ← Law.sub]
  rfl

lemma ref_le (u : Finset I) (h : Good S s f) :
    (C.avg P z u).E (uncurry (C.ref i f)) ≤ (C.avg P z u).E (uncurry (C.mix i f)) := by
  apply Law.mono
  rintro ⟨x,y⟩
  exact C.dom (x i) (f := fun v => f x (update y i v))
    (fun _ _ e => h.mg _ (upd_le le_rfl _ e))

lemma local_split (h : Good S s f) (k : Good T t g) (d : Disjoint s t)
    (p : ℝ) (x : I → A) (y : I → J → Bool) :
    C.mix i (fun x y => f x y * g x y) x y ≤
      C.boost i (1-p) f x y * C.ref i g x y + C.ref i f x y * C.boost i p g x y := by
  have hh := C.localCov (x i) (d.preimage (Prod.mk i)) ((h.supp x).part y i)
    ((k.supp x).part y i) (fun _ _ e => h.mg _ (upd_le le_rfl _ e))
    (fun _ _ e => k.mg _ (upd_le le_rfl _ e))
  unfold boost mix ref
  linarith

lemma induction_bound (hP : NA P) (d : Disjoint s t) (u : Finset I)
    (h : Good S s f) (k : Good T t g) (e : Disjoint S T)
    (w : ∀ i ∈ u, i ∉ S ∧ i ∉ T) :
    (C.avg P z u).E (uncurry (fun x y => f x y * g x y)) ≤
    (C.avg P z u).E (uncurry f) * (C.avg P z u).E (uncurry g) := by
  induction u using Finset.induction_on generalizing S T f g with
  | empty => exact hP e (h.dep z) (k.dep z) (h.mf z) (k.mf z)
  | @insert i u hi ih =>
    obtain ⟨p, _, _, ha, hb⟩ := C.split _ _ (d.preimage (Prod.mk i))
    obtain ⟨ni, nj⟩ := w i (mem_insert_self _ _)
    have e1 : Disjoint (insert i S) T := by simpa using And.intro nj e
    have e2 : Disjoint S (insert i T) := by simpa using And.intro ni e
    have wo (j) (hj : j ∈ u) : j ∉ S ∧ j ∉ T := w _ (mem_insert_of_mem hj)
    have ne (j) (hj : j ∈ u) : j ≠ i := by rintro rfl; contradiction
    have h1 := ih (h.boostg C i ha) (k.refg C i) e1 (fun j hj =>
      ⟨by simp [ne j hj, (wo j hj).1], (wo j hj).2⟩)
    have h2 := ih (h.refg C i) (k.boostg C i hb) e2 (fun j hj =>
      ⟨(wo j hj).1, by simp [ne j hj, (wo j hj).2]⟩)
    rw [next C i P z hi, next C i P z hi, next C i P z hi]
    refine le_trans ((C.avg P z u).mono
      (g := fun y => uncurry (fun x y => C.boost i (1-p) f x y * C.ref i g x y) y +
        uncurry (fun x y => C.ref i f x y * C.boost i p g x y) y)
      (fun y => C.local_split i h k d p y.1 y.2)) ?_
    rw [Law.add]
    apply (add_le_add h1 h2).trans
    rw [boost_avg, boost_avg]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (C.ref_le i P z u h))
      (sub_nonneg.mpr (C.ref_le i P z u k))]

lemma apply_NA [Fintype I] (hP : NA P) :
    Blocks (P.bind (fun x => tensor fun j => C.K (x j))) := by
  intro s t f g d hf hg mf mg
  have h : Good (∅ : Set I) s (A := A) (fun _ => f) :=
    ⟨fun _ _ _ _ => rfl, fun _ => hf, fun _ _ _ _ => le_rfl, fun _ => mf⟩
  have k : Good (∅ : Set I) t (A := A) (fun _ => g) :=
    ⟨fun _ _ _ _ => rfl, fun _ => hg, fun _ _ _ _ => le_rfl, fun _ => mg⟩
  exact C.induction_bound P (fun _ => Classical.arbitrary (J → Bool)) hP d univ
    h k (by simp) (by simp)
end Channel

end
end Mossel

namespace Mossel
open Finset Law
noncomputable section

/-! ### Sparse random rows and projections of the resulting linear space -/
def sign (b : Bool) : ℝ := if b then -1 else 1
def unit (x : ℝ) := x = 1 ∨ x = -1

lemma sign_unit (b : Bool) : unit (sign b) := by cases b <;> simp [unit,sign]
lemma unit.sq {x : ℝ} (h : unit x) : x*x = 1 := by rcases h with rfl|rfl <;> norm_num
lemma unit.abs {x : ℝ} (h : unit x) : |x| = 1 := by rcases h with rfl|rfl <;> norm_num
lemma unit.mul {x y : ℝ} (h : unit x) (k : unit y) : unit (x*y) := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> norm_num [unit]

variable {I J U A : Type}

lemma unit.prod {f : I → ℝ} {s : Finset I} (h : ∀ i ∈ s, unit (f i)) :
    unit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [unit]
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h _ (mem_insert_of_mem hj))

-- A finite first-moment bound, without any assumption on independence.
lemma select (P : Law A) (s : Finset I) (bad : I → A → Prop) [∀ i, DecidablePred (bad i)]
    (p : ℝ) (hp : ∀ i ∈ s, P.E (fun a => if bad i a then 1 else 0) ≤ p)
    (h : s.card * p < 1) : ∃ a : A, ∀ i ∈ s, ¬bad i a := by
  by_contra! he
  have hb : 1 ≤ P.E (fun a => ∑ i ∈ s, if bad i a then (1:ℝ) else 0) := by
    apply P.ge
    intro a
    obtain ⟨i, hi, hi'⟩ := he a
    exact le_trans (by simp [hi']) (single_le_sum (f := fun i => if bad i a then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hi)
  rw [P.sum] at hb
  apply h.not_ge
  simpa using hb.trans (sum_le_sum hp)

variable [DecidableEq I] [Fintype U]

def valAt (s : Finset I) (i : I) : ℝ := sign (decide (i ∈ s))
def par (s : Finset I) (r : U → I) : ℝ := ∏ p, valAt s (r p)
def even (d : J → U → I) (s : Finset I) : Prop := ∀ j, par s (d j) = 1

lemma val_union {s t : Finset I} (h : Disjoint s t) (i : I) :
    valAt (s ∪ t) i = valAt s i * valAt t i := by
  by_cases h' : i ∈ s
  · simp [valAt, sign, h', disjoint_left.mp h h']
  · simp [valAt, sign, h']

lemma par_union {s t : Finset I} (h : Disjoint s t) (r : U → I) :
    par (s ∪ t) r = par s r * par t r := by
  simp only [par, val_union h, prod_mul_distrib]

lemma even.empty (d : J → U → I) : even d ∅ := by
  intro j; simp [par, valAt, sign]

lemma even.union {s t : Finset I} {d : J → U → I} (h : even d s)
    (k : even d t) (e : Disjoint s t) : even d (s ∪ t) := by
  intro j; rw [par_union e, h, k, one_mul]

lemma exists_k : ∃ k : ℕ, Odd k ∧ (1 - 2/10000 : ℝ)^k ≤ 1/100 := by
  obtain ⟨k,h⟩ := exists_pow_lt_of_lt_one (show 0 < (1/100:ℝ) by norm_num)
    (show (1 - 2/10000 : ℝ) < 1 by norm_num)
  exact ⟨2*k+1, ⟨k,rfl⟩, (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (show k ≤ 2*k+1 by omega)).trans h.le⟩

section
variable [Fintype I] [Nonempty I] [DecidableEq U]

lemma par_mean (s : Finset I) :
    (tensor (fun _ : U => uni I)).E (par s) = (1 - 2 * (s.card:ℝ) / Fintype.card I)^Fintype.card U := by
  rw [show par (U := U) s = (fun r => ∏ p, valAt s (r p)) from rfl,
    tensor_prod _ (fun _ => valAt s)]
  have eq : valAt s = fun i => 1 - 2 * (if i ∈ s then (1:ℝ) else 0) := by
    funext i; by_cases h : i ∈ s <;> norm_num [valAt,sign,h]
  simp only [eq, uniE, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, sum_boole, filter_mem_eq_inter, univ_inter, prod_const]
  congr 1
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  field_simp

lemma par_bound {q : ℕ} (hn : Fintype.card I = 10000*q) (ho : Odd (Fintype.card U))
    (hk : (1-2/10000 : ℝ)^(Fintype.card U) ≤ 1/100) {s t : Finset I}
    (ds : Disjoint s t) (hs : q ≤ s.card) (ht : q ≤ t.card) :
    (tensor (fun _ : U => uni I)).E (fun r => if par s r = 1 ∧ par t r = 1 then 1 else 0)
      ≤ 103/400 := by
  have h (w : Finset I) (hw : q ≤ w.card) :
      (tensor (fun _ : U => uni I)).E (par w) ≤ 1/100 := by
    rw [par_mean]
    apply le_trans _ hk
    rw [ho.pow_le_pow]
    refine sub_le_sub_left ((le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card I)).mpr ?_) _
    rw [hn]; push_cast
    linarith [show (q:ℝ) ≤ w.card by exact_mod_cast hw]
  have e : (fun r : U → I => if par s r = 1 ∧ par t r = 1 then (1:ℝ) else 0) =
      fun r => (1/4) * (1 + par s r + par t r + par (s ∪ t) r) := by
    funext r
    rw [par_union ds]
    have hh (v : Finset I) : unit (par v r) := unit.prod fun _ _ => sign_unit _
    rcases hh s with h1|h1 <;> rcases hh t with h2|h2 <;> norm_num [h1,h2]
  rw [e, Law.mul, Law.add, Law.add, Law.add, Law.const]
  linarith [h s hs, h t ht, h (s ∪ t) (hs.trans (card_le_card subset_union_left))]

variable [Fintype J] [DecidableEq J]

lemma rows_exist {q : ℕ} (hq : 0 < q) (hn : Fintype.card I = 10000*q)
    (hm : Fintype.card J = 9000*q) (ho : Odd (Fintype.card U))
    (hk : (1-2/10000 : ℝ)^(Fintype.card U) ≤ 1/100) :
    ∃ d : J → U → I, ∀ s t, even d s → even d t → Disjoint s t → q ≤ s.card → t.card < q := by
  classical
  let good := fun c : I → Fin 3 => ∀ b : Fin 3, b ≠ 0 → q ≤ (univ.filter fun i => c i = b).card
  let s := fun c : I → Fin 3 => univ.filter fun i => c i = 1
  let t := fun c : I → Fin 3 => univ.filter fun i => c i = 2
  let u := univ.filter good
  let bad := fun (c : I → Fin 3) (d : J → U → I) => even d (s c) ∧ even d (t c)
  let P := tensor fun _ : U => uni I
  have hb (c) (hc : c ∈ u) : (tensor fun _ : J => P).E
      (fun d => if bad c d then (1:ℝ) else 0) ≤ (103/400 : ℝ)^Fintype.card J := by
    have h := (mem_filter.mp hc).2
    have hd : Disjoint (s c) (t c) := by
      simp only [s,t,disjoint_left,mem_filter]
      intro i hi hi'
      exact absurd (hi.2.symm.trans hi'.2) (by decide)
    let f := fun r : U → I => if par (s c) r = 1 ∧ par (t c) r = 1 then (1:ℝ) else 0
    have e : (fun d => if bad c d then (1:ℝ) else 0) =
        (fun d : J → U → I => ∏ j, f (d j)) := by
      funext d
      simp [bad, even, f, prod_boole, forall_and]; split <;> rename_i h1 <;> simp [h1]
    rw [e, tensor_prod _ (fun _ => f), prod_const, card_univ]
    exact pow_le_pow_left₀ (P.ge fun _ => by split <;> norm_num)
      (par_bound hn ho hk hd (h 1 (by decide)) (h 2 (by decide))) _
  have hs : (u.card:ℝ) * (103/400:ℝ)^Fintype.card J < 1 := by
    have e : (u.card:ℝ) ≤ 3^Fintype.card I := by
      exact_mod_cast (show u.card ≤ 3^Fintype.card I by
        simpa [Fintype.card_fun] using card_le_univ u)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right e (by positivity))
    rw [hn, hm, show 10000*q = 10*(1000*q) by ring, show 9000*q = 9*(1000*q) by ring,
      pow_mul _ 10, pow_mul _ 9, ← mul_pow]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  obtain ⟨d, hd⟩ := select _ _ bad _ hb hs
  refine ⟨d, fun a b ea eb dis ha => ?_⟩
  by_contra! hh
  let c := fun i => if i ∈ a then (1:Fin 3) else if i ∈ b then 2 else 0
  have sa : s c = a := by ext i; by_cases h : i ∈ a <;> simp [s,c,h] <;> split <;> decide
  have tb : t c = b := by
    ext i
    by_cases h : i ∈ a
    · simp [t,c,h,disjoint_left.mp dis h]
    · simp [t,c,h]
  apply hd c
  · refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
    fin_cases j
    · contradiction
    · change q ≤ (s c).card; rwa [sa]
    · change q ≤ (t c).card; rwa [tb]
  · unfold bad; rwa [sa,tb, and_iff_right ea]
end

def clearSet (d : J → U → I) (s : Finset I) : Prop :=
  ∀ v ⊆ s, even d v → v = ∅

variable [Fintype I] [Fintype J]
def occ (d : J → U → I) (i : I) : Finset (J × U) :=
  univ.filter (fun p => d p.1 p.2 = i)

lemma occ_sum (d : J → U → I) :
    ∑ i, (occ d i).card = Fintype.card J * Fintype.card U := by
  have he (i) : (occ d i).card = ∑ p : J × U, if d p.1 p.2 = i then (1:ℕ) else 0 := by
    simp [sum_boole,occ]
  simp_rw [he]
  rw [Finset.sum_comm]
  simp

lemma prune {q : ℕ} (d : J → U → I)
    (h : ∀ s t, even d s → even d t → Disjoint s t → q ≤ s.card → t.card < q) :
    ∃ z : Finset I, z.card ≤ 3*q ∧
      ∀ s t, Disjoint s z → Disjoint t z → Disjoint s t → clearSet d s ∨ clearSet d t := by
  classical
  let H := univ.filter fun s : Finset I => even d s ∧ s.card ≤ 2*q
  have he : ∅ ∈ H := by simp [H, even.empty]
  obtain ⟨a, ha, ma⟩ := exists_max_image H card ⟨_, he⟩
  obtain ⟨ea, ca⟩ := (mem_filter.mp ha).2
  by_cases hc : q ≤ a.card
  · let T := univ.filter fun s => even d s ∧ Disjoint a s
    have hn : ∅ ∈ T := by simp [T, even.empty]
    obtain ⟨b, hb, mb⟩ := exists_max_image T card ⟨_, hn⟩
    obtain ⟨eb, ab⟩ := (mem_filter.mp hb).2
    have cb := h a b ea eb ab hc
    refine ⟨a ∪ b, by rw [card_union_of_disjoint ab]; omega, fun s t hs ht _ => Or.inl ?_⟩
    intro v hv ev
    have hv' := disjoint_union_left.mp (hs.mono_left hv).symm
    have hm := mb (b ∪ v) (mem_filter.mpr ⟨mem_univ _, eb.union ev hv'.2,
      disjoint_union_right.mpr ⟨ab,hv'.1⟩⟩)
    rw [card_union_of_disjoint hv'.2] at hm
    exact card_eq_zero.mp (by omega)
  · have aux (s) (hs : Disjoint s a) (ng : ¬ clearSet d s) :
        ∃ v ⊆ s, even d v ∧ q ≤ v.card := by
      unfold clearSet at ng
      push Not at ng
      obtain ⟨v, hv, ev, nv⟩ := ng
      refine ⟨v, hv, ev, ?_⟩
      by_contra! cv
      have av := (hs.mono_left hv).symm
      have hm := ma (a ∪ v) (mem_filter.mpr ⟨mem_univ _, ea.union ev av,
        by rw [card_union_of_disjoint av]; omega⟩)
      rw [card_union_of_disjoint av] at hm
      exact nv.ne_empty (card_eq_zero.mp (by omega))
    refine ⟨a, by omega, fun s t hs ht st => ?_⟩
    by_contra! hn
    obtain ⟨v, hv, ev, cv⟩ := aux s hs hn.1
    obtain ⟨w, hw, ew, cw⟩ := aux t ht hn.2
    exact (h v w ev ew (st.mono hv hw) cv).not_ge cw

structure Patch (d : J → U → I) (q : ℕ) where
  live : Finset I
  few : liveᶜ.card ≤ 4*q
  low : ∀ i ∈ live, (occ d i).card ≤ 10000*Fintype.card U
  sep : ∀ s t, s ⊆ live → t ⊆ live → Disjoint s t → clearSet d s ∨ clearSet d t

lemma patch {q : ℕ} (hm : Fintype.card J = 9000*q) (d : J → U → I)
    (h : ∀ s t, even d s → even d t → Disjoint s t → q ≤ s.card → t.card < q) :
    Nonempty (Patch d q) := by
  obtain ⟨z, hz, hs⟩ := prune d h
  let y := univ.filter fun i => 10000*Fintype.card U < (occ d i).card
  have hy : y.card ≤ q := by
    have e : ∑ _i ∈ y, (10000 * Fintype.card U + 1) ≤ ∑ i, (occ d i).card :=
      (sum_le_sum (s := y) (g := fun i => (occ d i).card)
        (fun i hi => (mem_filter.mp hi).2)).trans (sum_le_sum_of_subset (subset_univ _))
    rw [sum_const, smul_eq_mul, occ_sum, hm] at e
    by_contra! hn
    nlinarith [Nat.mul_le_mul_right (Fintype.card U) hn.le]
  refine ⟨⟨(z ∪ y)ᶜ, ?_, ?_, ?_⟩⟩
  · rw [compl_compl]; exact (card_union_le _ _).trans (by omega)
  · intro i hi
    have ht : i ∉ y := fun he => mem_compl.mp hi (mem_union_right _ he)
    simpa [y] using ht
  · intro s t as at' st
    refine hs s t (disjoint_left.mpr fun i hi h => ?_) (disjoint_left.mpr fun i hi h => ?_) st
    · exact mem_compl.mp (as hi) (mem_union_left _ h)
    · exact mem_compl.mp (at' hi) (mem_union_left _ h)

def code (d : J → U → I) (z : J → Bool) (i : I) : ℝ :=
  ∏ p ∈ occ d i, sign (z p.1)

lemma code_unit (d : J → U → I) (z : J → Bool) (i : I) : unit (code d z i) :=
  unit.prod fun _ _ => sign_unit _

lemma code_prod (d : J → U → I) (z : J → Bool) (s : Finset I) :
    ∏ i ∈ s, code d z i = ∏ j, if z j then par s (d j) else 1 := by
  simp only [code, occ, Finset.prod_filter]
  rw [Finset.prod_comm, Fintype.prod_prod_type]
  refine prod_congr rfl fun j _ => ?_
  simp only [prod_ite_eq]
  cases e : z j <;> simp [par,valAt,sign]

variable [DecidableEq J]

def coins (J : Type) [DecidableEq J] [Fintype J] := tensor (fun _ : J => fair)

lemma code_zero (d : J → U → I) (s : Finset I) (hs : ¬ even d s) :
    (coins J).E (fun z => ∏ i ∈ s, code d z i) = 0 := by
  unfold even at hs
  push Not at hs
  obtain ⟨j,hj⟩ := hs
  simp only [code_prod, coins]
  rw [tensor_prod (fun _ : J => fair) (fun j (b : Bool) => if b then par s (d j) else 1)]
  refine prod_eq_zero (mem_univ j) ?_
  have hm : unit (par s (d j)) := unit.prod fun _ _ => sign_unit _
  norm_num [fairE,hm.resolve_left hj]

-- A product expansion tests the projection without choosing a basis.
lemma kernel (d : J → U → I) {s : Finset I} (hs : clearSet d s) (v : I → ℝ) :
    (coins J).E (fun z => ∏ i ∈ s, (v i * code d z i + 1)) = 1 := by
  simp only [prod_add, prod_const_one, mul_one, prod_mul_distrib, Law.sum, Law.mul]
  rw [sum_eq_single ∅]
  · simp [Law.const]
  · intro t ht h
    have hn : ¬even d t := fun he => h (hs t (mem_powerset.mp ht) he)
    rw [code_zero d t hn, mul_zero]
  · simp

lemma conceal (d : J → U → I) {s : Finset I} (hs : clearSet d s)
    (b : I → ℝ) (hb : ∀ i, unit (b i)) {f g : (J → Bool) → ℝ}
    (h : ∀ x y, (∀ i ∈ s, code d x i = b i * code d y i) → f x = g y) :
    (coins J).E f = (coins J).E g := by
  let P := coins J
  let D := fun (x y : J → Bool) => ∏ i ∈ s, (b i * code d x i * code d y i + 1)
  have hx (x) : P.E (D x) = 1 := kernel d hs (fun i => b i * code d x i)
  have hy (y) : P.E (fun x => D x y) = 1 := by
    rw [← kernel d hs (fun i => b i * code d y i)]
    exact P.congr fun x => prod_congr rfl fun i _ => by ring
  have he (x y) : f x * D x y = g y * D x y := by
    by_cases e : ∀ i ∈ s, code d x i = b i * code d y i
    · rw [h x y e]
    push Not at e
    obtain ⟨i,hi,ne⟩ := e
    have z : b i * code d x i * code d y i + 1 = 0 := by
      rcases hb i with h1|h1 <;> rcases code_unit d x i with h2|h2 <;>
        rcases code_unit d y i with h3|h3 <;> simp [h1,h2,h3] at ne ⊢
    rw [show D x y = 0 from prod_eq_zero hi z, mul_zero, mul_zero]
  calc
    _ = P.E (fun x => P.E fun y => f x * D x y) := by simp only [Law.mul,hx,mul_one]; rfl
    _ = P.E (fun y => P.E fun x => g y * D x y) := by simp_rw [he]; rw [Law.swap]
    _ = _ := by simp only [Law.mul,hy,mul_one]; rfl

def err (a b : ℝ) : ℝ := if a = b then 0 else 1
def hd (a b : I → ℝ) : ℝ := ∑ i, err (a i) (b i)

lemma err_nn (a b : ℝ) : 0 ≤ err a b := by unfold err; split <;> norm_num
lemma err_le (a b : ℝ) : err a b ≤ 1 := by unfold err; split <;> norm_num
lemma err_tri (a b c : ℝ) : err a c ≤ err a b + err b c := by
  unfold err; split_ifs <;> norm_num <;> grind
lemma hd_tri (a b c : I → ℝ) : hd a c ≤ hd a b + hd b c := by
  unfold hd; rw [← sum_add_distrib]; exact sum_le_sum fun i _ => err_tri _ _ _
lemma hd_nn (a b : I → ℝ) : 0 ≤ hd a b := sum_nonneg fun _ _ => err_nn _ _
lemma hd_le (a b : I → ℝ) : hd a b ≤ Fintype.card I :=
  (sum_le_sum (s := univ) (fun i _ => err_le (a i) (b i))).trans (by simp)
lemma hd_eq (a b : I → ℝ) : hd a b = ((univ.filter (fun i => a i ≠ b i)).card : ℝ) := by
  rw [← sum_boole]; simp [hd,err,ite_not]

lemma sign_far_aux {q : ℕ} (y : I → ℝ) (hy : ∀ i, unit (y i)) :
    (coins I).E (fun b => if hd (fun i => sign (b i)) y < 50*q then 1 else 0)
      ≤ 32^(50*q) * (33/64:ℝ)^Fintype.card I := by
  let f := fun (i : I) (b : Bool) => if sign b ≠ y i then (1/32:ℝ) else 1
  have h (i) : fair.E (f i) = 33/64 := by
    rcases hy i with hi|hi <;> norm_num [f,sign,fairE,hi]
  have e : (coins I).E (fun b => ∏ i, f i (b i)) = (33/64:ℝ)^Fintype.card I := by
    unfold coins
    rw [tensor_prod]
    simp only [h, prod_const, card_univ]
  rw [← e, ← Law.mul]
  apply Law.mono
  intro b
  let t := univ.filter fun i => sign (b i) ≠ y i
  have ht : ∏ i, f i (b i) = (1/32:ℝ)^t.card := by
    simp [f, prod_ite, t]
  rw [ht, hd_eq]
  split
  · rename_i h'
    have hv : t.card ≤ 50*q := le_of_lt (by exact_mod_cast h')
    rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hv
  · positivity

lemma far {q : ℕ} (hq : 0 < q) (hn : Fintype.card I = 10000*q)
    (hm : Fintype.card J = 9000*q) (d : J → U → I) :
    ∃ b : I → ℝ, (∀ i, unit (b i)) ∧ ∀ z, 50*q ≤ hd b (code d z) := by
  let bad := fun z (x : I → Bool) => hd (fun i => sign (x i)) (code d z) < 50*q
  have bound : ((univ : Finset (J → Bool)).card : ℝ) *
      (32^(50*q) * (33/64:ℝ)^Fintype.card I) < 1 := by
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, hm, hn]
    push_cast
    rw [show 10000*q = 20*(500*q) by ring, pow_mul _ 20]
    have aux := pow_le_pow_left₀ (by positivity)
      (show (33/64:ℝ)^20 ≤ (2^19)⁻¹ by norm_num) (500*q)
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left aux (by positivity)) (by positivity))
    rw [inv_pow, ← pow_mul, show (32:ℝ) = 2^5 by norm_num, ← pow_mul, ← mul_assoc,
      ← pow_add, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  obtain ⟨x,hx⟩ := select (coins I) _ bad _ (fun z _ => sign_far_aux _ (code_unit d z)) bound
  exact ⟨fun i => sign (x i), fun i => sign_unit _, fun z => le_of_not_gt (hx z (mem_univ _))⟩

lemma code_add (d : J → U → I) (z w : J → Bool) (i : I) :
    code d (fun j => z j ^^ w j) i = code d z i * code d w i := by
  unfold code
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  cases ez : z p.1 <;> cases ew : w p.1 <;> norm_num [sign, ez, ew]

def close (d : J → U → I) (x : I → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun z => hd x (code d z)

lemma close_le (d : J → U → I) (x : I → ℝ) (z) : close d x ≤ hd x (code d z) :=
  inf'_le _ (mem_univ _)

lemma le_close (d : J → U → I) (x : I → ℝ) {r : ℝ} (h : ∀ z, r ≤ hd x (code d z)) :
    r ≤ close d x := le_inf' _ _ fun z _ => h z

lemma close_range (d : J → U → I) (x : I → ℝ) :
    0 ≤ close d x ∧ close d x ≤ Fintype.card I :=
  ⟨le_close _ _ fun _ => hd_nn _ _, (close_le d x (fun _ => false)).trans (hd_le _ _)⟩

lemma close_far (d : J → U → I) (x b : I → ℝ) (z : J → Bool) {r : ℝ}
    (h : ∀ w, r ≤ hd b (code d w)) : r - hd x (fun i => b i * code d z i) ≤ close d x := by
  apply le_close
  intro w
  have ht := h (fun j => z j ^^ w j)
  have hh : hd b (code d (fun j => z j ^^ w j)) = hd (fun i => b i * code d z i) (code d w) := by
    refine sum_congr rfl fun i _ => ?_
    rw [code_add]
    rcases code_unit d z i with h1|h1 <;> simp [h1,err, neg_eq_iff_eq_neg]
  rw [hh] at ht
  have he : hd x (fun i => b i * code d z i) = hd (fun i => b i * code d z i) x :=
    sum_congr rfl fun i _ => by unfold err; split_ifs <;> grind
  rw [he]
  linarith [hd_tri (fun i => b i * code d z i) x (code d w)]

lemma close_lip (d : J → U → I) (x y : I → ℝ) (i : I) (h : ∀ j ≠ i, x j = y j) :
    |close d x - close d y| ≤ 1 := by
  have fuel (v w : I → ℝ) (he : ∀ j ≠ i, v j = w j) : close d v - close d w ≤ 1 := by
    have hh : hd v w ≤ 1 := by
      unfold hd
      rw [sum_eq_single i]
      · exact err_le _ _
      · intro j _ hj; simp [err, he j hj]
      · simp
    rw [sub_le_comm]
    apply le_close
    intro z
    linarith [hd_tri v w (code d z), close_le d v z]
  exact abs_sub_le_iff.mpr ⟨fuel x y h,fuel y x fun j hj => (h j hj).symm⟩

end
end Mossel

/-! ## 3. Sharing a sign using opposite transfers -/

namespace Mossel
open Real Finset
noncomputable section

open Law Function
variable {I U : Type}

structure Flag where
  lev : ℕ
  mark : ℝ
  bd : |mark| ≤ 1

instance : Inhabited Flag := ⟨⟨0,0, by norm_num⟩⟩

instance : Preorder Flag where
  le a b := a.lev < b.lev ∨ a = b
  le_refl _ := Or.inr rfl
  le_trans a b c h k := by
    rcases h with h | rfl
    · rcases k with k | rfl
      · exact Or.inl (lt_trans h k)
      · exact Or.inl h
    · exact k

-- An interval with extra weight at both endpoints.
structure Box where
  H : ℕ
  L : ℝ
  hp : 0 < H
  lp : 1 ≤ L

namespace Box
variable (B : Box)
def w : ℝ := (B.H + 2 * B.L)⁻¹
def p : ℝ := B.w * B.L

lemma wp : 0 < B.w := by
  have := B.lp
  exact inv_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) B.H])
lemma pl : B.w ≤ B.p := (le_mul_of_one_le_right B.wp.le B.lp)
lemma pp : 0 < B.p := B.wp.trans_le B.pl

def law : Law ℕ where
  E f := B.w * (∑ i ∈ range B.H, f (i+1)) + B.p * (f 0 + f (B.H+1))
  const c := by
    rw [sum_const,card_range,nsmul_eq_mul]
    have h := B.lp
    have he : (B.H : ℝ) + 2*B.L ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) B.H]
    unfold p w; field_simp; ring
  add f g := by rw [sum_add_distrib]; ring
  mul a f := by rw [← Finset.mul_sum]; ring
  mono h := add_le_add
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h _) B.wp.le)
    (mul_le_mul_of_nonneg_left (add_le_add (h _) (h _)) B.pp.le)
  fin := by
    refine ⟨range (B.H+2), fun f g h => ?_⟩
    rw [h 0 (by simp), h (B.H+1) (by simp)]
    congr 2
    exact sum_congr rfl fun i hi => h _ (mem_range.mpr (by have := mem_range.mp hi; omega))

lemma lawE (f : ℕ → ℝ) : B.law.E f =
    B.w * (∑ i ∈ range B.H, f (i+1)) + B.p * (f 0 + f (B.H+1)) := rfl

def middle (t : ℕ) : Prop := 0 < t ∧ t ≤ B.H
instance middleDec (t) : Decidable (B.middle t) := by unfold middle; infer_instance

def high (a : Bool) := if a then 0 else B.H+1
def low (a : Bool) := B.high (!a)
def bump (a : Bool) (t : ℕ) :=
  if B.middle t then (if a then t-1 else t+1) else t

def inc (a : Bool) (f : ℕ → ℝ) : Prop := if a then Antitone f else Monotone f

lemma atom (a : Bool) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    B.p * f (B.high a) ≤ B.law.E f := by
  rw [lawE]
  refine le_add_of_nonneg_of_le (mul_nonneg B.wp.le (sum_nonneg fun _ _ => hf _))
    (mul_le_mul_of_nonneg_left ?_ B.pp.le)
  cases a <;> simp [high,hf]

lemma tail : B.law.E (fun n => if B.middle n then 0 else 1) = 2*B.p := by
  rw [lawE, sum_eq_zero]
  · simp [middle]; ring
  · intro i hi; exact if_pos ⟨Nat.succ_pos _, mem_range.mp hi⟩

lemma bump_diff (a : Bool) (f : ℕ → ℝ) :
    B.law.E (fun n => f (B.bump a n)) - B.law.E f =
      B.w * (f (B.high a) - f (if a then B.H else 1)) := by
  have e : ∀ i ∈ range B.H, B.bump a (i+1) = if a then i else i+2 := by
    intro i hi
    simp [bump,middle,show i+1 ≤ B.H from mem_range.mp hi]
  rw [lawE, lawE]
  have he := sum_congr rfl (s₁ := range B.H) (fun i hi => congrArg f (e i hi))
  rw [he]
  have h := Finset.sum_range_sub f B.H
  have h' := Finset.sum_range_sub (fun n => f (n+1)) B.H
  simp only [sum_sub_distrib] at h h'
  cases a
  · simp [high,bump,middle]; linear_combination B.w * h'
  · simp [high,bump,middle]; linear_combination -B.w * h

lemma bump_le (a : Bool) {f : ℕ → ℝ} (h : inc a f) :
    B.law.E (fun n => f (B.bump a n)) - B.law.E f ≤
      B.w * (f (B.high a) - f (B.low a)) := by
  rw [bump_diff]
  apply mul_le_mul_of_nonneg_left _ B.wp.le
  apply sub_le_sub_left
  cases a
  · exact (show Monotone f from h) (show 0 ≤ 1 by decide)
  · exact (show Antitone f from h) (Nat.le_succ _)

lemma bump_dom (a : Bool) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    B.law.E (fun n => f (B.bump a n)) ≤ 2 * B.law.E f := by
  have h := B.bump_diff a f
  have hx := (mul_le_mul_of_nonneg_right B.pl (hf (B.high a))).trans (B.atom a hf)
  linarith [mul_nonneg B.wp.le (hf (if a then B.H else 1))]

variable [Fintype I] [DecidableEq I]

def cloud (I : Type) [Fintype I] [DecidableEq I] := tensor (fun _ : I => B.law)
def shift (a : Bool) (s : Finset I) (x : I → ℕ) (i : I) :=
  if i ∈ s then B.bump a (x i) else x i

lemma shift_unfold (a : Bool) {s : Finset I} {i : I} (hi : i ∉ s)
    (x : I → ℕ) (n : ℕ) :
    B.shift a (insert i s) (update x i n) = update (B.shift a s x) i (B.bump a n) ∧
    B.shift a s (update x i n) = update (B.shift a s x) i n := by
  constructor <;> funext j <;> by_cases h : j = i
  all_goals simp [shift, h, hi, update_of_ne]

lemma expose (i : I) (f : (I → ℕ) → ℝ) :
    (B.cloud I).E f = (B.cloud I).E fun x => B.law.E fun n => f (update x i n) := by
  rw [Law.swap]
  exact renew _ i _

lemma shift_zero (a : Bool) (x : I → ℕ) : B.shift a ∅ x = x := by funext i; simp [shift]

-- Shifting several interior values by one costs a factor of at most two per edge.
lemma shift_dom (a : Bool) (s : Finset I) {f : (I → ℕ) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (B.cloud I).E (fun x => f (B.shift a s x)) ≤ 2^s.card * (B.cloud I).E f := by
  induction s using Finset.induction_on with
  | empty => simp [shift_zero]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by norm_num))
    rw [B.expose i, B.expose i (fun x => f (B.shift a s x)), ← Law.mul]
    apply Law.mono
    intro x
    simp only [(B.shift_unfold a hi x _).1, (B.shift_unfold a hi x _).2]
    exact B.bump_dom a (f := fun n => f (update (B.shift a s x) i n)) (fun _ => hf _)

def rise (a : Bool) (f : (I → ℕ) → ℝ) (i : I) (x : I → ℕ) :=
  f (update x i (B.high a)) - f (update x i (B.low a))

def gain (a : Bool) (f : (I → ℕ) → ℝ) (i : I) := (B.cloud I).E (B.rise a f i)
def increasing (a : Bool) (f : (I → ℕ) → ℝ) (i : I) :=
  ∀ x, inc a (fun n => f (update x i n))

lemma rise_nn (a : Bool) {f : (I → ℕ) → ℝ} {i : I} (h : increasing a f i) (x) :
    0 ≤ B.rise a f i x := by
  apply sub_nonneg.mpr
  have hh := h x
  cases a <;> simp only [inc,Bool.false_eq_true,ite_false,ite_true] at hh
  · exact hh (Nat.zero_le (B.H+1))
  · exact hh (Nat.zero_le (B.H+1))

lemma shift_one (a : Bool) {s : Finset I} {i : I} (hi : i ∉ s)
    {f : (I → ℕ) → ℝ} (h : increasing a f i) :
    (B.cloud I).E (fun x => f (B.shift a (insert i s) x)) -
    (B.cloud I).E (fun x => f (B.shift a s x)) ≤
      B.w * 2^(Fintype.card I) * B.gain a f i := by
  have he := B.shift_dom a s (B.rise_nn a h)
  have e := (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ _))
      (Law.ge _ (B.rise_nn a h)))) B.wp.le)
  rw [mul_assoc]
  apply le_trans _ e
  rw [B.expose i, B.expose i (fun x => f (B.shift a s x)), ← Law.sub, ← Law.mul]
  apply Law.mono
  intro x
  simp only [(B.shift_unfold a hi x _).1, (B.shift_unfold a hi x _).2]
  exact B.bump_le a (h (B.shift a s x))

lemma shift_sum (a : Bool) (s : Finset I) {f : (I → ℕ) → ℝ}
    (h : ∀ i ∈ s, increasing a f i) :
    (B.cloud I).E (fun x => f (B.shift a s x)) - (B.cloud I).E f ≤
      ∑ i ∈ s, B.w * 2^(Fintype.card I) * B.gain a f i := by
  induction s using Finset.induction_on with
  | empty => simp [shift_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    linarith only [B.shift_one a hi (h _ (mem_insert_self _ _)),
      ih (fun j hj => h _ (mem_insert_of_mem hj))]

lemma shift_lt (a : Bool) (s : Finset I) {f : (I → ℕ) → ℝ} {r : ℝ} (hr : 0 < r)
    (hB : Fintype.card I * (2:ℝ)^Fintype.card I ≤ B.L)
    (h : ∀ i ∈ s, increasing a f i) (hh : ∀ i ∈ s, B.p * B.gain a f i < r) :
    (B.cloud I).E (fun x => f (B.shift a s x)) - (B.cloud I).E f < r := by
  apply lt_of_le_of_lt (B.shift_sum a s h)
  rcases s.eq_empty_or_nonempty with he|hn
  · simpa [he]
  have hl (i) (hi : i ∈ s) :
      (s.card:ℝ) * (B.w * 2^(Fintype.card I) * B.gain a f i) < r := by
    apply lt_of_le_of_lt _ (hh i hi)
    have hc : (s.card:ℝ) * 2^(Fintype.card I) ≤ B.L :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
        (show (0:ℝ) ≤ 2^(Fintype.card I) by positivity)).trans hB
    rw [← mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc B.wp.le)
      (Law.ge _ (B.rise_nn a (h i hi)))
  have aux := sum_lt_sum_of_nonempty hn hl
  rw [← Finset.mul_sum, sum_const,nsmul_eq_mul] at aux
  exact lt_of_mul_lt_mul_left aux (by positivity)

-- Retain the contribution of the two endpoints in a two-copy covariance identity.
lemma edge_cov {f g : (I → ℕ) → ℝ} (h : Opposed f g) (i : I) :
    B.p * B.gain false f i * (B.p * B.gain true g i) ≤
    2 * ((B.cloud I).E f * (B.cloud I).E g - (B.cloud I).E (fun x => f x * g x)) := by
  let P := B.cloud I
  let F := fun n => P.E fun x => f (update x i n)
  let G := fun n => P.E fun x => g (update x i n)
  let u := B.high false
  let l := B.high true
  have opp (a b : ℕ) : 0 ≤ (F a - F b) * (G b - G a) := by
    unfold F G
    rw [← Law.sub, ← Law.sub, ← Law.mul']
    exact P.ge fun x => by rw [← Law.mul]; exact P.ge fun y => h i x y a b
  have hf : B.gain false f i = F u - F l := (Law.sub _ _ _)
  have hg : B.gain true g i = G l - G u := (Law.sub _ _ _)
  have af : P.E f = B.law.E F := renew _ i _
  have ag : P.E g = B.law.E G := renew _ i _
  have ac : P.E (fun x => f x * g x) ≤ B.law.E (fun a => F a * G a) := by
    rw [show P.E (fun x => f x * g x) =
      B.law.E (fun a => P.E (fun x => f (update x i a) * g (update x i a))) from renew _ i _]
    exact B.law.mono fun a => tensor_cov _ (h.freeze i a)
  have hh := B.atom false (f := fun a => B.law.E (fun b => (F a-F b) * (G b-G a)))
    (fun a => B.law.ge (opp a))
  rw [B.law.bilinear] at hh
  have e := (mul_le_mul_of_nonneg_left (B.atom true (opp u)) B.pp.le).trans hh
  change B.p * (B.p * ((F u - F l) * (G l - G u))) ≤ _ at e
  rw [hf, hg]
  change _ ≤ 2 * (P.E f * P.E g - P.E _)
  rw [af,ag]
  linarith only [e,ac]

variable [Fintype U] [DecidableEq U]

def first (a : Bool) (e : U × U) := if a then e.2 else e.1
def last (a : Bool) (e : U × U) := first (!a) e
def cross (a : Bool) (s : Set U) (e : U × U) := first a e ∈ s ∧ last a e ∉ s

def view (i : U) (x : U × U → ℕ) (e : U × U) :=
  if e.1 = e.2 then 1 else if e.1 = i then min (x e) (B.H+1)
  else if e.2 = i then B.H+1 - x e else 1

def tag (b : Bool) (r : U × U → ℕ) : Flag where
  lev := ∑ e, r e
  mark := if ∀ e, B.middle (r e) then sign b else 0
  bd := by split; exact (sign_unit _).abs.le; norm_num

def emit (b : Bool) (x : U × U → ℕ) (i : U) := B.tag b (B.view i x)

lemma tag_le {r t : U × U → ℕ} (h : r ≤ t) {a b : Bool}
    (k : r = t → (∀ e, B.middle (r e)) → a = b) : B.tag a r ≤ B.tag b t := by
  by_cases e : r = t
  · subst t
    by_cases hc : ∀ e, B.middle (r e)
    · rw [k rfl hc]
    · exact Or.inr (by simp only [tag, if_neg hc])
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    exact Or.inl (sum_lt_sum (fun i _ => h i) ⟨i, mem_univ _, lt_of_le_of_ne (h _) hi⟩)

lemma bounded (b : Bool) (x : U × U → ℕ) (i : U) :
    (B.emit b x i).lev ≤ Fintype.card (U × U) * (B.H+1) := by
  change ∑ e, B.view i x e ≤ _
  simpa using sum_le_card_nsmul (univ : Finset (U × U)) (B.view i x) (B.H+1)
    (fun e _ => by unfold view; split_ifs <;> omega)

lemma true_tag (b : Bool) {x : U × U → ℕ} (h : ∀ e, B.middle (x e)) (i : U) :
    (B.emit b x i).mark = sign b := by
  refine if_pos ?_
  intro e
  have he := h e
  have hp := B.hp
  unfold middle at *
  unfold view
  split_ifs <;> omega

lemma view_const (i : U) (e : U × U) (x : U × U → ℕ) (n : ℕ)
    (h : e.1 ≠ i ∧ e.2 ≠ i ∨ e.1 = e.2) :
    B.view i (update x e n) = B.view i x := by
  funext k
  by_cases he : k = e
  · subst k
    rcases h with h|h
    · simp [view,h.1,h.2]
    · simp [view,h]
  · simp [view,update_of_ne he]

lemma view_inc (i : U) (e : U × U) (x : U × U → ℕ) (a : Bool)
    (hi : last a e ≠ i) {n m : ℕ} (h : if a then m ≤ n else n ≤ m) :
    B.view i (update x e n) ≤ B.view i (update x e m) := by
  intro k
  by_cases he : k = e
  · subst k
    cases a <;> simp [last,first] at hi h <;> simp [view,hi] <;> split_ifs <;> omega
  · simp [view,update_of_ne he]

def watch (b : Bool) (f : (U → Flag) → ℝ) (x : U × U → ℕ) := f (B.emit b x)

lemma watch_up {s : Set U} {f : (U → Flag) → ℝ} (hf : DependsOn f s) (mf : Monotone f)
    (b a : Bool) (e : U × U) (he : last a e ∉ s) : increasing a (B.watch b f) e := by
  intro x
  have hh {n m} (hn : if a then m ≤ n else n ≤ m) :
      B.watch b f (update x e n) ≤ B.watch b f (update x e m) := by
    classical
    let v := B.emit b (update x e n)
    let w := B.emit b (update x e m)
    have hu : v ≤ fun i => if i ∈ s then w i else v i := by
      intro i
      dsimp only
      split
      · rename_i hi
        exact B.tag_le (B.view_inc i e x a (by rintro h; exact he (h.symm ▸ hi)) hn)
          (fun _ _ => rfl)
      · exact le_rfl
    exact (mf hu).trans_eq (hf fun i hi => by simp [hi,w])
  cases a <;> simp [inc] at hh ⊢
  · exact fun _ _ h => hh h
  · exact fun _ _ h => hh h

lemma watch_const {s : Set U} {f : (U → Flag) → ℝ} (hf : DependsOn f s) (b : Bool)
    (e : U × U) (he : e.1 ∉ s) (he' : e.2 ∉ s) (x : U × U → ℕ) (n : ℕ) :
    B.watch b f (update x e n) = B.watch b f x := by
  refine hf fun i hi => ?_
  unfold emit
  rw [B.view_const i e x n (Or.inl ⟨fun h => he (h.symm ▸ hi), fun h => he' (h.symm ▸ hi)⟩)]

lemma opposed {s t : Set U} {f g : (U → Flag) → ℝ} (hst : Disjoint s t)
    (hf : DependsOn f s) (hg : DependsOn g t) (mf : Monotone f) (mg : Monotone g) (b : Bool) :
    Opposed (B.watch b f) (B.watch b g) := by
  intro e x y n m
  by_cases h : e.1 ∉ s ∧ e.2 ∉ s
  · rw [B.watch_const hf b e h.1 h.2 x n, B.watch_const hf b e h.1 h.2 x m]
    simp
  by_cases k : e.1 ∉ t ∧ e.2 ∉ t
  · rw [B.watch_const hg b e k.1 k.2 y n, B.watch_const hg b e k.1 k.2 y m]
    simp
  by_cases w : e.1 ∈ s
  · have ht := Set.disjoint_left.mp hst w
    have hs := Set.disjoint_left.mp hst.symm (show e.2 ∈ t by tauto)
    have hn : Monotone (fun a => B.watch b f (update x e a)) :=
      B.watch_up hf mf b false e hs x
    have hm : Antitone (fun a => B.watch b g (update y e a)) :=
      B.watch_up hg mg b true e ht y
    rcases le_total m n with l|l
    · exact mul_nonneg (sub_nonneg.mpr (hn l)) (sub_nonneg.mpr (hm l))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hn l)) (sub_nonpos.mpr (hm l))
  · have ht := Set.disjoint_left.mp hst (show e.2 ∈ s by tauto)
    have hn : Antitone (fun a => B.watch b f (update x e a)) :=
      B.watch_up hf mf b true e w x
    have hm : Monotone (fun a => B.watch b g (update y e a)) :=
      B.watch_up hg mg b false e ht y
    rcases le_total n m with l|l
    · exact mul_nonneg (sub_nonneg.mpr (hn l)) (sub_nonneg.mpr (hm l))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hn l)) (sub_nonpos.mpr (hm l))

lemma view_shift {s : Set U} (a : Bool) (T : Finset (U × U)) (hc : ∀ e ∈ T, cross a s e)
    (x : U × U → ℕ) {i} (hi : i ∈ s) :
    B.view i x ≤ B.view i (B.shift a T x) := by
  intro e
  by_cases h : e ∈ T
  · have hl : last a e ≠ i := fun he => (hc _ h).2 (he.symm ▸ hi)
    cases a <;> simp [last, first] at hl <;> simp [view, shift, h, bump, hl] <;>
      split_ifs <;> omega
  · simp [view,shift,h]

lemma view_strict {s : Set U} (a : Bool) (T : Finset (U × U)) (x : U × U → ℕ)
    {i} (hi : i ∈ s) {e} (he : e ∈ T) (hc : cross a s e) (h : first a e = i)
    (hw : B.middle (B.view i x e)) :
    B.view i x e < B.view i (B.shift a T x) e := by
  have hl : last a e ≠ i := fun he => hc.2 (he.symm ▸ hi)
  subst i
  cases a <;> simp [last, first] at hl hw ⊢
  · simp [view, middle, Ne.symm hl] at hw
    have hm : B.middle (x e) := by unfold middle; omega
    simp [view,shift,he,bump,hm,Ne.symm hl]; omega
  · simp [view, middle, hl] at hw
    have hm : B.middle (x e) := by unfold middle; omega
    simp [view,shift,he,bump,hm,hl]; omega

lemma watch_shift {s : Set U} {f : (U → Flag) → ℝ} (hf : DependsOn f s) (mf : Monotone f)
    (a b c : Bool) (T : Finset (U × U)) (hc : ∀ e ∈ T, cross a s e)
    (hk : ∀ i ∈ s, ∃ e ∈ T, first a e = i) (x : U × U → ℕ) :
    B.watch c f x ≤ B.watch b f (B.shift a T x) := by
  classical
  let v := B.emit c x
  let w := B.emit b (B.shift a T x)
  have hu : v ≤ fun i => if i ∈ s then w i else v i := by
    intro i
    dsimp only
    split
    · rename_i hi
      apply B.tag_le (B.view_shift a T hc x hi)
      intro he hm
      obtain ⟨e,hk',hi'⟩ := hk i hi
      exact False.elim ((B.view_strict a T x hi hk' (hc _ hk') hi' (hm e)).ne (congrFun he e))
    · exact le_rfl
  exact (mf hu).trans_eq (hf fun i hi => by simp [hi,w])

abbrev E (U : Type) [Fintype U] [DecidableEq U] := B.cloud (U × U)

def large (U : Type) [Fintype U] :=
  Fintype.card (U × U) * (2:ℝ)^Fintype.card (U × U) ≤ B.L

-- A change in the sign mean forces one vertex to have large gains on every cross edge.
lemma pinpoint (hB : B.large U) {s t : Set U} (hst : Disjoint s t)
    {f : (U → Flag) → ℝ} (hf : DependsOn f s) (mf : Monotone f) (a b c : Bool)
    (h : (B.E U).E (B.watch b f) < (B.E U).E (B.watch c f)) :
    ∃ i ∈ s, ∀ j ∈ t, (B.E U).E (B.watch c f) - (B.E U).E (B.watch b f) ≤
      B.p * B.gain a (B.watch b f) (if a then (j,i) else (i,j)) := by
  classical
  by_contra! hn
  let r := (B.E U).E (B.watch c f) - (B.E U).E (B.watch b f)
  let T := univ.filter (fun e => cross a s e ∧ B.p * B.gain a (B.watch b f) e < r)
  have hc (e) (he : e ∈ T) := (mem_filter.mp he).2.1
  have hk : ∀ i ∈ s, ∃ e ∈ T, first a e = i := by
    intro i hi
    obtain ⟨j,hj,he⟩ := hn i hi
    refine ⟨if a then (j,i) else (i,j), mem_filter.mpr ⟨mem_univ _, ?_, he⟩, ?_⟩
    · cases a <;> simp [cross, first,last,hi, Set.disjoint_left.mp hst.symm hj]
    · cases a <;> rfl
  have hr := B.shift_lt a T (f := B.watch b f) (sub_pos.mpr h) hB
    (fun e he => B.watch_up hf mf _ _ _ (hc e he).2) (fun _ he => (mem_filter.mp he).2.2)
  exact hr.not_ge (sub_le_sub ((B.E U).mono (B.watch_shift hf mf a b c T hc hk)) le_rfl)

lemma benefit (hB : B.large U) {s t : Set U} (hst : Disjoint s t)
    {f g : (U → Flag) → ℝ} (hf : DependsOn f s) (hg : DependsOn g t)
    (mf : Monotone f) (mg : Monotone g) (b c : Bool)
    (h : (B.E U).E (B.watch b f) < (B.E U).E (B.watch c f))
    (k : (B.E U).E (B.watch b g) < (B.E U).E (B.watch c g)) :
    ((B.E U).E (B.watch c f) - (B.E U).E (B.watch b f)) *
      ((B.E U).E (B.watch c g) - (B.E U).E (B.watch b g)) ≤
    2 * ((B.E U).E (B.watch b f) * (B.E U).E (B.watch b g) -
      (B.E U).E (fun x => B.watch b f x * B.watch b g x)) := by
  obtain ⟨i,hi,ai⟩ := B.pinpoint hB hst hf mf false b c h
  obtain ⟨j,hj,aj⟩ := B.pinpoint hB hst.symm hg mg true b c k
  exact (mul_le_mul (ai j hj) (aj i hi) (sub_nonneg.mpr k.le)
    ((sub_pos.mpr h).le.trans (ai j hj))).trans (B.edge_cov (B.opposed hst hf hg mf mg b) (i,j))

lemma arithmetic (F G T : Bool → ℝ) (h : ∀ b, T b ≤ F b * G b)
    (k : ∀ b c, F b < F c → G b < G c →
      (F c-F b) * (G c-G b) ≤ 2 * (F b * G b - T b)) :
    fair.E T ≤ fair.E F * fair.E G := by
  rw [fairE, fairE, fairE]
  have a := h false
  have b := h true
  rcases lt_or_ge (F false) (F true) with f|f
  · rcases lt_or_ge (G false) (G true) with g|g
    · linarith only [k _ _ f g,b]
    · nlinarith
  · rcases lt_or_ge (G true) (G false) with g|g
    · rcases f.eq_or_lt with e|e
      · rw [e] at b ⊢
        linarith
      · linarith only [k _ _ e g,a]
    · nlinarith

def row (U : Type) [Fintype U] [DecidableEq U] :=
  fair.bind fun b => (B.E U).map (B.emit b)

lemma row_na (hB : B.large U) : NA (B.row U) := by
  intro s t f g hst hf hg mf mg
  exact arithmetic (fun b => (B.E U).E (B.watch b f)) (fun b => (B.E U).E (B.watch b g))
    (fun b => (B.E U).E (fun x => B.watch b f x * B.watch b g x))
    (fun b => tensor_cov _ (B.opposed hst hf hg mf mg b))
    (B.benefit hB hst hf hg mf mg)

def clean (x : U × U → ℕ) := ∀ e, B.middle (x e)
instance cleanDec (x : U × U → ℕ) : Decidable (B.clean x) := by unfold clean; infer_instance

lemma erased (U : Type) [Fintype U] [DecidableEq U] :
    (B.E U).E (fun x => if B.clean x then 0 else 1) ≤ Fintype.card (U × U) * (2*B.p) := by
  have h (x : U × U → ℕ) : (if B.clean x then (0:ℝ) else 1) ≤
      ∑ e, if B.middle (x e) then (0:ℝ) else 1 := by
    have aux (i : U × U) (_ : i ∈ (univ : Finset (U × U))) :
        0 ≤ if B.middle (x i) then (0:ℝ) else 1 := by split <;> norm_num
    split
    · exact sum_nonneg aux
    · rename_i h
      unfold clean at h
      push Not at h
      obtain ⟨i,hi⟩ := h
      exact le_trans (by simp [hi]) (single_le_sum aux (mem_univ i))
  apply le_trans ((B.E U).mono h)
  rw [Law.sum]
  have he (e : U × U) : (B.E U).E (fun x => if B.middle (x e) then 0 else 1) = 2*B.p :=
    (marginal _ e (fun n => if B.middle n then 0 else 1)).trans B.tail
  simp only [he, sum_const, card_univ, nsmul_eq_mul, le_refl]

lemma exists_box (U : Type) [Fintype U] (ξ : ℝ) (h : 0 < ξ) :
    ∃ B : Box, B.large U ∧ (Fintype.card (U × U):ℝ) * (2*B.p) ≤ ξ := by
  let d := Fintype.card (U × U)
  let L : ℝ := 1 + d * (2:ℝ)^d
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (d * (2 * L) / ξ)
  have hp : 0 < n := by
    exact_mod_cast (lt_of_le_of_lt (by positivity) hn : (0:ℝ) < n)
  let B : Box := ⟨n,L,hp,hL⟩
  refine ⟨B, le_add_of_nonneg_left (by norm_num), ?_⟩
  change (d:ℝ) * (2 * (((n:ℝ) + 2 * L)⁻¹ * L)) ≤ ξ
  have hp' : 0 < (n:ℝ) + 2 * L := by positivity
  field_simp
  nlinarith [(div_lt_iff₀ h).mp hn]
end Box

end
end Mossel

/-! ## 4. Assembly of the two laws and the Hamming distance test -/

namespace Mossel
open Real Finset
noncomputable section

open Law Function
open OMA.S_pemantle_peres_lipschitz_concentration_negative_association
variable {U I J V : Type} {q S : ℕ}

def tol : ℝ := 1/10000

structure Gate (V : Type) (S : ℕ) where
  C : Channel V Flag
  key : V
  read : (V → Bool) → ℝ
  hide : ∀ (a b : Flag), a.lev = b.lev → ∀ f : (V → Bool) → ℝ,
    DependsOn f {i | i ≠ key} → (C.K a).E f = (C.K b).E f
  acc : ∀ a : Flag, a.lev ≤ S → unit a.mark →
    (C.K a).E (fun v => err (read v) a.mark) ≤ tol

lemma comparison [Fintype I] [DecidableEq I] (L M : I → Law (V → Bool))
    {s : Set (I × V)} {f : (I → V → Bool) → ℝ} (h : On f s)
    (he : ∀ i g, DependsOn g {j | (i,j) ∈ s} → (L i).E g = (M i).E g) :
    (tensor L).E f = (tensor M).E f := by
  classical
  let r := fun i (v : V → Bool) j => if (i,j) ∈ s then v j else false
  have hh (K : I → Law (V → Bool)) :
      (tensor K).E f = (tensor fun i => (K i).map (r i)).E f := by
    rw [← tensor_map, mapE]
    exact Law.congr _ fun x => h fun i j hij => by simp [r,hij]
  rw [hh, hh M]
  congr 2
  funext i
  apply Law.ext
  intro g
  apply he i (fun v => g (r i v))
  intro x y hxy
  apply congrArg g
  funext j
  by_cases hj : (i,j) ∈ s
  · simp [r, hj, hxy j hj]
  · simp [r,hj]

variable [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def combine (d : J → U → I) (i : I) (c : ℝ) (hc : unit c) (r : J × U → Flag) :
    Flag where
  lev := ∑ e ∈ occ d i, (r e).lev
  mark := c * ∏ e ∈ occ d i, (r e).mark
  bd := by
    rw [abs_mul, hc.abs, one_mul, Finset.abs_prod]
    exact prod_le_one (fun _ _ => abs_nonneg _) fun e _ => (r e).bd

lemma combine_eq (d : J → U → I) (i : I) (c : ℝ) (hc : unit c)
    (r t : J × U → Flag) (h : ∀ e, d e.1 e.2 = i → r e = t e) :
    combine d i c hc r = combine d i c hc t := by
  have he (e) (he : e ∈ occ d i) := h _ (mem_filter.mp he).2
  unfold combine
  congr 1
  · exact sum_congr rfl fun e he' => by rw [he e he']
  · exact congrArg (c * ·) (prod_congr rfl fun e he' => by rw [he e he'])

lemma combine_mono (d : J → U → I) (i : I) (c : ℝ) (hc : unit c) :
    Monotone (combine d i c hc) := by
  intro x y he
  by_cases h : ∀ e : J × U, d e.1 e.2 = i → x e = y e
  · exact Or.inr (combine_eq _ _ _ _ _ _ h)
  push Not at h
  obtain ⟨e,hei,ne⟩ := h
  exact Or.inl (sum_lt_sum (fun j _ => (he j).elim Nat.le_of_lt (fun k => by rw [k]))
    ⟨e,mem_filter.mpr ⟨mem_univ _,hei⟩,(he e).resolve_right ne⟩)

def height (B : Box) (U : Type) [Fintype U] :=
  (10000*Fintype.card U) * (Fintype.card (U × U) * (B.H + 1))

structure Net (U I J : Type) [Fintype U] [Fintype I] [DecidableEq I] [Fintype J] (q : ℕ) where
  d : J → U → I
  sub : Patch d q
  β : I → ℝ
  hb : ∀ i, unit (β i)
  hf : ∀ z, 50*q ≤ hd β (code d z)

namespace Net
variable (N : Net U I J q) (B : Box)

def twist (a : Bool) (i : I) := if a then N.β i else 1
lemma ht (a : Bool) (i : I) : unit (N.twist a i) := by
  unfold twist; split; exact N.hb _; exact Or.inl rfl

def pack (a : Bool) (r : J × U → Flag) (i : I) :=
  if i ∈ N.sub.live then combine N.d i (N.twist a i) (N.ht a i) r else default

def field (a : Bool) (z : J → Bool) (w : J → U × U → ℕ) : I → Flag :=
  N.pack a fun p => B.emit (z p.1) (w p.1) p.2

def background (U J : Type) [Fintype U] [DecidableEq U] [Fintype J] [DecidableEq J] (B : Box) :=
  tensor fun _ : J => B.E U

def phase (a : Bool) : Law (I → Flag) :=
  (coins J).bind fun z => (background U J B).map (N.field B a z)

lemma phase_NA (h : B.large U) (a : Bool) : NA (N.phase B a) := by
  have hu : Monotone (N.pack a) := by
    intro x y he i
    by_cases hi : i ∈ N.sub.live
    · simpa only [pack,if_pos hi] using combine_mono N.d i _ (N.ht a i) he
    · simp [pack,hi]
  have he : N.phase B a =
      ((tensor (fun _ : J => B.row U)).map
        (fun w (p : J × U) => w p.1 p.2)).map (N.pack a) := by
    unfold Box.row
    rw [← tensor_bind (fun _ : J => fair) (fun _ b => (B.E U).map (B.emit b))]
    apply Law.ext
    intro f
    apply (coins J).congr
    intro z
    dsimp only
    rw [← tensor_map (fun _ : J => B.E U) (fun j => B.emit (z j))]
    rfl
  rw [he]
  apply NA.image (Blocks.flat (tensor_blocks (fun _ : J => B.row U) (fun _ => B.row_na h)))
    _ hu (fun p => N.d p.1 p.2)
  intro i x y hh
  unfold pack
  split
  · exact combine_eq _ _ _ _ _ _ hh
  · rfl

variable (G : Gate V (height B U))

def sample (a : Bool) (z : J → Bool) (w : J → U × U → ℕ) :=
  tensor fun i => G.C.K (N.field B a z w i)

def out (a : Bool) :=
  (N.phase B a).bind fun x => tensor fun i => G.C.K (x i)

def total := fair.bind (N.out B G)

lemma outE (a : Bool) (f : (I → V → Bool) → ℝ) :
    (N.out B G a).E f = (coins J).E fun z =>
      (background U J B).E fun w => (N.sample B G a z w).E f := rfl

lemma height_eq (i) (z z' : J → Bool) (w : J → U × U → ℕ) :
    (N.field B false z w i).lev = (N.field B true z' w i).lev := by
  unfold field pack
  split <;> rfl

lemma mark_eq (i) (hi : i ∈ N.sub.live) (z z' : J → Bool) (w : J → U × U → ℕ)
    (e : code N.d z i = N.β i * code N.d z' i) :
    N.field B false z w i = N.field B true z' w i := by
  have tag (b : Bool) (x : U × U → ℕ) (u : U) :
      (B.emit b x u).mark = sign b * (B.emit false x u).mark := by
    simp only [Box.emit,Box.tag]
    split <;> simp [sign]
  have f (a v : Flag) (h : a.lev = v.lev) (k : a.mark = v.mark) : a = v := by
    cases a; cases v; congr
  apply f _ _ (N.height_eq B i z z' w)
  simp only [field,pack,if_pos hi,combine,twist,if_true,Bool.false_eq_true,if_false,one_mul]
  have aux (v : J → Bool) :
      (∏ p ∈ occ N.d i, (B.emit (v p.1) (w p.1) p.2).mark) =
      code N.d v i * ∏ p ∈ occ N.d i, (B.emit false (w p.1) p.2).mark := by
    unfold code
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun p _ => tag _ _ _
  rw [aux, aux z', e, mul_assoc]

def seen (s : Set (I × V)) : Finset I := by
  classical
  exact N.sub.live.filter fun i => (i,G.key) ∈ s

-- Given the transfers, the distinguished bits in the observed set control visibility.
lemma equal {s : Set (I × V)} {f : (I → V → Bool) → ℝ} (h : On f s)
    (hs : clearSet N.d (N.seen B G s)) :
    (N.out B G false).E f = (N.out B G true).E f := by
  classical
  rw [outE,outE]
  apply conceal N.d hs N.β N.hb
  intro z z' e
  apply Law.congr
  intro w
  apply comparison _ _ h
  intro i g hg
  by_cases hi : i ∈ N.sub.live
  · by_cases hk : (i,G.key) ∈ s
    · have hi' : i ∈ N.seen B G s := mem_filter.mpr ⟨hi,hk⟩
      rw [N.mark_eq B i hi z z' w (e _ hi')]
    · apply G.hide _ _ (N.height_eq B i z z' w)
      exact fun _ _ he => hg fun j hj => he j (fun hj' => hk (hj' ▸ hj))
  · simp [field,pack,hi]

lemma total_NA (hB : B.large U) : Blocks (N.total B G) := by
  classical
  intro s t f g dis hf hg mf mg
  have he (a : Bool) :
      (N.out B G a).E (fun x => f x * g x) ≤ (N.out B G a).E f * (N.out B G a).E g :=
    G.C.apply_NA _ (N.phase_NA B hB a) dis hf hg mf mg
  have hh (v : Set (I × V)) : N.seen B G v ⊆ N.sub.live := filter_subset _ _
  have hd : Disjoint (N.seen B G s) (N.seen B G t) :=
    disjoint_left.mpr fun i hi hj => Set.disjoint_left.mp dis (mem_filter.mp hi).2 (mem_filter.mp hj).2
  unfold total
  simp only [bindE, fairE]
  have a := he false
  have b := he true
  rcases N.sub.sep _ _ (hh _) (hh _) hd with h|h
  · rw [N.equal B G hf h] at a ⊢
    linarith only [a,b]
  · rw [N.equal B G hg h] at a ⊢
    linarith only [a,b]

lemma level_bound (a z w i) (hi : i ∈ N.sub.live) :
    (N.field B a z w i).lev ≤ height B U := by
  simp only [field,pack,if_pos hi,combine]
  have h := sum_le_card_nsmul (occ N.d i)
    (fun p => (B.emit (z p.1) (w p.1) p.2).lev) _ (fun p _ => B.bounded _ _ _)
  rw [smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (N.sub.low i hi))

lemma read_mark (a z w i) (hi : i ∈ N.sub.live) (hc : ∀ p ∈ occ N.d i, B.clean (w p.1)) :
    (N.field B a z w i).mark = N.twist a i * code N.d z i := by
  simp only [field,pack,if_pos hi,combine,code]
  exact congrArg (_ * ·) (prod_congr rfl fun p hp => B.true_tag _ (hc p hp) _)

def small (B : Box) (U : Type) [Fintype U] :=
  (10000 * (Fintype.card U:ℝ)) * (Fintype.card (U × U) * (2 * B.p)) ≤ tol

def ideal (a : Bool) (z : J → Bool) (i : I) := N.twist a i * code N.d z i
def decode (v : I → V → Bool) (i : I) := G.read (v i)

lemma err_point (a z w i) (hi : i ∈ N.sub.live) :
    (N.sample B G a z w).E (fun y => err (G.read (y i)) (N.ideal a z i)) ≤
      tol + ∑ p ∈ occ N.d i, if B.clean (w p.1) then (0:ℝ) else 1 := by
  have h (p) (_ : p ∈ occ N.d i) : 0 ≤ if B.clean (w p.1) then (0:ℝ) else 1 :=
    by split <;> norm_num
  by_cases hc : ∀ p ∈ occ N.d i, B.clean (w p.1)
  · apply le_add_of_le_of_nonneg _ (sum_nonneg h)
    have he : (N.field B a z w i).mark = N.ideal a z i := N.read_mark B a z w i hi hc
    rw [← he]
    unfold sample
    rw [marginal _ i (fun v => err (G.read v) (N.field B a z w i).mark)]
    exact G.acc _ (N.level_bound B a z w i hi) (by
      rw [he]; exact (N.ht a i).mul (code_unit _ _ _))
  · push Not at hc
    obtain ⟨p,hp,hc⟩ := hc
    have hh := single_le_sum h hp
    rw [if_neg hc] at hh
    exact (Law.le _ (fun _ => err_le _ _)).trans
      (le_add_of_nonneg_of_le (by norm_num [tol]) hh)

lemma err_site (hB : small B U) (a z i) :
    (background U J B).E (fun w =>
      (N.sample B G a z w).E (fun y => err (G.read (y i)) (N.ideal a z i))) ≤
      (if i ∈ N.sub.liveᶜ then 1 else 0) + 2*tol := by
  by_cases hi : i ∈ N.sub.live
  · apply le_trans (Law.mono _ fun w => N.err_point B G a z w i hi)
    rw [Law.add, Law.const, Law.sum, if_neg (by simpa)]
    have e (j : J) : (background U J B).E (fun w => if B.clean (w j) then 0 else 1) ≤
        Fintype.card (U × U) * (2 * B.p) := by
      unfold background
      rw [marginal _ j (fun w => if B.clean w then 0 else 1)]
      exact B.erased _
    have he := sum_le_card_nsmul (occ N.d i) _ _ (fun p _ => e p.1)
    rw [nsmul_eq_mul] at he
    have hu := he.trans ((mul_le_mul_of_nonneg_right
      (show ((occ N.d i).card:ℝ) ≤ 10000*Fintype.card U by exact_mod_cast N.sub.low i hi)
      (by have := B.pp; positivity)).trans hB)
    linarith only [hu]
  · rw [if_pos (mem_compl.mpr hi)]
    exact Law.le _ fun w => (Law.le _ (fun _ => err_le _ _)).trans (by norm_num [tol])

lemma error_bound (hn : Fintype.card I = 10000*q) (hB : small B U) (a z) :
    (background U J B).E (fun w => (N.sample B G a z w).E
      (fun y => hd (decode B G y) (N.ideal a z))) ≤ 6*q := by
  simp only [hd, decode, Law.sum]
  apply le_trans (sum_le_sum fun i _ => N.err_site B G hB a z i)
  rw [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, sum_const, card_univ,
    nsmul_eq_mul,hn]
  unfold tol; push_cast
  linarith [show (N.sub.liveᶜ.card:ℝ) ≤ 4*q by exact_mod_cast N.sub.few]

def score (y : I → V → Bool) := close N.d (decode B G y)

lemma score_low (hn : Fintype.card I = 10000*q) (hB : small B U) :
    (N.out B G false).E (N.score B G) ≤ 6*q := by
  rw [outE]
  apply Law.le
  intro z
  apply le_trans _ (N.error_bound B G hn hB false z)
  exact Law.mono _ fun w => Law.mono _ fun y => by
    unfold ideal twist
    simpa [score] using close_le N.d (decode B G y) z

lemma score_high (hn : Fintype.card I = 10000*q) (hB : small B U) :
    44*q ≤ (N.out B G true).E (N.score B G) := by
  rw [outE]
  apply Law.ge
  intro z
  have hh := N.error_bound B G hn hB true z
  let T := fun y => 50*(q:ℝ) - hd (decode B G y) (N.ideal true z)
  refine le_trans (b := (background U J B).E (fun w => (N.sample B G true z w).E T))
    ?_ (Law.mono _ fun w => Law.mono _ fun y => ?_)
  · simp only [T,Law.sub,Law.const]
    linarith
  · unfold T ideal twist
    simpa [score] using close_far N.d (decode B G y) N.β z N.hf

lemma tail_bound (hq : 0 < q) (hn : Fintype.card I = 10000*q) (hB : small B U) :
    1/2000 ≤ (N.total B G).E (fun y =>
      if (q:ℝ) ≤ N.score B G y - (N.total B G).E (N.score B G) then 1 else 0) := by
  let m := (N.total B G).E (N.score B G)
  let f := N.score B G
  let t := fun y => if (q:ℝ) ≤ f y - m then (1:ℝ) else 0
  have hq' : (0:ℝ) < q := by positivity
  have hm : 0 ≤ m := Law.ge _ fun y => (close_range _ _).1
  have he : (N.out B G true).E f - m ≥ 19*q := by
    unfold m f total
    rw [bindE,fairE]
    linarith [N.score_low B G hn hB, N.score_high B G hn hB]
  have ht (y) : f y ≤ m + q + (10000*q) * t y := by
    unfold t
    split
    · have h : f y ≤ Fintype.card I := (close_range _ _).2
      rw [hn] at h; push_cast at h; linarith
    · linarith
  have hr := (N.out B G true).mono ht
  rw [Law.add,Law.const,Law.mul] at hr
  have hg : 18/10000 ≤ (N.out B G true).E t := by
    apply le_of_mul_le_mul_left _ hq'
    linarith
  have hv : 0 ≤ (N.out B G false).E t :=
    Law.ge _ fun _ => by unfold t; split <;> norm_num
  change 1/2000 ≤ (N.total B G).E t
  rw [total,bindE,fairE]
  linarith

end Net

section
variable [Fintype V] {n : ℕ}
def flatten (e : Fin n ≃ I × V) (x : I → V → Bool) (j : Fin n) := x (e j).1 (e j).2
def unflat (e : Fin n ≃ I × V) (y : Fin n → Bool) (i : I) (j : V) := y (e.symm (i,j))

lemma unflat_flat (e : Fin n ≃ I × V) (x : I → V → Bool) :
    unflat e (flatten e x) = x := by funext i j; simp [unflat, flatten]

lemma surface (P : Law (I → V → Bool)) (e : Fin n ≃ I × V)
    (h : Blocks P) : NegativelyAssociated (P.map (flatten e)).weight := by
  intro s f g mf mg hf hg
  unfold OMA.S_pemantle_peres_lipschitz_concentration_negative_association.expect
  rw [← Law.total, ← Law.total, ← Law.total]
  let S := e.symm ⁻¹' s
  have fh : On (fun x => f (flatten e x)) S := by
    intro x y hx
    exact hf fun i hi => hx _ _ (by simpa [S])
  have gh : On (fun x => g (flatten e x)) Sᶜ := by
    intro x y hx
    exact hg fun i hi => hx _ _ (by simpa [S] using hi)
  exact h disjoint_compl_right fh gh (fun _ _ he => mf fun _ => he _ _)
    (fun _ _ he => mg fun _ => he _ _)

lemma weight_one (P : Law (Fin n → Bool)) : ∑ x, P.weight x = 1 := by
  simpa [Law.const] using (P.total (fun _ => 1)).symm

lemma lip (B : Box) (G : Gate V (height B U)) (N : Net U I J q) (e : Fin n ≃ I × V) :
    LipschitzOne (fun y => N.score B G (unflat e y)) := by
  intro x y h
  obtain ⟨j,hj⟩ := card_eq_one.mp h
  apply close_lip _ _ _ (e j).1
  intro i hi
  apply congrArg G.read
  funext k
  by_contra hn
  have hmem : e.symm (i,k) ∈ univ.filter fun i => x i ≠ y i :=
    mem_filter.mpr ⟨mem_univ _,hn⟩
  rw [hj,mem_singleton] at hmem
  rw [← hmem,e.apply_symm_apply] at hi
  contradiction

lemma upper_eq (P : Law (I → V → Bool)) (e : Fin n ≃ I × V)
    (f : (I → V → Bool) → ℝ) (a : ℝ) :
    upperTail (P.map (flatten e)).weight (fun y => f (unflat e y)) a =
      P.E (fun x => if a ≤ f x - P.E f then 1 else 0) := by
  have he : OMA.S_pemantle_peres_lipschitz_concentration_negative_association.expect (P.map (flatten e)).weight (fun y => f (unflat e y)) = P.E f := by
    unfold OMA.S_pemantle_peres_lipschitz_concentration_negative_association.expect
    rw [← Law.total, mapE]
    simp only [unflat_flat]
  unfold upperTail
  rw [he, Finset.sum_filter]
  let t := fun y => if a ≤ f (unflat e y) - P.E f then (1:ℝ) else 0
  have h := (P.map (flatten e)).total t
  simpa [t,mapE,unflat_flat,mul_ite] using h.symm
end

lemma choose_q (b : ℕ) (hb : 0 < b) (c₀ c : ℝ) (hc₀ : 0 < c₀) (hc : 0 < c) :
    ∃ q : ℕ, 0 < q ∧ c₀ * Real.exp (-c * q ^ 2 / ((10000*q*b:ℕ):ℝ)) < 1/2000 := by
  obtain ⟨q,hq⟩ := exists_nat_gt (2000*c₀ * (10000*b) / c)
  have hq' : 0 < q := by exact_mod_cast (lt_trans (by positivity) hq : (0:ℝ) < q)
  refine ⟨q, hq', ?_⟩
  let r := c*q / (10000*b)
  have hr : 2000*c₀ < r := by
    unfold r
    rw [lt_div_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hc).mp hq]
  have x : -c * (q:ℝ) ^ 2 / ((10000*q*b:ℕ):ℝ) = -r := by
    unfold r; push_cast; field_simp
  rw [x,Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp r]

def LocalResult := ∀ S : ℕ, ∃ n : ℕ, Nonempty (Gate (Option (Fin n)) S)

end
end Mossel

/-! ## 5. Sampling without replacement and bounds on count probabilities -/

namespace Mossel
open Real Finset
noncomputable section

open Law Function
namespace Slice
variable {I : Type} [DecidableEq I]

def drawAt (s : Finset I) (r : ℕ) : Law (Finset I) :=
  if h : r ≤ s.card then
    pm (s.powersetCard r) (fun _ => (Nat.choose s.card r : ℝ)⁻¹)
      (by intros; positivity) (by
        have ht : (0:ℝ) < Nat.choose s.card r := by exact_mod_cast Nat.choose_pos h
        simp [card_powersetCard,ht.ne'])
  else sure s

lemma scale {s : Finset I} {r : ℕ} (h : r ≤ s.card) (f : Finset I → ℝ) :
    (Nat.choose s.card r : ℝ) * (drawAt s r).E f = ∑ x ∈ s.powersetCard r, f x := by
  have ht : (0:ℝ) < Nat.choose s.card r := by exact_mod_cast Nat.choose_pos h
  unfold drawAt
  rw [dif_pos h]
  unfold pm
  simp only [← Finset.mul_sum]
  field_simp

lemma compare {s : Finset I} {r : ℕ} (h : r ≤ s.card) {f g : Finset I → ℝ}
    (hf : ∀ x ⊆ s, x.card = r → f x ≤ g x) : (drawAt s r).E f ≤ (drawAt s r).E g := by
  have ht : (0:ℝ) < Nat.choose s.card r := by exact_mod_cast Nat.choose_pos h
  apply le_of_mul_le_mul_left _ ht
  rw [scale h, scale h]
  exact sum_le_sum fun x hx => hf x (mem_powersetCard.mp hx).1 (mem_powersetCard.mp hx).2

lemma same {s : Finset I} {r : ℕ} (h : r ≤ s.card) {f g : Finset I → ℝ}
    (hf : ∀ x ⊆ s, x.card = r → f x = g x) : (drawAt s r).E f = (drawAt s r).E g :=
  le_antisymm (compare h fun x a b => (hf x a b).le) (compare h fun x a b => (hf x a b).ge)

-- Count flags of consecutive subsets in both directions.
lemma count_edges (s : Finset I) (r : ℕ) (f : Finset I → I → ℝ) :
    ∑ x ∈ s.powersetCard r, ∑ i ∈ s \ x, f x i =
    ∑ y ∈ s.powersetCard (r+1), ∑ i ∈ y, f (y.erase i) i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij' (fun p => ⟨insert p.2 p.1,p.2⟩) (fun p => ⟨p.1.erase p.2,p.2⟩)
  · rintro ⟨x,i⟩ h
    simp only [mem_sigma,mem_powersetCard,mem_sdiff] at h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨insert_subset h.2.1 h.1.1,
      by rw [card_insert_of_notMem h.2.2,h.1.2]⟩,mem_insert_self _ _⟩
  · rintro ⟨y,i⟩ h
    simp only [mem_sigma,mem_powersetCard] at h
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨(erase_subset _ _).trans h.1.1,
      by rw [card_erase_of_mem h.2,h.1.2]; omega⟩, mem_sdiff.mpr ⟨h.1.1 h.2,notMem_erase _ _⟩⟩
  · rintro ⟨x,i⟩ h
    simp only [mem_sigma,mem_sdiff] at h
    simp [erase_insert h.2.2]
  · rintro ⟨y,i⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨x,i⟩ h
    simp only [mem_sigma,mem_sdiff] at h
    simp [erase_insert h.2.2]

lemma bridge (s : Finset I) {r : ℕ} (h : r < s.card) (f : Finset I → I → ℝ) :
    ((r:ℝ)+1) * (drawAt s r).E (fun x => ∑ i ∈ s \ x, f x i) =
    ((s.card:ℝ) - r) * (drawAt s (r+1)).E (fun y => ∑ i ∈ y, f (y.erase i) i) := by
  let F := fun x => ∑ i ∈ s \ x, f x i
  let G := fun y : Finset I => ∑ i ∈ y, f (y.erase i) i
  have hh : (Nat.choose s.card r:ℝ) * (drawAt s r).E F =
      (Nat.choose s.card (r+1):ℝ) * (drawAt s (r+1)).E G := by
    rw [scale h.le,scale h]
    exact count_edges s r f
  have hc := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq s.card r)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h.le, Nat.cast_add, Nat.cast_one] at hc
  apply mul_left_cancel₀ (show (Nat.choose s.card r:ℝ) ≠ 0 by
    exact_mod_cast (Nat.choose_pos h.le).ne')
  change _ * (_ * (drawAt s r).E F) = _ * (_ * (drawAt s (r+1)).E G)
  rw [mul_left_comm,hh,← mul_assoc _ _ ((drawAt s (r+1)).E G),mul_comm ((r:ℝ)+1),hc,
    mul_assoc]

lemma next_le (s : Finset I) {r : ℕ} (h : r < s.card) {f g : Finset I → ℝ}
    (hf : ∀ x ⊆ s, x.card = r → ∀ i ∈ s \ x, f x ≤ g (insert i x)) :
    (drawAt s r).E f ≤ (drawAt s (r+1)).E g := by
  let d := (s.card:ℝ)-r
  have hp : 0 < d := sub_pos.mpr (by exact_mod_cast h)
  have hq : (0:ℝ) < r+1 := by positivity
  have e : (drawAt s r).E (fun x => ∑ _ ∈ s \ x, f x) = d * (drawAt s r).E f := by
    rw [← Law.mul]
    apply same h.le
    intro x hx hx'
    rw [sum_const,card_sdiff_of_subset hx,hx',nsmul_eq_mul,Nat.cast_sub h.le]
  have hh : (drawAt s (r+1)).E (fun y => ∑ i ∈ y, f (y.erase i)) ≤
      ((r:ℝ)+1) * (drawAt s (r+1)).E g := by
    rw [← Law.mul]
    apply compare h
    intro y hy hy'
    have h1 (i) (hi : i ∈ y) : f (y.erase i) ≤ g y := by
      simpa [insert_erase hi] using hf _ ((erase_subset _ _).trans hy)
        (by rw [card_erase_of_mem hi,hy']; omega) i (mem_sdiff.mpr ⟨hy hi,notMem_erase _ _⟩)
    simpa [hy'] using sum_le_sum h1
  have hb := bridge s h (fun x _ => f x)
  rw [e] at hb
  apply le_of_mul_le_mul_left _ hp
  apply le_of_mul_le_mul_left _ hq
  rw [hb,mul_left_comm ((r:ℝ)+1) d]
  exact mul_le_mul_of_nonneg_left hh hp.le

lemma mono {s : Finset I} {r t : ℕ} (h : r ≤ t) (ht : t ≤ s.card)
    {f : Finset I → ℝ} (hf : Monotone f) : (drawAt s r).E f ≤ (drawAt s t).E f := by
  induction t, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (by omega)).trans (next_le s ht fun _ _ _ _ _ => hf (subset_insert _ _))

def cnt (s x : Finset I) := (x ∩ s).card

lemma cnt_le (s x : Finset I) : cnt s x ≤ s.card := card_le_card inter_subset_right

lemma cnt_le' (s x : Finset I) : cnt s x ≤ x.card := card_le_card inter_subset_left

lemma cnt_mono (s : Finset I) : Monotone (cnt s) :=
  fun _ _ h => card_le_card (inter_subset_inter h (Subset.refl _))

lemma cnt_step (s x : Finset I) (i : I) : cnt s (insert i x) ≤ cnt s x + 1 := by
  apply le_trans (b := (insert i (x ∩ s)).card) _ (card_insert_le _ _)
  apply card_le_card
  intro j hj
  simp only [mem_inter,mem_insert] at *
  tauto

lemma joined {s t x y : Finset I} (h : Disjoint s t) (hx : x ⊆ s) (hy : y ⊆ t) :
    (x ∪ y) ∩ s = x ∧ (x ∪ y) ∩ t = y := by
  have a := disjoint_left.mp h
  constructor <;> ext i <;> simp only [mem_inter,mem_union]
  all_goals have b := @a i; have u := @hx i; have v := @hy i; tauto

lemma counted {s t x : Finset I} (h : Disjoint s t) (hx : x ⊆ s ∪ t) :
    cnt s x + cnt t x = x.card := by
  rw [cnt,cnt,← card_union_of_disjoint (h.mono inter_subset_right inter_subset_right),
    ← inter_union_distrib_left, inter_eq_left.mpr hx]

lemma separate {s t : Finset I} (h : Disjoint s t) (r : ℕ) (f : Finset I → ℝ) :
    ∑ x ∈ (s ∪ t).powersetCard r, f x =
      ∑ a ∈ s.powerset, ∑ b ∈ t.powerset, if a.card + b.card = r then f (a ∪ b) else 0 := by
  rw [← sum_product' (f := fun a b => if a.card + b.card = r then f (a ∪ b) else 0),
    ← sum_filter]
  apply sum_nbij' (fun x => (x ∩ s, x ∩ t)) (fun y => y.1 ∪ y.2)
  · intro x hx
    obtain ⟨a,b⟩ := mem_powersetCard.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩,(counted h a).trans b⟩
  · rintro ⟨x,y⟩ hxy
    simp only [mem_filter,mem_product,mem_powerset] at hxy
    exact mem_powersetCard.mpr ⟨union_subset_union hxy.1.1 hxy.1.2,
      (card_union_of_disjoint (h.mono hxy.1.1 hxy.1.2)).trans hxy.2⟩
  · intro x hx
    exact (inter_union_distrib_left x s t).symm.trans (inter_eq_left.mpr (mem_powersetCard.mp hx).1)
  · rintro ⟨x,y⟩ hxy
    simp only [mem_filter,mem_product,mem_powerset] at hxy
    have hj := joined h hxy.1.1 hxy.1.2
    exact Prod.ext hj.1 hj.2
  · intro x hx
    exact (congrArg f ((inter_union_distrib_left x s t).symm.trans
      (inter_eq_left.mpr (mem_powersetCard.mp hx).1))).symm

lemma replace_one (s : Finset I) (f : Finset I → ℝ) (g : ℕ → ℝ) :
    ∑ x ∈ s.powerset, f x * g x.card =
      ∑ x ∈ s.powerset, (drawAt s x.card).E f * g x.card := by
  have e (x) (hx : x ∈ s.powerset) : x.card ∈ range (s.card + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hx)))
  rw [← sum_fiberwise_of_maps_to e, ← sum_fiberwise_of_maps_to e
    (fun x => (drawAt s x.card).E f * g x.card)]
  refine sum_congr rfl fun r hr => ?_
  have h : s.powerset.filter (fun x => x.card = r) = s.powersetCard r := by
    ext; simp [mem_powersetCard]
  rw [h]
  have hr' : r ≤ s.card := Nat.le_of_lt_succ (mem_range.mp hr)
  calc
    _ = ∑ x ∈ s.powersetCard r, f x * g r :=
      sum_congr rfl fun x hx => by rw [(mem_powersetCard.mp hx).2]
    _ = ∑ _ ∈ s.powersetCard r, (drawAt s r).E f * g r := by
      rw [← Finset.sum_mul, ← scale hr',sum_const,nsmul_eq_mul,card_powersetCard,mul_assoc]
    _ = _ := sum_congr rfl fun x hx => by rw [(mem_powersetCard.mp hx).2]

def reads (f : Finset I → ℝ) (s : Finset I) := ∀ x, f x = f (x ∩ s)

lemma replace_pair {s t : Finset I} (h : Disjoint s t) {r : ℕ} (hr : r ≤ (s ∪ t).card)
    {f g : Finset I → ℝ} (hf : reads f s) (hg : reads g t) :
    (drawAt (s ∪ t) r).E (fun x => f x * g x) =
    (drawAt (s ∪ t) r).E (fun x => (drawAt s (cnt s x)).E f * (drawAt t (cnt t x)).E g) := by
  apply mul_left_cancel₀ (show (Nat.choose (s ∪ t).card r:ℝ) ≠ 0 by
    exact_mod_cast (Nat.choose_pos hr).ne')
  rw [scale hr,scale hr,separate h,separate h]
  let A := fun a b : Finset I => if a.card+b.card=r then f a * g b else 0
  let B := fun a b : Finset I => if a.card+b.card=r then (drawAt s a.card).E f * g b else 0
  let C := fun a b : Finset I => if a.card+b.card=r then
    (drawAt s a.card).E f * (drawAt t b.card).E g else 0
  calc
    _ = ∑ a ∈ s.powerset, ∑ b ∈ t.powerset, A a b := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      have hy := joined h (mem_powerset.mp ha) (mem_powerset.mp hb)
      rw [hf (a ∪ b),hg (a ∪ b),hy.1,hy.2]
    _ = ∑ a ∈ s.powerset, ∑ b ∈ t.powerset, B a b := by
      rw [Finset.sum_comm, Finset.sum_comm (s := s.powerset)]
      refine sum_congr rfl fun b _ => ?_
      simpa [A,B,mul_ite] using replace_one s f (fun k => if k+b.card = r then g b else 0)
    _ = ∑ a ∈ s.powerset, ∑ b ∈ t.powerset, C a b := by
      refine sum_congr rfl fun a _ => ?_
      simpa [B,C,mul_ite,mul_comm] using replace_one t g
        (fun k => if a.card+k = r then (drawAt s a.card).E f else 0)
    _ = _ := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      have hy := joined h (mem_powerset.mp ha) (mem_powerset.mp hb)
      simp only [cnt,hy.1,hy.2,C]

lemma replace_mean {s t : Finset I} (h : Disjoint s t) {r : ℕ} (hr : r ≤ (s ∪ t).card)
    {f : Finset I → ℝ} (hf : reads f s) :
    (drawAt (s ∪ t) r).E f = (drawAt (s ∪ t) r).E (fun x => (drawAt s (cnt s x)).E f) := by
  simpa [Law.const] using replace_pair h hr hf (g := fun _ => 1) (fun _ => rfl)

def mass (s t : Finset I) (r j : ℕ) : ℝ :=
  (drawAt (s ∪ t) r).E (fun x => if cnt s x = j then 1 else 0)

lemma count_mass {s t : Finset I} (h : Disjoint s t) (r j : ℕ) (hj : j ≤ r)
    (hr : r ≤ (s ∪ t).card) :
    (Nat.choose (s ∪ t).card r:ℝ) * mass s t r j =
      (Nat.choose s.card j:ℝ) * Nat.choose t.card (r-j) := by
  unfold mass
  rw [scale hr,separate h]
  calc
    _ = ∑ a ∈ s.powerset, ∑ b ∈ t.powerset,
        if a.card=j then (if b.card=r-j then (1:ℝ) else 0) else 0 := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      have hy := joined h (mem_powerset.mp ha) (mem_powerset.mp hb)
      simp only [cnt,hy.1]
      split_ifs <;> first | rfl | omega
    _ = _ := by
      have e (v : Finset I) (k : ℕ) : v.powerset.filter (fun a => a.card = k) = v.powersetCard k :=
        by ext; simp [mem_powersetCard]
      simp only [← ite_sum_zero, sum_boole, e, card_powersetCard]
      rw [← Finset.sum_filter,e,sum_const,nsmul_eq_mul,card_powersetCard]

def num (t x : Finset I) := (cnt t x : ℝ)

lemma remove {t y : Finset I} {i : I} (h : i ∈ y ∩ t) : num t (y.erase i) = num t y - 1 := by
  have e : (y.erase i) ∩ t = (y ∩ t).erase i := by ext; simp
  have hc := card_pos.mpr (show (y ∩ t).Nonempty from ⟨_,h⟩)
  unfold num cnt
  rw [e,card_erase_of_mem h,Nat.cast_sub hc,Nat.cast_one]

-- Count just the flags that add an element of the second part.
lemma restrict {u t : Finset I} (ht : t ⊆ u) {r : ℕ} (h : r < u.card)
    {f g : Finset I → ℝ}
    (hf : ∀ y ⊆ u, y.card = r+1 → ∀ i ∈ y ∩ t, f (y.erase i) = g y) :
    ((r:ℝ)+1) * (drawAt u r).E (fun x => ((t.card:ℝ)-num t x)*f x) =
    ((u.card:ℝ)-r) * (drawAt u (r+1)).E (fun y => num t y * g y) := by
  have hh := bridge u h (fun x i => if i ∈ t then f x else 0)
  have e1 (x : Finset I) : ∑ i ∈ u \ x, (if i ∈ t then f x else 0) =
      (t.card - num t x) * f x := by
    have he : (u \ x).filter (fun i => i ∈ t) = t \ (x ∩ t) := by
      ext i; simp only [mem_filter,mem_inter,mem_sdiff]; have := @ht i; tauto
    rw [← sum_filter,he,sum_const,nsmul_eq_mul,card_sdiff_of_subset inter_subset_right,
        Nat.cast_sub (card_le_card inter_subset_right)]
    rfl
  have e2 : (drawAt u (r+1)).E (fun y => ∑ i ∈ y, if i ∈ t then f (y.erase i) else 0) =
      (drawAt u (r+1)).E (fun y => num t y*g y) := by
    apply same h
    intro y hy he
    rw [← sum_filter, filter_mem_eq_inter]
    exact (sum_congr rfl (fun i hi => hf y hy he i hi)).trans
      (by rw [sum_const,nsmul_eq_mul];rfl)
  simp only [e1,e2] at hh
  exact hh

lemma mean {u t : Finset I} (ht : t ⊆ u) {r : ℕ} (hr : r ≤ u.card) :
    (u.card:ℝ) * (drawAt u r).E (num t) = (r:ℝ)*t.card := by
  induction r with
  | zero =>
    have hz : (drawAt u 0).E (num t) = 0 := by
      rw [← (drawAt u 0).const 0]
      apply same hr
      intro x _ e
      simp [num,cnt,card_eq_zero.mp e]
    rw [hz]; simp
  | succ r ih =>
    have h := restrict ht hr (f := fun _ => 1) (g := fun _ => 1) (by intros; rfl)
    simp only [mul_one,Law.sub,Law.const] at h
    have hh := ih (by omega)
    have hn : 0 < (u.card:ℝ)-r := sub_pos.mpr (Nat.cast_lt.mpr hr)
    push_cast
    apply mul_left_cancel₀ hn.ne'
    linear_combination -(r+1:ℝ) * hh - (u.card:ℝ) * h

lemma second {u t : Finset I} (ht : t ⊆ u) {r : ℕ} (hr : r ≤ u.card) :
    (drawAt u r).E (fun x => (num t x - (drawAt u r).E (num t))^2) ≤ (u.card:ℝ) := by
  cases r with
  | zero =>
    have hz : (drawAt u 0).E (num t) = 0 := by
      rw [← (drawAt u 0).const 0]
      apply same hr; intro x _ e; simp [num,cnt,card_eq_zero.mp e]
    rw [hz, ← (drawAt u 0).const (u.card:ℝ)]
    apply compare hr
    intro x _ e
    simp [num,cnt,card_eq_zero.mp e]
  | succ r =>
    let a := (drawAt u r).E (num t)
    let b := (drawAt u (r+1)).E (num t)
    let X := num t
    have ha : a ≤ b :=
      mono (Nat.le_succ _) hr (fun _ _ h => Nat.cast_le.mpr (cnt_mono _ h))
    have hb : 0 ≤ b := Law.ge _ fun _ => Nat.cast_nonneg _
    have hc : b ≤ u.card := Law.le _ fun x => Nat.cast_le.mpr ((cnt_le _ _).trans (card_le_card ht))
    have h := restrict ht hr (f := X) (g := fun y => X y - 1) (fun _ _ _ _ hi => remove hi)
    change ((r:ℝ)+1) * (drawAt u r).E (fun x => ((t.card:ℝ)-X x)*X x) =
      ((u.card:ℝ)-r) * (drawAt u (r+1)).E (fun y => X y * (X y - 1)) at h
    simp only [sub_mul,mul_sub,mul_one] at h
    simp only [Law.sub,Law.mul] at h
    have h1 := restrict ht hr (f := fun _ => 1) (g := fun _ => 1) (by intros; rfl)
    simp only [mul_one,Law.sub,Law.const] at h1
    have hz {P : Law (Finset I)} :
        P.E (fun x => (X x - P.E X)^2) = P.E (fun x => X x * X x) - P.E X * P.E X := by
      simp only [sq,sub_mul,mul_sub,Law.sub,Law.mul,Law.mul',Law.const]
      ring
    have hj : a*a ≤ (drawAt u r).E (fun x => X x * X x) :=
      sub_nonneg.mp (by
        rw [show a = (drawAt u r).E X from rfl, ← hz]
        exact Law.ge _ fun _ => sq_nonneg _)
    have hu : ((u.card:ℝ)-r) * ((drawAt u (r+1)).E (fun x => X x * X x) - b) ≤
        ((u.card:ℝ)-r)*(b*a) := by
      change ((r:ℝ)+1) * ((t.card:ℝ)-a) = ((u.card:ℝ)-r)*b at h1
      rw [← mul_assoc, ← h1]
      nlinarith only [mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ (r:ℝ)+1),h]
    have hv := le_of_mul_le_mul_left hu (sub_pos.mpr (Nat.cast_lt.mpr hr))
    change (drawAt u (r+1)).E (fun x => (X x - (drawAt u (r+1)).E X)^2) ≤ _
    rw [hz]
    change _ - b*b ≤ _
    nlinarith only [hv,hc,mul_le_mul_of_nonneg_left ha hb]

def hit (s : Finset I) (k : ℕ) (x : Finset I) : ℝ := if k ≤ cnt s x then 1 else 0
lemma hit0 (s : Finset I) (k : ℕ) (x : Finset I) : 0 ≤ hit s k x :=
  by unfold hit; split <;> norm_num
lemma hit1 (s : Finset I) (k : ℕ) (x : Finset I) : hit s k x ≤ 1 :=
  by unfold hit; split <;> norm_num
lemma hit_up (s : Finset I) (k : ℕ) : Monotone (hit s k) := by
  intro x y h
  have := cnt_mono s h
  unfold hit; split_ifs <;> first | rfl | linarith

lemma bias {u t : Finset I} (ht : t ⊆ u) {r : ℕ} (hr : r ≤ u.card)
    {δ : ℝ} (hd : 0 < δ) (hn : 1 ≤ δ^2 * u.card)
    (s : Finset I) (k : ℕ) :
    (drawAt u r).E (num t) * (drawAt u r).E (hit s k) -
      (drawAt u r).E (fun x => num t x * hit s k x) ≤ 2*δ*u.card := by
  let P := drawAt u r
  let m := P.E (num t)
  let a : ℝ := δ*u.card
  have hpos : 0 < (u.card:ℝ) := by
    by_contra! he
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg δ) he]
  have ha : 0 < a := mul_pos hd hpos
  have hu : (u.card:ℝ) ≤ a^2 := by
    unfold a
    nlinarith [mul_le_mul_of_nonneg_right hn hpos.le]
  have hl (x : Finset I) :
      a * (m * hit s k x - num t x * hit s k x) ≤ a^2 + (num t x - m)^2 := by
    unfold hit
    split
    · nlinarith [sq_nonneg (a + (num t x - m))]
    · nlinarith
  have hh := P.mono hl
  rw [Law.mul, Law.sub, Law.mul, Law.add, Law.const] at hh
  apply le_of_mul_le_mul_left _ ha
  change a * (m * P.E (hit s k) - _) ≤ _
  have he := second ht hr
  change P.E (fun x => (num t x - m)^2) ≤ _ at he
  linarith only [hh, he, hu, show a*(2*δ*u.card) = 2*a^2 by unfold a; ring]

lemma oscillate_aux {n r m m' t a b u v δ : ℝ}
    (hn : 1 ≤ n) (hr : 0 ≤ r) (hs : 3*r ≤ 2*n) (hm : n ≤ 6*m') (hd : 0 < δ)
    (he : (r+1)*(t-m) = (n-r)*m')
    (h : (r+1)*(t*a-u) = (n-r)*v)
    (h1 : m*a-u ≤ 2*δ*n) (h2 : m'*b-v ≤ 2*δ*n) : b - a ≤ 72*δ := by
  have hu : (n-r)*m'*(b-a) ≤ (n+1)*(2*δ*n) := by
    have hnr : 0 ≤ n-r := by linarith
    linear_combination (r+1)*h1 + (n-r)*h2 + a*he - h
  have hl : n^2 ≤ 18*((n-r)*m') := by
    nlinarith only [mul_le_mul (show n ≤ 3*(n-r) by linarith) hm (by linarith)
      (by linarith)]
  have hp : 0 < (n-r)*m' := by nlinarith
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hu,mul_le_mul_of_nonneg_right hl hd.le,
    mul_le_mul_of_nonneg_right hn (by nlinarith : 0 ≤ δ*n)]

lemma oscillate {s t : Finset I} (h : Disjoint s t) (hc : s.card ≤ t.card)
    {r : ℕ} (hr : r < (s ∪ t).card) (ha : (s ∪ t).card ≤ 3*(r+1))
    (hb : 3*r ≤ 2*(s ∪ t).card) {δ : ℝ} (hd : 0 < δ) (hn : 1 ≤ δ^2 * (s ∪ t).card)
    (k : ℕ) : (drawAt (s ∪ t) (r+1)).E (hit s k) -
      (drawAt (s ∪ t) r).E (hit s k) ≤ 72*δ := by
  let u := s ∪ t
  have ht : t ⊆ u := subset_union_right
  have hv : (1:ℝ) ≤ u.card := by exact_mod_cast (show 1 ≤ (s ∪ t).card by omega)
  have hm : (u.card:ℝ) ≤ 6*(drawAt u (r+1)).E (num t) := by
    apply le_of_mul_le_mul_left _ (show 0 < (u.card:ℝ) by linarith)
    rw [mul_left_comm _ 6, mean ht hr]
    push_cast
    have ht' : (u.card:ℝ) ≤ 2*t.card := by
      exact_mod_cast (show (s ∪ t).card ≤ 2*t.card by rw [card_union_of_disjoint h]; omega)
    have ha' : (u.card:ℝ) ≤ 3*(r+1) := by exact_mod_cast ha
    nlinarith [mul_le_mul ht' ha' (by positivity) (by positivity)]
  have he := restrict ht hr (f := fun _ => 1) (g := fun _ => 1) (by intros; rfl)
  simp only [mul_one,Law.sub,Law.const] at he
  have hh := restrict ht hr (f := hit s k) (g := hit s k) (by
    intro y hy e i hi
    have ne := disjoint_left.mp h.symm (mem_inter.mp hi).2
    have eq : (y.erase i) ∩ s = y ∩ s := by
      ext j; by_cases hv : j = i <;> simp [hv,ne]
    have e : cnt s (y.erase i) = cnt s y := congrArg card eq
    unfold hit; rw [e])
  rw [show (fun x => ((t.card:ℝ) - num t x)*hit s k x) =
    (fun x => t.card*hit s k x - num t x*hit s k x) from funext fun x => sub_mul _ _ _,
    Law.sub, Law.mul] at hh
  exact oscillate_aux hv (Nat.cast_nonneg _) (by exact_mod_cast hb) hm hd he hh
    (bias ht hr.le hd hn s k) (bias ht hr hd hn s k)

lemma choose_bound {n j : ℕ} (h : j+2 ≤ n) :
    (Nat.choose n (j+1):ℝ)^2 ≤ 4 * Nat.choose n j * Nat.choose n (j+2) := by
  let a := (Nat.choose n j:ℝ)
  let b := (Nat.choose n (j+1):ℝ)
  let c := (Nat.choose n (j+2):ℝ)
  have h₁ : b * (j+1:ℝ) = a * ((n:ℝ)-j) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at e
    exact e
  have h₂ : c * (j+2:ℝ) = b * ((n:ℝ)-j-1) := by
    have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n (j+1))
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at e
    push_cast at e
    unfold c b
    convert e using 2 <;> ring
  have hj : (j:ℝ)+2 ≤ n := by exact_mod_cast h
  have hn : 0 < (n:ℝ)-j-1 := by linarith
  have hx : b*(j+1:ℝ) ≤ 2*a*((n:ℝ)-j-1) := by
    rw [h₁]
    nlinarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ a by positivity)]
  have hy : b*((n:ℝ)-j-1) ≤ 2*c*(j+1:ℝ) := by
    rw [← h₂]; nlinarith [(show 0 ≤ c by positivity),(show 0 ≤ c*j by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*((n:ℝ)-j-1) by positivity)
  change b^2 * _ ≤ 4*a*c*_
  nlinarith only [mul_le_mul hx hy (by positivity) (by positivity)]

lemma mass_bound {s t : Finset I} (h : Disjoint s t) {r j : ℕ}
    (hr : r ≤ (s ∪ t).card) (hx : j+2 ≤ r) (hy : j+2 ≤ s.card) (hz : r-j ≤ t.card) :
    (mass s t r (j+1))^2 ≤ 16 * mass s t r j * mass s t r (j+2) := by
  let v := r-(j+2)
  have hv : v+2 = r-j := by unfold v; omega
  have hw : v+1 = r-(j+1) := by unfold v; omega
  have he := choose_bound (show v+2 ≤ t.card by omega)
  have hd := choose_bound hy
  let k := (Nat.choose (s ∪ t).card r:ℝ)
  have hk : 0 < k := by unfold k; exact_mod_cast Nat.choose_pos hr
  apply le_of_mul_le_mul_left _ (show 0 < k^2 by positivity)
  calc
    _ = (k*mass s t r (j+1))^2 := (mul_pow _ _ _).symm
    _ ≤ 16 * (k*mass s t r j) * (k*mass s t r (j+2)) := by
      unfold k
      rw [count_mass h _ _ (by omega) hr, count_mass h _ _ (by omega) hr,
        count_mass h _ _ hx hr, ← hv, ← hw]
      change (_ * _)^2 ≤ 16 * _ * (_ * (Nat.choose t.card v : ℝ))
      nlinarith only [mul_le_mul hd he (sq_nonneg _) (by positivity)]
    _ = _ := by ring

def tail (s t : Finset I) (r j : ℕ) : ℝ := (drawAt (s ∪ t) r).E (hit s j)

lemma tail_nn (s t : Finset I) (r j) : 0 ≤ tail s t r j := Law.ge _ (hit0 _ _)
lemma tail_le (s t : Finset I) (r j) : tail s t r j ≤ 1 := Law.le _ (hit1 _ _)
lemma tail_anti (s t : Finset I) (r) : Antitone (tail s t r) := by
  intro i j hij
  apply Law.mono
  intro x
  unfold hit; split_ifs <;> first | rfl | linarith
lemma tail_zero (s t : Finset I) (r) : tail s t r 0 = 1 := by unfold tail hit; simp [Law.const]

lemma step (s t : Finset I) (r j) : tail s t r j =
    tail s t r (j+1) + mass s t r j := by
  unfold tail mass
  rw [← Law.add]
  apply Law.congr
  intro x
  unfold hit
  split_ifs <;> first | norm_num; done | omega

lemma bottomA {s t : Finset I} {r : ℕ} (hp : 0 < s.card)
    (hr : r ≤ (s ∪ t).card) (hr' : (s ∪ t).card ≤ 3*r) :
    1 ≤ 3 * tail s t r 1 := by
  have e := mean (subset_union_left (s₂ := t)) hr (t := s)
  have b : (drawAt (s ∪ t) r).E (num s) ≤ (s.card:ℝ)*tail s t r 1 := by
    unfold tail
    rw [← Law.mul]
    apply Law.mono
    intro x
    unfold hit num
    split
    · rw [mul_one]; exact_mod_cast cnt_le s x
    · rename_i h; simp [show cnt s x = 0 by omega]
  have hl : (s ∪ t).card * (s.card:ℝ) > 0 := by
    have := hp.trans_le (card_le_card (subset_union_left (s₂ := t)))
    positivity
  have hh : ((s ∪ t).card:ℝ) ≤ 3*r := by exact_mod_cast hr'
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [e, mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ s.card by positivity),
    mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ (s ∪ t).card by positivity)]

lemma bottomB {s t : Finset I} (h : Disjoint s t) {r k : ℕ}
    (hp : 0 < t.card) (hr : r ≤ (s ∪ t).card) (hr' : 3*r ≤ 2*(s ∪ t).card)
    (h1 : k+t.card ≤ r+1) : 1 ≤ 3 * tail s t r k := by
  have e := mean (subset_union_right (s₁ := s)) hr (t := t)
  have b : (t.card:ℝ) - (drawAt (s ∪ t) r).E (num t) ≤ (t.card:ℝ)*tail s t r k := by
    unfold tail
    rw [← Law.mul,← (drawAt (s ∪ t) r).const (t.card:ℝ), ← Law.sub,Law.const]
    apply compare hr
    intro x hx hx'
    have hc := counted h hx
    unfold hit num
    split
    · rw [mul_one]; exact sub_le_self _ (by positivity)
    · rename_i hn
      have := cnt_le t x
      simp [show cnt t x = t.card by omega]
  have hl : (s ∪ t).card * (t.card:ℝ) > 0 := by
    have := hp.trans_le (card_le_card (subset_union_right (s₁ := s)))
    positivity
  have hh : 3*(r:ℝ) ≤ 2*(s ∪ t).card := by exact_mod_cast hr'
  apply le_of_mul_le_mul_left _ hl
  nlinarith only [e, mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ t.card by positivity),
    mul_le_mul_of_nonneg_left b (show (0:ℝ) ≤ (s ∪ t).card by positivity)]

-- Adjacent tail probabilities, including the bottom of the support.
lemma tail_ratio {s t : Finset I} (h : Disjoint s t) {r j : ℕ} (hp : 0 < t.card)
    (hr : r ≤ (s ∪ t).card) (lo : (s ∪ t).card ≤ 3*r) (hi : 3*r ≤ 2*(s ∪ t).card)
    (hx : j ≤ s.card) (hy : j ≤ r) :
    (tail s t r (j-1))^2 ≤ 32 * tail s t r j * tail s t r (j-2) := by
  have easy (hh : 1 ≤ 3 * tail s t r j) :
      (tail s t r (j-1))^2 ≤ 32 * tail s t r j * tail s t r (j-2) := by
    have a := tail_nn s t r (j-1)
    have b := tail_anti s t r (show j-2 ≤ j-1 by omega)
    nlinarith only [mul_le_mul_of_nonneg_right hh (a.trans b),
      mul_le_mul_of_nonneg_right (tail_le s t r (j-1)) a, a,b]
  rcases j with _|(_|k)
  · apply easy; rw [tail_zero]; norm_num
  · exact easy (bottomA hx hr lo)
  by_cases hz : r-k ≤ t.card
  · have e := mass_bound h hr hy hx hz
    have h1 := step s t r k
    have h2 := step s t r (k+1)
    have h3 := tail_nn s t r (k+2)
    have h4 := tail_anti s t r (show k+1 ≤ k+2 by omega)
    have h5 : 0 ≤ mass s t r (k+2) := Law.ge _ fun _ => by split <;> norm_num
    have h6 : 0 ≤ mass s t r k := Law.ge _ fun _ => by split <;> norm_num
    have h7 : mass s t r (k+2) ≤ tail s t r (k+2) := by
      linarith only [step s t r (k+2),tail_nn s t r (k+2+1)]
    have h8 := (mul_le_mul_of_nonneg_left h7 h6)
    rw [show k+1+1-1 = k+1 by omega,show k+1+1-2 = k by omega,h1,h2]
    nlinarith only [e, h8, mul_le_mul_of_nonneg_left h4 h3,
      sq_nonneg (tail s t r (k+2) - mass s t r (k+1)),sq_nonneg (tail s t r (k+2)),
      show 0 ≤ tail s t r (k+2)*mass s t r (k+1) by
        exact mul_nonneg h3 (Law.ge _ fun _ => by split <;> norm_num)]
  · exact easy (bottomB h hp hr hi (by omega))

def factor (L : ℕ) : ℝ := 32^(4^L)
lemma factor_pos (L) : 0 < factor L := by unfold factor; positivity

lemma dyadic (F : ℕ → ℝ) (hn : ∀ n, 0 ≤ F n)
    (h : ∀ n, F (n+1)^2 ≤ 32*F n*F (n+2)) (L a : ℕ) :
    F (a+2^L)^2 ≤ factor L * F a * F (a+2*2^L) := by
  induction L generalizing a with
  | zero => simpa [factor] using h a
  | succ L ih =>
    have h0 := ih a
    have h1 := ih (a+2^L)
    have h2 := ih (a+2*2^L)
    rw [show a+2^L+2^L = a+2*2^L by ring,
      show a+2^L+2*2^L = a+2*2^L+2^L by ring] at h1
    have hk := factor_pos L
    rw [show factor (L+1) = factor L ^ 4 by unfold factor; rw [pow_succ, pow_mul],
      pow_succ' 2,show a+2*(2*2^L) = a+2*2^L+2*2^L by ring]
    by_cases he : F (a+2*2^L) = 0
    · rw [he,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (mul_nonneg (by positivity) (hn _)) (hn _)
    apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero he)
    have u := pow_le_pow_left₀ (sq_nonneg _) h1 2
    have v := mul_le_mul_of_nonneg_left (mul_le_mul h0 h2 (sq_nonneg _)
      (mul_nonneg (mul_nonneg hk.le (hn _)) (hn _))) (sq_nonneg (factor L))
    nlinarith only [u,v]

def cutoff (γ : ℝ) (L : ℕ) := γ^2 / (4 * (factor L)^2 * factor (L+1))
lemma cutoff_pos {γ} (h : 0 < γ) (L) : 0 < cutoff γ L := by
  unfold cutoff; have := factor_pos L; have := factor_pos (L+1); positivity

-- A relative estimate is needed in the tails. Iterate at dyadic scales.
lemma tiny {s t : Finset I} (h : Disjoint s t) {r u L : ℕ} {γ : ℝ} (hg : 0 < γ)
    (hp : 0 < t.card) (hr : r ≤ (s ∪ t).card) (lo : (s ∪ t).card ≤ 3*r)
    (hi : 3*r ≤ 2*(s ∪ t).card) (hx : u ≤ s.card) (hy : u ≤ r)
    (ht : tail s t r u ≤ cutoff γ L) :
    2 * (tail s t r (u-2^L))^2 ≤ γ * tail s t r u := by
  let F := fun i => tail s t r (u-i)
  have he : ∀ n, F (n+1)^2 ≤ 32*F n*F (n+2) := by
    intro n
    unfold F
    rw [← Nat.sub_sub, ← Nat.sub_sub]
    exact tail_ratio h hp hr lo hi (by omega) (by omega)
  have hd (k : ℕ) := dyadic F (fun _ => tail_nn _ _ _ _) he k 0
  have hl := hd L
  have hm := hd (L+1)
  simp only [zero_add,F,tsub_zero] at hl hm
  rw [pow_succ' 2] at hm
  have hL := factor_pos L
  have hM := factor_pos (L+1)
  have hh := (le_div_iff₀ (show 0 < 4*(factor L)^2 * factor (L+1) by positivity)).mp ht
  have hu : (tail s t r (u-2*2^L))^2 ≤ factor (L+1)*tail s t r u :=
    hm.trans (mul_le_of_le_one_right (mul_nonneg hM.le (tail_nn _ _ _ _)) (tail_le _ _ _ _))
  have hv : 2*factor L*tail s t r (u-2*2^L) ≤ γ := by
    have hk : (2*factor L*tail s t r (u-2*2^L))^2 ≤ γ^2 := by
      nlinarith only [hh,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*(factor L)^2)]
    exact le_of_sq_le_sq hk hg.le
  linarith only [hl, mul_le_mul_of_nonneg_right hv (tail_nn s t r u)]

lemma rise_one {s t : Finset I} {r k : ℕ} (h : r < (s ∪ t).card) :
    tail s t (r+1) k ≤ tail s t r (k-1) := by
  have hd := next_le (s ∪ t) h (f := fun x => 0-hit s (k-1) x)
    (g := fun x => 0-hit s k x) (by
      intro x _ _ i _
      have he := cnt_step s x i
      unfold hit
      split_ifs <;> first | linarith | omega)
  rw [Law.sub,Law.const,Law.sub,Law.const] at hd
  simpa [tail] using hd

lemma tail_mono (s t : Finset I) (k : ℕ) {r v : ℕ} (h : r ≤ v) (hh : v ≤ (s ∪ t).card) :
    tail s t r k ≤ tail s t v k := mono h hh (hit_up s k)

lemma rise {s t : Finset I} {r w l : ℕ} (h : w ≤ r+l) (hr : r ≤ (s ∪ t).card)
    (hw : w ≤ (s ∪ t).card) (k : ℕ) :
    tail s t w k ≤ tail s t r (k-l) := by
  induction l generalizing w k with
  | zero => simpa using tail_mono s t k h hr
  | succ l ih =>
    cases w with
    | zero => exact (tail_mono s t k (Nat.zero_le _) hr).trans (tail_anti _ _ _ (by omega))
    | succ w =>
      exact (rise_one hw).trans ((ih (by omega) (by omega) (k-1)).trans
        (tail_anti _ _ _ (by omega)))

lemma miss_bound {s t : Finset I} (hs : Disjoint s t) {u v r w l : ℕ}
    (h : r+1 = u+v) (h1 : r ≤ w+l) (hr : r ≤ (s ∪ t).card) (hw : w ≤ (s ∪ t).card) :
    1 - tail t s w v ≤ tail s t r (u-l) := by
  by_cases hv : w ≤ r
  · apply le_trans _ (tail_mono _ _ _ hv hr)
    unfold tail
    rw [union_comm t s, ← (drawAt (s ∪ t) w).const 1, ← Law.sub]
    apply compare hw
    intro x hx hx'
    have := counted hs hx
    unfold hit; split_ifs <;> first | norm_num; done | omega
  · have ha := tail_mono t s v (by omega : r ≤ w) (by rwa [union_comm])
    apply le_trans (sub_le_sub_left ha _)
    unfold tail
    rw [union_comm t s, ← (drawAt (s ∪ t) r).const 1, ← Law.sub]
    apply compare hr
    intro x hx hx'
    have := counted hs hx
    unfold hit; split_ifs <;> first | norm_num; done | omega

lemma oscillation {s t : Finset I} (hs : Disjoint s t) (hc : s.card ≤ t.card)
    {r w : ℕ} (ha : (s ∪ t).card ≤ 3*r) (hb : 3*w ≤ 2*(s ∪ t).card)
    {δ : ℝ} (hd : 0 < δ) (hn : 1 ≤ δ^2 * (s ∪ t).card) (k : ℕ) :
    tail s t w k - tail s t r k ≤ 72 * δ * ((w-r:ℕ):ℝ) := by
  rcases le_total w r with hr|hr
  · by_cases h : r ≤ (s ∪ t).card
    · exact le_trans (sub_nonpos.mpr (tail_mono _ _ _ hr h)) (by positivity)
    · have he : tail s t r k = hit s k (s ∪ t) := by
        unfold tail drawAt; rw [dif_neg h]; rfl
      rw [he]
      have hh := compare (s := s ∪ t) (r := w) (by omega) (f := hit s k)
        (g := fun _ => hit s k (s ∪ t)) (fun _ hx _ => hit_up _ _ hx)
      rw [Law.const] at hh
      exact le_trans (sub_nonpos.mpr hh) (by positivity)
  induction w, hr using Nat.le_induction with
  | base => simp
  | succ w hw ih =>
    have hu := ih (by omega)
    have hv : tail s t (w+1) k - tail s t w k ≤ 72*δ :=
      oscillate hs hc (by omega) (by omega) (by omega) hd hn k
    rw [Nat.succ_sub hw, Nat.cast_succ]
    linarith
end Slice

end
end Mossel

/-! ## 6. The local covariance inequality and the binary encoding -/

namespace Mossel
open Real Finset
noncomputable section

open Law Function Slice
variable {I A : Type}

def localOK (P R : Law A) (f g : A → ℝ) :=
  P.E (fun x => f x*g x) ≤ P.E f * R.E g + R.E f * P.E g - R.E f * R.E g

lemma localOK.symm {P R : Law A} {f g : A → ℝ} (h : localOK P R f g) : localOK P R g f := by
  unfold localOK at *
  rw [show (fun x => g x * f x) = (fun x => f x * g x) by funext; ring]
  linarith

lemma localOK.add {P R : Law A} {f g h : A → ℝ} (hf : localOK P R f h)
    (hg : localOK P R g h) {c : ℝ} (hc : 0 ≤ c) :
    localOK P R (fun x => f x + c * g x) h := by
  unfold localOK at *
  simp only [add_mul,mul_assoc,Law.add,Law.mul]
  linarith only [hf,mul_le_mul_of_nonneg_left hg hc]

variable [DecidableEq I]

lemma extend_side {P R : Law (Finset I)} {s : Finset I} {g : Finset I → ℝ} {a : ℕ → ℝ}
    (ha : ∀ k < s.card, a k ≤ a (k+1))
    (h : ∀ k, 0 < k → k ≤ s.card → localOK P R (hit s k) g) :
    localOK P R (fun x => a (cnt s x)) g := by
  have aux (n : ℕ) (hn : n ≤ s.card) : localOK P R (fun x => a (min (cnt s x) n)) g := by
    induction n with
    | zero =>
      unfold localOK
      simp only [Nat.min_zero, Law.const, Law.mul]
      linarith
    | succ n ih =>
      have he := (ih (by omega)).add (h _ (by omega) hn) (sub_nonneg.mpr (ha _ hn))
      have hu : (fun x => a (min (cnt s x) (n+1))) = fun x =>
          a (min (cnt s x) n) + (a (n+1) - a n) * hit s (n+1) x := by
        funext x
        by_cases e : n+1 ≤ cnt s x
        · rw [min_eq_right e,min_eq_right (by omega : n ≤ cnt s x),hit,if_pos e];ring
        · rw [min_eq_left (by omega : cnt s x ≤ n+1),min_eq_left (by omega : cnt s x ≤ n),
            hit,if_neg e]; ring
      rw [hu]
      exact he
  simpa only [min_eq_left (cnt_le _ _)] using aux s.card le_rfl

def MetricOK (M R : Law ℕ) (F G C : ℕ → ℝ) : Prop :=
  M.E C ≤ M.E F * R.E G + R.E F * M.E G - R.E F * R.E G

namespace MetricOK
variable {M R : Law ℕ} {F G C : ℕ → ℝ}

lemma flip (h : MetricOK M R F G C) : MetricOK M R G F C := by
  unfold MetricOK at *; linarith

lemma comp (h : MetricOK M R (fun r => 1-F r) (fun r => 1-G r)
    (fun r => 1-F r-G r+C r)) : MetricOK M R F G C := by
  unfold MetricOK at *
  simp only [Law.add,Law.sub,Law.const] at h
  linarith

lemma disjoint (h : M.E C = 0) (f : 0 ≤ R.E F) (g : 0 ≤ R.E G)
    (hf : R.E F ≤ 2 * M.E F) (hg : R.E G ≤ 2 * M.E G) :
    MetricOK M R F G C := by
  unfold MetricOK
  linarith only [h,mul_le_mul_of_nonneg_right hf g,mul_le_mul_of_nonneg_left hg f]

lemma rare {z γ J : ℝ} (ht : 2*z^2 ≤ γ*J)
    (h : γ*J ≤ M.E (fun r => F r - C r))
    (f : M.E F ≤ z) (g : R.E F ≤ z) (a : M.E (fun r => 1-G r) ≤ z)
    (b : R.E (fun r => 1-G r) ≤ z) (h0 : 0 ≤ R.E F)
    (h1 : 0 ≤ M.E (fun r => 1-G r)) (h2 : 0 ≤ R.E (fun r => 1-G r)) :
    MetricOK M R F G C := by
  have hz := h0.trans g
  have x := mul_le_mul f b h2 hz
  have y := mul_le_mul g a h1 hz
  have w := mul_nonneg h0 h2
  simp only [Law.sub,Law.const] at x y w h
  unfold MetricOK
  linarith only [h,x,y,w,ht]
end MetricOK

def within (d L r : ℕ) := d ≤ r ∧ r ≤ d+L

def keeps (P : Law ℕ) (d L : ℕ) :=
  ∀ {f g : ℕ → ℝ}, (∀ r, within d L r → f r ≤ g r) → P.E f ≤ P.E g

def climbs (f : ℕ → ℝ) (d L : ℕ) :=
  ∀ i j, within d L i → within d L j → i ≤ j → f i ≤ f j

structure Band (n d L : ℕ) (γ δ : ℝ) (M R : Law ℕ) : Prop where
  pos : 0 < γ
  fine : 0 < δ
  lo : n ≤ 3*d
  hi : 3*(d+L) ≤ 2*n
  big : 1 ≤ δ^2 * n
  gap : 72*δ*L ≤ γ * (cutoff γ L)^2
  lawM : keeps M d L
  lawR : keeps R d L
  floor : ∀ r, within d L r → ∀ f : ℕ → ℝ, (∀ i, within d L i → 0 ≤ f i) →
    γ * f r ≤ M.E f
  half : ∀ f : ℕ → ℝ, (∀ i, within d L i → 0 ≤ f i) →
    (climbs f d L ∨ climbs (fun i => -f i) d L) → R.E f ≤ 2*M.E f

variable {n d L : ℕ} {M R : Law ℕ} {γ δ : ℝ}

lemma keeps.le {P : Law ℕ} (k : keeps P d L) {f : ℕ → ℝ} {z : ℝ}
    (h : ∀ r, within d L r → f r ≤ z) : P.E f ≤ z :=
  (k h).trans_eq (P.const z)

lemma keeps.ge {P : Law ℕ} (k : keeps P d L) {f : ℕ → ℝ} {z : ℝ}
    (h : ∀ r, within d L r → z ≤ f r) : z ≤ P.E f :=
  (P.const z).symm.trans_le (k h)

lemma keeps.eq {P : Law ℕ} (k : keeps P d L) {f g : ℕ → ℝ}
    (h : ∀ r, within d L r → f r = g r) : P.E f = P.E g :=
  le_antisymm (k fun r hr => (h r hr).le) (k fun r hr => (h r hr).ge)

namespace Band
variable (W : Band n d L γ δ M R)

lemma fits (W : Band n d L γ δ M R) {r : ℕ} (h : within d L r) : r ≤ n := by
  have := W.hi
  unfold within at h
  omega

lemma middle_aux {f g a b ε c : ℝ} (h : c = 0 ∨ c = f+g-1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 1) (hl : a-f ≤ ε) (hr : f-a ≤ ε) :
    0 ≤ f*b + a*g - a*b - c + ε := by
  rcases h with h|h
  · linarith only [h, mul_nonneg ha hg, mul_nonneg hb (sub_nonneg.mpr hl),
      mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ ε by linarith)]
  · linarith only [h, mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hg'),
      mul_nonneg (sub_nonneg.mpr hb') (sub_nonneg.mpr hr),
      mul_nonneg hb (show 0 ≤ ε by linarith)]

lemma middle (W : Band n d L γ δ M R) {F G C : ℕ → ℝ} {j : ℕ} (hj : within d L j)
    (h0 : ∀ r, within d L r → C r = 0 ∨ C r = F r+G r-1)
    (h1 : C j = 0) (_h2 : F j + G j = 1)
    (hf : ∀ r, 0 ≤ F r) (hf' : ∀ r, F r ≤ 1)
    (hg : ∀ r, 0 ≤ G r) (hg' : ∀ r, G r ≤ 1)
    (hF : cutoff γ L ≤ F j) (hG : cutoff γ L ≤ G j)
    (ho : ∀ r t, within d L r → within d L t → F r - F t ≤ 72*δ*L) :
    MetricOK M R F G C := by
  let a := R.E F
  let b := R.E G
  let ε : ℝ := 72*δ*L
  have hl (r) (hr : within d L r) : a - F r ≤ ε :=
    sub_le_iff_le_add.mpr (keeps.le W.lawR fun i hi => sub_le_iff_le_add.mp (ho i r hi hr))
  have hu (r) (hr : within d L r) : F r - a ≤ ε :=
    sub_le_comm.mp (keeps.ge W.lawR (z := F r - ε)
      fun i hi => sub_le_comm.mp (ho r i hr hi))
  let D := fun r => F r*b + a*G r - a*b - C r + ε
  have he (r) (hr : within d L r) : 0 ≤ D r :=
    middle_aux (h0 r hr) (R.ge hf) (R.le hf') (R.ge hg) (R.le hg') (hg r) (hg' r)
      (hl r hr) (hu r hr)
  have hd : F j * G j ≤ D j := by
    have hb : 0 ≤ b := R.ge hg
    have hb' : b ≤ 1 := R.le hg'
    have eh : |(a-F j)*(G j-b)| ≤ ε := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [hg j],by linarith [hg' j]⟩)).trans
        (abs_le.mpr ⟨by linarith [hu j hj],hl j hj⟩)
    unfold D
    linarith only [h1,(abs_le.mp eh).1]
  have eg : ε ≤ M.E D :=
    W.gap.trans ((mul_le_mul_of_nonneg_left
      (le_trans (by rw [sq]; exact mul_le_mul hF hG (cutoff_pos W.pos _).le (hf _)) hd)
        W.pos.le).trans (W.floor j hj D he))
  simp only [D,Law.add,Law.sub,Law.mul,Law.mul',Law.const] at eg
  unfold MetricOK
  unfold a b at eg
  linarith only [eg]
end Band

namespace Slice
variable {s t : Finset I} {u v j : ℕ}

def both (s t : Finset I) (u v r : ℕ) :=
  (drawAt (s ∪ t) r).E (fun x => hit s u x * hit t v x)

lemma swap_both (s t : Finset I) (u v : ℕ) : both s t u v = both t s v u := by
  funext r; unfold both; rw [union_comm]
  exact Law.congr _ fun _ => mul_comm _ _

lemma only_one (hs : Disjoint s t) {r : ℕ} (h : r < u+v) (hr : r ≤ (s ∪ t).card) :
    both s t u v r = 0 := by
  unfold both
  rw [← (drawAt (s ∪ t) r).const 0]
  apply same hr
  intro x hx he
  have := counted hs hx
  unfold hit; split_ifs <;> first | norm_num; done | omega

lemma some_one (hs : Disjoint s t) {r : ℕ} (h : u+v ≤ r+1) (hr : r ≤ (s ∪ t).card) :
    both s t u v r = tail s t r u + tail t s r v - 1 := by
  unfold both tail
  rw [union_comm t s, ← (drawAt (s ∪ t) r).const 1, ← Law.add, ← Law.sub]
  apply same hr
  intro x hx he
  have := counted hs hx
  unfold hit; split_ifs <;> first | norm_num; done | omega

def chance (s t : Finset I) (k r : ℕ) := tail s t r k

lemma tiny_case (W : Band (s ∪ t).card d L γ δ M R) (hs : Disjoint s t)
    (hp : 0 < v) (hu : u ≤ s.card) (hv : v ≤ t.card)
    (he : j+1 = u+v) (hj : within d L j)
    (hr : tail s t j u ≤ cutoff γ L) :
    MetricOK M R (chance s t u) (chance t s v) (both s t u v) := by
  have lo := W.lo
  have hi := W.hi
  have hd := hj.1
  have hL := hj.2
  have h1 : ∀ i, within d L i → chance s t u i ≤ tail s t j (u-2^L) := by
    intro i h
    have := Nat.lt_two_pow_self (n := L)
    exact rise (by unfold within at h; omega) (W.fits hj) (W.fits h) _
  have h2 : ∀ i, within d L i → 1 - chance t s v i ≤ tail s t j (u-2^L) := by
    intro i h
    have := Nat.lt_two_pow_self (n := L)
    exact miss_bound hs he (by unfold within at h; omega) (W.fits hj) (W.fits h)
  refine MetricOK.rare (tiny hs W.pos (by omega) (W.fits hj) (by omega) (by omega)
    hu (by omega) hr) ?_ (keeps.le W.lawM h1) (keeps.le W.lawR h1)
    (keeps.le W.lawM h2) (keeps.le W.lawR h2) (R.ge fun _ => tail_nn _ _ _ _)
    (M.ge fun _ => sub_nonneg.mpr (tail_le _ _ _ _))
    (R.ge fun _ => sub_nonneg.mpr (tail_le _ _ _ _))
  have hh (i) (hi' : within d L i) : 0 ≤ chance s t u i - both s t u v i := by
    exact sub_nonneg.mpr (Law.mono _ fun x =>
      mul_le_of_le_one_right (hit0 _ _ _) (hit1 _ _ _))
  simpa only [only_one hs (show j < u+v by omega) (W.fits hj),sub_zero,chance] using
    W.floor j hj _ hh

lemma left_support (W : Band (s ∪ t).card d L γ δ M R) {C : ℕ → ℝ}
    {F G : ℕ → ℝ} (h : ∀ i, within d L i → C i = 0)
    (hf : ∀ i, 0 ≤ F i) (hg : ∀ i, 0 ≤ G i)
    (cf : climbs F d L ∨ climbs (fun i => -F i) d L)
    (cg : climbs G d L ∨ climbs (fun i => -G i) d L) :
    MetricOK M R F G C :=
  MetricOK.disjoint ((keeps.eq W.lawM (g := fun _ => 0) h).trans (M.const 0))
    (R.ge hf) (R.ge hg) (W.half _ (fun i _ => hf i) cf) (W.half _ (fun i _ => hg i) cg)

-- Rank u + v - 1 separates disjoint successes from disjoint failures.
lemma ordered_tests (W : Band (s ∪ t).card d L γ δ M R) (hs : Disjoint s t)
    (hc : s.card ≤ t.card) (hu : 0 < u) (hv : 0 < v) (ku : u ≤ s.card) (kv : v ≤ t.card) :
    MetricOK M R (chance s t u) (chance t s v) (both s t u v) := by
  let j := u+v-1
  have he : j+1 = u+v := by unfold j; omega
  have cf : climbs (chance s t u) d L :=
    fun _ _ _ hj h => tail_mono _ _ _ h (W.fits hj)
  have cg : climbs (chance t s v) d L :=
    fun _ _ _ hj h => tail_mono _ _ _ h (by rw [union_comm]; exact W.fits hj)
  by_cases hj : d+L ≤ j
  · exact left_support W (fun i hi =>
      only_one hs (by have := hi.2; omega) (W.fits hi))
      (fun _ => tail_nn _ _ _ _) (fun _ => tail_nn _ _ _ _) (Or.inl cf) (Or.inl cg)
  by_cases hh : j ≤ d
  · apply MetricOK.comp
    refine left_support W (fun i hi => ?_) (fun _ => sub_nonneg.mpr (tail_le _ _ _ _))
      (fun _ => sub_nonneg.mpr (tail_le _ _ _ _)) (Or.inr ?_) (Or.inr ?_)
    · unfold chance
      rw [some_one hs (by have := hi.1; omega) (W.fits hi)]
      ring
    · intro i k a b c; linarith only [cf _ _ a b c]
    · intro i k a b c; linarith only [cg _ _ a b c]
  have hj' : within d L j := ⟨by omega,by omega⟩
  by_cases ht : tail s t j u ≤ cutoff γ L
  · exact tiny_case W hs hv ku kv he hj' ht
  by_cases ht' : tail t s j v ≤ cutoff γ L
  · rw [swap_both]
    exact MetricOK.flip (tiny_case (by rwa [union_comm] : Band (t ∪ s).card d L γ δ M R)
      hs.symm hu kv ku (by omega) hj' ht')
  have h1 : both s t u v j = 0 := only_one hs (by omega) (W.fits hj')
  have h2 : both s t u v j = tail s t j u + tail t s j v - 1 :=
    some_one hs (by omega) (W.fits hj')
  refine W.middle hj' ?_ h1 (by unfold chance; linarith only [h1,h2])
    (fun _ => tail_nn _ _ _ _) (fun _ => tail_le _ _ _ _)
    (fun _ => tail_nn _ _ _ _) (fun _ => tail_le _ _ _ _)
    (le_of_not_ge ht) (le_of_not_ge ht') ?_
  · intro i hi
    rcases lt_or_ge i (u+v) with H|H
    · exact Or.inl (only_one hs H (W.fits hi))
    · exact Or.inr (some_one hs (by omega) (W.fits hi))
  · intro i k hi hk
    have hlo := W.lo
    have hhi := W.hi
    unfold within at hi hk
    exact (oscillation hs hc (r := k) (w := i) (by omega) (by omega) W.fine W.big u).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by have := W.fine; positivity))

def rank (s : Finset I) (P : Law ℕ) := P.bind (drawAt s)

lemma thresholds (W : Band (s ∪ t).card d L γ δ M R) (hs : Disjoint s t)
    (hu : 0 < u) (hv : 0 < v) (ku : u ≤ s.card) (kv : v ≤ t.card) :
    localOK (rank (s ∪ t) M) (rank (s ∪ t) R) (hit s u) (hit t v) := by
  have h : MetricOK M R (chance s t u) (chance t s v) (both s t u v) := by
    rcases le_total s.card t.card with h|h
    · exact ordered_tests W hs h hu hv ku kv
    · rw [swap_both]
      exact MetricOK.flip (ordered_tests (by rwa [union_comm] : Band (t ∪ s).card d L γ δ M R)
        hs.symm h hv hu kv ku)
  unfold MetricOK chance both tail at h
  rw [union_comm t s] at h
  exact h

lemma rankOK (W : Band (s ∪ t).card d L γ δ M R) (hs : Disjoint s t)
    {f g : Finset I → ℝ} (hf : reads f s) (hg : reads g t) (mf : Monotone f) (mg : Monotone g) :
    localOK (rank (s ∪ t) M) (rank (s ∪ t) R) f g := by
  let F := fun x => (drawAt s (cnt s x)).E f
  let G := fun x => (drawAt t (cnt t x)).E g
  have hh : localOK (rank (s ∪ t) M) (rank (s ∪ t) R) F G := by
    refine extend_side (a := fun k => (drawAt s k).E f) (s := s)
      (fun k hk => mono (Nat.le_succ _) hk mf) (fun k hk hk' => localOK.symm ?_)
    exact extend_side (a := fun i => (drawAt t i).E g) (s := t)
      (fun i hi => mono (Nat.le_succ _) hi mg) (fun i hi hi' =>
        localOK.symm (thresholds W hs hk hi hk' hi'))
  have hf' (P) (p : keeps P d L) :
      (rank (s ∪ t) P).E f = (rank (s ∪ t) P).E F :=
    keeps.eq p fun _ hr => replace_mean hs (W.fits hr) hf
  have hg' (P) (p : keeps P d L) :
      (rank (s ∪ t) P).E g = (rank (s ∪ t) P).E G := by
    rw [union_comm]
    exact keeps.eq p fun _ hr => replace_mean hs.symm (by rw [union_comm]; exact W.fits hr) hg
  have hfg : (rank (s ∪ t) M).E (fun x => f x*g x) =
      (rank (s ∪ t) M).E (fun x => F x*G x) :=
    keeps.eq W.lawM fun _ hr => replace_pair hs (W.fits hr) hf hg
  unfold localOK
  rw [hfg,hf' _ W.lawM,hf' _ W.lawR,hg' _ W.lawM,hg' _ W.lawR]
  exact hh

end Slice

end
end Mossel

namespace Mossel
open Real Finset Law Slice
noncomputable section
/-! ### Bias at the endpoints and an alternating bias in the interior -/
namespace Encoder

def θ : ℝ := 1/100000
def c : ℝ := 1/100000000000
def step (S : ℕ) : ℝ := c / (S+1)
def slope (S : ℕ) (a : Flag) := step S * (min a.lev (S+1):ℕ)
def symb (S : ℕ) (a : Flag) := if a.lev ≤ S then a.mark else 0
lemma cp : 0 < c := by norm_num [c]
lemma sp (S) : 0 < step S := div_pos cp (by positivity)
lemma sc (S) : step S ≤ c := div_le_self cp.le (by linarith [Nat.cast_nonneg (α := ℝ) S])

lemma sl0 (S a) : 0 ≤ slope S a := mul_nonneg (sp S).le (by positivity)
lemma sl1 (S a) : slope S a ≤ c := by
  have h : ((min a.lev (S+1):ℕ):ℝ) ≤ S+1 := by exact_mod_cast min_le_right _ _
  unfold slope step
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h cp.le

structure Tilt where
  drift : ℝ
  alt : ℝ
  hd : |drift| ≤ 3*c
  ha : |alt| ≤ 1-tol

def ref : Tilt := ⟨-3*c,0,by norm_num [c],by norm_num [tol]⟩
def plain (S : ℕ) (a : Flag) : Tilt :=
  ⟨slope S a,0,by rw [abs_of_nonneg (sl0 _ _)]; linarith [sl1 S a,cp],by norm_num [tol]⟩
def skew (S : ℕ) (a : Flag) (b : Bool) : Tilt where
  drift := slope S a + sign b*c
  alt := sign b * symb S a * (1-tol)
  hd := by
    apply abs_le.mpr
    rcases sign_unit b with h|h <;> rw [h] <;>
      constructor <;> linarith [sl0 S a, sl1 S a,cp]
  ha := by
    rw [abs_mul,abs_mul,(sign_unit b).abs,one_mul,abs_of_nonneg (by norm_num [tol] : 0 ≤ 1-tol)]
    apply mul_le_of_le_one_left (by norm_num [tol])
    unfold symb; split; exact a.bd; norm_num

structure Grid (S : ℕ) where
  l : ℕ
  base : ℕ
  w : ℝ
  wp : 0 < w
  drift : 2*w ≤ step S
  total : 2*θ + (l:ℝ)*(2*w) = 1
  lo : 2*l+1 ≤ base
  δ : ℝ
  hd : 0 < δ
  big : 1 ≤ δ^2 * (↑(2*base+(2*l+1):ℕ):ℝ)
  gap : 72*δ* (↑(2*l+1:ℕ):ℝ) ≤ (w*tol) * (cutoff (w*tol) (2*l+1))^2

lemma grid (S : ℕ) : Nonempty (Grid S) := by
  let a := 1-2*θ
  have ha : 0 < a := by norm_num [a,θ]
  obtain ⟨l, hl⟩ := exists_nat_gt (a / step S)
  have hk : (0:ℝ) < l := (div_pos ha (sp S)).trans hl
  let w := a / (2*l)
  have hw : 0 < w := by unfold w; positivity
  have hd : 2*w ≤ step S := by
    unfold w; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (sp _)).mp hl]
  let L := 2*l+1
  let γ := w*tol
  let δ := γ * (cutoff γ L)^2 / (72*L)
  have hg : 0 < γ := mul_pos hw (by norm_num [tol])
  have hL : (0:ℝ) < L := by unfold L; positivity
  have he : 0 < δ := by unfold δ; have := cutoff_pos hg L; positivity
  obtain ⟨d,h⟩ := exists_nat_gt (1 / δ^2)
  refine ⟨⟨l,d+L,w,hw,hd,?_,Nat.le_add_left _ _,δ,he,?_,?_⟩⟩
  · unfold w a; field_simp; ring
  · have h' : (d:ℝ) ≤ (↑(2*(d+L)+L:ℕ):ℝ) := by exact_mod_cast (by omega : d ≤ 2*(d+L)+L)
    exact (div_le_iff₀' (by positivity : 0 < δ^2)).mp (h.le.trans h')
  · change 72*δ*(L:ℝ) ≤ γ * (cutoff γ L)^2
    unfold δ; field_simp; linarith

namespace Grid
variable {S : ℕ} (D : Grid S)
def W := 2*D.l+1
def n := 2*D.base+D.W
def top := D.base + D.W
def left (i : ℕ) := D.base + 2*i+1
def right (i : ℕ) := D.base + 2*i+2

lemma wc : D.w ≤ c := by linarith [D.wp,D.drift,sc S]
lemma hb : within D.base D.W D.base := ⟨le_rfl,Nat.le_add_right _ _⟩
lemma ht : within D.base D.W D.top := ⟨Nat.le_add_right _ _,le_rfl⟩
lemma hl (i) (hi : i ∈ range D.l) : within D.base D.W (D.left i) := by
  have := mem_range.mp hi
  unfold within W left; omega
lemma hr (i) (hi : i ∈ range D.l) : within D.base D.W (D.right i) := by
  have := mem_range.mp hi
  unfold within W right; omega
lemma enough {r} (h : within D.base D.W r) : r ≤ D.n := by
  unfold within at h; unfold n; omega

def pair (v : Tilt) (f : ℕ → ℝ) (i : ℕ) :=
  D.w*(1+v.alt)*f (D.left i) + D.w*(1-v.alt)*f (D.right i)
def calcE (v : Tilt) (f : ℕ → ℝ) :=
  (θ-v.drift)*f D.base + (θ+v.drift)*f D.top + ∑ i ∈ range D.l, D.pair v f i

lemma pos (v : Tilt) : D.w*tol ≤ θ-v.drift ∧ D.w*tol ≤ θ+v.drift ∧
    D.w*tol ≤ D.w*(1+v.alt) ∧ D.w*tol ≤ D.w*(1-v.alt) := by
  have h := abs_le.mp v.hd
  have k := abs_le.mp v.ha
  have hh := D.wc
  refine ⟨?_,?_,mul_le_mul_of_nonneg_left (by linarith) D.wp.le,
    mul_le_mul_of_nonneg_left (by linarith) D.wp.le⟩
  all_goals unfold θ c tol at *; linarith

lemma wp' : 0 < D.w*tol := mul_pos D.wp (by norm_num [tol])

lemma semipos (v : Tilt) : 0 ≤ θ-v.drift ∧ 0 ≤ θ+v.drift ∧
    0 ≤ D.w*(1+v.alt) ∧ 0 ≤ D.w*(1-v.alt) := by
  obtain ⟨a,b,e,f⟩ := D.pos v
  exact ⟨D.wp'.le.trans a,D.wp'.le.trans b,D.wp'.le.trans e,D.wp'.le.trans f⟩

lemma ordered (v : Tilt) {f g : ℕ → ℝ} (h : ∀ r, within D.base D.W r → f r ≤ g r) :
    D.calcE v f ≤ D.calcE v g := by
  obtain ⟨a,b,e,k⟩ := D.semipos v
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h _ D.hb) a)
    (mul_le_mul_of_nonneg_left (h _ D.ht) b))
    (sum_le_sum fun i hi => add_le_add (mul_le_mul_of_nonneg_left (h _ (D.hl i hi)) e)
      (mul_le_mul_of_nonneg_left (h _ (D.hr i hi)) k))

def measure (v : Tilt) : Law ℕ where
  E := D.calcE v
  const x := by
    have h (i) : D.pair v (fun _ => x) i = 2*D.w*x := by unfold pair; ring
    simp only [calcE,h,sum_const,card_range,nsmul_eq_mul]
    linear_combination x * D.total
  add f g := by
    have h (i) : D.pair v (fun x => f x + g x) i = D.pair v f i + D.pair v g i :=
      by unfold pair;ring
    simp only [calcE,h,sum_add_distrib]
    ring
  mul x f := by
    have h (i) : D.pair v (fun y => x*f y) i = x * D.pair v f i := by unfold pair;ring
    simp only [calcE,h,← Finset.mul_sum]
    ring
  mono h := D.ordered v (fun i _ => h i)
  fin := by
    refine ⟨range (D.top+1),fun f g h => le_antisymm (D.ordered v ?_) (D.ordered v ?_)⟩
    · exact fun i hi => (h i (mem_range.mpr (Nat.lt_succ_of_le hi.2))).le
    · exact fun i hi => (h i (mem_range.mpr (Nat.lt_succ_of_le hi.2))).ge

lemma EqM (v : Tilt) (f : ℕ → ℝ) : (D.measure v).E f = D.calcE v f := rfl
lemma support (v : Tilt) : keeps (D.measure v) D.base D.W := fun h => D.ordered v h

lemma pair_nn (v : Tilt) {f : ℕ → ℝ} (h : ∀ i, within D.base D.W i → 0 ≤ f i)
    (i) (hi : i ∈ range D.l) : 0 ≤ D.pair v f i := by
  have ⟨_,_,a,b⟩ := D.semipos v
  exact add_nonneg (mul_nonneg a (h _ (D.hl i hi))) (mul_nonneg b (h _ (D.hr i hi)))

lemma contains (v : Tilt) (r) (hr : within D.base D.W r)
    (f : ℕ → ℝ) (h : ∀ i, within D.base D.W i → 0 ≤ f i) :
    D.w*tol*f r ≤ (D.measure v).E f := by
  obtain ⟨a,b,e,k⟩ := D.semipos v
  obtain ⟨a',b',e',k'⟩ := D.pos v
  have hu := mul_nonneg a (h _ D.hb)
  have hv := mul_nonneg b (h _ D.ht)
  have hw := sum_nonneg (D.pair_nn v h)
  rw [EqM,calcE]
  by_cases he : r = D.base
  · subst r
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right a' (h _ D.hb)) hv) hw
  by_cases ht : r = D.top
  · subst r
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_of_le hu
      (mul_le_mul_of_nonneg_right b' (h _ D.ht))) hw
  let i := (r-D.base-1)/2
  unfold top W at ht; unfold within W at hr
  have hi : i ∈ range D.l := mem_range.mpr (by unfold i; omega)
  apply le_add_of_nonneg_of_le (add_nonneg hu hv)
  apply le_trans _ (single_le_sum (D.pair_nn v h) hi)
  have hf : r = D.left i ∨ r = D.right i := by unfold left right i;omega
  unfold pair
  rcases hf with h1|h1
  · rw [h1]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right e' (h _ (D.hl i hi)))
      (mul_nonneg k (h _ (D.hr i hi)))
  · rw [h1]
    exact le_add_of_nonneg_of_le (mul_nonneg e (h _ (D.hl i hi)))
      (mul_le_mul_of_nonneg_right k' (h _ (D.hr i hi)))

def spread (f : ℕ → ℝ) := f D.top - f D.base
def osc (f : ℕ → ℝ) := ∑ i ∈ range D.l, (f (D.right i) - f (D.left i))

lemma changeE (v u : Tilt) (f : ℕ → ℝ) :
    (D.measure v).E f - (D.measure u).E f =
    (v.drift-u.drift)*D.spread f - D.w*(v.alt-u.alt)*D.osc f := by
  rw [EqM,EqM,calcE,calcE,add_sub_add_comm,←sum_sub_distrib]
  unfold spread osc
  rw [Finset.mul_sum]
  have h (i) : D.pair v f i - D.pair u f i =
      -(D.w*(v.alt-u.alt) * (f (D.right i) - f (D.left i))) := by unfold pair;ring
  simp only [h,sum_neg_distrib]
  ring

lemma osc_bounds {f : ℕ → ℝ} (hf : climbs f D.base D.W) :
    0 ≤ D.osc f ∧ D.osc f ≤ D.spread f := by
  have e (i) (hi : i ∈ range D.l) : D.right i ≤ D.left (i+1) := by unfold left right;omega
  have h (i) (hi : i ≤ D.l) : within D.base D.W (D.left i) := by
    unfold within W left;omega
  constructor
  · exact sum_nonneg fun i hi => sub_nonneg.mpr
      (hf _ _ (D.hl i hi) (D.hr i hi) (by unfold left right;omega))
  · apply le_trans (sum_le_sum (s := range D.l)
      (g := fun i => f (D.left (i+1))-f (D.left i)) (fun i hi =>
      sub_le_sub (hf _ _ (D.hr i hi) (h _ (mem_range.mp hi)) (e i hi)) le_rfl))
    rw [sum_range_sub (fun i => f (D.left i))]
    exact sub_le_sub (hf _ _ (h _ le_rfl) D.ht (by unfold top W left; omega))
      (hf _ _ D.hb (h 0 (Nat.zero_le _)) (by unfold left;omega))

lemma dominates {v u : Tilt} (h : step S ≤ v.drift-u.drift) {f : ℕ → ℝ}
    (hf : climbs f D.base D.W) : (D.measure u).E f ≤ (D.measure v).E f := by
  apply sub_nonneg.mp
  rw [changeE]
  have h1 : D.w * (v.alt-u.alt) ≤ step S := by
    have hp : 0 ≤ tol := by norm_num [tol]
    have he : v.alt-u.alt ≤ 2 := by linarith [(abs_le.mp v.ha).2,(abs_le.mp u.ha).1]
    linarith only [mul_le_mul_of_nonneg_left he D.wp.le, D.drift]
  have hu := D.osc_bounds hf
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (h1.trans h) hu.1).trans
    (mul_le_mul_of_nonneg_left hu.2 ((sp S).le.trans h)))

lemma cover_ends {f : ℕ → ℝ} (hf : ∀ i, within D.base D.W i → 0 ≤ f i)
    (e : climbs f D.base D.W ∨ climbs (fun i => -f i) D.base D.W) :
    |D.osc f| ≤ f D.top + f D.base := by
  rcases e with e|e
  · have h := D.osc_bounds e
    rw [abs_of_nonneg h.1]
    unfold spread at h; linarith [hf _ D.hb]
  · have h := D.osc_bounds e
    have he : D.osc (fun i => -f i) = -D.osc f := by
      unfold osc; rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [he] at h
    rw [← abs_neg,abs_of_nonneg h.1]
    unfold spread at h; linarith [hf _ D.ht]

lemma balanced (v : Tilt) {f : ℕ → ℝ} (hf : ∀ i, within D.base D.W i → 0 ≤ f i)
    (e : climbs f D.base D.W ∨ climbs (fun i => -f i) D.base D.W) :
    (D.measure ref).E f ≤ 2*(D.measure v).E f := by
  let A := f D.top + f D.base
  have h0 := hf _ D.hb
  have h1 := hf _ D.ht
  have hn : 0 ≤ A := add_nonneg h1 h0
  have ha : |v.drift-ref.drift| ≤ 6*c := by
    change |v.drift- -3*c| ≤ _
    have := abs_le.mp v.hd
    exact abs_le.mpr ⟨by linarith [cp],by linarith [cp]⟩
  have hb : |D.spread f| ≤ A := by unfold spread A; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hk : |D.w*(v.alt-ref.alt)| ≤ c := by
    rw [abs_mul,abs_of_pos D.wp]
    apply le_trans _ D.wc
    exact mul_le_of_le_one_right D.wp.le (by
      have := v.ha; simp only [ref,sub_zero]; linarith [show 0 < tol by norm_num [tol]])
  have hE : |(D.measure v).E f - (D.measure ref).E f| ≤ 7*c*A := by
    rw [changeE]
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_mul (D.w*_)]
    have hl := mul_le_mul ha hb (abs_nonneg _) (by have := cp; positivity)
    have hm := mul_le_mul hk (D.cover_ends hf e) (abs_nonneg _) cp.le
    change _ * _ ≤ c * A at hm
    linarith only [hl,hm]
  have hu : 14*c*A ≤ (D.measure ref).E f := by
    rw [EqM,calcE]
    apply le_add_of_le_of_nonneg _ (sum_nonneg (D.pair_nn ref hf))
    unfold A ref c θ; dsimp;linarith
  linarith only [(abs_le.mp hE).1,hu]

lemma band (v : Tilt) : Band D.n D.base D.W (D.w*tol) D.δ (D.measure v) (D.measure ref) :=
  ⟨D.wp', D.hd, by unfold n W; have := D.lo; omega, by unfold n W; have := D.lo; omega,
    D.big, D.gap, D.support v,D.support ref,D.contains v,fun _ h => D.balanced v h⟩

lemma above (a : Flag) (b : Bool) {f : ℕ → ℝ} (hf : climbs f D.base D.W) :
    (D.measure ref).E f ≤ (D.measure (skew S a b)).E f := by
  refine D.dominates ?_ hf
  simp only [skew,ref]
  rcases sign_unit b with h|h <;> rw [h] <;> linarith [sl0 S a,sc S,cp]

lemma order_key (a : Flag) {f : ℕ → ℝ} (hf : climbs f D.base D.W) :
    (D.measure (skew S a true)).E f ≤ (D.measure (skew S a false)).E f := by
  apply D.dominates _ hf
  simp [skew,sign]
  linarith [sc S,cp]

lemma order_flag {a a' : Flag} (ha : a ≤ a') (b : Bool) {f : ℕ → ℝ}
    (hf : climbs f D.base D.W) :
    (D.measure (skew S a b)).E f ≤ (D.measure (skew S a' b)).E f := by
  rcases ha with ha|rfl
  · by_cases hw : a.lev ≤ S
    · apply D.dominates _ hf
      have he : ((min a.lev (S+1):ℕ):ℝ)+1 ≤ ((min a'.lev (S+1):ℕ):ℝ) := by
        exact_mod_cast (by omega : min a.lev (S+1)+1 ≤ min a'.lev (S+1))
      simp only [skew,slope]
      linarith only [mul_le_mul_of_nonneg_left he (sp S).le]
    · have he : skew S a b = skew S a' b := by
        simp [skew,slope,symb,hw,show ¬ a'.lev ≤ S by omega,
          min_eq_right (show S+1 ≤ a.lev by omega),min_eq_right (show S+1 ≤ a'.lev by omega)]
      rw [he]
  · exact le_rfl

lemma averageE (a : Flag) (f : ℕ → ℝ) :
    fair.E (fun b => (D.measure (skew S a b)).E f) = (D.measure (plain S a)).E f := by
  rw [fairE]
  have h := D.changeE (skew S a false) (plain S a) f
  have k := D.changeE (skew S a true) (plain S a) f
  simp only [skew,plain,sign,Bool.false_eq_true,if_false,if_true] at h k ⊢
  linarith only [h,k]

lemma absolute (v : Tilt) {p : ℝ} (hp : 0 ≤ p) (h1 : p*(θ+3*c) ≤ θ-3*c)
    (h2 : p ≤ 1-|v.alt|) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) :
    p * (D.measure ref).E f ≤ (D.measure v).E f := by
  rw [EqM,EqM,calcE,calcE,mul_add,Finset.mul_sum,mul_add]
  have h := abs_le.mp v.hd
  have he := abs_le.mp (show |v.alt| ≤ 1-p by linarith)
  apply add_le_add
  · rw [← mul_assoc p _ (f _),← mul_assoc p _ (f _)]
    exact add_le_add (mul_le_mul_of_nonneg_right (by simp only [ref];linarith [mul_nonneg hp cp.le])
      (hf _)) (mul_le_mul_of_nonneg_right (by simp only [ref];linarith [mul_nonneg hp cp.le])
      (hf _))
  · apply sum_le_sum
    intro i _
    unfold pair
    rw [mul_add, ← mul_assoc p _ (f _),← mul_assoc p _ (f _)]
    apply add_le_add <;> apply mul_le_mul_of_nonneg_right _ (hf _)
    · simp only [ref,add_zero,mul_one,mul_comm p]
      exact mul_le_mul_of_nonneg_left (by linarith) D.wp.le
    · simp only [ref,sub_zero,mul_one,mul_comm p]
      exact mul_le_mul_of_nonneg_left (by linarith) D.wp.le

abbrev Bits (n : ℕ) := Option (Fin n) → Bool

def fill {n : ℕ} (b : Bool) (x : Finset (Fin n)) : Bits n
  | none => b
  | some i => decide (i ∈ x)

lemma fill_mono {n : ℕ} {b a : Bool} (h : b ≤ a) {x y : Finset (Fin n)} (hx : x ⊆ y) :
    fill b x ≤ fill a y := by
  rintro (_|i)
  · exact h
  · by_cases hi : i ∈ x
    · simp [fill,hi,hx hi]
    · simp [fill,hi]

def reaction (f : Bits D.n → ℝ) (b : Bool) (r : ℕ) :=
  (drawAt univ r).E (fun x => f (fill b x))

def K (a : Flag) : Law (Bits D.n) :=
  fair.bind fun b => (rank univ (D.measure (skew S a b))).map (fill b)

def baseLaw : Law (Bits D.n) :=
  fair.bind fun b => (rank univ (D.measure ref)).map (fill b)

lemma KE (a : Flag) (f : Bits D.n → ℝ) :
    (D.K a).E f = fair.E fun b => (D.measure (skew S a b)).E (D.reaction f b) := rfl
lemma BE (f : Bits D.n → ℝ) :
    D.baseLaw.E f = fair.E fun b => (D.measure ref).E (D.reaction f b) := rfl

variable {f g : Bits D.n → ℝ} {s t : Set (Option (Fin D.n))}

lemma sameR (h : DependsOn f s) (e : none ∉ s) (b : Bool) :
    D.reaction f b = D.reaction f false := by
  funext r
  apply Law.congr
  intro x
  apply h
  rintro (_|i) hi
  · exact False.elim (e hi)
  · rfl

lemma ordinary (h : DependsOn f s) (e : none ∉ s) (a : Flag) :
    (D.K a).E f = (D.measure (plain S a)).E (D.reaction f false) := by
  have hh (b) := D.sameR h e b
  rw [KE,← averageE]; exact fair.congr fun b => by rw [hh b]
lemma ordinaryB (h : DependsOn f s) (e : none ∉ s) :
    D.baseLaw.E f = (D.measure ref).E (D.reaction f false) := by
  rw [BE,← fair.const ((D.measure ref).E _)]
  exact fair.congr fun b => by rw [D.sameR h e b]

lemma hide (a b : Flag) (he : a.lev = b.lev) (f : Bits D.n → ℝ)
    (hf : DependsOn f {i | i ≠ none}) : (D.K a).E f = (D.K b).E f := by
  rw [D.ordinary hf (by simp),D.ordinary hf (by simp)]
  have h : plain S a = plain S b := by simp [plain,slope,he]
  rw [h]

lemma dom_full (a : Flag) (h : ∀ y, 0 ≤ f y) :
    (tol/4)*D.baseLaw.E f ≤ (D.K a).E f := by
  rw [BE,KE,← Law.mul]
  apply Law.mono
  intro b
  apply D.absolute _ (by norm_num [tol]) (by norm_num [tol,θ,c])
  · linarith [(skew S a b).ha,show 0 ≤ tol by norm_num [tol]]
  · intro i; exact Law.ge _ fun _ => h _

lemma dom_part (a : Flag) (h : DependsOn f s) (e : none ∉ s) (hf : ∀ y, 0 ≤ f y) :
    (1-tol/4)*D.baseLaw.E f ≤ (D.K a).E f := by
  rw [D.ordinary h e, D.ordinaryB h e]
  apply D.absolute _ (by norm_num [tol]) (by norm_num [tol,θ,c]) (by norm_num [plain,tol])
  intro r; exact Law.ge _ fun _ => hf _

lemma reaction_up (h : Monotone f) (b : Bool) : climbs (D.reaction f b) D.base D.W := by
  intro i j hi hj he
  exact Slice.mono he (by simpa using D.enough hj : j ≤ (univ : Finset (Fin D.n)).card)
    (fun _ _ hx => h (fill_mono le_rfl hx))

lemma base_up (h : Monotone f) :
    Monotone (fun b => (D.measure ref).E (D.reaction f b)) :=
  fun _ _ he => Law.mono _ fun _ => Law.mono _ fun _ => h (fill_mono he (Subset.refl _))

lemma drift_down (a : Flag) (h : Monotone g) :
    Antitone (fun b => (D.measure (skew S a b)).E (D.reaction g false)) := by
  intro i j hij
  cases i <;> cases j
  · exact le_rfl
  · exact D.order_key a (D.reaction_up h false)
  · exact False.elim ((by decide : ¬true ≤ false) hij)
  · exact le_rfl

lemma fixed_key (a : Flag) (b : Bool) (e : none ∉ t) (dis : Disjoint s t)
    (hf : DependsOn f s) (hg : DependsOn g t) (mf : Monotone f) (mg : Monotone g) :
    (D.measure (skew S a b)).E (D.reaction (fun y => f y*g y) b) ≤
      (D.measure (skew S a b)).E (D.reaction f b) * (D.measure ref).E (D.reaction g false) +
      (D.measure ref).E (D.reaction f b) * (D.measure (skew S a b)).E (D.reaction g false) -
      (D.measure ref).E (D.reaction f b) * (D.measure ref).E (D.reaction g false) := by
  classical
  let A := univ.filter fun i : Fin D.n => some i ∈ s
  have he : A ∪ Aᶜ = univ := union_compl _
  have h1 : reads (fun x => f (fill b x)) A := by
    intro x
    apply hf
    rintro (_|i) hi
    · rfl
    · simp [fill,A,hi]
  have h2 : reads (fun x => g (fill b x)) Aᶜ := by
    intro x
    apply hg
    rintro (_|i) hi
    · rfl
    · simp [fill,A,Set.disjoint_left.mp dis.symm hi]
  have hW : Band (A ∪ Aᶜ).card D.base D.W (D.w*tol) D.δ (D.measure (skew S a b))
      (D.measure ref) := by rw [he,card_univ,Fintype.card_fin]; exact D.band _
  have hh := rankOK hW disjoint_compl_right h1 h2 (fun _ _ h => mf (fill_mono le_rfl h))
    (fun _ _ h => mg (fill_mono le_rfl h))
  rw [he] at hh
  rw [← D.sameR hg e b]
  exact hh

-- Average the fixed-key bound. The two remaining means move in opposite directions.
lemma key_cov (a : Flag) (e : none ∉ t) (dis : Disjoint s t)
    (hf : DependsOn f s) (hg : DependsOn g t) (mf : Monotone f) (mg : Monotone g) :
    localOK (D.K a) D.baseLaw f g := by
  have d := fair.mono (fun b => D.fixed_key a b e dis hf hg mf mg)
  have h := fair.opp (D.base_up mf) (D.drift_down a mg)
  simp only [Law.sub,Law.add,Law.mul'] at d
  unfold localOK
  rw [D.ordinaryB hg e, D.ordinary hg e, ← D.averageE]
  rw [KE,KE,BE]
  linarith only [d,h]

def channel : Channel (Option (Fin D.n)) Flag where
  K := D.K
  B := D.baseLaw
  up := by
    intro a a' ha f mf
    rw [KE,KE]
    exact fair.mono fun b => D.order_flag ha b (D.reaction_up mf b)
  dom := by
    intro a f mf
    rw [KE,BE]
    exact fair.mono fun b => D.above a b (D.reaction_up mf b)
  localCov := by
    intro a s t f g dis hf hg mf mg
    by_cases h : none ∈ s
    · exact D.key_cov a (Set.disjoint_left.mp dis h) dis hf hg mf mg
    · exact localOK.symm (D.key_cov a h dis.symm hg hf mg mf)
  split := by
    intro s t dis
    by_cases h : none ∈ s
    · refine ⟨1-tol/4,by norm_num [tol],by norm_num [tol],?_,?_⟩
      · intro a f _ hf
        rw [sub_sub_cancel]
        exact D.dom_full a hf
      · exact fun a _ k hk => D.dom_part a k (Set.disjoint_left.mp dis h) hk
    · exact ⟨tol/4,by norm_num [tol],by norm_num [tol],
        fun a _ k hk => D.dom_part a k h hk,fun a _ _ hf => D.dom_full a hf⟩

def decodeAt (b : Bool) (r : ℕ) : ℝ :=
  if (r-D.base)%2 = 1 then sign b else -sign b

def read (y : Bits D.n) : ℝ := D.decodeAt (y none)
  (univ.filter (fun i => y (some i) = true)).card

lemma read_fill (b : Bool) (x : Finset (Fin D.n)) :
    D.read (fill b x) = D.decodeAt b x.card := by simp [read,fill]

lemma read_err (a : Flag) (b : Bool) (r) (h : within D.base D.W r) :
    D.reaction (fun y => err (D.read y) a.mark) b r = err (D.decodeAt b r) a.mark := by
  unfold reaction
  rw [← (drawAt (univ : Finset (Fin D.n)) r).const (err _ _)]
  apply same (by simpa using D.enough h)
  intro x _ e
  simp only [read_fill,e]

lemma pair_err (a : Flag) (ha : a.lev ≤ S) (hu : unit a.mark)
    (b : Bool) (i) (hi : i ∈ range D.l) :
    D.pair (skew S a b) (D.reaction (fun y => err (D.read y) a.mark) b) i = D.w*tol := by
  have hl : D.decodeAt b (D.left i) = sign b := by
    unfold decodeAt left; rw [if_pos (by omega)]
  have hr : D.decodeAt b (D.right i) = -sign b := by
    unfold decodeAt right; rw [if_neg (by omega)]
  rw [pair, D.read_err a b _ (D.hl i hi), D.read_err a b _ (D.hr i hi),hl,hr]
  rcases hu with h|h <;> rcases sign_unit b with k|k <;>
    norm_num [skew,symb,ha,h,k,err]

lemma key_err (a : Flag) (ha : a.lev ≤ S) (hu : unit a.mark) (b : Bool) :
    (D.measure (skew S a b)).E (D.reaction (fun y => err (D.read y) a.mark) b) ≤ tol := by
  let v := skew S a b
  let F := D.reaction (fun y => err (D.read y) a.mark) b
  have he : ∑ i ∈ range D.l, D.pair v F i = D.l * (D.w * tol) := by
    rw [sum_congr rfl (fun i hi => D.pair_err a ha hu b i hi)]
    simp
  have h (r) : F r ≤ 1 := Law.le _ (fun _ => err_le _ _)
  change (D.measure v).E F ≤ _
  rw [EqM,calcE,he]
  have ⟨h₁,h₂,_⟩ := D.semipos v
  have ht := D.total
  have hb := mul_le_of_le_one_right h₁ (h D.base)
  have hu' := mul_le_of_le_one_right h₂ (h D.top)
  unfold θ tol at *
  linarith only [ht,hb,hu']

def gate : Gate (Option (Fin D.n)) S where
  C := D.channel
  key := none
  read := D.read
  hide := D.hide
  acc := by
    intro a ha hu
    exact fair.le (D.key_err a ha hu)

end Grid
end Encoder

theorem local_result : LocalResult := by
  intro S
  obtain ⟨D⟩ := Encoder.grid S
  exact ⟨D.n,⟨D.gate⟩⟩

end
end Mossel

open Mossel Mossel.Law Finset Real

theorem OMA.disproof : ¬ (type_of% @OMA.S_pemantle_peres_lipschitz_concentration_negative_association.main) := by
  have hK := Mossel.local_result
  rintro ⟨c₀,c,hc₀,hc,h⟩
  obtain ⟨k,ho,hk⟩ := exists_k
  let U := Fin k
  let m := 10000 * (Fintype.card U:ℝ)
  have hm : 0 ≤ m := by unfold m; positivity
  obtain ⟨B,hB,he⟩ := Box.exists_box U (tol / (m+1)) (by unfold tol; positivity)
  have small : Net.small B U := by
    have hh : 0 ≤ (Fintype.card (U × U):ℝ) * (2*B.p) := by have := B.pp; positivity
    unfold Net.small
    change m * _ ≤ _
    linarith [(le_div_iff₀ (by positivity : 0 < m+1)).mp he]
  obtain ⟨v,⟨G⟩⟩ := hK (height B U)
  let V := Option (Fin v)
  let b := Fintype.card V
  obtain ⟨q,hq,ht⟩ := choose_q b Fintype.card_pos c₀ c hc₀ hc
  let I := Fin (10000*q)
  let J := Fin (9000*q)
  have hn : Fintype.card I = 10000*q := Fintype.card_fin _
  have hj : Fintype.card J = 9000*q := Fintype.card_fin _
  have hu : Fintype.card U = k := Fintype.card_fin _
  have : Nonempty I := Fintype.card_pos_iff.mp (by rw [hn]; omega)
  obtain ⟨d,hd⟩ := rows_exist hq hn hj (U := U) (hu.symm ▸ ho) (by rw [hu]; exact hk)
  obtain ⟨A⟩ := patch hj d hd
  obtain ⟨β,hβ,hf⟩ := far hq hn hj d
  let N : Net U I J q := ⟨d, A, β, hβ, hf⟩
  let e : Fin (10000*q*b) ≃ I × V := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_prod,hn])
  have lb := N.tail_bound B G hq hn small
  have ub := h _ _ (N.total B G |>.map (flatten e) |>.weight_ge)
    (weight_one _) (surface _ e (N.total_NA B G hB)) _ (lip B G N e)
    q (by positivity)
  rw [upper_eq] at ub
  exact ht.not_ge (lb.trans ub)
