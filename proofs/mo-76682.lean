import OMAStatements.S_mo_76682

/-!
A counterexample using a Boolean algebra with an additive invariant.
The initial monoid has a budget for every finite packing but no infinite packing.

We construct a conical refinement monoid containing a and b with n•a
below b for every n in the algebraic preorder. No remainder after taking
one copy of a from b has this same property. We obtain refinement by
successive unitary extensions, a technique motivated by Wehrung's work
on unitary embeddings of commutative monoids. The construction below
uses the cost of balanced 2-by-2 matrices.

The countable measured algebra realizes all additive splittings and
has enough automorphisms to exchange disjoint pieces of equal value.
We then decorate a family of copies of this algebra by atoms with
cardinal markers. The rigidity lemma ensures that even an arbitrary
principal-ideal isomorphism from a constant piece forces its value to
fit inside the eventual value on the other side. This is the key to
ruling out an infinite packing.
-/

namespace Packing
noncomputable section

variable {M : Type} [AddCommMonoid M]

def Positive (M : Type) [AddCommMonoid M] := ∀ x y : M, x + y = 0 → x = 0

def Fits (a b : M) := ∃ t, a + t = b

def Bad (a b : M) : Prop :=
  (∀ n : ℕ, Fits (n • a) b) ∧
  ∀ z : M, a + z = b → ¬ ∀ n : ℕ, Fits (n • a) z

def Refines (a b c d : M) : Prop :=
  ∃ p q r s : M, p + q = a ∧ r + s = b ∧ p + r = c ∧ q + s = d

def Refining (M : Type) [AddCommMonoid M] :=
  ∀ a b c d : M, a + b = c + d → Refines a b c d

inductive Seed where
  | dot (n : ℕ)
  | rem (t k : ℕ)
  | big

namespace Seed

def shift (t k n : ℕ) : Seed :=
  if n = 0 ∨ k+n < t then rem t (k+n) else rem 0 (k+n-t)

def plus : Seed → Seed → Seed
  | dot m, dot n => dot (m+n)
  | dot n, rem t k | rem t k, dot n => shift t k n
  | _, _ => big

lemma shift_add (t k m n : ℕ) :
    plus (shift t k m) (dot n) = shift t k (m+n) := by
  unfold shift
  split <;> simp only [plus, shift] <;> split_ifs <;> first | omega | (congr 1; omega)

lemma comm (a b : Seed) : plus a b = plus b a := by
  cases a <;> cases b <;> simp [plus, Nat.add_comm]

lemma assoc (a b c : Seed) : plus (plus a b) c = plus a (plus b c) := by
  cases a <;> cases b <;> cases c <;> try rfl
  case dot.dot.dot m n k => exact congrArg dot (Nat.add_assoc m n k)
  case dot.dot.rem m n t k =>
    change shift t k (m+n) = plus (dot m) (shift t k n)
    rw [comm, shift_add, Nat.add_comm]
  case dot.rem.dot m t k n =>
    change plus (shift t k m) (dot n) = plus (dot m) (shift t k n)
    rw [shift_add, comm, shift_add, Nat.add_comm]
  case rem.dot.dot t k m n => exact shift_add t k m n
  all_goals simp only [plus, shift]; split_ifs <;> rfl

instance : Zero Seed := ⟨dot 0⟩
instance : Add Seed := ⟨plus⟩
instance : Countable Seed := by
  apply Function.Surjective.countable (f := fun x : Option (ℕ ⊕ ℕ × ℕ) =>
    match x with
    | none => big
    | some (.inl n) => dot n
    | some (.inr p) => rem p.1 p.2)
  intro x; cases x with
  | dot n => exact ⟨some (.inl n), rfl⟩
  | rem t k => exact ⟨some (.inr (t,k)), rfl⟩
  | big => exact ⟨none, rfl⟩


instance : AddCommMonoid Seed where
  zero := dot 0
  add := plus
  add_assoc := assoc
  add_comm := comm
  zero_add := by intro a; change plus (dot 0) a = a; cases a <;> simp [plus, shift]
  add_zero := by intro a; change plus a (dot 0) = a; cases a <;> simp [plus, shift]
  nsmul := nsmulRec

lemma pos : Positive Seed := by
  intro x y
  change plus x y = dot 0 → x = dot 0
  cases x <;> cases y <;> simp [plus, shift] <;> grind

lemma dots (n : ℕ) : n • dot 1 = dot n := by
  induction n with
  | zero => rw [zero_smul]; rfl
  | succ n ih => rw [succ_nsmul, ih]; rfl

lemma bad : Bad (dot 1) (rem 0 0) := by
  constructor
  · intro n
    refine ⟨rem n 0, ?_⟩
    rw [dots]
    change shift n 0 n = _
    simp [shift]

  · intro z he hf
    change plus (dot 1) z = rem 0 0 at he
    cases z with
    | rem t k =>
      obtain ⟨y, hy⟩ := hf (k+1)
      rw [dots] at hy
      change plus (dot (k+1)) y = rem t k at hy
      cases y <;> simp [plus, shift] at he hy; split_ifs at he hy <;>
        simp only [rem.injEq] at * <;> omega
    | _ => contradiction

end Seed
end
end Packing

namespace Packing
noncomputable section
variable {M : Type} [AddCommMonoid M]

/-! Add a two-by-two refinement for every nondegenerate equation.
The sum of the diagonal entries minus the other two is a grading.
In degree zero the cost of a table is uniquely specified by the equation. -/

structure Eqn (M : Type) [AddCommMonoid M] where
  a : M
  b : M
  c : M
  d : M
  eqn : a + b = c + d
  ha : a ≠ 0
  hb : b ≠ 0
  hc : c ≠ 0
  hd : d ≠ 0

instance [Countable M] : Countable (Eqn M) :=
  Function.Injective.countable (f := fun i : Eqn M => (i.a,i.b,i.c,i.d)) (by
    rintro ⟨a,b,c,d,_,_,_,_,_⟩ ⟨e,f,g,h,_,_,_,_,_⟩
    simp)

abbrev Table := ℕ × ℕ × ℕ × ℕ
def rect (a b c d : ℕ) : Table := (a+c,a+d,b+c,b+d)
def Bal (x : Table) := x.1 + x.2.2.2 = x.2.1 + x.2.2.1

lemma rect_add (a b c d e f g h : ℕ) :
    rect a b c d + rect e f g h = rect (a+e) (b+f) (c+g) (d+h) := by
  simp [rect, Prod.mk_add_mk]; omega

lemma rect_exists {x : Table} (hx : Bal x) : ∃ a b c d, x = rect a b c d := by
  rcases x with ⟨p,q,r,s⟩
  simp [Bal] at hx
  refine ⟨min p q, min r s, p - q, q - p, ?_⟩
  simp [rect]; omega

def cost (i : Eqn M) (x : Table) :=
  min x.1 x.2.1 • i.a + min x.2.2.1 x.2.2.2 • i.b +
    (x.1-x.2.1) • i.c + (x.2.1-x.1) • i.d

lemma cost_rect (i : Eqn M) (a b c d : ℕ) :
    cost i (rect a b c d) = a • i.a + b • i.b + c • i.c + d • i.d := by
  let k := min c d
  change min (a+c) (a+d) • i.a + min (b+c) (b+d) • i.b +
    (a+c-(a+d)) • i.c + (a+d-(a+c)) • i.d = _
  rw [show min (a+c) (a+d) = a+k by unfold k; omega,
      show min (b+c) (b+d) = b+k by unfold k; omega,
      add_smul, add_smul]
  have e : k • i.a + k • i.b = k • i.c + k • i.d := by
    rw [← smul_add, i.eqn, smul_add]
  calc
    _ = (a • i.a + b • i.b) + (k • i.a + k • i.b) +
        (a+c-(a+d)) • i.c + (a+d-(a+c)) • i.d := by rw [add_add_add_comm (a • i.a)]
    _ = a • i.a + b • i.b + (k+(a+c-(a+d))) • i.c + (k+(a+d-(a+c))) • i.d := by
        rw [e, add_smul, add_smul]; ac_rfl
    _ = _ := by
        rw [show k+(a+c-(a+d)) = c by unfold k; omega,
            show k+(a+d-(a+c)) = d by unfold k; omega]

lemma cost_add (i : Eqn M) (x y : Table) (hx : Bal x) (hy : Bal y) :
    cost i (x+y) = cost i x + cost i y := by
  obtain ⟨a,b,c,d,rfl⟩ := rect_exists hx
  obtain ⟨e,f,g,h,rfl⟩ := rect_exists hy
  simp only [rect_add, cost_rect, add_smul]
  ac_rfl

lemma cost_zero (i : Eqn M) : cost i 0 = 0 := by simp [cost]

lemma pos_smul (hp : Positive M) {x : M} (hx : x ≠ 0) {n : ℕ} (he : n • x = 0) :
    n = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [succ_nsmul, add_comm] at he; exact (hx (hp _ _ he)).elim

lemma cost_pos (hp : Positive M) (i : Eqn M) (x : Table) (hx : Bal x)
    (he : cost i x = 0) : x = 0 := by
  obtain ⟨a,b,c,d,rfl⟩ := rect_exists hx
  rw [cost_rect] at he
  have hr : ∀ x y : M, x+y=0 → y=0 := fun x y h => hp _ _ ((add_comm y x).trans h)
  have hd := pos_smul hp i.hd (hr _ _ he)
  have hc := pos_smul hp i.hc (hr _ _ (hp _ _ he))
  have hb := pos_smul hp i.hb (hr _ _ (hp _ _ (hp _ _ he)))
  have ha := pos_smul hp i.ha (hp _ _ (hp _ _ (hp _ _ he)))
  subst a b c d
  rfl

abbrev Supply (M : Type) [AddCommMonoid M] := Eqn M →₀ Table
def Balanced (x : Supply M) := ∀ i, Bal (x i)
def price (x : Supply M) := x.sum cost

lemma price_zero : price (0 : Supply M) = 0 := by simp [price]

lemma price_add {x y : Supply M} (hx : Balanced x) (hy : Balanced y) :
    price (x+y) = price x + price y := by
  classical
  let t := x.support ∪ y.support
  have hs : (x+y).support ⊆ t := Finsupp.support_add
  unfold price
  rw [Finsupp.sum_of_support_subset _ hs _ (fun i _ => cost_zero i),
    Finsupp.sum_of_support_subset x (show x.support ⊆ t from Finset.subset_union_left) _
      (fun i _ => cost_zero i),
    Finsupp.sum_of_support_subset y (show y.support ⊆ t from Finset.subset_union_right) _
      (fun i _ => cost_zero i), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => cost_add _ _ _ (hx i) (hy i)

lemma price_pos (hp : Positive M) (x : Supply M) (hx : Balanced x) (he : price x = 0) :
    x = 0 := by
  classical
  ext i : 1
  by_contra hn
  have hi := Finsupp.mem_support_iff.mpr hn
  unfold price Finsupp.sum at he
  rw [← Finset.add_sum_erase _ _ hi] at he
  exact hn (cost_pos hp i _ (hx i) (hp _ _ he))

end
end Packing

namespace Packing
noncomputable section
variable {M : Type} [AddCommMonoid M]

abbrev Raw (M : Type) [AddCommMonoid M] := M × Supply M

open Classical in
def observe (p : Raw M) : Option M :=
  if Balanced p.2 then some (p.1 + price p.2) else none

def same (M : Type) [AddCommMonoid M] : AddCon (Raw M) where
  r p q := ∀ z, observe (p+z) = observe (q+z)
  iseqv := ⟨fun _ _ => rfl, fun h z => (h z).symm, fun h h' z => (h z).trans (h' z)⟩
  add' := by
    intro p q r s h k z
    rw [add_assoc, h, add_comm q, add_assoc, k]; congr 1; ac_rfl

abbrev Grow (M : Type) [AddCommMonoid M] := (same M).Quotient

def emb (M : Type) [AddCommMonoid M] : M →+ Grow M :=
  (same M).mk'.comp (AddMonoidHom.inl M (Supply M))

lemma emb_eq (x : M) : emb M x = (same M).mk' (x,0) := rfl

lemma balanced_zero : Balanced (0 : Supply M) := fun _ => by simp [Bal]

lemma push_balanced {p : Raw M} (hp : Balanced p.2) :
    (same M).mk' p = emb M (p.1 + price p.2) := by
  apply (same M).eq.mpr
  intro z
  change observe (p+z) = observe ((p.1 + price p.2, (0 : Supply M))+z)
  have h : Balanced (p.2 + z.2) ↔ Balanced z.2 := by
    unfold Balanced
    apply forall_congr'
    intro i
    have hi := hp i
    simp [Bal] at hi ⊢
    omega
  by_cases hz : Balanced z.2
  · simp only [observe, Prod.fst_add, Prod.snd_add, zero_add, if_pos (h.mpr hz),
      price_add hp hz]
    rw [add_add_add_comm]; simp [hz,add_assoc]
  · simp [observe, h, hz]

lemma read_emb (x : M) : observe (x, (0 : Supply M)) = some x := by
  simp [observe, balanced_zero, price_zero]

lemma observed {p : Raw M} {x : M} (h : (same M).mk' p = emb M x) :
    Balanced p.2 ∧ p.1 + price p.2 = x := by
  have he : ∀ z, observe (p+z) = observe ((x, (0 : Supply M))+z) :=
    (same M).eq.mp h
  have e := he 0
  rw [add_zero, add_zero, read_emb, observe] at e
  split at e <;> simp_all

def Unitary {N : Type} [AddCommMonoid N] (f : M →+ N) : Prop :=
  Function.Injective f ∧ ∀ x y : M, ∀ z : N, f x + z = f y → ∃ t, f t = z

lemma un_emb (M : Type) [AddCommMonoid M] : Unitary (M := M) (N := Grow M) (emb M) := by
  constructor
  · intro x y h
    simpa only [price_zero, add_zero] using (observed ((emb_eq x).symm.trans h)).2
  · intro x y z he
    obtain ⟨p,rfl⟩ := (same M).mk'_surjective z
    rw [emb_eq x, ← map_add] at he
    have hp : Balanced p.2 := by simpa using (observed he).1
    exact ⟨_, (push_balanced hp).symm⟩

lemma grow_pos (hp : Positive M) : Positive (Grow M) := by
  intro x y h
  obtain ⟨p,rfl⟩ := (same M).mk'_surjective x
  obtain ⟨q,rfl⟩ := (same M).mk'_surjective y
  rw [← map_add, ← map_zero (emb M)] at h
  obtain ⟨hb,he⟩ := observed h
  have h0 : (p+q).1 = 0 := hp _ _ he
  have hr : price (p+q).2 = 0 := hp _ _ ((add_comm _ _).trans he)
  have h1 := price_pos hp _ hb hr
  have hx : p.2 = 0 := by
    ext i : 1
    have hi := DFunLike.congr_fun h1 i
    simp [Prod.ext_iff] at hi ⊢
    exact hi.1
  have ep : p = 0 := Prod.ext (hp p.1 q.1 h0) hx
  exact ep ▸ map_zero _

instance [Countable M] : Countable (Grow M) := by
  exact Function.Surjective.countable (same M).mk'_surjective

def token (i : Eqn M) (u : Table) : Grow M :=
  (same M).mk' (0, Finsupp.single i u)

lemma pair (i : Eqn M) (u v : Table) (h : Bal (u+v)) :
    token i u + token i v = emb M (cost i (u+v)) := by
  classical
  have hb : Balanced (Finsupp.single i (u+v)) := by
    intro j
    by_cases hi : i = j
    · subst j; simpa using h
    · simp [hi, Bal]
  unfold token
  rw [← map_add, Prod.mk_add_mk, zero_add, ← Finsupp.single_add]
  exact (push_balanced (p := (0,Finsupp.single i (u+v))) hb).trans (by
    simp only [price, Finsupp.sum_single_index (cost_zero i), zero_add])

lemma refine_map {N : Type} [AddCommMonoid N] (f : M →+ N)
    (hf : ∀ i : Eqn M, Refines (f i.a) (f i.b) (f i.c) (f i.d))
     (a b c d : M) (h : a+b = c+d) :
    Refines (f a) (f b) (f c) (f d) := by
  by_cases ha : a = 0
  · subst a; rw [zero_add] at h; subst b
    exact ⟨0,0,f c,f d,by simp, by simp, by simp, by simp⟩
  by_cases hb : b = 0
  · subst b; rw [add_zero] at h; subst a
    exact ⟨f c,f d,0,0,by simp, by simp, by simp, by simp⟩
  by_cases hc : c = 0
  · subst c; rw [zero_add] at h; subst d
    exact ⟨0,f a,0,f b,by simp, by simp, by simp, by simp⟩
  by_cases hd : d = 0
  · subst d; rw [add_zero] at h; subst c
    exact ⟨f a,0,f b,0,by simp, by simp, by simp, by simp⟩
  exact hf ⟨a,b,c,d,h,ha,hb,hc,hd⟩

lemma refine_emb (a b c d : M) (h : a+b = c+d) :
    Refines (emb M a) (emb M b) (emb M c) (emb M d) := by
  refine refine_map (N := Grow M) (emb M) ?_ _ _ _ _ h
  intro i
  refine ⟨token i (1,0,0,0),token i (0,1,0,0),token i (0,0,1,0),token i (0,0,0,1),
    ?_,?_,?_,?_⟩ <;> rw [pair _ _ _ (by rfl)] <;> simp [cost]

end
end Packing

namespace Packing
noncomputable section

lemma un_trans {M N P : Type} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    {f : M →+ N} {g : N →+ P} (hf : Unitary f) (hg : Unitary g) :
    Unitary (g.comp f) := by
  refine ⟨hg.1.comp hf.1, ?_⟩
  intro x y z he
  obtain ⟨t,rfl⟩ := hg.2 _ _ z he
  obtain ⟨w,rfl⟩ := hf.2 x y t (hg.1 (by rw [map_add]; exact he))
  exact ⟨w,rfl⟩

lemma map_bad {M N : Type} [AddCommMonoid M] [AddCommMonoid N]
    {f : M →+ N} (hf : Unitary f) {a b : M} (hb : Bad a b) : Bad (f a) (f b) := by
  constructor
  · intro n
    obtain ⟨v,hv⟩ := hb.1 n
    exact ⟨f v, by rw [← map_nsmul, ← map_add, hv]⟩
  · intro z hz he
    obtain ⟨t,rfl⟩ := hf.2 _ _ _ hz
    apply hb.2 t (hf.1 (by rw [map_add]; exact hz))
    intro n
    obtain ⟨u,hu⟩ := he n
    rw [← map_nsmul] at hu
    obtain ⟨w,rfl⟩ := hf.2 _ _ _ hu
    exact ⟨w,hf.1 (by rw [map_add]; exact hu)⟩

section
variable (G : ℕ → Type) [∀ i, AddCommMonoid (G i)]
  (step : ∀ i, G i →+ G (i+1))

def up (i j : ℕ) (h : i ≤ j) : G i →+ G j :=
  Nat.leRec (motive := fun k _ => G i →+ G k) (AddMonoidHom.id _) (fun k _ f =>
    (step k).comp f) h

lemma up_id (i : ℕ) : up G step i i le_rfl = AddMonoidHom.id _ := Nat.leRec_self _ _

lemma up_succ {i j : ℕ} (h : i ≤ j) :
    up G step i (j+1) (Nat.le_succ_of_le h) = (step j).comp (up G step i j h) :=
  Nat.leRec_succ _ _ h

instance ds : DirectedSystem G (fun i j h => ⇑(up G step i j h)) where
  map_self := by intro i x; rw [up_id]; rfl
  map_map := by
    intro k j i hij hjk x
    induction k, hjk using Nat.le_induction with
    | base => rw [up_id]; rfl
    | succ k hk ih =>
      rw [up_succ _ _ hk, up_succ _ _ (le_trans hij hk)]
      simp only [AddMonoidHom.comp_apply, ih]

abbrev Lim := DirectLimit G (up G step)

def inc (i : ℕ) : G i →+ Lim G step where
  toFun x := ⟦⟨i,x⟩⟧
  map_zero' := (DirectLimit.zero_def _).symm
  map_add' x y := (DirectLimit.add_def i x y).symm

lemma inc_up (i j : ℕ) (h : i ≤ j) (x : G i) :
    inc G step j (up G step i j h x) = inc G step i x :=
  DirectLimit.mk_apply (f := up G step) i j x h

lemma inc_step (i : ℕ) (x : G i) :
    inc G step (i+1) (step i x) = inc G step i x := by
  have h := inc_up G step i (i+1) (Nat.le_succ i) x
  rw [up_succ _ _ le_rfl, up_id] at h
  exact h

lemma lim_repr (z : Lim G step) : ∃ i x, z = inc G step i x :=
  DirectLimit.exists_eq_mk _ z

lemma later (z : Lim G step) (i : ℕ) :
    ∃ j ≥ i, ∃ x, z = inc G step j x := by
  obtain ⟨k,x,rfl⟩ := lim_repr G step z
  exact ⟨max i k, le_max_left _ _, _, (inc_up G step k _ (le_max_right i k) x).symm⟩

variable (hs : ∀ i, Unitary (step i))
include hs

lemma un_up (i j : ℕ) (h : i ≤ j) : Unitary (up G step i j h) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [up_id]
    exact ⟨fun _ _ h => h, fun _ _ z _ => ⟨z,rfl⟩⟩
  | succ k h ih =>
    rw [up_succ _ _ h]
    exact un_trans ih (hs _)

lemma inc_inj (i : ℕ) : Function.Injective (inc G step i) :=
  DirectLimit.mk_injective (up G step) (fun i j h => (un_up G step hs i j h).1) i

lemma un_inc (i : ℕ) : Unitary (inc G step i) := by
  refine ⟨inc_inj G step hs i, ?_⟩
  intro x y z he
  obtain ⟨j,hj,u,rfl⟩ := later G step z i
  rw [← inc_up G step i j hj x, ← inc_up G step i j hj y, ← map_add] at he
  obtain ⟨t,rfl⟩ := (un_up G step hs i j hj).2 x y u (inc_inj G step hs j he)
  exact ⟨t,(inc_up G step i j hj t).symm⟩

lemma lim_pos (hp : ∀ i, Positive (G i)) : Positive (Lim G step) := by
  intro x y h
  obtain ⟨i,a,rfl⟩ := lim_repr G step x
  obtain ⟨j,hj,b,rfl⟩ := later G step y i
  rw [← inc_up G step i j hj, ← map_add, ← map_zero (inc G step j)] at h
  rw [← inc_up G step i j hj, hp j _ _ (inc_inj G step hs j h), map_zero]

lemma lim_refine (hr : ∀ i a b c d, a+b=c+d →
    Refines (step i a) (step i b) (step i c) (step i d)) : Refining (Lim G step) := by
  intro x y z w h
  obtain ⟨i,a,b,c,hx,hy,hz⟩ : ∃ i a b c, x = inc G step i a ∧ y = inc G step i b ∧
      z = inc G step i c := DirectLimit.exists_eq_mk₃ _ x y z
  obtain ⟨j,hj,d,rfl⟩ := later G step w i
  rw [hx,hy,hz,← inc_up G step i j hj a, ← inc_up G step i j hj b,
      ← inc_up G step i j hj c, ← map_add (inc G step j), ← map_add (inc G step j)] at h
  obtain ⟨p,q,r,s,hp,hq,hr',hs'⟩ := hr j _ _ _ _ (inc_inj G step hs j h)
  refine ⟨inc G step _ p,inc G step _ q,inc G step _ r,inc G step _ s,?_⟩
  simp only [← map_add, hp,hq,hr',hs',inc_step,inc_up,hx,hy,hz,and_self]

omit hs in
lemma lim_count [∀ i, Countable (G i)] : Countable (Lim G step) := by
  apply Function.Surjective.countable (f := fun t : Σ i, G i => inc G step t.1 t.2)
  intro z
  obtain ⟨i,x,rfl⟩ := lim_repr G step z
  exact ⟨⟨i,x⟩,rfl⟩

end

structure Stage where
  T : Type
  add : AddCommMonoid T
  cnt : Countable T
  pos : @Positive T add

def Stage.more (s : Stage) : Stage :=
  letI := s.add
  letI := s.cnt
  ⟨Grow s.T, inferInstance, inferInstance, grow_pos s.pos⟩

def stage (n : ℕ) := Stage.more^[n] ⟨Seed, inferInstance, inferInstance, Seed.pos⟩

def car (n : ℕ) : Type := (stage n).T
instance (n : ℕ) : AddCommMonoid (car n) := (stage n).add
instance (n : ℕ) : Countable (car n) := (stage n).cnt

lemma next_stage (n : ℕ) : stage (n+1) = (stage n).more := Function.iterate_succ_apply' _ _ _

def Move (s t : Stage) : Prop :=
  letI := s.add
  letI := t.add
  ∃ f : s.T →+ t.T, Unitary f ∧ ∀ a b c d, a+b=c+d →
    Refines (f a) (f b) (f c) (f d)

lemma move_more (s : Stage) : Move s s.more := by
  let _ := s.add
  exact ⟨emb s.T, un_emb s.T, refine_emb⟩

lemma step_exists (n : ℕ) :
    ∃ f : car n →+ car (n+1), Unitary f ∧ ∀ a b c d, a+b=c+d →
      Refines (f a) (f b) (f c) (f d) := by
  change Move (stage n) (stage (n+1))
  rw [next_stage]
  exact move_more _

theorem monoid_exists : ∃ (M : Type) (_ : AddCommMonoid M), Countable M ∧
    Positive M ∧ Refining M ∧ ∃ a b : M, Bad a b := by
  choose f hu hr using step_exists
  have hb : ∃ a b : car 0, Bad a b := ⟨Seed.dot 1,Seed.rem 0 0,Seed.bad⟩
  obtain ⟨a,b,hab⟩ := hb
  exact ⟨Lim car f, inferInstance, lim_count car f,
    lim_pos car f hu (fun i => (stage i).pos), lim_refine car f hu hr,
    _,_,map_bad (un_inc car f hu 0) hab⟩

end
end Packing

namespace Packing
noncomputable section

variable {M : Type} [AddCommMonoid M]

/-- A schedule on which every request is made arbitrarily late. -/
lemma schedule {P Q : Type} [Countable Q] [Nonempty Q] (R : P → P → Prop)
    (W : Q → P → P → Prop) (p : P) (extend : ∀ x q, ∃ y, R x y ∧ W q x y) :
    ∃ f : ℕ → P, f 0 = p ∧ (∀ n, R (f n) (f (n+1))) ∧
      ∀ q k, ∃ n ≥ k, W q (f n) (f (n+1)) := by
  choose g hg using extend
  obtain ⟨q,hq⟩ := exists_surjective_nat Q
  let f : ℕ → P := Nat.rec p (fun n x => g x (q n.unpair.1))
  refine ⟨f,rfl,fun n => (hg _ _).1,?_⟩
  intro a k
  obtain ⟨m,rfl⟩ := hq a
  refine ⟨Nat.pair m k, Nat.right_le_pair _ _,?_⟩
  rw [show q m = q (Nat.pair m k).unpair.1 by simp]
  exact (hg _ _).2

/-- Finite measured algebras, built as disjoint unions of one-cell algebras. -/
abbrev Region := Set ℕ
abbrev Book (M : Type) := Set (Region × M)

def glue (r t : Book M) : Book M :=
  Set.image2 (fun p q => (p.1 ∪ q.1,p.2+q.2)) r t

lemma glue_in {r t : Book M} {u v : Region} {a b : M}
    (hu : (u,a) ∈ r) (hv : (v,b) ∈ t) : (u ∪ v,a+b) ∈ glue r t :=
  ⟨_,hu,_,hv,rfl⟩

lemma glue_out {r t : Book M} {x : Region} {m : M} (h : (x,m) ∈ glue r t) :
    ∃ u v a b, (u,a) ∈ r ∧ (v,b) ∈ t ∧ x = u ∪ v ∧ m = a+b := by
  rcases h with ⟨⟨u,a⟩,hu,⟨v,b⟩,hv,e⟩
  exact ⟨u,v,a,b,hu,hv,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩

inductive Chart : Region → M → Book M → Prop
  | one (u : Region) (a : M) (hu : u.Infinite) (ha : a ≠ 0) :
    Chart u a {(∅,0),(u,a)}
  | join {u v : Region} {a b : M} {r t : Book M} (d : Disjoint u v)
    (l : Chart u a r) (m : Chart v b t) : Chart (u ∪ v) (a+b) (glue r t)

namespace Chart
variable {u v x y : Region} {a b c d : M} {r t : Book M}

lemma finite (h : Chart u a r) : r.Finite := by
  induction h with
  | one => simp
  | join _ _ _ ih jh => exact Set.Finite.image2 _ ih jh

lemma ends (h : Chart u a r) : (∅,0) ∈ r ∧ (u,a) ∈ r := by
  induction h with
  | one => simp
  | join _ _ _ ih jh => exact ⟨by simpa using glue_in ih.1 jh.1,glue_in ih.2 jh.2⟩

lemma sub (h : Chart u a r) (e : (x,c) ∈ r) : x ⊆ u := by
  induction h generalizing x c with
  | one => simp at e; rcases e with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
  | join _ _ _ ih jh =>
    obtain ⟨_,_,_,_,hl,hr,rfl,_⟩ := glue_out e
    exact Set.union_subset_union (ih hl) (jh hr)

lemma unique (h : Chart u a r) (hx : (x,c) ∈ r) (hy : (x,d) ∈ r) : c=d := by
  induction h generalizing x c d with
  | one u a hu =>
    have he := hu.nonempty.ne_empty
    simp at hx hy
    grind
  | @join u v a b r t hd l m ih jh =>
    obtain ⟨s,z,_,_,hl,hr,rfl,rfl⟩ := glue_out hx
    obtain ⟨s',z',_,_,hl',hr',e,rfl⟩ := glue_out hy
    have h₁ := l.sub hl
    have h₂ := m.sub hr
    have h₃ := l.sub hl'
    have h₄ := m.sub hr'
    rw [Set.disjoint_left] at hd
    rw [Set.ext_iff] at e
    have es : s=s' := by clear ih jh; ext i; specialize e i; grind
    have ez : z=z' := by clear ih jh; ext i; specialize e i; grind
    subst s' z'
    rw [ih hl hl', jh hr hr']

lemma faithful (hp : Positive M) (h : Chart u a r) (e : (x,(0 : M)) ∈ r) : x=∅ := by
  induction h generalizing x with
  | one u a _ ha => simp at e; grind
  | join _ _ _ ih jh =>
    obtain ⟨s,z,c,d,hl,hr,rfl,he⟩ := glue_out e
    have hc := hp _ _ he.symm
    subst c
    rw [zero_add] at he
    subst d
    simp [ih hl, jh hr]

lemma add (h : Chart u a r) (hx : (x,c) ∈ r) (hy : (y,d) ∈ r)
    (hd : Disjoint x y) : (x ∪ y, c+d) ∈ r := by
  induction h generalizing x c y d with
  | one u a hu =>
    have he := hu.nonempty.ne_empty
    simp at hx hy
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp_all
  | join _ _ _ ih jh =>
    obtain ⟨s,z,_,_,hl,hr,rfl,rfl⟩ := glue_out hx
    obtain ⟨s',z',_,_,hl',hr',rfl,rfl⟩ := glue_out hy
    rw [Set.union_union_union_comm, add_add_add_comm]
    exact glue_in (ih hl hl' (hd.mono Set.subset_union_left Set.subset_union_left))
      (jh hr hr' (hd.mono Set.subset_union_right Set.subset_union_right))

lemma diff (h : Chart u a r) (hx : (x,c) ∈ r) (hy : (y,d) ∈ r) :
    ∃ e, (x \ y,e) ∈ r := by
  induction h generalizing x c y d with
  | one u a hu =>
    simp at hx hy
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
  | join hd l m ih jh =>
    obtain ⟨s,z,_,_,hl,hr,rfl,rfl⟩ := glue_out hx
    obtain ⟨s',z',_,_,hl',hr',rfl,rfl⟩ := glue_out hy
    obtain ⟨i,hi⟩ := ih hl hl'
    obtain ⟨j,hj⟩ := jh hr hr'
    have h₁ := l.sub hl
    have h₂ := m.sub hr
    have h₃ := l.sub hl'
    have h₄ := m.sub hr'
    rw [Set.disjoint_left] at hd
    rw [show (s ∪ z) \ (s' ∪ z') = (s \ s') ∪ (z \ z') by clear ih jh; grind]
    exact ⟨_,glue_in hi hj⟩

end Chart
end
end Packing

namespace Packing
noncomputable section
variable {M : Type} [AddCommMonoid M]

def SplitAt (r : Book M) (x : Region) (p q : M) :=
  ∃ y z : Region, Disjoint y z ∧ y ∪ z = x ∧ (y,p) ∈ r ∧ (z,q) ∈ r

omit [AddCommMonoid M] in
lemma split_mono {r t : Book M} {x : Region} {p q : M} (hr : r ⊆ t)
    (h : SplitAt r x p q) : SplitAt t x p q := by
  obtain ⟨y,z,hd,he,hy,hz⟩ := h
  exact ⟨y,z,hd,he,hr hy,hr hz⟩

lemma infinite_split {u : Region} (hu : u.Infinite) :
    ∃ v : Region, v ⊆ u ∧ v.Infinite ∧ (u \ v).Infinite := by
  let f : ℕ → ℕ := fun n => (hu.natEmbedding u n).val
  have hf : Function.Injective f := Subtype.val_injective.comp (hu.natEmbedding u).injective
  refine ⟨Set.range (fun n : ℕ => f (2*n)),?_, Set.infinite_range_of_injective ?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact (hu.natEmbedding u _).property
  · intro x y h; have := hf h; omega
  · apply (Set.infinite_range_of_injective (f := fun n : ℕ => f (2*n+1)) ?_).mono
    · rintro _ ⟨n,rfl⟩
      refine ⟨(hu.natEmbedding u _).property, ?_⟩
      rintro ⟨m,he⟩
      have := hf he
      omega
    · intro x y h; have := hf h; omega

lemma Chart.extend (hp : Positive M) (hm : Refining M) {u x : Region}
    {a p q : M} {r : Book M} (h : Chart u a r) (hx : (x,p+q) ∈ r) :
    ∃ t, Chart u a t ∧ r ⊆ t ∧ SplitAt t x p q := by
  induction h generalizing x p q with
  | one u a hu ha =>
    by_cases h0 : p=0
    · subst p
      rw [zero_add] at hx
      exact ⟨_,.one u a hu ha,Set.Subset.rfl,∅,x,by simp,by simp,by simp,hx⟩
    by_cases h1 : q=0
    · subst q
      rw [add_zero] at hx
      exact ⟨_,.one u a hu ha,Set.Subset.rfl,x,∅,by simp,by simp,hx,by simp⟩
    simp at hx
    rcases hx with ⟨_,he⟩|⟨rfl,rfl⟩
    · exact (h0 (hp _ _ he)).elim
    rename_i w
    obtain ⟨v,hv,hvi,hwi⟩ := infinite_split hu
    have hg := Chart.join Set.disjoint_sdiff_right (Chart.one v p hvi h0)
      (Chart.one _ q hwi h1)
    rw [Set.union_sdiff_cancel hv] at hg
    refine ⟨_,hg,?_,v,_,Set.disjoint_sdiff_right,Set.union_sdiff_cancel hv,?_,?_⟩
    · exact Set.insert_subset hg.ends.1 (Set.singleton_subset_iff.mpr hg.ends.2)
    · simpa using glue_in (Chart.one v p hvi h0).ends.2 (Chart.one _ q hwi h1).ends.1
    · simpa using glue_in (Chart.one v p hvi h0).ends.1 (Chart.one _ q hwi h1).ends.2
  | @join u v a b r t hd l m ih jh =>
    obtain ⟨s,z,c,d,hl,hr,rfl,he⟩ := glue_out hx
    obtain ⟨e,f,g,k,he',hf,hg,hk⟩ := hm _ _ _ _ he.symm
    subst c d p q
    obtain ⟨r',hr',ir,y,w,dy,ey,hy,hw⟩ := ih hl
    obtain ⟨t',ht',it,y',w',dy',ey',hy',hw'⟩ := jh hr
    refine ⟨_,.join hd hr' ht', Set.image2_subset ir it, y ∪ y',w ∪ w',?_,?_,
      glue_in hy hy',glue_in hw hw'⟩
    · rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
      exact ⟨⟨dy,hd.mono (hr'.sub hy) (ht'.sub hw')⟩,
        hd.symm.mono (ht'.sub hy') (hr'.sub hw),dy'⟩
    · rw [Set.union_union_union_comm, ey, ey']

lemma Chart.extend_many (hp : Positive M) (hm : Refining M) {u : Region}
    {a : M} (p q : M) {r : Book M} (h : Chart u a r) :
    ∃ t, Chart u a t ∧ r ⊆ t ∧ ∀ x, (x,p+q) ∈ r → SplitAt t x p q := by
  classical
  suffices ∀ s : Finset Region, ∃ t, Chart u a t ∧ r ⊆ t ∧
      ∀ x ∈ s, (x,p+q) ∈ r → SplitAt t x p q by
    obtain ⟨t,ht,it,hs⟩ := this (h.finite.image Prod.fst).toFinset
    exact ⟨t,ht,it,fun x hx => hs x (by rw [Set.Finite.mem_toFinset]; exact ⟨_,hx,rfl⟩) hx⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,h,Set.Subset.rfl,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨t,ht,it,hs⟩ := ih
    by_cases hx : (x,p+q) ∈ r
    · obtain ⟨w,hw,iw,sw⟩ := ht.extend hp hm (it hx)
      refine ⟨_,hw,it.trans iw,?_⟩
      intro y hy he
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact sw
      · exact split_mono iw (hs y hy he)
    · refine ⟨_,ht,it,?_⟩
      intro y hy he
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact (hx he).elim
      · exact hs y hy he

lemma chart_chain [Countable M] (hp : Positive M) (hm : Refining M) {a : M} (ha : a ≠ 0) :
    ∃ f : ℕ → Book M, (∀ i, Chart Set.univ a (f i)) ∧ Monotone f ∧
      ∀ x p q, (x,p+q) ∈ (⋃ i, f i) → SplitAt (⋃ i, f i) x p q := by
  let P := {r // Chart Set.univ a r}
  let W := fun (pq : M × M) (r t : P) =>
    ∀ x, (x,pq.1+pq.2) ∈ r.val → SplitAt t.val x pq.1 pq.2
  obtain ⟨g,_,hg,hw⟩ := schedule (fun r t : P => r.val ⊆ t.val) W
    ⟨_,.one _ a Set.infinite_univ ha⟩ (by
      intro r pq
      obtain ⟨t,ht,it,st⟩ := r.property.extend_many hp hm pq.1 pq.2
      exact ⟨⟨_,ht⟩,it,st⟩)
  have hmono : Monotone (fun i => (g i).val) := monotone_nat_of_le_succ hg
  refine ⟨_,fun i => (g i).property,hmono,?_⟩
  intro x p q hx
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n,hn,h⟩ := hw (p,q) k
  exact split_mono (Set.subset_iUnion _ (n+1)) (h x (hmono hn hk))

end
end Packing

namespace Packing
noncomputable section
variable {M : Type} [AddCommMonoid M]

structure Weight (A M : Type) [BooleanAlgebra A] [AddCommMonoid M] where
  val : A → M
  empty : val ⊥ = 0
  strict : ∀ x, val x = 0 → x = ⊥
  add : ∀ {x y}, Disjoint x y → val (x ⊔ y) = val x + val y
  split : ∀ x p q, val x = p + q →
    ∃ y z, Disjoint y z ∧ y ⊔ z = x ∧ val y = p ∧ val z = q

omit [AddCommMonoid M] in
lemma book_pair {f : ℕ → Book M} (hf : Monotone f) {x y : Region} {a b : M}
    (hx : (x,a) ∈ ⋃ i, f i) (hy : (y,b) ∈ ⋃ i, f i) :
    ∃ i, (x,a) ∈ f i ∧ (y,b) ∈ f i := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
  exact ⟨max i j, hf (le_max_left _ _) hi, hf (le_max_right _ _) hj⟩

lemma weight_exists [Countable M] (hp : Positive M) (hm : Refining M) {a : M} (ha : a ≠ 0) :
    ∃ (A : BooleanSubalgebra Region) (w : Weight A M), Countable A ∧ w.val ⊤ = a := by
  obtain ⟨f,hf,mono,hsplit⟩ := chart_chain hp hm ha
  let R := ⋃ i, f i
  have he : (∅,0) ∈ R := Set.mem_iUnion.mpr ⟨0,(hf 0).ends.1⟩
  have hu : (Set.univ,a) ∈ R := Set.mem_iUnion.mpr ⟨0,(hf 0).ends.2⟩
  have hdiff {x y : Region} {m n : M} (hx : (x,m) ∈ R) (hy : (y,n) ∈ R) :
      ∃ e, (x \ y,e) ∈ R := by
    obtain ⟨i,hi,hj⟩ := book_pair mono hx hy
    obtain ⟨e,he'⟩ := (hf i).diff hi hj
    exact ⟨e, Set.mem_iUnion.mpr ⟨i,he'⟩⟩
  have hadd {x y : Region} {m n : M} (hx : (x,m) ∈ R) (hy : (y,n) ∈ R)
      (hd : Disjoint x y) : (x ∪ y,m+n) ∈ R := by
    obtain ⟨i,hi,hj⟩ := book_pair mono hx hy
    exact Set.mem_iUnion.mpr ⟨i,(hf i).add hi hj hd⟩
  let A : BooleanSubalgebra Region := {
    carrier := {x | ∃ m, (x,m) ∈ R}
    bot_mem' := ⟨_,he⟩
    compl_mem' := by
      rintro x ⟨m,hx⟩
      change ∃ m, (xᶜ,m) ∈ R
      simpa only [Set.compl_eq_univ_sdiff] using hdiff hu hx
    supClosed' := by
      rintro x ⟨m,hx⟩ y ⟨n,hy⟩
      obtain ⟨e,he'⟩ := hdiff hy hx
      refine ⟨m+e,?_⟩
      change (x ∪ y,m+e) ∈ R
      rw [show x ∪ y = x ∪ y \ x by ext i; simp only [Set.mem_union,Set.mem_sdiff]; tauto]
      exact hadd hx he' Set.disjoint_sdiff_right
    infClosed' := by
      rintro x ⟨m,hx⟩ y ⟨n,hy⟩
      obtain ⟨e,he'⟩ := hdiff hx hy
      change ∃ e, (x ∩ y,e) ∈ R
      rw [show x ∩ y = x \ (x \ y) by ext i; change (i ∈ x ∧ i ∈ y) ↔ (i ∈ x ∧ ¬ (i ∈ x ∧ i ∉ y)); tauto]
      exact hdiff hx he' }
  have hval : ∀ x : A, ∃ m, (x.val,m) ∈ R := fun x => x.property
  choose w hw using hval
  have uniq (x : A) {m : M} (h : (x.val,m) ∈ R) : w x = m := by
    obtain ⟨i,hi,hj⟩ := book_pair mono (hw x) h
    exact (hf i).unique hi hj
  have strict (x : A) (h : w x = 0) : x = ⊥ := by
    have hh := hw x
    rw [h] at hh
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hh
    exact Subtype.ext ((hf i).faithful hp hi)
  have add {x y : A} (hd : Disjoint x y) : w (x ⊔ y) = w x + w y := by
    have h : Disjoint x.val y.val := Set.disjoint_iff_inter_eq_empty.mpr
      (congrArg Subtype.val (disjoint_iff.mp hd))
    exact uniq _ (hadd (hw x) (hw y) h)
  have split (x : A) (p q : M) (h : w x = p+q) :
      ∃ y z : A, Disjoint y z ∧ y ⊔ z = x ∧ w y = p ∧ w z = q := by
    obtain ⟨y,z,hd,hx,hy,hz⟩ := hsplit x.val p q (h ▸ hw x)
    exact ⟨⟨y,_,hy⟩,⟨z,_,hz⟩,disjoint_iff.mpr (Subtype.ext (Set.disjoint_iff_inter_eq_empty.mp hd)),
      Subtype.ext hx,uniq _ hy,uniq _ hz⟩
  refine ⟨A,⟨w,uniq _ he, strict, add, split⟩,?_,uniq _ hu⟩
  have hc : R.Countable := Set.countable_iUnion fun n => (hf n).finite.countable
  have hA : (A : Set Region).Countable :=
    (hc.image Prod.fst).mono (fun x hx => by obtain ⟨m,hm⟩ := hx; exact ⟨_,hm,rfl⟩)
  exact hA.to_subtype

end
end Packing

namespace Packing
noncomputable section
variable {M A : Type} [AddCommMonoid M] [BooleanAlgebra A]
abbrev Link (A : Type) := Set (A × A)

def pairUp (r t : Link A) : Link A :=
  Set.image2 (fun p q => (p.1 ⊔ q.1,p.2 ⊔ q.2)) r t

omit [AddCommMonoid M] in
lemma pairIn {r t : Link A} {a b c d : A} (ha : (a,b) ∈ r) (hc : (c,d) ∈ t) :
    (a ⊔ c,b ⊔ d) ∈ pairUp r t := ⟨_,ha,_,hc,rfl⟩

omit [AddCommMonoid M] in
lemma pairOut {r t : Link A} {a b : A} (h : (a,b) ∈ pairUp r t) :
    ∃ x y z w, (x,y) ∈ r ∧ (z,w) ∈ t ∧ a = x ⊔ z ∧ b = y ⊔ w := by
  rcases h with ⟨⟨x,y⟩,hx,⟨z,w⟩,hz,e⟩
  exact ⟨x,y,z,w,hx,hz,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩

/-- Match two finite partitions piece by piece, preserving the weight. -/
inductive Mirror (w : Weight A M) : A → A → Link A → Prop
  | one (a b : A) (h : w.val a = w.val b) :
    Mirror w a b {(⊥,⊥),(a,b)}
  | join {a b c d : A} {r t : Link A} (l : Mirror w a b r) (m : Mirror w c d t)
    (hac : Disjoint a c) (hbd : Disjoint b d) :
    Mirror w (a ⊔ c) (b ⊔ d) (pairUp r t)

namespace Mirror
variable {w : Weight A M} {a b c d x y : A} {r t : Link A}

lemma ends (h : Mirror w a b r) : (⊥,⊥) ∈ r ∧ (a,b) ∈ r := by
  induction h with
  | one => simp
  | join _ _ _ _ ih jh => exact ⟨by simpa using pairIn ih.1 jh.1, pairIn ih.2 jh.2⟩

lemma info (h : Mirror w a b r) (hx : (x,y) ∈ r) :
    x ≤ a ∧ y ≤ b ∧ w.val x = w.val y := by
  induction h generalizing x y with
  | one _ _ he =>
    simp at hx
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [he]
  | join _ _ hl hr ih jh =>
    obtain ⟨_,_,_,_,hu,hv,rfl,rfl⟩ := pairOut hx
    obtain ⟨i,j,e⟩ := ih hu
    obtain ⟨k,l,f⟩ := jh hv
    exact ⟨sup_le_sup i k, sup_le_sup j l, by rw [w.add (hl.mono i k),w.add (hr.mono j l),e,f]⟩

lemma rev (h : Mirror w a b r) : Mirror w b a (Prod.swap ⁻¹' r) := by
  induction h with
  | one a b he =>
    convert Mirror.one b a he.symm using 1
    ext ⟨x,y⟩
    simp [and_comm]
  | @join a b c d r t l m hl hr ih jh =>
    convert ih.join jh hr hl using 1
    ext ⟨x,y⟩
    constructor
    · intro he
      obtain ⟨_,_,_,_,hu,hv,rfl,rfl⟩ := pairOut (show (y,x) ∈ pairUp r t from he)
      exact pairIn hu hv
    · intro he
      obtain ⟨_,_,_,_,hu,hv,rfl,rfl⟩ := pairOut he
      exact pairIn hu hv

lemma bound {u v p q : A} (hu : u ≤ a) (hv : v ≤ b) (hp : p ≤ a) (hq : q ≤ b)
    (hd : Disjoint a b) (he : u ⊔ v ≤ p ⊔ q) : u ≤ p := by
  have h := inf_le_inf_left a he
  simpa only [inf_sup_left,inf_eq_right.mpr hu,inf_eq_right.mpr hp,
    disjoint_iff.mp (hd.mono_right hv),disjoint_iff.mp (hd.mono_right hq),sup_bot_eq] using h

lemma mono (h : Mirror w a b r) (hx : (x,y) ∈ r) (hz : (c,d) ∈ r) (he : x ≤ c) :
    y ≤ d := by
  induction h generalizing x y c d with
  | one a b e =>
    simp at hx hz
    rcases hx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      first | exact bot_le | exact le_rfl | skip
    exact le_of_eq (w.strict _ (e.symm.trans ((congrArg w.val (le_bot_iff.mp he)).trans w.empty)))
  | join l m hl _ ih jh =>
    obtain ⟨_,_,_,_,hu,hv,rfl,rfl⟩ := pairOut hx
    obtain ⟨_,_,_,_,hp,hq,rfl,rfl⟩ := pairOut hz
    have i := (l.info hu).1
    have j := (m.info hv).1
    have k := (l.info hp).1
    have o := (m.info hq).1
    exact sup_le_sup (ih hu hp (bound i j k o hl he))
      (jh hv hq (bound j i o k hl.symm (by simpa only [sup_comm] using he)))

lemma forth (h : Mirror w a b r) (x : A) :
    ∃ t, Mirror w a b t ∧ r ⊆ t ∧ ∃ y, (a ⊓ x,y) ∈ t := by
  induction h with
  | one a b he =>
    have hh : w.val b = w.val (a ⊓ x) + w.val (a \ x) := by
      rw [← w.add disjoint_inf_sdiff, sup_inf_sdiff,he]
    obtain ⟨u,v,hd,rfl,hu,hv⟩ := w.split b _ _ hh
    have l := Mirror.one _ _ hu.symm
    have m := Mirror.one _ _ hv.symm
    have g := l.join m disjoint_inf_sdiff hd
    rw [sup_inf_sdiff] at g
    refine ⟨_,g,Set.insert_subset g.ends.1 (Set.singleton_subset_iff.mpr g.ends.2),u,?_⟩
    simpa using pairIn l.ends.2 m.ends.1
  | join l m hl hr ih jh =>
    obtain ⟨_,ht,it,y,hy⟩ := ih
    obtain ⟨_,hs,is,z,hz⟩ := jh
    refine ⟨_,ht.join hs hl hr,Set.image2_subset it is,y ⊔ z,?_⟩
    rw [inf_sup_right]
    exact pairIn hy hz

lemma back (h : Mirror w a b r) (y : A) :
    ∃ t, Mirror w a b t ∧ r ⊆ t ∧ ∃ x, (x,b ⊓ y) ∈ t := by
  obtain ⟨s,hs,ires,x,hx⟩ := h.rev.forth y
  exact ⟨_,hs.rev,fun ⟨u,v⟩ he => ires (show (v,u) ∈ Prod.swap ⁻¹' r from he),x,hx⟩

end Mirror

end
end Packing

namespace Packing
noncomputable section
variable {M A : Type} [AddCommMonoid M] [BooleanAlgebra A]

abbrev Sym (w : Weight A M) := {g : A ≃o A // ∀ x, w.val (g x) = w.val x}

def neutral (w : Weight A M) : Sym w := ⟨OrderIso.refl A,fun _ => rfl⟩

def act {w : Weight A M} (g : Sym w) : Equiv.Perm (Sym w) where
  toFun h := ⟨h.val.trans g.val, fun x => (g.property _).trans (h.property _)⟩
  invFun h := ⟨h.val.trans g.val.symm, fun x => by
    change w.val (g.val.symm (h.val x)) = _
    rw [← g.property (g.val.symm (h.val x)),OrderIso.apply_symm_apply,h.property]⟩
  left_inv h := by apply Subtype.ext; ext; simp
  right_inv h := by apply Subtype.ext; ext; simp

lemma auto_from_link [Countable A] {w : Weight A M} {r : Link A} (h : Mirror w ⊤ ⊤ r) :
    ∃ g : Sym w, ∀ x y, (x,y) ∈ r → g.val x = y := by
  let P := {s // Mirror w ⊤ ⊤ s}
  obtain ⟨s,h0,hm,hs⟩ := schedule (fun r t : P => r.val ⊆ t.val)
    (fun (x : A) (_ t : P) => (∃ y, (x,y) ∈ t.val) ∧ (∃ y, (y,x) ∈ t.val))
    ⟨r,h⟩ (by
      intro u x
      obtain ⟨v,hv,iv,y,hy⟩ := u.property.forth x
      obtain ⟨z,hz,iz,t,ht⟩ := hv.back x
      rw [top_inf_eq] at hy ht
      exact ⟨⟨_,hz⟩,iv.trans iz,⟨_,iz hy⟩,⟨_,ht⟩⟩)
  have hmono : Monotone (fun i => (s i).val) := monotone_nat_of_le_succ hm
  have graph : ∀ x, ∃ y i, (x,y) ∈ (s i).val := by
    intro x
    obtain ⟨i,_,⟨y,hy⟩,_⟩ := hs x 0
    exact ⟨y,i+1,hy⟩
  choose f k hf using graph
  have agrees (x y : A) (i : ℕ) (hy : (x,y) ∈ (s i).val) : f x = y := by
    have h₁ := hmono (le_max_left (k x) i) (hf x)
    have h₂ := hmono (le_max_right (k x) i) hy
    have e := (s (max (k x) i)).property
    exact le_antisymm (e.mono h₁ h₂ le_rfl) (e.mono h₂ h₁ le_rfl)
  have rel (x y : A) : f x ≤ f y ↔ x ≤ y := by
    have h₁ := hmono (le_max_left (k x) (k y)) (hf x)
    have h₂ := hmono (le_max_right (k x) (k y)) (hf y)
    have e := (s (max (k x) (k y))).property
    exact ⟨e.rev.mono h₁ h₂, e.mono h₁ h₂⟩
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      exact le_antisymm ((rel _ _).mp he.le) ((rel _ _).mp he.ge)
    · intro y
      obtain ⟨i,_,_,x,hx⟩ := hs y 0
      exact ⟨x,agrees x y (i+1) hx⟩
  let g : A ≃o A := ⟨Equiv.ofBijective f bij, fun {x y} => rel x y⟩
  exact ⟨⟨g,fun x => ((s (k x)).property.info (hf x)).2.2.symm⟩,fun x y he =>
    agrees x y 0 (by rw [h0]; exact he)⟩

lemma exchange [Countable A] {w : Weight A M} {a b : A} (hd : Disjoint a b)
    (he : w.val a = w.val b) : ∃ g : Sym w, g.val a = b := by
  have h₁ := Mirror.one a b he
  have h₂ := Mirror.one b a he.symm
  have h₃ := Mirror.one (w := w) (a ⊔ b)ᶜ _ rfl
  have h := (h₁.join h₂ hd hd.symm).join h₃ disjoint_compl_right
    (by rw [sup_comm b a]; exact disjoint_compl_right)
  rw [sup_comm b a, sup_compl_eq_top] at h
  obtain ⟨g,hg⟩ := auto_from_link h
  exact ⟨g,hg _ _ (by simpa using pairIn (pairIn h₁.ends.2 h₂.ends.1) h₃.ends.1)⟩

end
end Packing

namespace Packing
noncomputable section
open Filter Cardinal

/- Decorate a family of copies of the measured algebra. A label is encoded
by an infinite cardinal, and is repeated infinitely often at any point
where it applies. The auxiliary real index allows us to avoid countably
many exceptional coordinates. -/
abbrev Label (A : BooleanSubalgebra Region) := ℝ × A

variable {M : Type} [AddCommMonoid M] {A : BooleanSubalgebra Region}

def code (l : Label A) : Cardinal.{0} := aleph (Ordinal.typein WellOrderingRel l)

lemma code_inj : Function.Injective (code (A := A)) :=
  aleph.injective.comp (Ordinal.typein_injective WellOrderingRel)

lemma code_inf (l : Label A) : ℵ₀ ≤ code l := aleph0_le_aleph _

instance (l : Label A) : Infinite (code l).out :=
  aleph0_le_mk_iff.mp (by rw [mk_out]; exact code_inf l)

structure Mark (w : Weight A M) where
  lab : Label A
  g : Sym w
  d : ℕ
  hd : d ∈ lab.2.val
  n : ℕ

structure Dot (w : Weight A M) where
  t : Mark w
  k : (code t.lab).out

abbrev Coord (w : Weight A M) := ℝ × Sym w
abbrev FieldOf (w : Weight A M) := Coord w → A

variable {w : Weight A M}

def active (f : FieldOf w) (t : Mark w) : Prop :=
  t.d ∈ (t.g.val.symm (f (t.lab.1,t.g))).val

def Descr (X : Set (Dot w)) (f : FieldOf w) (a : A) : Prop :=
  (∀ᶠ j in cofinite, f j = a) ∧
  ∃ U : Set (Mark w), (∀ᶠ p in cofinite, p ∈ X ↔ p.t ∈ U) ∧
    (∀ᶠ t in cofinite, t ∈ U ↔ active f t)

variable {X Y : Set (Dot w)} {f h : FieldOf w} {a b : A}

lemma Descr.sup (u : Descr X f a) (v : Descr Y h b) :
    Descr (X ∪ Y) (f ⊔ h) (a ⊔ b) := by
  obtain ⟨hf,U,hX,hU⟩ := u
  obtain ⟨hh,V,hY,hV⟩ := v
  refine ⟨?_,U ∪ V,?_,?_⟩
  · filter_upwards [hf,hh] with j hj hk
    rw [Pi.sup_apply,hj,hk]
  · filter_upwards [hX,hY] with p hp hq
    exact or_congr hp hq
  · filter_upwards [hU,hV] with t ht hs
    rw [Set.mem_union,ht,hs]
    unfold active
    rw [Pi.sup_apply,OrderIso.map_sup]
    rfl

lemma Descr.inf (u : Descr X f a) (v : Descr Y h b) :
    Descr (X ∩ Y) (f ⊓ h) (a ⊓ b) := by
  obtain ⟨hf,U,hX,hU⟩ := u
  obtain ⟨hh,V,hY,hV⟩ := v
  refine ⟨?_,U ∩ V,?_,?_⟩
  · filter_upwards [hf,hh] with j hj hk
    rw [Pi.inf_apply,hj,hk]
  · filter_upwards [hX,hY] with p hp hq
    exact and_congr hp hq
  · filter_upwards [hU,hV] with t ht hs
    rw [Set.mem_inter_iff,ht,hs]
    unfold active
    rw [Pi.inf_apply,OrderIso.map_inf]
    rfl

lemma Descr.compl (u : Descr X f a) :
    Descr Xᶜ fᶜ aᶜ := by
  obtain ⟨hf,U,hX,hU⟩ := u
  refine ⟨?_,Uᶜ,?_,?_⟩
  · filter_upwards [hf] with j hj
    exact congrArg (fun x : A => xᶜ) hj
  · filter_upwards [hX] with p hp
    exact not_congr hp
  · filter_upwards [hU] with t ht
    rw [Set.mem_compl_iff,ht]
    unfold active
    change _ ↔ t.d ∈ (t.g.val.symm (f (t.lab.1,t.g))ᶜ).val
    rw [← (t.g.val.symm.isCompl isCompl_compl).compl_eq]
    rfl

lemma inactive (t : Mark w) : ¬ active ⊥ t := by
  unfold active
  rw [Pi.bot_apply,OrderIso.map_bot]
  exact id

lemma null_descr (hX : ∀ᶠ p in cofinite, p ∉ X) :
    Descr X ⊥ ⊥ := by
  refine ⟨Eventually.of_forall (fun _ => rfl),∅,?_,?_⟩
  · filter_upwards [hX] with p hp
    exact iff_of_false hp id
  · exact Eventually.of_forall fun t => iff_of_false id (inactive t)

def decorated (w : Weight A M) : BooleanSubalgebra (Set (Dot w)) where
  carrier := {X | ∃ f a, Descr X f a}
  bot_mem' := ⟨_,_,null_descr (Eventually.of_forall fun _ => id)⟩
  compl_mem' := by
    rintro _ ⟨_,_,u⟩
    exact ⟨_,_,u.compl⟩
  supClosed' := by
    rintro _ ⟨_,_,u⟩ _ ⟨_,_,v⟩
    exact ⟨_,_,u.sup v⟩
  infClosed' := by
    rintro _ ⟨_,_,u⟩ _ ⟨_,_,v⟩
    exact ⟨_,_,u.inf v⟩

end
end Packing

namespace Packing
noncomputable section
open Filter Cardinal
variable {M : Type} [AddCommMonoid M] {A : BooleanSubalgebra Region}
variable {w : Weight A M}

def repeatMark (w : Weight A M) (l : Label A) (g : Sym w) (d : ℕ) (hd : d ∈ l.2.val) :
    ℕ ↪ Mark w where
  toFun n := ⟨l,g,d,hd,n⟩
  inj' _ _ h := congrArg Mark.n h

def fill (t : Mark w) : (code t.lab).out ↪ Dot w where
  toFun k := ⟨t,k⟩
  inj' _ _ h := (Dot.mk.inj h).2 |> eq_of_heq

lemma Descr.mono {X Y : Set (Dot w)} {f h : FieldOf w} {a b : A}
    (u : Descr X f a) (v : Descr Y h b) (i : X ⊆ Y) : f ≤ h := by
  obtain ⟨_,U,hX,hU⟩ := u
  obtain ⟨_,V,hY,hV⟩ := v
  rintro ⟨j,g⟩
  apply g.val.symm.le_iff_le.mp
  intro d hd
  let e := repeatMark w (j,⊤) g d (Set.mem_univ d)
  obtain ⟨n,hn,hm⟩ := (e.injective.tendsto_cofinite.eventually (hU.and hV)).exists
  obtain ⟨k,hk,hl⟩ := ((fill (e n)).injective.tendsto_cofinite.eventually (hX.and hY)).exists
  exact hm.mp (hl.mp (i (hk.mpr (hn.mpr hd))))

instance (w : Weight A M) : Nonempty (Sym w) := ⟨neutral w⟩

abbrev Box (w : Weight A M) := ↥(decorated w)

lemma described (x : Box w) : ∃ f a, Descr x.val f a := x.property

def proj (x : Box w) : FieldOf w := (described x).choose

def base (x : Box w) : A := (described x).choose_spec.choose

lemma desc (x : Box w) : Descr x.val (proj x) (base x) :=
  (described x).choose_spec.choose_spec

lemma Descr.unique {x : Box w} {f : FieldOf w} {a : A}
    (u : Descr x.val f a) : proj x = f ∧ base x = a := by
  have he := le_antisymm ((desc x).mono u le_rfl) (u.mono (desc x) le_rfl)
  obtain ⟨j,hj,hk⟩ := ((desc x).1.and u.1).exists
  exact ⟨he,hj.symm.trans ((congrFun he j).trans hk)⟩

lemma proj_mono : Monotone (proj (w := w)) :=
  fun x y h => (desc x).mono (desc y) h

lemma base_mono : Monotone (base (w := w)) := by
  intro x y h
  obtain ⟨j,hj,hk⟩ := ((desc x).1.and (desc y).1).exists
  rw [← hj,← hk]
  exact proj_mono h j

lemma proj_bot : proj (⊥ : Box w) = ⊥ :=
  (Descr.unique (x := ⊥) (null_descr (Eventually.of_forall fun _ => id))).1

lemma base_bot : base (⊥ : Box w) = ⊥ :=
  (Descr.unique (x := ⊥) (null_descr (Eventually.of_forall fun _ => id))).2

lemma proj_sup (x y : Box w) : proj (x ⊔ y) = proj x ⊔ proj y :=
  (Descr.unique (x := x ⊔ y) ((desc x).sup (desc y))).1

lemma proj_inf (x y : Box w) : proj (x ⊓ y) = proj x ⊓ proj y :=
  (Descr.unique (x := x ⊓ y) ((desc x).inf (desc y))).1

lemma base_inf (x y : Box w) : base (x ⊓ y) = base x ⊓ base y :=
  (Descr.unique (x := x ⊓ y) ((desc x).inf (desc y))).2

lemma proj_compl (x : Box w) : proj xᶜ = (proj x)ᶜ :=
  (Descr.unique (x := xᶜ) (desc x).compl).1

def realize (f : FieldOf w) (a : A) (hf : ∀ᶠ j in cofinite, f j = a) : Box w :=
  ⟨{p | active f p.t},f,a,hf,{t | active f t},
    Eventually.of_forall (fun _ => Iff.rfl),Eventually.of_forall (fun _ => Iff.rfl)⟩

lemma realize_desc (f : FieldOf w) (a : A) (hf : ∀ᶠ j in cofinite, f j = a) :
    Descr (realize f a hf).val f a :=
  ⟨hf,{t | active f t},Eventually.of_forall (fun _ => Iff.rfl),
    Eventually.of_forall (fun _ => Iff.rfl)⟩

lemma active_mono {f h : FieldOf w} (e : f ≤ h) {t : Mark w} (u : active f t) :
    active h t := t.g.val.symm.monotone (e _) u

def liftA (w : Weight A M) (a : A) : Box w :=
  realize (fun _ => a) a (Eventually.of_forall fun _ => rfl)

lemma proj_lift (w : Weight A M) (a : A) : proj (liftA w a) = fun _ => a :=
  (Descr.unique (x := liftA w a) (realize_desc (w := w) (fun _ => a) a _)).1

lemma base_lift (w : Weight A M) (a : A) : base (liftA w a) = a :=
  (Descr.unique (x := liftA w a) (realize_desc (w := w) (fun _ => a) a _)).2

lemma lift_mono (w : Weight A M) : Monotone (liftA w) := by
  intro a b h p hp
  exact active_mono (f := fun _ => a) (h := fun _ => b) (fun _ => h) (t := p.t) hp

lemma lift_inf (w : Weight A M) (a b : A) : liftA w (a ⊓ b) = liftA w a ⊓ liftA w b := by
  apply Subtype.ext
  ext p
  change p.t.d ∈ (p.t.g.val.symm (a ⊓ b)).val ↔ _
  rw [OrderIso.map_inf]
  rfl

lemma lift_bot (w : Weight A M) : liftA w ⊥ = ⊥ :=
  bot_unique fun p hp => (inactive p.t hp).elim

open Classical in
def slice (j : Coord w) (a : A) : Box w :=
  realize (fun k => if k = j then a else ⊥) ⊥ (by
    filter_upwards [eventually_cofinite_ne j] with k hk
    exact if_neg hk)

open Classical in
lemma proj_slice (j : Coord w) (a : A) :
    proj (slice j a) = fun k => if k = j then a else ⊥ :=
  (Descr.unique (x := slice j a)
    (realize_desc (w := w) (fun k => if k = j then a else ⊥) ⊥ _)).1

lemma slice_le (j : Coord w) (a : A) : slice j a ≤ liftA w a := by
  classical
  intro p hp
  exact active_mono (f := fun k => if k = j then a else ⊥) (h := fun _ => a)
    (fun k => by dsimp only; split <;> simp) (t := p.t) hp

end
end Packing

namespace Packing
noncomputable section
open Filter Cardinal
variable {M : Type} [AddCommMonoid M] {A : BooleanSubalgebra Region}
variable {w : Weight A M}

def reverseSym (g : Sym w) : Sym w :=
  ⟨g.val.symm, fun x => by rw [← g.property (g.val.symm x),OrderIso.apply_symm_apply]⟩

def shiftMark (g : Sym w) (t : Mark w) : Mark w := { t with g := act g t.g }

def shiftDot (g : Sym w) (p : Dot w) : Dot w := ⟨shiftMark g p.t,p.k⟩

lemma shiftMark_back (g : Sym w) (t : Mark w) :
    shiftMark (reverseSym g) (shiftMark g t) = t := by
  change { t with g := (act g).symm (act g t.g) } = t
  rw [Equiv.symm_apply_apply]

lemma shiftMark_back' (g : Sym w) (t : Mark w) :
    shiftMark g (shiftMark (reverseSym g) t) = t := by
  change { t with g := act g ((act g).symm t.g) } = t
  rw [Equiv.apply_symm_apply]

def moveDot (g : Sym w) : Equiv.Perm (Dot w) where
  toFun := shiftDot g
  invFun := shiftDot (reverseSym g)
  left_inv := by
    rintro ⟨⟨l,h,d,hd,n⟩,k⟩
    change Dot.mk ⟨l,(act g).symm (act g h),d,hd,n⟩ k = _
    rw [Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨⟨l,h,d,hd,n⟩,k⟩
    change Dot.mk ⟨l,act g ((act g).symm h),d,hd,n⟩ k = _
    rw [Equiv.apply_symm_apply]

def pull (g : Sym w) (x : Box w) : Box w := by
  let r : Coord w → Coord w := fun j => (j.1,act g j.2)
  have ir : Function.Injective r := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    exact Prod.ext hx ((act g).injective hy)
  have im : Function.Injective (shiftMark g) :=
    Function.LeftInverse.injective (shiftMark_back g)
  refine ⟨shiftDot g ⁻¹' x.val,?_⟩
  obtain ⟨hf,U,hX,hU⟩ := desc x
  refine ⟨(fun j => g.val.symm (proj x (r j))),g.val.symm (base x),
    ?_,shiftMark g ⁻¹' U,?_,?_⟩
  · filter_upwards [ir.tendsto_cofinite.eventually hf] with j hj
    exact congrArg g.val.symm hj
  · exact (moveDot g).injective.tendsto_cofinite.eventually hX
  · exact im.tendsto_cofinite.eventually hU

def move (g : Sym w) : Box w ≃o Box w where
  toFun := pull (reverseSym g)
  invFun := pull g
  left_inv x := by
    apply Subtype.ext
    ext p
    change (moveDot g).symm (moveDot g p) ∈ x.val ↔ p ∈ x.val
    rw [Equiv.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    ext p
    change moveDot g ((moveDot g).symm p) ∈ x.val ↔ p ∈ x.val
    rw [Equiv.apply_symm_apply]
  map_rel_iff' := by
    intro x y
    constructor
    · intro h p hp
      obtain ⟨q,rfl⟩ := (moveDot g).symm.surjective p
      exact h (a := q) hp
    · exact fun h _ hp => h hp

lemma move_lift (g : Sym w) (a : A) :
    move g (liftA w a) = liftA w (g.val a) := by
  apply Subtype.ext
  rfl

end
end Packing

namespace Packing
noncomputable section
open Filter Cardinal
variable {M : Type} [AddCommMonoid M] {A : BooleanSubalgebra Region}
variable {w : Weight A M}

/- Infinite pieces which cannot be separated into two infinite pieces
are recognizable in every principal ideal. They recover individual
markers, up to the freedom to change finitely many atoms. -/
def indiv (x : Box w) : Prop :=
  ℵ₀ ≤ #x.val ∧ ∀ y z : Box w, y ≤ x → z ≤ x → y ⊓ z = ⊥ →
    ℵ₀ ≤ #y.val → ℵ₀ ≤ #z.val → False

def fiber (t : Mark w) : Box w := by
  refine ⟨{p | p.t = t},⊥,⊥,Eventually.of_forall (fun _ => rfl),{t},
    Eventually.of_forall (fun _ => Iff.rfl),?_⟩
  filter_upwards [eventually_cofinite_ne t] with u hu
  exact iff_of_false hu (inactive u)

lemma fiber_card (t : Mark w) : #(fiber t).val = code t.lab := by
  have he : (fiber t).val = Set.range (fill t) := by
    ext ⟨s,k⟩
    change s = t ↔ _
    constructor
    · rintro rfl
      exact ⟨k,rfl⟩
    · rintro ⟨i,h⟩
      exact (congrArg Dot.t h).symm
  rw [he,mk_range_eq _ (fill t).injective,mk_out]

lemma fiber_disjoint {s t : Mark w} (h : s ≠ t) : fiber s ⊓ fiber t = ⊥ := by
  apply bot_unique
  intro p hp
  exact (h ((show p.t = s from hp.1).symm.trans hp.2)).elim

lemma le_mod_fin {T : Type} {X Y : Set T}
    (hx : ℵ₀ ≤ #X) (h : ∀ᶠ p in cofinite, p ∈ X → p ∈ Y) : #X ≤ #Y := by
  let S := {p | ¬ (p ∈ X → p ∈ Y)}
  have hf : #S < ℵ₀ := (eventually_cofinite.mp h).lt_aleph0
  have hs : X ⊆ Y ∪ S := by
    intro p hp
    by_cases hy : p ∈ Y
    · exact Or.inl hy
    · exact Or.inr (fun he => hy (he hp))
  have hu := (mk_le_mk_of_subset hs).trans (mk_union_le _ _)
  have hy := (aleph0_le_add_iff.mp (hx.trans hu)).resolve_right hf.not_ge
  exact hu.trans_eq (add_eq_left hy (hf.le.trans hy))

def hasMark (x : Box w) (t : Mark w) : Prop :=
  ∀ᶠ k in cofinite, fill t k ∈ x.val

lemma hasMark_iff {x : Box w} {U : Set (Mark w)}
    (h : ∀ᶠ p in cofinite, p ∈ x.val ↔ p.t ∈ U) (t : Mark w) :
    hasMark x t ↔ t ∈ U := by
  have e := (fill t).injective.tendsto_cofinite.eventually h
  constructor
  · intro ht
    obtain ⟨k,hk,hl⟩ := (e.and ht).exists
    exact hk.mp hl
  · intro ht
    exact e.mono (fun _ hk => hk.mpr ht)

lemma atom_info (x : Box w) :
    (∀ᶠ p in cofinite, p ∈ x.val ↔ hasMark x p.t) ∧
    (∀ᶠ t in cofinite, hasMark x t ↔ active (proj x) t) := by
  obtain ⟨U,hx,hu⟩ := (desc x).2
  exact ⟨hx.mono (fun p hp => hp.trans (hasMark_iff hx p.t).symm),
    hu.mono (fun t ht => (hasMark_iff hx t).trans ht)⟩

lemma hasMark.exists_of_inf {x : Box w} (hx : ℵ₀ ≤ #x.val) : ∃ t, hasMark x t := by
  by_contra! h
  have hfin : x.valᶜ ∈ (cofinite : Filter (Dot w)) :=
    (atom_info x).1.mono (fun p hp hm => h _ (hp.mp hm))
  exact hx.not_gt (Set.Finite.lt_aleph0 (by simpa using mem_cofinite.mp hfin))

lemma hasMark.mono {x y : Box w} {t : Mark w} (h : hasMark x t) (he : x ≤ y) :
    hasMark y t := Eventually.mono h (fun _ hk => he hk)

lemma hasMark.unique {x y : Box w} {t : Mark w}
    (h : hasMark x t) (h' : hasMark y t) (he : x ⊓ y = ⊥) : False := by
  obtain ⟨k,hk,hl⟩ := (h.and h').exists
  have hm : fill t k ∈ (x ⊓ y : Box w).val := ⟨hk,hl⟩
  rw [he] at hm
  exact hm

lemma hasMark.big {x : Box w} {t : Mark w} (h : hasMark x t) :
    code t.lab ≤ #(x ⊓ fiber t : Box w).val := by
  rw [← fiber_card]
  apply le_mod_fin (by rw [fiber_card]; exact code_inf _)
  filter_upwards [(atom_info x).1] with p hp ht
  exact ⟨hp.mpr (by rw [show p.t = t from ht]; exact h),ht⟩

lemma hasMark.fiber_eq {s t : Mark w} (h : hasMark (fiber s) t) : t = s := by
  obtain ⟨_,hk⟩ := h.exists
  exact hk

lemma indiv_fiber (t : Mark w) : indiv (fiber t) := by
  refine ⟨by rw [fiber_card]; exact code_inf _,?_⟩
  intro y z hy hz hd yi zi
  obtain ⟨s,hs⟩ := hasMark.exists_of_inf yi
  obtain ⟨r,hr⟩ := hasMark.exists_of_inf zi
  rw [(hs.mono hy).fiber_eq] at hs
  rw [(hr.mono hz).fiber_eq] at hr
  exact hs.unique hr hd

lemma indiv.card {x : Box w} (hx : indiv x) {t : Mark w} (ht : hasMark x t) :
    #x.val = code t.lab := by
  have huniq (s : Mark w) (hs : hasMark x s) : s = t := by
    by_contra hn
    apply hx.2 _ _ inf_le_left inf_le_left _ ((code_inf _).trans hs.big)
      ((code_inf _).trans ht.big)
    rw [inf_inf_inf_comm, fiber_disjoint hn,inf_bot_eq]
  apply le_antisymm
  · rw [← fiber_card]
    apply le_mod_fin hx.1
    filter_upwards [(atom_info x).1] with p hp h
    exact huniq _ (hp.mp h)
  · exact ht.big.trans (mk_le_mk_of_subset
      (show (x ⊓ fiber t : Box w).val ⊆ x.val from fun _ h => h.1))

end
end Packing

namespace Packing
noncomputable section
open Filter Cardinal
variable {M : Type} [AddCommMonoid M] {A : BooleanSubalgebra Region}
variable {w : Weight A M}

def Hit (f : FieldOf w) (l : Label A) : Prop :=
  ∃ g : Sym w, ∃ d ∈ l.2.val, d ∈ (g.val.symm (f (l.1,g))).val

def visible (x : Box w) (κ : Cardinal.{0}) : Prop :=
  ∃ u : ℕ → Box w, (∀ n, u n ≤ x ∧ indiv (u n) ∧ #(u n).val = κ) ∧
    Pairwise (fun i j => u i ⊓ u j = ⊥)

lemma Hit.visible {x : Box w} {l : Label A} (h : Hit (proj x) l) :
    visible x (code l) := by
  obtain ⟨g,d,hd,hf⟩ := h
  let z := repeatMark w l g d hd
  have he : ∀ᶠ n in cofinite, hasMark x (z n) :=
    (z.injective.tendsto_cofinite.eventually (atom_info x).2).mono
      (fun _ ht => ht.mpr hf)
  let U := {n | hasMark x (z n)}
  let s := Set.Infinite.natEmbedding U (Set.infinite_of_finite_compl (mem_cofinite.mp he))
  let t : ℕ → Mark w := fun i => z (s i).val
  have hi : Function.Injective t := z.injective.comp (Subtype.val_injective.comp s.injective)
  refine ⟨fun i => x ⊓ fiber (t i),?_,?_⟩
  · intro i
    have ht : hasMark x (t i) := (s i).property
    have hd : indiv (x ⊓ fiber (t i)) := by
      refine ⟨(code_inf _).trans ht.big,?_⟩
      intro y r hy hr
      exact (indiv_fiber _).2 _ _ (hy.trans inf_le_right) (hr.trans inf_le_right)
    exact ⟨inf_le_left,hd,hd.card (t := t i) (Eventually.mono ht (fun k hk => ⟨hk,rfl⟩))⟩
  · intro i j hn
    dsimp only
    rw [inf_inf_inf_comm,fiber_disjoint (hi.ne hn),inf_bot_eq]

lemma visible.hit {x : Box w} {l : Label A} (h : visible x (code l)) :
    Hit (proj x) l := by
  obtain ⟨u,hu,hd⟩ := h
  choose t ht using fun i => hasMark.exists_of_inf (hu i).2.1.1
  have hi : Function.Injective t := by
    intro i j he
    by_contra hn
    exact (ht i).unique (he.symm ▸ ht j) (hd hn)
  obtain ⟨i,h1⟩ := (hi.tendsto_cofinite.eventually (atom_info x).2).exists
  have hl : (t i).lab = l :=
    code_inj (((hu i).2.1.card (ht i)).symm.trans (hu i).2.2)
  rw [← hl]
  exact ⟨(t i).g,(t i).d,(t i).hd,h1.mp ((ht i).mono (hu i).1)⟩

end
end Packing

namespace Packing
noncomputable section
open Filter Cardinal
variable {M : Type} [AddCommMonoid M] {A : BooleanSubalgebra Region}
variable {w : Weight A M}

def nested {B : Type*} [PartialOrder B] {x : B} (y : Set.Iic x) :
    Set.Iic y ≃o Set.Iic y.val where
  toFun z := ⟨z.val.val,z.property⟩
  invFun z := ⟨⟨z.val,le_trans z.property y.property⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def below {B : Type*} [Lattice B] {x y : B} (e : Set.Iic x ≃o Set.Iic y)
    (z : Set.Iic x) : Set.Iic z.val ≃o Set.Iic (e z).val :=
  (nested z).symm.trans ((e.Iic z).trans (nested (e z)))

def singletonBox (p : Dot w) : Box w :=
  ⟨{p},⊥,⊥,null_descr (eventually_cofinite_ne p)⟩

lemma card_atoms (x : Box w) :
    #x.val = #{u : Set.Iic x // IsAtom u} := by
  let f : x.val → Set.Iic x :=
    fun p => ⟨singletonBox p.val,Set.singleton_subset_iff.mpr p.property⟩
  have mem (p : x.val) : p.val ∈ (f p).val.val := Set.mem_singleton p.val
  have least (p : x.val) (u : Set.Iic x) : f p ≤ u ↔ p.val ∈ u.val.val :=
    Set.singleton_subset_iff
  have atom (p : x.val) : IsAtom (f p) := by
    constructor
    · intro he
      have hp := mem p
      rw [he] at hp
      exact hp
    · intro u hu
      apply bot_unique
      change u.val.val ⊆ (⊥ : Box w).val
      intro q hq
      have he : q = p.val := hu.le (show q ∈ u.val.val from hq)
      exact (hu.not_ge ((least _ _).mpr (he ▸ hq))).elim
  let g : x.val → {u : Set.Iic x // IsAtom u} := fun p => ⟨f p,atom p⟩
  apply mk_congr (Equiv.ofBijective g ?_)
  constructor
  · intro p q he
    have h : f p = f q := congrArg Subtype.val he
    exact Subtype.ext ((least _ _).mp h.le)
  · rintro ⟨u,hu⟩
    have hn : u.val.val.Nonempty := by
      by_contra hn
      exact hu.1 (Subtype.ext (Subtype.ext (Set.not_nonempty_iff_eq_empty.mp hn)))
    obtain ⟨p,hp⟩ := hn
    let q : x.val := ⟨p,u.property hp⟩
    have hle : f q ≤ u := (least _ _).mpr hp
    exact ⟨q,Subtype.ext (hle.eq_or_lt.resolve_right (fun h => (atom q).1 (hu.2 _ h)))⟩

lemma card_iso {x y : Box w} (e : Set.Iic x ≃o Set.Iic y) :
    #x.val = #y.val := by
  rw [card_atoms,card_atoms y]
  exact mk_congr (e.toEquiv.subtypeEquiv fun u => (e.isAtom_iff u).symm)

lemma inf_map {B : Type*} [Lattice B] [OrderBot B] {x y : B}
    (e : Set.Iic x ≃o Set.Iic y) (u v : Set.Iic x) (hd : u.val ⊓ v.val = ⊥) :
    (e u).val ⊓ (e v).val = ⊥ := by
  have h : u ⊓ v = ⊥ := Subtype.ext hd
  rw [← Set.Iic.coe_inf,← e.map_inf,h,e.map_bot,Set.Iic.coe_bot]

lemma indiv.transfer {x y : Box w} (h : indiv x) (e : Set.Iic x ≃o Set.Iic y) :
    indiv y := by
  refine ⟨h.1.trans_eq (card_iso e),?_⟩
  intro u v hu hv hd h1 h2
  exact h.2 _ _ (e.symm ⟨u,hu⟩).property (e.symm ⟨v,hv⟩).property
    (inf_map e.symm _ _ hd) (h1.trans_eq (card_iso (below e.symm ⟨u,hu⟩)))
    (h2.trans_eq (card_iso (below e.symm ⟨v,hv⟩)))

lemma visible.transfer {x y : Box w} {κ : Cardinal.{0}} (h : visible x κ)
    (e : Set.Iic x ≃o Set.Iic y) : visible y κ := by
  obtain ⟨u,hu,hd⟩ := h
  let v : ℕ → Set.Iic x := fun i => ⟨u i,(hu i).1⟩
  exact ⟨fun i => (e (v i)).val,fun i =>
    ⟨(e (v i)).property,(hu i).2.1.transfer (below e (v i)),
     (card_iso (below e (v i))).symm.trans (hu i).2.2⟩,
    fun i j hij => inf_map e (v i) (v j) (hd hij)⟩

lemma hit_iso {x y : Box w} (e : Set.Iic x ≃o Set.Iic y) (l : Label A) :
    Hit (proj x) l ↔ Hit (proj y) l :=
  ⟨fun h => (h.visible.transfer e).hit,fun h => (h.visible.transfer e.symm).hit⟩

end
end Packing

namespace Packing
noncomputable section
open Filter Cardinal
variable {M : Type} [AddCommMonoid M] {A : BooleanSubalgebra Region}
variable {w : Weight A M}

/- Isomorphisms therefore induce isomorphisms on the quotient by
the kernel of the projection. For each row, upper bounds on all
its entries (pulled back by the column automorphisms) are invariant. -/
lemma row_le (f : FieldOf w) (i : ℝ) (a : A) :
    (∀ g : Sym w, g.val.symm (f (i,g)) ≤ a) ↔ ¬ Hit f (i,aᶜ) := by
  constructor
  · rintro h ⟨g,d,hd,hf⟩
    exact hd (h g hf)
  · intro h g d hd
    by_contra hn
    exact h ⟨g,d,hn,hd⟩

lemma row_iso {x y : Box w} (e : Set.Iic x ≃o Set.Iic y) (i : ℝ) (a : A) :
    (∀ g : Sym w, g.val.symm (proj x (i,g)) ≤ a) ↔
    (∀ g : Sym w, g.val.symm (proj y (i,g)) ≤ a) := by
  rw [row_le,row_le,hit_iso e]

lemma row_zero {x y : Box w} (e : Set.Iic x ≃o Set.Iic y) (i : ℝ)
    (h : ∀ g, proj x (i,g) = ⊥) : ∀ g, proj y (i,g) = ⊥ := by
  intro g
  apply bot_unique
  apply g.val.symm.le_iff_le.mp
  rw [OrderIso.map_bot]
  exact (row_iso e i ⊥).mp (fun g => by rw [h,OrderIso.map_bot]) g

lemma kernel_map {x y : Box w} (e : Set.Iic x ≃o Set.Iic y)
    (h : proj x = ⊥) : proj y = ⊥ := by
  funext ⟨i,g⟩
  exact row_zero e i (fun _ => by rw [h]; rfl) g

lemma proj_map {x y : Box w} (e : Set.Iic x ≃o Set.Iic y) {p q : Set.Iic x}
    (h : proj p.val ≤ proj q.val) : proj (e p).val ≤ proj (e q).val := by
  let r : Set.Iic x := ⟨p.val \ q.val,by rw [Set.mem_Iic,sdiff_eq]; exact le_trans inf_le_left p.property⟩
  have he : p = (p ⊓ q) ⊔ r := Subtype.ext (sup_inf_sdiff _ _).symm
  have hz : proj r.val = ⊥ := by
    change proj (p.val \ q.val) = _
    rw [sdiff_eq,proj_inf,proj_compl,← sdiff_eq,sdiff_eq_bot_iff]
    exact h
  calc
    proj (e p).val = proj (e (p ⊓ q ⊔ r)).val := congrArg (fun z => proj (e z).val) he
    _ ≤ proj (e q).val := by
      rw [e.map_sup,Set.Iic.coe_sup,proj_sup,kernel_map (below e r) hz,sup_bot_eq]
      exact proj_mono (e.monotone inf_le_right)

def column (f : FieldOf w) (j : Coord w) := ∀ k, k ≠ j → f k = ⊥

lemma col_slice {x : Box w} {j : Coord w} {a : A} (h : x ≤ slice j a) :
    column (proj x) j := by
  classical
  intro k hk
  exact bot_unique ((proj_mono h k).trans_eq (by rw [proj_slice]; exact if_neg hk))

lemma column.bound {f : FieldOf w} {i : ℝ} {g : Sym w} (h : column f (i,g)) :
    ∀ r : Sym w, r.val.symm (f (i,r)) ≤ g.val.symm (f (i,g)) := by
  intro r
  by_cases he : r = g
  · rw [he]
  · rw [h _ (by simpa),OrderIso.map_bot]
    exact bot_le

lemma col_match {x y : Box w} {i : ℝ} {g : Sym w}
    (e : Set.Iic x ≃o Set.Iic y) (h : column (proj x) (i,neutral w))
    (k : column (proj y) (i,g)) : w.val (proj x (i,neutral w)) = w.val (proj y (i,g)) := by
  have h1 := (row_iso e i _).mp h.bound g
  have h2 := (row_iso e i _).mpr k.bound (neutral w)
  have he : g.val.symm (proj y (i,g)) = proj x (i,neutral w) := le_antisymm h1 h2
  rw [← he,← g.property (g.val.symm _),OrderIso.apply_symm_apply]

lemma fresh [Countable A] (y : Box w) (f : A → Box w) :
    ∃ i : ℝ, (∀ g, proj y (i,g) = base y) ∧ ∀ a g, proj (f a) (i,g) = base (f a) := by
  let bad (x : Box w) := Prod.fst '' {j | ¬ proj x j = base x}
  have cnt (x : Box w) : (bad x).Countable :=
    ((eventually_cofinite.mp (desc x).1).image _).countable
  let S := bad y ∪ ⋃ a, bad (f a)
  have hs : S.Countable := (cnt y).union (Set.countable_iUnion fun _ => cnt _)
  have hex : ∃ i, i ∉ S := by
    by_contra! h
    exact Set.not_countable_univ (hs.mono (fun i _ => h i))
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,fun g => ?_,fun a g => ?_⟩
  · by_contra hn
    exact hi (Or.inl ⟨(i,g),hn,rfl⟩)
  · by_contra hn
    exact hi (Or.inr (Set.mem_iUnion.mpr ⟨a,(i,g),hn,rfl⟩))

end
end Packing

namespace Packing
noncomputable section
open Filter Cardinal
variable {M : Type} [AddCommMonoid M] {A : BooleanSubalgebra Region}
variable {w : Weight A M}

lemma support_fin {x : Box w} {i : ℝ} (h : ∀ j, j ≠ i → ∀ g, proj x (j,g) = ⊥) :
    ∃ S : Finset (Sym w), ∀ g, g ∉ S → proj x (i,g) = ⊥ := by
  classical
  let r : ℝ → Coord w := fun j => (j,neutral w)
  have hr : Function.Injective r := fun _ _ he => congrArg Prod.fst he
  obtain ⟨j,hj,he⟩ := ((eventually_cofinite_ne i).and
    (hr.tendsto_cofinite.eventually (desc x).1)).exists
  have hz : base x = ⊥ := he.symm.trans (h j hj _)
  have hf := (eventually_cofinite.mp (desc x).1).image Prod.snd
  refine ⟨hf.toFinset,fun g hg => ?_⟩
  by_contra hn
  exact hg (hf.mem_toFinset.mpr ⟨(i,g),fun eq => hn (eq.trans hz),rfl⟩)

lemma proj_disj {x y : Box w} (h : x ⊓ y = ⊥) (j : Coord w) :
    Disjoint (proj x j) (proj y j) := by
  rw [disjoint_iff,← Pi.inf_apply,← proj_inf,h,proj_bot,Pi.bot_apply]

lemma base_disj {x y : Box w} (h : x ⊓ y = ⊥) :
    Disjoint (base x) (base y) := by
  rw [disjoint_iff,← base_inf,h,base_bot]

lemma Weight.sum {B : Type} [BooleanAlgebra B] (v : Weight B M)
    {ι : Type} (u : ι → B) (hd : Pairwise (fun i j => Disjoint (u i) (u j))) (S : Finset ι) :
    v.val (S.sup u) = ∑ i ∈ S, v.val (u i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [v.empty]
  | @insert i s hi ih =>
    rw [Finset.sup_insert,Finset.sum_insert hi,v.add,ih]
    exact Finset.disjoint_sup_right.mpr (fun j hj => hd (by rintro rfl; contradiction))

lemma Weight.fits {B : Type} [BooleanAlgebra B] (v : Weight B M)
    {a b : B} (h : a ≤ b) : Fits (v.val a) (v.val b) :=
  ⟨v.val (b \ a),by rw [← v.add disjoint_sdiff_self_right,sup_sdiff_cancel_right h]⟩

lemma slice_disj {j k : Coord w} (hne : j ≠ k) :
    slice j ⊤ ⊓ slice k ⊤ = ⊥ := by
  classical
  apply bot_unique
  intro p hp
  have hl (r : Coord w) (hr : p ∈ (slice r ⊤).val) : (p.t.lab.1,p.t.g) = r := by
    by_contra hn
    change p.t.d ∈ (p.t.g.val.symm (if (p.t.lab.1,p.t.g) = r then ⊤ else ⊥)).val at hr
    rw [if_neg hn,OrderIso.map_bot] at hr
    exact hr
  exact (hne ((hl _ hp.1).symm.trans (hl _ hp.2))).elim

/- Pick a fresh row for the given isomorphism. The identity column on
the left goes into finitely many columns on the right. Pull the pieces
back and use images of constant cuts to see that these pieces have
disjoint values even after forgetting the column indices. -/
set_option maxHeartbeats 1000000 in
lemma rigidity [Countable A] (a : A) (y : Box w)
    (e : Set.Iic (liftA w a) ≃o Set.Iic y) :
    Fits (w.val a) (w.val (base y)) := by
  classical
  let cut : A → Set.Iic (liftA w a) :=
    fun b => ⟨liftA w (a ⊓ b),lift_mono w inf_le_left⟩
  obtain ⟨i,hy,hfresh⟩ := fresh y (fun b => (e (cut b)).val)
  let j := (i,neutral w)
  let s : Set.Iic (liftA w a) := ⟨slice j a,slice_le _ _⟩
  let t := e s
  have hrow : ∀ k, k ≠ i → ∀ g, proj t.val (k,g) = ⊥ := by
    intro k hk
    apply row_zero (below e s)
    exact fun g => col_slice (x := s.val) (j := j) (a := a) le_rfl _ (by
      intro he
      exact hk (congrArg Prod.fst he))
  obtain ⟨S,hS⟩ := support_fin hrow
  let z : Sym w → Set.Iic y :=
    fun g => ⟨t.val ⊓ slice (i,g) ⊤,by rw [Set.mem_Iic]; exact le_trans inf_le_left t.property⟩
  let r := fun g => e.symm (z g)
  let p := fun g => proj (r g).val j
  let q := fun g => proj (z g).val (i,g)
  have hz (g) : (z g).val ≤ slice (i,g) ⊤ := inf_le_right
  have hr (g) : (r g).val ≤ slice j a := by
    change e.symm (z g) ≤ s
    apply e.le_iff_le.mp
    rw [OrderIso.apply_symm_apply]
    exact (show (z g).val ≤ t.val from inf_le_left)
  have hval (g) : w.val (p g) = w.val (q g) :=
    (col_match (below e.symm (z g)).symm (col_slice (hr g)) (col_slice (hz g)))
  have hp (g) : p g ≤ a := by
    apply (proj_mono (hr g) j).trans
    simp [proj_slice]
  have hdp : Pairwise (fun g h => Disjoint (p g) (p h)) := by
    intro g h hne
    apply proj_disj (inf_map e.symm (z g) (z h) _) j
    exact bot_unique ((inf_le_inf (hz g) (hz h)).trans_eq
      (slice_disj (by simpa)))
  have hcut (g) (b : A) (hb : p g ≤ b) : proj (z g).val ≤ proj (e (cut b)).val := by
    have hc : proj (r g).val ≤ proj (cut b).val := by
      intro k
      change _ ≤ proj (liftA w (a ⊓ b)) k
      rw [proj_lift]
      by_cases he : k = j
      · subst k
        exact le_inf (hp g) hb
      · rw [col_slice (hr g) _ he]
        exact bot_le
    have hv := proj_map e hc
    unfold r at hv
    rw [OrderIso.apply_symm_apply] at hv
    exact hv
  have hq (g) : q g ≤ base (e (cut (p g))).val :=
    ((hcut g _ le_rfl) (i,g)).trans_eq (hfresh (p g) g)
  have hdq : Pairwise (fun g h => Disjoint (q g) (q h)) := by
    intro g h hne
    apply Disjoint.mono (hq g) (hq h)
    apply base_disj
    apply inf_map e
    change liftA w (a ⊓ p g) ⊓ liftA w (a ⊓ p h) = ⊥
    rw [← lift_inf,inf_inf_inf_comm,(hdp hne).eq_bot,inf_bot_eq,lift_bot]
  have cover : proj t.val ≤ proj (e (cut (S.sup p))).val := by
    rintro ⟨k,g⟩
    by_cases hk : k = i
    · subst k
      by_cases hg : g ∈ S
      · apply le_trans _ (hcut g _ (Finset.le_sup hg) (i,g))
        change _ ≤ proj (t.val ⊓ slice (i,g) ⊤) (i,g)
        simp [proj_inf,proj_slice]
      · rw [hS g hg]
        exact bot_le
    · rw [hrow k hk]
      exact bot_le
  have hsum : S.sup p = a := by
    refine le_antisymm (Finset.sup_le fun g _ => hp g) ?_
    have hv := proj_map e.symm cover
    unfold t at hv
    rw [OrderIso.symm_apply_apply,OrderIso.symm_apply_apply] at hv
    have hj : proj (slice j a) j ≤ proj (liftA w (a ⊓ S.sup p)) j := hv j
    simp only [proj_slice,proj_lift] at hj
    exact hj.trans inf_le_right
  have hle : S.sup q ≤ base y :=
    Finset.sup_le fun g _ => (proj_mono (show (z g).val ≤ y from (z g).property)
      (i,g)).trans_eq (hy g)
  have he : w.val a = w.val (S.sup q) := by
    calc
      w.val a = w.val (S.sup p) := congrArg w.val hsum.symm
      _ = w.val (S.sup q) := by
        rw [w.sum _ hdp,w.sum _ hdq]
        exact Finset.sum_congr rfl (fun g _ => hval g)
  rw [he]
  exact w.fits hle

end
end Packing

namespace Packing
noncomputable section
open OMA.S_mo_76682

abbrev idealBA {B : Type*} [BooleanAlgebra B] (x : B) : BooleanAlgebra (Set.Iic x) where
  __ := (inferInstance : Lattice (Set.Iic x))
  le_sup_inf a b c := DistribLattice.le_sup_inf a.val b.val c.val
  compl a := ⟨x \ a.val,sdiff_le⟩
  inf_compl_le_bot a := by
    change a.val ⊓ (x \ a.val) ≤ (⊥ : B)
    exact (disjoint_iff_inf_le.mp
      (show Disjoint a.val (x \ a.val) from disjoint_sdiff_self_right))
  top_le_sup_compl a := (sup_sdiff_cancel_right (show a.val ≤ x from a.property)).ge
  le_top a := a.property
  bot_le a := bot_le (a := a.val)

variable {M B : Type} [AddCommMonoid M] [BooleanAlgebra B]

lemma many (w : Weight B M) (a : M) (n : ℕ) (b : B) (h : Fits (n • a) (w.val b)) :
    ∃ u : Fin n → B, (∀ i, u i ≤ b ∧ w.val (u i) = a) ∧ Pairwise (fun i j => Disjoint (u i) (u j)) := by
  induction n generalizing b with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := h
    rw [succ_nsmul,add_comm (n • a),add_assoc] at hc
    obtain ⟨p,q,hd,he,hp,hq⟩ := w.split b a (n • a + c) hc.symm
    obtain ⟨u,hu,hdu⟩ := ih q ⟨c,hq.symm⟩
    refine ⟨Fin.cons p u,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨le_sup_left.trans_eq he,hp⟩
      | succ j => exact ⟨(hu j).1.trans (le_sup_right.trans_eq he),(hu j).2⟩
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · exact hd.mono_right (hu _).1
      · exact hd.symm.mono_left (hu _).1
      · exact hdu (fun he => hij (congrArg Fin.succ he))

lemma obstruction (w : Weight B M) (a : M) (b : B) (h : Bad a (w.val b))
    (u : ℕ → B) (hu : ∀ i, u i ≤ b ∧ Fits a (w.val (u i)))
    (hd : Pairwise (fun i j => Disjoint (u i) (u j))) : False := by
  choose t ht using fun i => (hu i).2
  let r := b \ u 0
  have he : a + (t 0 + w.val r) = w.val b := by
    rw [← add_assoc,ht,← w.add (show Disjoint (u 0) r from disjoint_sdiff_self_right)]
    exact congrArg w.val (sup_sdiff_cancel_right (hu 0).1)
  apply h.2 _ he
  intro n
  let v := fun i : ℕ => u (i+1)
  have hv : Pairwise (fun i j => Disjoint (v i) (v j)) :=
    fun _ _ hn => hd (by omega)
  have hle : (Finset.range n).sup v ≤ r := by
    unfold r
    rw [sdiff_eq]
    exact Finset.sup_le fun i _ => le_inf (hu _).1
      (le_compl_iff_disjoint_left.mpr (hd (by omega)))
  obtain ⟨c,hc⟩ := w.fits hle
  have hs : w.val ((Finset.range n).sup v) = n • a + ∑ i ∈ Finset.range n, t (i+1) := by
    have hm : n • a = ∑ _i ∈ Finset.range n, a := by rw [Finset.sum_const,Finset.card_range]
    rw [w.sum _ hv,hm,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (ht (i+1)).symm)
  refine ⟨(∑ i ∈ Finset.range n, t (i+1)) + c + t 0,?_⟩
  rw [← add_assoc,← add_assoc,← hs,hc,add_comm]

def Fails (D E : Type*) [BooleanAlgebra D] [BooleanAlgebra E] : Prop :=
  (∀ n : ℕ, ∃ u : Fin n → E, disjointCopies D u) ∧
  ¬ (∃ u : ℕ → E, disjointCopies D u)

set_option maxHeartbeats 800000 in
lemma fails_box {A : BooleanSubalgebra Region} [Countable A] (w : Weight A M) (a b : A)
    (hd : Disjoint a b) (h : Bad (w.val a) (w.val b)) :
    letI := idealBA (liftA w a)
    letI := idealBA (liftA w b)
    Fails (Set.Iic (liftA w a)) (Set.Iic (liftA w b)) := by
  let _ := idealBA (liftA w a)
  let _ := idealBA (liftA w b)
  constructor
  · intro n
    obtain ⟨u,hu,hdu⟩ := many w _ n b (h.1 n)
    let v : Fin n → Set.Iic (liftA w b) := fun i => ⟨liftA w (u i),lift_mono w (hu i).1⟩
    refine ⟨v,?_,?_⟩
    · intro i
      obtain ⟨g,hg⟩ := exchange (w := w) (hd.mono_right (hu i).1) (hu i).2.symm
      have he : move g (liftA w a) = (v i).val := by rw [move_lift,hg]
      have hi := (move g).Iic (liftA w a)
      rw [he] at hi
      exact ⟨hi.trans (nested (v i)).symm⟩
    · intro i j hne
      apply Subtype.ext
      change liftA w (u i) ⊓ liftA w (u j) = ⊥
      rw [← lift_inf,(hdu hne).eq_bot,lift_bot]
  · rintro ⟨u,hu,hdu⟩
    apply obstruction w _ _ h (fun i => base (u i).val)
    · intro i
      obtain ⟨e⟩ := hu i
      exact ⟨(base_mono (show (u i).val ≤ liftA w b from (u i).property)).trans_eq
        (base_lift w b), rigidity a _ (e.trans (nested (u i)))⟩
    · intro i j hne
      exact base_disj (congrArg Subtype.val (hdu hne))

lemma fails_exists : ∃ (D E : Type) (_ : BooleanAlgebra D) (_ : BooleanAlgebra E),
    Fails D E := by
  obtain ⟨M,m,cm,hp,hr,a,b,h⟩ := monoid_exists
  have ha : a + b ≠ 0 := by
    intro he
    have hz := hp a b he
    rw [hz] at h
    exact h.2 b (zero_add _) h.1
  obtain ⟨A,w,cA,hw⟩ := weight_exists hp hr ha
  obtain ⟨x,y,hd,_,hx,hy⟩ := w.split ⊤ a b hw
  exact ⟨Set.Iic (liftA w x),Set.Iic (liftA w y),idealBA _,idealBA _,
    fails_box w x y hd (by rwa [hx,hy])⟩

end
end Packing

namespace Packing
noncomputable section
open OMA.S_mo_76682
universe u v

lemma copies_iso {D : Type*} {E : Type*} {D' : Type*} {E' : Type*}
    [BooleanAlgebra D] [BooleanAlgebra E] [BooleanAlgebra D'] [BooleanAlgebra E']
    (f : D ≃o D') (g : E ≃o E') {ι : Type} {b : ι → E}
    (h : disjointCopies D b) : disjointCopies D' (fun i => g (b i)) := by
  constructor
  · intro i
    obtain ⟨e⟩ := h.1 i
    exact ⟨f.symm.trans (e.trans (g.Iic (b i)))⟩
  · intro i j hij
    rw [← g.map_inf,h.2 hij,g.map_bot]

lemma lifted : ∃ (D : Type u) (E : Type v) (_ : BooleanAlgebra D) (_ : BooleanAlgebra E),
    (∀ n : ℕ, ∃ b : Fin n → E, disjointCopies D b) ∧
    ¬ (∃ b : ℕ → E, disjointCopies D b) := by
  obtain ⟨D,E,d,e,h⟩ := fails_exists
  let f : ULift.{u} D ≃ D := Equiv.ulift
  let g : ULift.{v} E ≃ E := Equiv.ulift
  let _ := f.booleanAlgebra
  let _ := g.booleanAlgebra
  let F : ULift.{u} D ≃o D := ⟨f,Iff.rfl⟩
  let G : ULift.{v} E ≃o E := ⟨g,Iff.rfl⟩
  refine ⟨ULift.{u} D,ULift.{v} E,f.booleanAlgebra,g.booleanAlgebra,?_,?_⟩
  · intro n
    obtain ⟨b,hb⟩ := h.1 n
    exact ⟨_,copies_iso F.symm G.symm hb⟩
  · rintro ⟨b,hb⟩
    exact h.2 ⟨_,copies_iso F G hb⟩

end
end Packing

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_76682.main) := by
  intro h
  obtain ⟨D,E,d,e,h₁,h₂⟩ := Packing.lifted
  exact h₂ (h D E h₁)
