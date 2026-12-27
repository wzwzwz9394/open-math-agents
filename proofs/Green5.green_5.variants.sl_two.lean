import FormalConjectures.GreensOpenProblems.«5»

/-!
# An exact product-free extremizer via the central cover

For each subset of the projective group keep its full inverse image U.
A fibre can be doubled precisely when it is isolated from the multiplication
triples inside U. On the other fibres the choices of signs satisfy a binary
linear system. We solve this system by successive projections over the field
of two elements, and include both points of every isolated fibre.

Thus for odd p there is at most one candidate to compare for each of the
2^(|SL₂|/2) projective supports, with no enumeration of their lifts.
For the exceptional trivial cover in characteristic two we work directly
with the six-element group. The formula is exponential and returns one
extremizer, without predicting a simple asymptotic for its cardinality.

The use of isolated fibres and binary signs builds on observations in the
Left to Solve notes by @anywheredoor.
-/

namespace CentralFibres
open Finset

abbrev F := ZMod 2
abbrev V (G : Type) := G → F
abbrev Row (G : Type) := (V G →ₗ[F] F) × F

section Elimination
variable {G : Type} [Fintype G] [DecidableEq G]

lemma dichotomy (a : F) : a = 0 ∨ a = 1 := by
  exact (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a

/-- Materialize a vector before the next projection. -/
def cache (v : V G) : V G :=
  let s := univ.filter (fun x => v x = 1)
  fun x => if x ∈ s then 1 else 0

lemma cache_eq (v : V G) : cache v = v := by
  ext x
  rcases dichotomy (v x) with h | h <;> simp [cache, h]

structure Frame (G : Type) where
  offset : V G
  lin : V G →ₗ[F] V G

def Frame.out (f : Frame G) (x : V G) : V G := f.offset + f.lin x

def delta (i : G) : V G := Pi.single i 1

def tangent (r : Row G) (v : V G) : V G →ₗ[F] V G where
  toFun x := cache (x - r.1 x • v)
  map_add' x y := by simp only [cache_eq, map_add, add_smul]; abel
  map_smul' a x := by simp [cache_eq, smul_sub, smul_smul]

def adjust (r : Row G) (f : Frame G) (i : G) : Frame G :=
  let v := cache (f.lin (delta i))
  ⟨cache (f.offset + (r.2 - r.1 f.offset) • v), (tangent r v).comp f.lin⟩

lemma adjust_out (r : Row G) (f : Frame G) (i : G) (x : V G) :
    (adjust r f i).out x = f.out x + (r.2 - r.1 (f.out x)) • f.lin (delta i) := by
  simp only [adjust, Frame.out, cache_eq, LinearMap.comp_apply, tangent, LinearMap.coe_mk,
    AddHom.coe_mk, map_add, sub_smul, add_smul]
  abel

def step (order : List G) (r : Row G) (f : Frame G) : Frame G :=
  match order.find? (fun i => decide (r.1 (f.lin (delta i)) = 1)) with
  | some i => adjust r f i
  | none => f

def solve (order : List G) : List (Row G) → Frame G
  | [] => ⟨0, LinearMap.id⟩
  | r :: rs => step order r (solve order rs)

def Valid (rs : List (Row G)) (x : V G) := ∀ r ∈ rs, r.1 x = r.2

omit [Fintype G] [DecidableEq G] in
lemma valid_cons (r : Row G) (rs : List (Row G)) (x : V G) :
    Valid (r :: rs) x ↔ r.1 x = r.2 ∧ Valid rs x := by simp [Valid]

lemma dot_vanish {r : Row G} {f : Frame G}
    (h : ∀ i, r.1 (f.lin (delta i)) ≠ 1) (x : V G) : r.1 (f.lin x) = 0 := by
  have he : x = ∑ i : G, x i • delta i := by
    ext j
    simp [Finset.sum_apply, delta, Pi.single_apply]
  have hz (i : G) : r.1 (f.lin (delta i)) = 0 := (dichotomy _).resolve_right (h i)
  rw [he]
  simp only [map_sum, map_smul, hz, smul_zero, sum_const_zero]

lemma step_fixed {r : Row G} {f : Frame G} {x : V G}
    (order : List G) (hx : f.out x = x) (he : r.1 x = r.2) :
    (step order r f).out x = x := by
  unfold step
  split
  · rw [adjust_out, hx, he, sub_self, zero_smul, add_zero]
  · exact hx

lemma step_out (order : List G) (ho : ∀ i, i ∈ order)
    (r : Row G) (f : Frame G) {z : V G} (hz : f.out z = z) (he : r.1 z = r.2)
    (x : V G) : r.1 ((step order r f).out x) = r.2 ∧
      ∃ y, (step order r f).out x = f.out y := by
  unfold step
  split
  next i hi =>
    have hip : r.1 (f.lin (delta i)) = 1 := by
      have h := List.find?_some hi
      simpa using h
    rw [adjust_out]
    constructor
    · rw [map_add, map_smul, hip, smul_eq_mul, mul_one, add_sub_cancel]
    · refine ⟨x + (r.2 - r.1 (f.out x)) • delta i, ?_⟩
      simp only [Frame.out, map_add, map_smul, add_assoc]
  next h =>
    have h0 (i : G) : r.1 (f.lin (delta i)) ≠ 1 := by
      simpa using (List.find?_eq_none.mp h) i (ho i)
    refine ⟨?_, x, rfl⟩
    rw [← he, ← hz]
    simp only [Frame.out, map_add, dot_vanish h0]

lemma solver (order : List G) (ho : ∀ i, i ∈ order) (rs : List (Row G))
    {z : V G} (hz : Valid rs z) :
    (solve order rs).out z = z ∧ ∀ x, Valid rs ((solve order rs).out x) := by
  induction rs with
  | nil => simp [solve, Frame.out, Valid]
  | cons r rs ih =>
    obtain ⟨he, ht⟩ := (valid_cons _ _ _).mp hz
    obtain ⟨hfix, hall⟩ := ih ht
    rw [solve]
    refine ⟨step_fixed order hfix he, fun x => ?_⟩
    obtain ⟨h₁, y, h₂⟩ := step_out order ho r _ hfix he x
    exact (valid_cons _ _ _).mpr ⟨h₁, h₂.symm ▸ hall y⟩

end Elimination

section Cover
variable {G : Type} [Group G] [HasDistribNeg G] [LinearOrder G]

def expand (A : Finset G) : Finset G := A ∪ A.image Neg.neg

lemma mem_expand {A : Finset G} {g : G} : g ∈ expand A ↔ g ∈ A ∨ -g ∈ A := by
  simp [expand, mem_image, neg_eq_iff_eq_neg]

lemma neg_mem_expand {A : Finset G} {g : G} : -g ∈ expand A ↔ g ∈ expand A := by
  simp only [mem_expand, neg_neg, or_comm]

def coord (x : G) : V G →ₗ[F] F := LinearMap.proj x

def eqns (U : Finset G) : List (Row G) :=
  let l := U.sort (· ≤ ·)
  l.map (fun x => (coord x + coord (-x), 1)) ++
    l.flatMap fun x => (l.filter fun y => x * y ∈ U).map fun y =>
      (coord x + coord y - coord (x * y), 0)

def Legal (U : Finset G) (w : V G) : Prop :=
  (∀ x ∈ U, w x + w (-x) = 1) ∧
  (∀ x ∈ U, ∀ y ∈ U, x * y ∈ U → w x + w y = w (x * y))

lemma rows_iff {U : Finset G} {w : V G} : Valid (eqns U) w ↔ Legal U w := by
  simp [Valid, eqns, Legal, coord, or_imp, forall_and]
  intro _
  constructor
  · intro h x hx y hy hm
    simpa [sub_eq_zero] using h _ _ _ hx _ hy hm rfl rfl
  · rintro h a b x hx y hy hm rfl rfl
    simpa [sub_eq_zero] using h x hx y hy hm

def lonely (U : Finset G) (x : G) : Prop :=
  (∀ y ∈ U, x * y ∉ U ∧ y * x ∉ U) ∧
  ∀ y ∈ U, ∀ z ∈ U, y * z ≠ x

instance (U : Finset G) (x : G) : Decidable (lonely U x) := by
  unfold lonely
  infer_instance

def liftSet (U : Finset G) (w : V G) : Finset G :=
  U.filter fun x => w x = 1 ∨ lonely U x

lemma lift_free {U : Finset G} {w : V G} (hw : Legal U w) :
    IsProductFree (liftSet U w : Set G) := by
  rw [isProductFree_iff]
  intro x hx y hy hz
  obtain ⟨hx, hxw⟩ := mem_filter.mp hx
  obtain ⟨hy, hyw⟩ := mem_filter.mp hy
  obtain ⟨hz, hzw⟩ := mem_filter.mp hz
  have he := hw.2 x hx y hy hz
  have ex := hxw.resolve_right fun h => (h.1 y hy).1 hz
  have ey := hyw.resolve_right fun h => (h.1 x hx).2 hz
  have ez := hzw.resolve_right fun h => h.2 x hx y hy rfl
  rw [ex, ey, ez] at he
  exact (by decide : (1 : F) + 1 ≠ 1) he

def mark (A : Finset G) (x : G) : F :=
  if x ∈ A ∧ (-x ∉ A ∨ x < -x) then 1 else 0

lemma mark_one {A : Finset G} {x : G} (h : mark A x = 1) : x ∈ A := by
  unfold mark at h
  split at h
  · exact (by assumption : x ∈ A ∧ (-x ∉ A ∨ x < -x)).1
  · exact absurd h zero_ne_one

lemma mark_zero {A : Finset G} {x : G} (hx : x ∈ expand A)
    (h : mark A x = 0) : -x ∈ A := by
  by_contra hn
  have hm := (mem_expand.mp hx).resolve_right hn
  simp [mark, hm, hn] at h

lemma mark_legal {A : Finset G} (ha : IsProductFree (A : Set G)) (hne : ∀ x : G, -x ≠ x) :
    Legal (expand A) (mark A) := by
  have hp : ∀ x ∈ A, ∀ y ∈ A, x * y ∉ A := isProductFree_iff.mp ha
  constructor
  · intro x hx
    have he := mem_expand.mp hx
    have hn := hne x
    unfold mark
    rw [neg_neg]
    split_ifs <;> grind
  · intro x hx y hy hz
    rcases dichotomy (mark A x) with ex | ex <;>
      rcases dichotomy (mark A y) with ey | ey <;>
      rcases dichotomy (mark A (x*y)) with ez | ez <;>
      rw [ex,ey,ez] <;> first | decide | skip
    · exact (hp _ (mark_zero hx ex) _ (mark_zero hy ey)
        (by rw [neg_mul, mul_neg, neg_neg]; exact mark_one ez)).elim
    · exact (hp _ (mark_zero hx ex) _ (mark_one ey)
        (by rw [neg_mul]; exact mark_zero hz ez)).elim
    · exact (hp _ (mark_one ex) _ (mark_zero hy ey)
        (by rw [mul_neg]; exact mark_zero hz ez)).elim
    · exact (hp _ (mark_one ex) _ (mark_one ey) (mark_one ez)).elim

lemma double_lonely {A : Finset G} (ha : IsProductFree (A : Set G)) {x : G}
    (hx : x ∈ A) (hn : -x ∈ A) : lonely (expand A) x := by
  have hp : ∀ x ∈ A, ∀ y ∈ A, x * y ∉ A := isProductFree_iff.mp ha
  constructor
  · intro y hy
    rcases mem_expand.mp hy with h | h
    · have h₁ := hp _ hx _ h
      have h₂ := hp _ hn _ h
      have h₃ := hp _ h _ hx
      have h₄ := hp _ h _ hn
      rw [neg_mul] at h₂
      rw [mul_neg] at h₄
      simp [mem_expand, h₁, h₂, h₃, h₄]
    · have h₁ := hp _ hx _ h
      have h₂ := hp _ hn _ h
      have h₃ := hp _ h _ hx
      have h₄ := hp _ h _ hn
      rw [mul_neg] at h₁
      rw [neg_mul, mul_neg, neg_neg] at h₂
      rw [neg_mul] at h₃
      rw [neg_mul, mul_neg, neg_neg] at h₄
      simp [mem_expand, h₁, h₂, h₃, h₄]
  · intro y hy z hz h
    subst x
    rcases mem_expand.mp hy with h₁ | h₁ <;>
      rcases mem_expand.mp hz with h₂ | h₂ <;> apply hp _ h₁ _ h₂ <;>
      first | assumption | (simp only [neg_mul, mul_neg, neg_neg]; assumption)

lemma lift_dominates {A : Finset G} (ha : IsProductFree (A : Set G))
    {w : V G} (hw : Legal (expand A) w) :
    A.card ≤ (liftSet (expand A) w).card := by
  let B := liftSet (expand A) w
  let f (x : G) := if x ∈ B then x else -x
  have hx (x : G) (h : x ∈ A) : x ∈ expand A := mem_expand.mpr (Or.inl h)
  have hd (x : G) (h : x ∈ A) (h' : -x ∈ A) : x ∈ B :=
    mem_filter.mpr ⟨hx x h, Or.inr (double_lonely ha h h')⟩
  refine card_le_card_of_injOn f ?_ ?_
  · intro x h
    change f x ∈ B
    by_cases he : x ∈ B
    · simp [f, he]
    have hp : w x ≠ 1 := fun hh => he (mem_filter.mpr ⟨hx x h, Or.inl hh⟩)
    have hh := hw.1 x (hx x h)
    rw [(dichotomy _).resolve_right hp, zero_add] at hh
    rw [show f x = -x by simp [f, he]]
    exact mem_filter.mpr ⟨neg_mem_expand.mpr (hx x h), Or.inl hh⟩
  · intro x h y k hxy
    change x ∈ A at h
    change y ∈ A at k
    unfold f at hxy
    split_ifs at hxy with e₁ e₂
    · exact hxy
    · exact (e₂ (hd y k (hxy ▸ h))).elim
    · exact (e₁ (hd x h (hxy.symm ▸ k))).elim
    · exact neg_injective hxy

variable [Fintype G]

def orderList (G : Type) [Fintype G] [LinearOrder G] := (univ : Finset G).sort (· ≤ ·)

def signs (U : Finset G) : V G := (solve (orderList G) (eqns U)).out 0

lemma signs_legal {A : Finset G} (ha : IsProductFree (A : Set G)) (hne : ∀ x : G, -x ≠ x) :
    Legal (expand A) (signs (expand A)) := by
  have hv := rows_iff.mpr (mark_legal ha hne)
  exact rows_iff.mp ((solver (orderList G) (by simp [orderList]) _ hv).2 0)

omit [Fintype G] in
lemma expand_lift {U : Finset G} (hu : expand U = U) {w : V G} (hw : Legal U w) :
    expand (liftSet U w) = U := by
  ext x
  rw [mem_expand]
  constructor
  · intro h
    rw [← hu, mem_expand]
    exact h.imp (fun e => (mem_filter.mp e).1) (fun e => (mem_filter.mp e).1)
  · intro hx
    rcases dichotomy (w x) with he | he
    · have h := hw.1 x hx
      rw [he, zero_add] at h
      have hn : -x ∈ U := by
        rw [← hu, mem_expand, neg_neg]
        exact Or.inr hx
      exact Or.inr (mem_filter.mpr ⟨hn, Or.inl h⟩)
    · exact Or.inl (mem_filter.mpr ⟨hx, Or.inl he⟩)

/-- Feasibility of a projective support is exactly the success of the binary solver. -/
theorem support_criterion (U : Finset G) (hu : expand U = U) (hn : ∀ x : G, -x ≠ x) :
    (∃ A : Finset G, IsProductFree (A : Set G) ∧ expand A = U) ↔ Legal U (signs U) := by
  constructor
  · rintro ⟨A, ha, rfl⟩
    exact signs_legal ha hn
  · intro h
    exact ⟨liftSet U (signs U), lift_free h, expand_lift hu h⟩

omit [Fintype G] in
/-- Every extremizer has all its isolated fibres doubled. -/
theorem extremal_form {A : Finset G}
    (ha : MaximalFor (IsProductFree (M := G)) Set.ncard (A : Set G))
    (hn : ∀ x : G, -x ≠ x) :
    A = liftSet (expand A) (mark A) := by
  have hsub : A ⊆ liftSet (expand A) (mark A) := by
    intro x hx
    refine mem_filter.mpr ⟨mem_expand.mpr (Or.inl hx), ?_⟩
    by_cases hh : -x ∈ A
    · exact Or.inr (double_lonely ha.1 hx hh)
    · exact Or.inl (by simp [mark, hx, hh])
  have hk := ha.2 (lift_free (mark_legal ha.1 hn)) (by
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact card_le_card hsub)
  rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at hk
  exact eq_of_subset_of_card_le hsub hk

instance (U : Finset G) (w : V G) : Decidable (Legal U w) := by
  unfold Legal
  infer_instance

def candidate (U : Finset G) : Finset G :=
  if (-1 : G) = 1 then
    if ∀ x ∈ U, ∀ y ∈ U, x * y ∉ U then U else ∅
  else
    let w := signs U
    if Legal U w then liftSet U w else ∅

lemma candidate_free (U : Finset G) : IsProductFree (candidate U : Set G) := by
  unfold candidate
  split
  · split
    · exact isProductFree_iff.mpr (by assumption)
    · simp [isProductFree_iff]
  · dsimp only
    split
    · apply lift_free; assumption
    · simp [isProductFree_iff]

lemma candidate_dominates {A : Finset G} (ha : IsProductFree (A : Set G)) :
    A.card ≤ (candidate (expand A)).card := by
  unfold candidate
  split
  next h =>
    have e (g : G) : -g = g := by simpa using congrArg (fun a : G => a * g) h
    have he : expand A = A := by ext g; simp [mem_expand, e]
    have hp : ∀ x ∈ A, ∀ y ∈ A, x * y ∉ A := isProductFree_iff.mp ha
    rw [he, if_pos hp]
  next h =>
    have hn (g : G) : -g ≠ g := fun hg => h (mul_right_cancel (show (-1 : G) * g = 1 * g by
      simpa using hg))
    have hv := signs_legal ha hn
    dsimp only
    rw [if_pos hv]
    exact lift_dominates ha hv

def transversal (G : Type) [Group G] [HasDistribNeg G] [LinearOrder G] [Fintype G] : Finset G :=
  univ.filter (fun x => x ≤ -x)

lemma transversal_half (hn : (-1 : G) ≠ 1) :
    2 * (transversal G).card = Fintype.card G := by
  let R := transversal G
  have hu : R ∪ R.image Neg.neg = univ := by
    apply eq_univ_of_forall
    intro x
    change x ∈ expand R
    simpa [mem_expand, R, transversal] using le_total x (-x)
  have hd : Disjoint R (R.image Neg.neg) := by
    rw [disjoint_left]
    intro x hx hm
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hm
    have h₁ : -y ≤ - -y := (mem_filter.mp hx).2
    have h₂ : y ≤ -y := (mem_filter.mp hy).2
    rw [neg_neg] at h₁
    exact hn (mul_right_cancel (show (-1 : G) * y = 1 * y by simpa using le_antisymm h₁ h₂))
  have hc := congrArg Finset.card hu
  rw [card_union_of_disjoint hd, card_image_of_injective _ neg_injective, card_univ] at hc
  rwa [two_mul]

lemma reps_cover (A : Finset G) :
    expand (((transversal G).sort (· ≤ ·)).filter (fun x => x ∈ expand A)).toFinset = expand A := by
  ext x
  rw [mem_expand]
  simp only [List.mem_toFinset, List.mem_filter, transversal, Finset.mem_sort, mem_filter,
    mem_univ, true_and, decide_eq_true_eq, neg_neg, neg_mem_expand]
  exact ⟨by tauto, fun h => (le_total x (-x)).imp (fun e => ⟨e,h⟩) (fun e => ⟨e,h⟩)⟩

/-- Depth-first recursion on the projective supports. -/
def scan (A : Finset G) : List G → Finset G
  | [] => candidate (expand A)
  | g :: gs =>
    let a := scan A gs
    let b := scan (insert g A) gs
    if a.card ≤ b.card then b else a

lemma scan_free (A : Finset G) (l : List G) : IsProductFree (scan A l : Set G) := by
  induction l generalizing A with
  | nil => exact candidate_free _
  | cons g gs ih =>
    rw [scan]
    split <;> exact ih _

lemma scan_ge (B A : Finset G) (l : List G) :
    (candidate (expand (A ∪ (l.filter fun x => x ∈ B).toFinset))).card ≤ (scan A l).card := by
  induction l generalizing A with
  | nil => simp [scan]
  | cons g gs ih =>
    rw [scan]
    by_cases h : g ∈ B
    · have he : A ∪ ((g :: gs).filter fun x => x ∈ B).toFinset =
          insert g A ∪ (gs.filter fun x => x ∈ B).toFinset := by
        ext x
        simp [h]
      rw [he]
      have := ih (insert g A)
      split <;> omega
    · rw [List.filter_cons_of_neg (by simpa using h)]
      have := ih A
      split <;> omega

def best (G : Type) [Group G] [HasDistribNeg G] [LinearOrder G] [Fintype G] : Finset G :=
  scan ∅ ((transversal G).sort (· ≤ ·))

theorem optimal :
    MaximalFor (IsProductFree (M := G)) Set.ncard (best G : Set G) := by
  refine ⟨scan_free _ _, ?_⟩
  intro T hT _
  classical
  let A := T.toFinset
  have he : (A : Set G) = T := Set.coe_toFinset T
  have ha : IsProductFree (A : Set G) := he.symm ▸ hT
  have hb := scan_ge (expand A) ∅ ((transversal G).sort (· ≤ ·))
  rw [empty_union, reps_cover] at hb
  rw [← he, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact (candidate_dominates ha).trans hb

end Cover

open scoped MatrixGroups

def encode (p : ℕ) [Fact p.Prime] (g : SL(2, ZMod p)) : ℕ :=
  Nat.pair (Nat.pair (g 0 0).val (g 0 1).val) (Nat.pair (g 1 0).val (g 1 1).val)

lemma encode_inj (p : ℕ) [Fact p.Prime] : Function.Injective (encode p) := by
  intro g h he
  simp only [encode, Nat.pair_eq_pair] at he
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  apply ZMod.val_injective p
  fin_cases i <;> fin_cases j
  · exact he.1.1
  · exact he.1.2
  · exact he.2.1
  · exact he.2.2

end CentralFibres

open scoped MatrixGroups
open CentralFibres

def OMA.answer (p : ℕ) : Finset SL(2, ZMod p) :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    letI : LinearOrder SL(2, ZMod p) := LinearOrder.lift' (encode p) (encode_inj p)
    best SL(2, ZMod p)
  else ∅

theorem OMA.solution :
    Green5.green_5.variants.sl_two.answer = OMA.answer →
      type_of% @Green5.green_5.variants.sl_two := by
  intro h
  rw [h]
  intro p hp
  dsimp only
  rw [OMA.answer, dif_pos hp.out]
  let : LinearOrder SL(2, ZMod p) := LinearOrder.lift' (encode p) (encode_inj p)
  exact optimal
