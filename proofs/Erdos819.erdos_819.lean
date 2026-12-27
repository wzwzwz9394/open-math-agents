import FormalConjectures.ErdosProblems.«819»
import Mathlib

/-
Erdős Problem 819: f(N) ~ N/2.

THIS FILE IS A PORT, NOT NEW MATHEMATICS. The proof and all of its ideas are the work of others:

* Discovery Lab, An asymptotic solution to Erdős Problem 819 (research manuscript v1.1.1, 13 December 2026).
  Lean 4.19 source: https://github.com/yukari-C-byte/erdos-problem-819
  at commit df4fa1527bdb4d3989f414476bf090aad1dd6de7 (Final, Limit, Seed819, Combine819, Slots819, Tracks, Phase, Base,
  Model and ROCore/). Its credits say that Codex developed the argument and wrote the Lean formalization, under human
  supervision. Licence of the Lean code: Apache License 2.0.
* GPT Astra, Discovery Lab, A Continuous Variational Principle for Restricted Additive 2-Bases, v1.1.0.
  https://github.com/yukari-C-byte/restricted-additive-2-bases at commit e8da321f8ee2505bd352d2613b3c4c3cf797f0ca:
  the 35 modules Model and ROCore/ below. Licence of the Lean code: Apache License 2.0. Discovery Lab edited only
  comments in Blocks, Discount, FactorialTransfer, Operators, Recovery, Specialization and Transfer for Problem 819.
* The adaptation to Lean 4.35, which this file was made from:
  https://github.com/1337isnot1337/solved-conjectures (OpenAI Codex and Cinna Davis)
  at commit 22e8e8ad5f4983c021c93b12064fa26b7173b377, folder lean/, root lean/Conjectures/Erdos819Final.lean.
  Its 43 Erdos819 modules are marked Apache-2.0 there (lean/LICENSE-formalpedia).

Apache License 2.0: http://www.apache.org/licenses/LICENSE-2.0

Earlier announcement: Cinna Davis announced the same asymptotic formula and published a candidate proof on
11 December 2026, before the first release of the Discovery Lab paper, as that paper itself notes:
https://itsdavis.com/solved-conjectures/results/erdos-819-quasi-sidon/sharp/

Changes made for this file:
* the 43 modules are joined in dependency order, each in its own section, with import lines and per-file headers removed;
* names back-ported from Lean 4.35 / newer Mathlib to Lean 4.33.1 (if_pos, if_neg, dif_pos, Finset.prod_le_prod and
  Finset.prod_le_prod'), seven definitions marked noncomputable, and two occurrences of 0<i respaced as 0 < i, because
  they did not parse on this version;
* the last section (OMA.answer, E819.site_f_eq, E819.site_isEquivalent, OMA.solution) is new and only links
  E819.limit_f to the statement of formal-conjectures.
-/

/- ### ROCore/Universal.lean -/

section

/-! Verified components of theorem U.  Endpoints can be taken to be the
positive-probability refined roles.  No existence of a high-density table is
assumed or concluded here. -/
namespace ROCore.Universal

section SingerOrders

/-- An explicit tower of powers of three. Its Singer orders supply both
the odd base modulus and arbitrarily many pairwise coprime private moduli. -/
def fieldSize (i : ℕ) := 3 ^ (3 ^ i)
def singerOrder (i : ℕ) := (fieldSize i)^2 + fieldSize i + 1

theorem fieldSize_succ (i : ℕ) : fieldSize (i+1) = (fieldSize i)^3 := by
  simp only [fieldSize, pow_succ 3 i, pow_mul]

theorem fieldSize_gt_index (i : ℕ) : i < fieldSize i :=
  (Nat.lt_pow_self (by decide : 1 < 3)).trans (Nat.lt_pow_self (by decide : 1 < 3))

private theorem fieldSize_mod_three (i : ℕ) : fieldSize i % 3 = 0 := by
  induction i with
  | zero => decide
  | succ i ih => rw [fieldSize_succ, pow_succ]; simp [Nat.mul_mod, ih]

theorem singerOrder_mod_three (i : ℕ) : singerOrder i % 3 = 1 := by
  simp [singerOrder, pow_two, Nat.add_mod, Nat.mul_mod, fieldSize_mod_three]

theorem singerOrder_odd (i : ℕ) : singerOrder i % 2 = 1 := by
  have h : fieldSize i % 2 = 0 ∨ fieldSize i % 2 = 1 := by omega
  rcases h with h | h <;> simp [singerOrder, pow_two, Nat.add_mod, Nat.mul_mod, h]

private theorem singerOrder_gt_three (i : ℕ) : 3 < singerOrder i := by
  have h : 3 ≤ fieldSize i := Nat.le_self_pow (by exact pow_ne_zero _ (by decide) : 3^i ≠ 0) 3
  unfold singerOrder
  omega

private theorem later_size_mod (i j : ℕ) (hij : i < j) :
    fieldSize j % singerOrder i = 1 := by
  have hbig := singerOrder_gt_three i
  have hsmall : 1 % singerOrder i = 1 := Nat.mod_eq_of_lt (by omega)
  induction j with
  | zero => omega
  | succ j ih =>
    rw [fieldSize_succ]
    rcases Nat.eq_or_lt_of_le (by omega : i ≤ j) with rfl | h
    · obtain ⟨a, ha⟩ : ∃ a, fieldSize i = a+1 := ⟨fieldSize i - 1, by
        have := fieldSize_gt_index i
        omega⟩
      have hfac : fieldSize i ^ 3 = 1 + a * singerOrder i := by
        simp only [singerOrder, ha]
        ring1
      rw [hfac, Nat.add_mul_mod_self_right, hsmall]
    · have hmod := ih h
      simp [pow_succ, Nat.mul_mod, hmod, hsmall]

theorem singerOrder_coprime (i j : ℕ) (hij : i < j) :
    Nat.gcd (singerOrder i) (singerOrder j) = 1 := by
  have hbig := singerOrder_gt_three i
  have hsmall (a : ℕ) (ha : a ≤ 3) : a % singerOrder i = a := Nat.mod_eq_of_lt (by omega)
  have hmod : singerOrder j % singerOrder i = 3 := by
    change (fieldSize j ^ 2 + fieldSize j + 1) % singerOrder i = 3
    simp [pow_two, Nat.add_mod, Nat.mul_mod, later_size_mod i j hij, hsmall 1,
      hsmall 2, hsmall 3]
  rw [Nat.gcd_rec, hmod, Nat.gcd_rec, singerOrder_mod_three]
  decide

/-- One cyclic phase parametrizes every assignment to every factor of an
arbitrary finite consecutive segment of the tower, preserving group addition. -/
noncomputable def phaseCRT (start count : ℕ) :
    ZMod (∏ i : Fin count, singerOrder (start+i.val)) ≃+*
      ((i : Fin count) → ZMod (singerOrder (start+i.val))) := by
  apply ZMod.prodEquivPi
  intro i j hij
  have hv : i.val ≠ j.val := by exact fun he => hij (Fin.ext he)
  by_cases h : i.val < j.val
  · exact singerOrder_coprime _ _ (by omega)
  · exact Nat.Coprime.symm (singerOrder_coprime _ _ (show start+j.val < start+i.val by omega))

end SingerOrders

section ConditionalFiber

/-- Bounded representative tests for x+y=t and x-y=d in a cyclic group of
odd order. Each disjunction accounts for all possible wraps, including zero. -/
def HasSum {n : ℕ} (t x y : Fin n) : Prop :=
  x.val + y.val = t.val ∨ x.val + y.val = t.val + n

def HasDifference {n : ℕ} (d x y : Fin n) : Prop :=
  x.val = y.val + d.val ∨ x.val + n = y.val + d.val

private theorem halfPhase (m : ℕ) (t d : Fin (2*m+1)) :
    ∃ x : Fin (2*m+1), 2*x.val = t.val+d.val ∨
      2*x.val = t.val+d.val+(2*m+1) ∨ 2*x.val+(2*m+1) = t.val+d.val := by
  have ht := t.isLt
  have hd := d.isLt
  by_cases he : (t.val+d.val)%2 = 0
  · exact ⟨⟨(t.val+d.val)/2, by omega⟩, Or.inl (by dsimp; omega)⟩
  · by_cases hlo : t.val+d.val < 2*m+1
    · exact ⟨⟨(t.val+d.val+(2*m+1))/2, by omega⟩, Or.inr (Or.inl (by dsimp; omega))⟩
    · exact ⟨⟨(t.val+d.val-(2*m+1))/2, by omega⟩, Or.inr (Or.inr (by dsimp; omega))⟩

/-- For *each* full local sum t, every difference d has one ordered
representation. This gives uniform conditional difference for two uniform
endpoints at an active deletion coordinate, including t = 0. -/
theorem unique_pair_of_sum_difference (m : ℕ) (t d : Fin (2*m+1)) :
    ∃! p : Fin (2*m+1) × Fin (2*m+1), HasSum t p.1 p.2 ∧ HasDifference d p.1 p.2 := by
  have ht := t.isLt
  have hd := d.isLt
  obtain ⟨x, hx⟩ := halfPhase m t d
  have hxlt := x.isLt
  let z := if x.val ≤ t.val then t.val - x.val else t.val + (2*m+1) - x.val
  have hz : z < 2*m+1 := by dsimp [z]; split <;> omega
  let y : Fin (2*m+1) := ⟨z,hz⟩
  have hsum : HasSum t x y := by
    change x.val + z = t.val ∨ x.val + z = t.val + (2*m+1)
    dsimp [z]
    split <;> omega
  have hdiff : HasDifference d x y := by
    change x.val = z+d.val ∨ x.val + (2*m+1) = z+d.val
    dsimp [z]
    split <;> omega
  refine ⟨(x,y), ⟨hsum, hdiff⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨hs, hh⟩
  have ha := a.isLt
  have hb := b.isLt
  have hy := y.isLt
  change HasSum t a b at hs
  change HasDifference d a b at hh
  unfold HasSum at hsum hs
  unfold HasDifference at hdiff hh
  apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

end ConditionalFiber

section DeleteMask

/-- The local deletion test sees at most d(d+1)/2 sums of a d-element
set. This uses only commutativity and works with repeated representations. -/
theorem twice_self_sum_card_le {A : Type*} [AddCommSemigroup A] [DecidableEq A]
    (s : Finset A) :
    2 * ((s ×ˢ s).image (fun p => p.1+p.2)).card ≤ s.card * (s.card+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let old := (s ×ˢ s).image fun p => p.1+p.2
    let fresh := (insert a s).image fun y => a+y
    have hsub : ((insert a s ×ˢ insert a s).image (fun p => p.1+p.2)) ⊆ old ∪ fresh := by
      intro z hz
      obtain ⟨⟨x,y⟩, hp, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
      change x ∈ insert a s at hx
      change y ∈ insert a s at hy
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,hy,rfl⟩)
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,
          add_comm _ _⟩)
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le old fresh)
    have hfresh : fresh.card ≤ (insert a s).card := Finset.card_image_le
    change 2 * old.card ≤ _ at ih
    rw [Finset.card_insert_of_notMem ha] at hfresh ⊢
    have hid : (s.card+1)*(s.card+1+1) = s.card*(s.card+1)+2*(s.card+1) := by ring1
    omega

/-- Uniform constant used for a single private deletion coordinate, in
integer arithmetic so the estimate needs no floating-point rounding. -/
theorem three_fifths_mask {A : Type*} [AddCommSemigroup A] [DecidableEq A]
    (q : ℕ) (hq : 10 ≤ q) (D : Finset A) (hD : D.card = q+1) :
    5 * ((D ×ˢ D).image (fun p => p.1+p.2)).card ≤ 3*(q^2+q+1) := by
  have hc := twice_self_sum_card_le D
  rw [hD] at hc
  obtain ⟨k,rfl⟩ : ∃ k, q = 10+k := ⟨q-10,by omega⟩
  have hid : 5*((10+k+1)*(10+k+1+1))+(k^2+11*k+6) = 6*((10+k)^2+(10+k)+1) := by ring1
  omega

end DeleteMask

section PrivateBlocks

variable {B I R X H : Type*} [Add H]

/-- For each base sum and pair of matching edges, retain the projection to the
whole private block (all k coordinates). The two endpoints of one edge are
specified by their base roles. -/
structure Table (B I R X H : Type*) [Add H] where
  base : X → R
  phase : X → H
  short : B → I → R
  long : B → I → R
  LocalPhase : B → I → I → Type*
  project : (b : B) → (i j : I) → H → LocalPhase b i j

variable (T : Table B I R X H)

/-- Two shorts conflict if their possible completions to long endpoints
have equal sums in their private block. The predicate is frozen across
all full targets. Only the projection of the sums is compared. -/
def Conflict (x y : X) : Prop :=
  ∃ (b : B) (i j : I), i ≠ j ∧ T.base x = T.short b i ∧ T.base y = T.short b j ∧
    ∃ (v w : X), T.base v = T.long b i ∧ T.base w = T.long b j ∧
      T.project b i j (T.phase x + T.phase v) = T.project b i j (T.phase y + T.phase w)

def Adj (x y : X) : Prop :=
  T.base x ≠ T.base y ∧ ¬ Conflict T x y ∧ ¬ Conflict T y x

theorem adj_symm {x y : X} (h : Adj T x y) : Adj T y x :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

theorem adj_irrefl (x : X) : ¬ Adj T x x :=
  fun h => h.1 rfl

/-- Short endpoints admitting an actual completion at this one full target.
Using this subset of the paper's selected shorts suffices to hit every
matching representation. No intersection over target real coordinates is used. -/
def Selected (b : B) (t : H) (x : X) : Prop :=
  ∃ (i : I) (y : X), T.base x = T.short b i ∧ T.base y = T.long b i ∧
    T.phase x + T.phase y = t

theorem selected_independent {b : B} {t : H} {x y : X}
    (hx : Selected T b t x) (hy : Selected T b t y) : ¬ Adj T x y := by
  obtain ⟨i, v, hxi, hvi, hv⟩ := hx
  obtain ⟨j, w, hyj, hwj, hw⟩ := hy
  intro hedge
  have hij : i ≠ j := by
    rintro rfl
    exact hedge.1 (hxi.trans hyj.symm)
  exact hedge.2.1 ⟨b, i, j, hij, hxi, hyj, v, w, hvi, hwj,
    congrArg (T.project b i j) (hv.trans hw.symm)⟩

theorem match_hits_exactly_one {b : B} {t : H} {x y : X} {i : I}
    (hx : T.base x = T.short b i) (hy : T.base y = T.long b i)
    (hsum : T.phase x + T.phase y = t) (hedge : Adj T x y) :
    Selected T b t x ∧ ¬ Selected T b t y := by
  have hs : Selected T b t x := ⟨i, y, hx, hy, hsum⟩
  exact ⟨hs, fun h => selected_independent T hs h hedge⟩

end PrivateBlocks

namespace FiberMass

/-- One atom in a private coordinate's finite law of the two endpoints.
The flags record the requested local sum and membership in each block's
local deletion mask. Set the mask to true outside the block. -/
structure Atom (B : Type*) where
  mass : ℕ
  sumHit : Bool
  mask : B → Bool

variable {B : Type*}

def join (a b : Atom B) : Atom B :=
  ⟨a.mass*b.mass, a.sumHit && b.sumHit, fun h => a.mask h && b.mask h⟩

def joint (rows : List (List (Atom B))) : List (Atom B) :=
  match rows with
  | [] => [⟨1,true,fun _ => true⟩]
  | row :: rest => row.flatMap fun x => (joint rest).map (join x)

def weight (f : Atom B → ℕ) (xs : List (Atom B)) := (xs.map f).sum

def fiber (a : Atom B) : ℕ := if a.sumHit then a.mass else 0

def loss (h : B) (a : Atom B) : ℕ := if a.sumHit && a.mask h then a.mass else 0

private theorem weight_append (f : Atom B → ℕ) (xs ys : List (Atom B)) :
    weight f (xs ++ ys) = weight f xs + weight f ys := by simp [weight]

private theorem weight_map_join (f : Atom B → ℕ) (hm : ∀ x y, f (join x y) = f x * f y)
    (x : Atom B) (ys : List (Atom B)) :
    weight f (ys.map (join x)) = f x * weight f ys := by
  induction ys with
  | nil => simp [weight]
  | cons y ys ih => simpa [weight, hm, Nat.mul_add] using congrArg (f x*f y + ·) ih

private theorem weight_step (f : Atom B → ℕ) (hm : ∀ x y, f (join x y) = f x * f y)
    (xs ys : List (Atom B)) :
    weight f (xs.flatMap fun x => ys.map (join x)) = weight f xs * weight f ys := by
  induction xs with
  | nil => simp [weight]
  | cons x xs ih =>
    rw [List.flatMap_cons, weight_append, weight_map_join f hm, ih]
    simp [weight, Nat.add_mul]

private theorem fiber_join (x y : Atom B) : fiber (join x y) = fiber x * fiber y := by
  cases h : x.sumHit <;> cases k : y.sumHit <;> simp [join,fiber,h,k]

private theorem loss_join (h : B) (x y : Atom B) : loss h (join x y) = loss h x * loss h y := by
  cases a : x.sumHit <;> cases b : y.sumHit <;> cases c : x.mask h <;> cases d : y.mask h <;>
    simp [join,loss,a,b,c,d]

/-- The unnormalized weight at each fixed full sum factors exactly. -/
theorem joint_fiber (rows : List (List (Atom B))) :
    weight fiber (joint rows) = (rows.map (weight fiber)).prod := by
  induction rows with
  | nil => simp [joint,weight,fiber]
  | cons row rest ih => simp [joint,weight_step fiber fiber_join,ih]

/-- The numerator of conditional loss factors over coordinates even with
nonuniform or zero-mass atoms and at exceptional high-multiplicity sums. -/
theorem joint_loss (h : B) (rows : List (List (Atom B))) :
    weight (loss h) (joint rows) = (rows.map (weight (loss h))).prod := by
  induction rows with
  | nil => simp [joint,weight,loss]
  | cons row rest ih => simp [joint,weight_step (loss h) (loss_join h),ih]

private theorem weight_loss_le (h : B) (row : List (Atom B)) :
    weight (loss h) row ≤ weight fiber row := by
  induction row with
  | nil => simp [weight]
  | cons a row ih =>
    change loss h a + weight (loss h) row ≤ fiber a + weight fiber row
    apply Nat.add_le_add _ ih
    cases x : a.sumHit <;> cases y : a.mask h <;> simp [loss,fiber,x,y]

/-- A tagged coordinate marks whether this block uses it. Records in a
tagged row must satisfy the single-coordinate 3/5 estimate at this target.
Other coordinates may have any law. -/
theorem block_loss_bound (h : B) (rows : List (Bool × List (Atom B)))
    (hlocal : ∀ c ∈ rows, c.1 = true → 5*weight (loss h) c.2 ≤ 3*weight fiber c.2) :
    5^(rows.countP Prod.fst) * weight (loss h) (joint (rows.map Prod.snd)) ≤
    3^(rows.countP Prod.fst) * weight fiber (joint (rows.map Prod.snd)) := by
  rw [joint_loss, joint_fiber]
  induction rows with
  | nil => simp
  | cons c rest ih =>
    have hrest := ih (fun d hd => hlocal d (List.mem_cons_of_mem _ hd))
    rcases c with ⟨active,row⟩
    cases active with
    | false =>
      simpa [List.countP_cons, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul (weight_loss_le h row) hrest
    | true =>
      have hc := hlocal (true,row) (by simp) rfl
      simpa [List.countP_cons, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
        Nat.mul_le_mul hc hrest

def survive (blocks : List B) (a : Atom B) : ℕ :=
  if a.sumHit && !(blocks.any a.mask) then a.mass else 0

private theorem union_step (h : B) (blocks : List B) (xs : List (Atom B)) :
    weight (survive blocks) xs ≤ weight (survive (h::blocks)) xs + weight (loss h) xs := by
  induction xs with
  | nil => simp [weight]
  | cons a xs ih =>
    have hp : survive blocks a ≤ survive (h::blocks) a + loss h a := by
      cases x : a.sumHit <;> cases y : a.mask h <;> cases z : blocks.any a.mask <;>
        simp [survive,loss,x,y,z]
    change survive blocks a + weight (survive blocks) xs ≤ survive (h::blocks) a + weight (survive (h::blocks)) xs + (loss h a + weight (loss h) xs)
    omega

private theorem union_bound (blocks : List B) (xs : List (Atom B)) :
    weight fiber xs ≤ weight (survive blocks) xs + (blocks.map (fun h => weight (loss h) xs)).sum := by
  induction blocks with
  | nil =>
    have he : survive ([] : List B) = fiber := by funext a; simp [survive,fiber]
    simp [he]
  | cons h blocks ih =>
    have := union_step h blocks xs
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem scaled_sum_bound (P U : ℕ) (g : B → ℕ) (bs : List B)
    (hg : ∀ h ∈ bs, P * g h ≤ U) : P * (bs.map g).sum ≤ bs.length * U := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hr := ih (fun h hh => hg h (List.mem_cons_of_mem _ hh))
    have hb := hg b (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.one_mul]
    omega

/-- For a specified complete sum vector, choose flags for that vector's
coordinate fibers, and mark each block's k active coordinates. The surviving
weight satisfies 5^k total ≤ 5^k retained + F 3^k total for that very target.
No independence of different blocks is assumed or needed. -/
theorem target_retention (blocks : List B) (rows : List ((B → Bool) × List (Atom B))) (k : ℕ)
    (hcount : ∀ h ∈ blocks,
      ((rows.map fun c => (c.1 h, c.2)).countP Prod.fst) = k)
    (hlocal : ∀ h ∈ blocks, ∀ c ∈ rows, c.1 h = true →
      5 * weight (loss h) c.2 ≤ 3 * weight fiber c.2) :
    let xs := joint (rows.map Prod.snd)
    5^k * weight fiber xs ≤ 5^k * weight (survive blocks) xs +
      blocks.length * (3^k * weight fiber xs) := by
  let xs := joint (rows.map Prod.snd)
  have hblock (h : B) (hb : h ∈ blocks) : 5^k * weight (loss h) xs ≤ 3^k * weight fiber xs := by
    have he := block_loss_bound h (rows.map fun c => (c.1 h,c.2)) (by
      intro c hc
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
      exact hlocal h hb z hz)
    rw [hcount h hb] at he
    simpa [xs,List.map_map,Function.comp_def] using he
  have hsum := scaled_sum_bound _ _ _ blocks hblock
  have hub := Nat.mul_le_mul_left (5^k) (union_bound blocks xs)
  rw [Nat.mul_add] at hub
  exact hub.trans (Nat.add_le_add_left hsum _)

end FiberMass

section Orientation
open Finset
open scoped BigOperators

variable {X A : Type*} [AddCommMonoid A]

/-- A symmetric weight can include the iid product weight and the indicator
of the requested full phase sum. Each surviving edge carries that weight in
both orientations. The right side counts it once, from the selected endpoint.
The same independent set is used throughout the double sum. -/
theorem ordered_eq_twice_oriented (s : Finset X) (edge : X → X → Prop)
    [DecidableRel edge] (sel : X → Prop) [DecidablePred sel]
    (w : X → X → A) (hsym : ∀ x y, edge x y ↔ edge y x)
    (hw : ∀ x y, w x y = w y x)
    (hind : ∀ x y, sel x → sel y → ¬ edge x y) :
    (∑ x ∈ s, ∑ y ∈ s, if edge x y ∧ (sel x ∨ sel y) then w x y else 0) =
    (∑ x ∈ s, ∑ y ∈ s, if edge x y ∧ sel x ∧ ¬sel y then w x y else 0) +
    (∑ x ∈ s, ∑ y ∈ s, if edge x y ∧ sel x ∧ ¬sel y then w x y else 0) := by
  classical
  let f := fun x y => if edge x y ∧ sel x ∧ ¬sel y then w x y else 0
  have pointwise (x y : X) :
      (if edge x y ∧ (sel x ∨ sel y) then w x y else 0) = f x y + f y x := by
    by_cases he : edge x y <;> by_cases hx : sel x <;> by_cases hy : sel y
    all_goals first | exact (hind x y hx hy he).elim | simp [f, ← hsym x y, he, hx, hy, hw y x]
  calc
    _ = ∑ x ∈ s, ∑ y ∈ s, (f x y + f y x) := by simp_rw [pointwise]
    _ = (∑ x ∈ s, ∑ y ∈ s, f x y) + (∑ x ∈ s, ∑ y ∈ s, f y x) := by
      simp_rw [sum_add_distrib]
    _ = _ := congrArg ((∑ x ∈ s, ∑ y ∈ s, f x y) + ·) sum_comm

end Orientation

end ROCore.Universal

end

/- ### ROCore/PhaseTable.lean -/

section

/-! Concrete roles, supports, graph and target-independent iid endpoint law. -/
namespace ROCore.PhaseTable
open Finset
open scoped BigOperators

/-- The redundant ordered blocks include every pair of oriented disjoint base edges.
There is no target parameter in the graph. -/
abbrev Block (R : Type*) := {p : (R × R) × (R × R) //
  p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2 ∧ p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2 ∧
  p.1.2 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2}

abbrev Index (R : Type*) (k : ℕ) := Block R × Fin k

variable {R : Type*} [Fintype R] [DecidableEq R] [AddCommGroup R] {k : ℕ}
variable {Q : Index R k → ℕ} [∀ i, NeZero (Q i)]

abbrev Priv (Q : Index R k → ℕ) := (j : Index R k) → ZMod (Q j)
abbrev Full (Q : Index R k → ℕ) := R × Priv Q

def support (D : ∀ i, Finset (ZMod (Q i))) (r : R) (i : Index R k) : Finset (ZMod (Q i)) :=
  if r = i.1.val.1.2 then D i else if r = i.1.val.2.2 then (D i).image Neg.neg else univ

noncomputable def box (D : ∀ i, Finset (ZMod (Q i))) (r : R) : Finset (Priv Q) := by
  classical exact Fintype.piFinset (support D r)

omit [AddCommGroup R] in
theorem box_nonempty (D : ∀ i, Finset (ZMod (Q i))) (hD : ∀ i, (D i).Nonempty)
    (r : R) : (box D r).Nonempty := by
  classical
  have h (i : Index R k) : (support D r i).Nonempty := by
    unfold support
    split_ifs
    · exact hD i
    · exact (hD i).image _
    · exact univ_nonempty
  exact ⟨fun i => (h i).choose, Fintype.mem_piFinset.mpr fun i => (h i).choose_spec⟩

/-- Choose the base uniformly, then choose uniformly from its private
coordinate box. This gives equal weight to every actual clone of a base. -/
noncomputable def mass (D : ∀ i, Finset (ZMod (Q i))) (x : Full Q) : ℚ := by
  classical exact if x.2 ∈ box D x.1 then (Fintype.card R : ℚ)⁻¹ * ((box D x.1).card : ℚ)⁻¹ else 0

omit [AddCommGroup R] in
theorem mass_nonneg (D : ∀ i, Finset (ZMod (Q i))) (x : Full Q) : 0 ≤ mass D x := by
  classical
  unfold mass
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  · exact le_rfl

theorem mass_sum_one (D : ∀ i, Finset (ZMod (Q i))) (hD : ∀ i, (D i).Nonempty) :
    ∑ x : Full Q, mass D x = 1 := by
  classical
  have hr : (Fintype.card R : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hx (r : R) : ∑ v : Priv Q, mass D (r,v) = (Fintype.card R : ℚ)⁻¹ := by
    have hb : ((box D r).card : ℚ) ≠ 0 := by exact_mod_cast (box_nonempty D hD r).card_pos.ne'
    simp [mass,Finset.sum_ite_mem, nsmul_eq_mul, mul_left_comm, hb]
  rw [Fintype.sum_prod_type]
  simp [hx, nsmul_eq_mul, hr]

def Mask (D : ∀ i, Finset (ZMod (Q i))) (i : Index R k) (u v : ZMod (Q i)) : Prop :=
  ∃ d ∈ D i, ∃ e ∈ D i, u-v = -(d+e)

def Kills (D : ∀ i, Finset (ZMod (Q i))) (P : Block R) (x y : Full Q) : Prop :=
  x.1 = P.val.1.1 ∧ y.1 = P.val.2.1 ∧ ∀ j : Fin k, Mask D (P,j) (x.2 (P,j)) (y.2 (P,j))

def Adj (D : ∀ i, Finset (ZMod (Q i))) (x y : Full Q) : Prop :=
  x.1 ≠ y.1 ∧ (∀ P, ¬ Kills D P x y) ∧ ∀ P, ¬ Kills D P y x

omit [Fintype R] [DecidableEq R] [AddCommGroup R] [∀ i, NeZero (Q i)] in
theorem adj_symm (D : ∀ i, Finset (ZMod (Q i))) {x y : Full Q} (h : Adj D x y) : Adj D y x :=
  ⟨h.1.symm,h.2.2,h.2.1⟩

/-- Membership tests the actual complementary phase vector in its legal box. -/
def Select (D : ∀ i, Finset (ZMod (Q i))) (rank : R ↪ ℕ) (t x : Full Q) : Prop :=
  rank x.1 < rank (t.1-x.1) ∧ (t.2-x.2) ∈ box D (t.1-x.1)

omit [Fintype R] [DecidableEq R] in
private theorem makes_block (rank : R ↪ ℕ) {s x y : R} (hn : x ≠ y)
    (hx : rank x < rank (s-x)) (hy : rank y < rank (s-y)) :
    ∃ P : Block R, P.val = ((x,s-x),(y,s-y)) := by
  refine ⟨⟨_, ?_⟩,rfl⟩
  change x ≠ s-x ∧ y ≠ s-y ∧ x ≠ y ∧ x ≠ s-y ∧ s-x ≠ y ∧ s-x ≠ s-y
  have hx' : x ≠ s-y := by
    intro h
    have h' : s-x=y := by rw [h]; abel
    rw [h'] at hx
    rw [← h] at hy
    omega
  exact ⟨fun h => hx.ne (congrArg rank h),fun h => hy.ne (congrArg rank h),hn,hx',
    fun h => hx' (by rw [← h]; abel),fun h => hn (sub_right_injective h)⟩

theorem selected_independent (D : ∀ i, Finset (ZMod (Q i))) (rank : R ↪ ℕ)
    {t x y : Full Q} (hx : Select D rank t x) (hy : Select D rank t y) : ¬ Adj D x y := by
  classical
  intro edge
  obtain ⟨P,hP⟩ := makes_block rank edge.1 hx.1 hy.1
  apply edge.2.1 P
  refine ⟨by simp [hP],by simp [hP], ?_⟩
  intro j
  have h1 := Fintype.mem_piFinset.mp hx.2 (P,j)
  have h2 := Fintype.mem_piFinset.mp hy.2 (P,j)
  have hne : t.1-y.1 ≠ t.1-x.1 := fun he => edge.1 (sub_right_injective he).symm
  change (t.2 (P,j)-x.2 (P,j)) ∈ support D (t.1-x.1) (P,j) at h1
  change (t.2 (P,j)-y.2 (P,j)) ∈ support D (t.1-y.1) (P,j) at h2
  simp [support,hP] at h1
  simp [support,hP,hne] at h2
  obtain ⟨v,hv,he⟩ := h2
  exact ⟨_,h1,v,hv,by rw [neg_eq_iff_eq_neg.mp he]; abel⟩

theorem retained_pair_hits (D : ∀ i, Finset (ZMod (Q i))) (rank : R ↪ ℕ)
    {x y : Full Q} (hx : x.2 ∈ box D x.1) (hy : y.2 ∈ box D y.1) (he : Adj D x y) :
    Select D rank (x+y) x ∨ Select D rank (x+y) y := by
  have hn : rank x.1 ≠ rank y.1 := fun h => he.1 (rank.injective h)
  rcases lt_or_gt_of_ne hn with h | h
  · left
    simpa [Select] using And.intro h hy
  · right
    simpa [Select] using And.intro h hx

end ROCore.PhaseTable

end

/- ### ROCore/Singer.lean -/

section

/-! Uniqueness of the projective differences in the Singer construction. -/
namespace ROCore.Singer

open Polynomial
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- The q+1 projective points of the span of 1 and θ have normalized
representatives 1 and θ−a. -/
noncomputable def form : Option K → K[X]
  | none => 1
  | some a => X - C a

private theorem monic_form (a : Option K) : (form a).Monic := by
  cases a with
  | none => exact monic_one
  | some a => exact monic_X_sub_C _

private theorem deg_form (a : Option K) : (form a).natDegree ≤ 1 := by
  cases a <;> simp [form]

private theorem eval_form_zero (x : K) (c : Option K) :
    (form c).eval x = 0 ↔ some x = c := by
  cases c <;> simp [form,sub_eq_zero]

private theorem form_inj : Function.Injective (form (K := K)) := by
  intro a b h
  cases a with
  | some a => exact (eval_form_zero a b).mp (by rw [← h]; simp [form])
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have := congrArg natDegree h
      simp [form] at this

private theorem first_factor (a b c d : Option K) (h : form a*form b = form c*form d) :
    a = c ∨ a = d := by
  cases a with
  | some a =>
    have hh := congrArg (eval a) h
    have hz : (form c).eval a * (form d).eval a = 0 := by simpa [form] using hh.symm
    exact (mul_eq_zero.mp hz).imp (eval_form_zero a c).mp (eval_form_zero a d).mp
  | none =>
    cases c with
    | none => exact Or.inl rfl
    | some c =>
      cases d with
      | none => exact Or.inr rfl
      | some d =>
        have hh := congrArg natDegree h
        have hd := deg_form b
        simp only [form,one_mul,natDegree_mul (monic_X_sub_C c).ne_zero
          (monic_X_sub_C d).ne_zero,natDegree_X_sub_C] at hh
        change (form b).natDegree = 1+1 at hh; omega

private theorem deg_product (a b : Option K) : (form a * form b).natDegree ≤ 2 :=
  natDegree_mul_le.trans (Nat.add_le_add (deg_form a) (deg_form b))

/-- Distinct projective endpoints cannot give the same proportional ratio
twice. Cross multiplication is done in the extension; θ's degree forces a
polynomial identity, then monicity removes the scalar. -/
theorem ratio_unique (θ : L) (hθ : 3 ≤ (minpoly K θ).natDegree) {a b c d : Option K}
    (hab : a ≠ b) (scale : K)
    (he : (aeval θ) (form a) * (aeval θ) (form d) =
      algebraMap K L scale * ((aeval θ) (form c) * (aeval θ) (form b))) :
    a = c ∧ b = d := by
  let P := form a * form d
  let Q := form c * form b
  have hx : aeval θ (P - C scale * Q) = 0 := by simp [P,Q,he]
  have id : P = C scale * Q := by
    by_contra hn
    have hm := natDegree_le_of_dvd (minpoly.dvd K θ hx) (sub_ne_zero.mpr hn)
    have hd : (P - C scale * Q).natDegree ≤ 2 :=
      (natDegree_sub_le _ _).trans (max_le (deg_product a d) ((natDegree_C_mul_le _ _).trans (deg_product c b)))
    omega
  have hP := (monic_form a).mul (monic_form d)
  have hQ := (monic_form c).mul (monic_form b)
  have hscale : scale = 1 := by
    have := congrArg leadingCoeff id
    simpa [P,Q,leadingCoeff_mul,hP.leadingCoeff,hQ.leadingCoeff,(monic_form _).leadingCoeff] using this.symm
  have eq : form a * form d = form c * form b := by simpa [P,Q,hscale] using id
  obtain hac | hfalse := first_factor _ _ _ _ eq
  · subst c
    exact ⟨rfl,(form_inj (mul_left_cancel₀ (monic_form a).ne_zero eq)).symm⟩
  · exact (hab hfalse).elim

section Cubic

/-- The two inputs 0 and 1 already have the same image under x ↦ x³−x.
Over a finite field a missing value supplies an irreducible monic cubic. -/
theorem exists_cubic (K : Type*) [Field K] [Finite K] :
    ∃ f : K[X], f.Monic ∧ f.natDegree = 3 ∧ Irreducible f := by
  let g : K → K := fun x => x^3-x
  have hn : ¬Function.Surjective g := by
    intro h
    exact zero_ne_one ((Finite.injective_iff_surjective.mpr h) (show g 0 = g 1 by simp [g]))
  obtain ⟨c,hc⟩ := Classical.not_forall.mp hn
  let P : K[X] := X^3 - X
  have hX : (X : K[X]).natDegree < (X^3 : K[X]).natDegree := by simp
  have hd : P.natDegree = 3 := by simp [P,natDegree_sub_eq_left_of_natDegree_lt hX]
  have hC : (C c).natDegree < P.natDegree := by simp [hd]
  have hm : P.Monic := (monic_X_pow 3).sub_of_left (degree_lt_degree hX)
  refine ⟨P-C c, hm.sub_of_left (degree_lt_degree hC), (natDegree_sub_eq_left_of_natDegree_lt hC).trans hd, ?_⟩
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [natDegree_sub_eq_left_of_natDegree_lt hC,hd]
  · intro x hx
    apply hc
    refine ⟨x, ?_⟩
    simpa [g,P,IsRoot,sub_eq_zero] using hx

end Cubic

variable (K L) in
def scalarUnits : Kˣ →* Lˣ := Units.map (algebraMap K L).toMonoidHom

abbrev Projective (K L : Type*) [Field K] [Field L] [Algebra K L] :=
  Lˣ ⧸ (scalarUnits K L).range

private theorem form_value_ne (θ : L) (hθ : 3 ≤ (minpoly K θ).natDegree) (a : Option K) :
    aeval θ (form a) ≠ 0 := by
  intro h
  have := natDegree_le_of_dvd (minpoly.dvd K θ h) (monic_form a).ne_zero
  have := deg_form a
  omega

noncomputable def unitPoint (θ : L) (hθ : 3 ≤ (minpoly K θ).natDegree) (a : Option K) : Lˣ :=
  Units.mk0 _ (form_value_ne θ hθ a)

noncomputable def point (θ : L) (hθ : 3 ≤ (minpoly K θ).natDegree) (a : Option K) : Projective K L :=
  (unitPoint θ hθ a : Projective K L)

theorem projective_ratio_unique (θ : L) (hθ : 3 ≤ (minpoly K θ).natDegree) {a b c d : Option K}
    (hab : a ≠ b) (hr : point θ hθ a / point θ hθ b = point θ hθ c / point θ hθ d) :
    a = c ∧ b = d := by
  have eq : (↑(unitPoint θ hθ a * unitPoint θ hθ d) : Projective K L) =
      ↑(unitPoint θ hθ c * unitPoint θ hθ b) := by
    simpa only [point, QuotientGroup.mk_mul] using ((div_eq_div_iff_mul_eq_mul (a := point θ hθ a) (b := point θ hθ b) (c := point θ hθ c) (d := point θ hθ d)).mp hr)
  obtain ⟨z,hz⟩ := QuotientGroup.eq_iff_div_mem.mp eq
  have hz' := congrArg Units.val (eq_div_iff_mul_eq'.mp hz)
  exact ratio_unique θ hθ hab z hz'.symm

theorem point_injective (θ : L) (hθ : 3 ≤ (minpoly K θ).natDegree) :
    Function.Injective (point θ hθ) := by
  intro a b he
  by_contra hn
  exact hn (projective_ratio_unique θ hθ (c := b) (d := b) hn (by rw [he])).1

/-- Count the scalar orbits in the unit group of a cubic extension. -/
theorem projective_card [Finite K] [Finite L] (hL : Nat.card L = (Nat.card K)^3) :
    Nat.card (Projective K L) = (Nat.card K)^2 + Nat.card K + 1 := by
  classical
  have hinj : Function.Injective (scalarUnits K L) := by
    intro x y h
    exact Units.ext ((algebraMap K L).injective (congrArg Units.val h))
  have hr : Nat.card (scalarUnits K L).range = Nat.card Kˣ :=
    (Nat.card_congr (Equiv.ofInjective _ hinj)).symm
  have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup (scalarUnits K L).range
  rw [hr] at hq
  have hsmall := Nat.card_eq_card_units_add_one (α := K)
  have hlarge := Nat.card_eq_card_units_add_one (α := L)
  have he : Nat.card (Projective K L) * Nat.card Kˣ + 1 = (Nat.card Kˣ + 1)^3 := by
    rw [← hsmall, ← hL,hlarge,hq]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Kˣ))
  rw [hsmall]
  have hp : ((Nat.card Kˣ + 1)^2 + (Nat.card Kˣ + 1) + 1)*Nat.card Kˣ+1 = (Nat.card Kˣ + 1)^3 := by ring
  omega

section ExactPacking
open Finset
/-- A Sidon packing with the right order and support size covers all
nonzero differences. The diagonal is excluded throughout the cardinal
comparison. -/
theorem difference_set_of_packing {I G : Type*} [Fintype I] [Fintype G] [AddGroup G]
    (f : I → G) (hf : Function.Injective f)
    (hs : ∀ {a b c d}, a ≠ b → f a - f b = f c - f d → a = c ∧ b = d)
    (hc : Fintype.card G - 1 = Fintype.card I * Fintype.card I - Fintype.card I) :
    ∃ D : Finset G, D.card = Fintype.card I ∧ ∀ z : G, z ≠ 0 →
      ∃! p : G × G, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1-p.2=z := by
  classical
  let D := univ.image f
  refine ⟨D, (card_image_of_injective univ hf).trans card_univ, ?_⟩
  let pairs := (univ : Finset I).offDiag
  let delta := fun p : I × I => f p.1 - f p.2
  have hi : Set.InjOn delta pairs := by
    intro a ha b _ he
    obtain ⟨hp,hq⟩ := hs (mem_offDiag.mp ha).2.2 he
    exact Prod.ext hp hq
  have hsub : pairs.image delta ⊆ univ.erase (0 : G) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    exact fun he => (mem_offDiag.mp hp).2.2 (hf (sub_eq_zero.mp he))
  have himage : pairs.image delta = univ.erase (0 : G) := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_iff.mpr hi,card_erase_of_mem (mem_univ _),card_univ,hc]
    simp [pairs,offDiag_card]
  intro z hz
  obtain ⟨p,hp,hpz⟩ := mem_image.mp (himage.symm ▸ mem_erase.mpr ⟨hz, mem_univ z⟩)
  refine ⟨(f p.1,f p.2), ⟨mem_image_of_mem _ (mem_univ _),mem_image_of_mem _ (mem_univ _),hpz⟩, ?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv,hz'⟩
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  obtain ⟨b,_,rfl⟩ := mem_image.mp hv
  obtain ⟨h1,h2⟩ := hs (mem_offDiag.mp hp).2.2 (hpz.trans hz'.symm)
  exact Prod.ext (congrArg f h1.symm) (congrArg f h2.symm)

end ExactPacking

/-- A cyclic difference set in the exact modulus required by theorem U. -/
def HasSingerSet (q n : ℕ) : Prop :=
  ∃ D : Finset (ZMod n), D.card = q+1 ∧ ∀ z : ZMod n, z ≠ 0 →
    ∃! p : ZMod n × ZMod n, p.1 ∈ D ∧ p.2 ∈ D ∧ p.1-p.2=z

theorem singer_of_field (K : Type*) [Field K] [Fintype K] :
    HasSingerSet (Fintype.card K) ((Fintype.card K)^2 + Fintype.card K + 1) := by
  classical
  obtain ⟨f,hm,hd,hi⟩ := exists_cubic K
  let : Fact (Irreducible f) := ⟨hi⟩
  let L := AdjoinRoot f
  let θ : L := AdjoinRoot.root f
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  have : Finite L := Finite.of_injective _ pb.basis.equivFun.injective
  let : Fintype L := Fintype.ofFinite L
  have hdim : Module.finrank K L = 3 := pb.finrank.trans hd
  have hL : Nat.card L = (Nat.card K)^3 := by
    simpa only [Nat.card_eq_fintype_card,hdim] using (Module.card_eq_pow_finrank (K := K) (V := L))
  have hθ : 3 ≤ (minpoly K θ).natDegree := by
    change 3 ≤ (minpoly K (AdjoinRoot.root f)).natDegree
    simp [AdjoinRoot.minpoly_root hm.ne_zero,hm.leadingCoeff,hd]
  let G := Projective K L
  have hG : Nat.card G = (Fintype.card K)^2 + Fintype.card K + 1 := by
    simpa only [Nat.card_eq_fintype_card (α := K)] using projective_card hL
  have : NeZero (Nat.card G) := ⟨by omega⟩
  have hcyc : IsCyclic G := isCyclic_of_surjective (QuotientGroup.mk' (scalarUnits K L).range)
    QuotientGroup.mk_surjective
  let e := (zmodCyclicMulEquiv hcyc).symm
  let label := fun a : Option K => (e (point θ hθ a)).toAdd
  have hlabel : Function.Injective label := by
    intro a b h
    exact point_injective θ hθ (e.injective h)
  have hrat {a b c d : Option K} (hn : a ≠ b)
      (h : label a - label b = label c - label d) : a=c ∧ b=d := by
    apply projective_ratio_unique θ hθ hn
    apply e.injective
    rw [_root_.map_div,_root_.map_div]
    exact h
  have hcount : Fintype.card (ZMod (Nat.card G)) - 1 =
      Fintype.card (Option K) * Fintype.card (Option K) - Fintype.card (Option K) := by
    rw [ZMod.card,hG,Fintype.card_option]
    simp [Nat.add_mul,Nat.mul_add,pow_two]
  have h := difference_set_of_packing label hlabel hrat hcount
  have result : HasSingerSet (Fintype.card K) (Nat.card G) := by
    simpa only [HasSingerSet,Fintype.card_option] using h
  rwa [hG] at result

theorem singer_prime_power (p r : ℕ) [Fact p.Prime] (hr : r ≠ 0) :
    HasSingerSet (p^r) ((p^r)^2 + p^r + 1) := by
  let K := GaloisField p r
  let : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = p^r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p r hr
  simpa only [hc] using singer_of_field K

end ROCore.Singer

end

/- ### ROCore/PhaseLocal.lean -/

section

namespace ROCore.PhaseTable
open Finset
open scoped BigOperators

/-- For a fixed sum the second endpoint is forced. -/
def fiber {A : Type*} [AddCommGroup A] [DecidableEq A] (S T : Finset A) (u : A) :=
  S.filter (fun x => u-x ∈ T)

theorem fiber_full_right {A : Type*} [AddCommGroup A] [DecidableEq A] [Fintype A]
    (S : Finset A) (u : A) : fiber S univ u = S := by simp [fiber]

theorem fiber_full_left {A : Type*} [AddCommGroup A] [DecidableEq A] [Fintype A]
    (T : Finset A) (u : A) : (fiber univ T u).card = T.card := by
  classical
  have he : fiber univ T u = T.image (u-·) := by
    ext x
    simp only [fiber,mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro h; exact ⟨u-x,h,by abel⟩
    · rintro ⟨z,hz,rfl⟩; simpa using hz
  rw [he,card_image_of_injective _ (fun _ _ h => sub_right_injective h)]

/-- Local integer denominator inequality covering all support types, including
both long endpoints. Multiplication over coordinates gives an unconditioned
lower bound at every specified complete sum. -/
theorem support_density {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}
    {Q : Index R k → ℕ} [∀ i, NeZero (Q i)] (D : ∀ i, Finset (ZMod (Q i)))
    (i : Index R k) (q : ℕ) (hQ : Q i = q^2+q+1) (hd : (D i).card = q+1)
    (hdiff : ∀ t : ZMod (Q i), ∃ x ∈ D i, ∃ y ∈ D i, x-y=t)
    {r s : R} (hrs : r ≠ s) (u : ZMod (Q i)) :
    (support D r i).card * (support D s i).card ≤
      (q+1)^2 * (fiber (support D r i) (support D s i) u).card := by
  classical
  have hq : Q i ≤ (q+1)^2 := by rw [hQ]; nlinarith
  have hneg : ((D i).image Neg.neg).card = q+1 :=
    (card_image_of_injective _ neg_injective).trans hd
  have hrl : (fiber (D i) ((D i).image Neg.neg) u).Nonempty := by
    obtain ⟨x,hx,y,hy,h⟩ := hdiff u
    exact ⟨x,mem_filter.mpr ⟨hx,mem_image.mpr ⟨y,hy,by rw [← h]; abel⟩⟩⟩
  have hlr : (fiber ((D i).image Neg.neg) (D i) u).Nonempty := by
    obtain ⟨x,hx,y,hy,h⟩ := hdiff u
    exact ⟨-y,mem_filter.mpr ⟨mem_image_of_mem _ hy,by rw [← h]; simpa using hx⟩⟩
  have hA : (q+1)*(q+1) ≤ (q+1)^2*(fiber (D i) ((D i).image Neg.neg) u).card := by
    rw [← pow_two]; exact (Nat.le_mul_of_pos_right _ hrl.card_pos)
  have hB : (q+1)*(q+1) ≤ (q+1)^2*(fiber ((D i).image Neg.neg) (D i) u).card := by
    rw [← pow_two]; exact (Nat.le_mul_of_pos_right _ hlr.card_pos)
  have h0 : ∀ n, Q i * n ≤ (q+1)^2 * n := fun _ => Nat.mul_le_mul_right _ hq
  have h1 : ∀ n, n * Q i ≤ (q+1)^2 * n := fun _ => (Nat.mul_comm ..).trans_le (h0 _)
  by_cases r1 : r = i.1.val.1.2
  · have h : s ≠ i.1.val.1.2 := fun e => hrs (r1.trans e.symm)
    by_cases s2 : s = i.1.val.2.2
    · simpa only [support,if_pos r1,if_neg h,if_pos s2,hd,hneg] using hA
    · simpa only [support,if_pos r1,if_neg h,if_neg s2,fiber_full_right,card_univ,ZMod.card,hd]
        using h1 (q+1)
  by_cases r2 : r = i.1.val.2.2
  · have h : s ≠ i.1.val.2.2 := fun e => hrs (r2.trans e.symm)
    by_cases s1 : s = i.1.val.1.2
    · simpa only [support,if_neg r1,if_pos r2,if_pos s1,hd,hneg] using hB
    · simpa only [support,if_neg r1,if_pos r2,if_neg s1,if_neg h,fiber_full_right,card_univ,
        ZMod.card,hneg] using h1 (q+1)
  have he : support D r i = univ := by simp [support,r1,r2]
  rw [he,fiber_full_left,card_univ,ZMod.card]
  exact h0 _

/-- At fixed sum u the map x ↦ x−(u−x) is injective in odd order. -/
theorem diff_fixed_sum_injective {n : ℕ} (hn : Odd n) (u : ZMod n) :
    Function.Injective (fun x : ZMod n => x-(u-x)) := by
  have hunit : IsUnit (2 : ZMod n) := by
    simpa using (ZMod.isUnit_iff_coprime 2 n).mpr hn.coprime_two_left
  intro x y he
  apply hunit.mul_left_cancel
  simpa [sub_sub_eq_add_sub,two_mul] using congrArg (·+u) he

/-- The actual masking subset of first endpoints has relative size at most
3/5 at every fixed local sum. -/
theorem active_card {R : Type*} {k : ℕ} {Q : Index R k → ℕ}
    (D : ∀ i, Finset (ZMod (Q i))) (i : Index R k) (q : ℕ) (hq : 10 ≤ q)
    (hQ : Q i = q^2+q+1) (ho : Odd (Q i)) (hd : (D i).card = q+1)
    [NeZero (Q i)] (u : ZMod (Q i)) :
    letI := Classical.propDecidable
    5*(univ.filter (fun x => Mask D i x (u-x))).card ≤ 3*(Q i) := by
  classical
  let A := univ.filter fun x => Mask D i x (u-x)
  let T := ((D i ×ˢ D i).image (fun p => p.1+p.2))
  let δ := fun x : ZMod (Q i) => x-(u-x)
  have hs : A.image δ ⊆ T.image Neg.neg := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨d,hd,e,he,hh⟩ := (mem_filter.mp hx).2
    exact mem_image.mpr ⟨d+e,mem_image.mpr ⟨(d,e),mem_product.mpr ⟨hd,he⟩,rfl⟩,hh.symm⟩
  have hcard := card_le_card hs
  rw [card_image_of_injective _ (diff_fixed_sum_injective ho u),
    card_image_of_injective _ neg_injective] at hcard
  apply (Nat.mul_le_mul_left 5 hcard).trans
  calc 5*T.card ≤ 3*(q^2+q+1) := ROCore.Universal.three_fifths_mask q hq (D i) hd
       _ = _ := congrArg (3*·) hQ.symm

end ROCore.PhaseTable

end

/- ### ROCore/PhaseProduct.lean -/

section

namespace ROCore.PhaseTable
open Finset
open scoped BigOperators
variable {R : Type*} [Fintype R] [DecidableEq R] {k : ℕ}
variable {Q : Index R k → ℕ} [∀ i, NeZero (Q i)]

noncomputable def candidates (D : ∀ i, Finset (ZMod (Q i))) (r s : R) (t : Priv Q) :
    Finset (Priv Q) := by
  classical exact Fintype.piFinset (fun i => fiber (support D r i) (support D s i) (t i))

theorem candidates_iff (D : ∀ i, Finset (ZMod (Q i))) (r s : R) (t x : Priv Q) :
    x ∈ candidates D r s t ↔ x ∈ box D r ∧ t-x ∈ box D s := by
  classical
  simp only [candidates,box,Fintype.mem_piFinset,fiber,mem_filter,Pi.sub_apply,forall_and]

def orderMask (D : ∀ i, Finset (ZMod (Q i))) (rev : Bool) (i : Index R k) (t x : ZMod (Q i)) :=
  if rev then Mask D i (t-x) x else Mask D i x (t-x)

omit [Fintype R] [DecidableEq R] in
private theorem reverse_mask_card (D : ∀ i, Finset (ZMod (Q i))) (i : Index R k) (u : ZMod (Q i)) :
    letI := Classical.propDecidable
    (univ.filter (orderMask D true i u)).card = (univ.filter (orderMask D false i u)).card := by
  classical
  let S := univ.filter (orderMask D false i u)
  have he : univ.filter (orderMask D true i u) = S.image (u-·) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image,S,orderMask,
      ite_true]
    constructor
    · intro h; exact ⟨u-x,by simpa using h,by abel⟩
    · rintro ⟨y,hy,rfl⟩; simpa using hy
  rw [he,card_image_of_injective _ (fun _ _ h => sub_right_injective h)]

def activeRoles (p : Block R) (rev : Bool) (r s : R) : Prop :=
  if rev then s=p.val.1.1 ∧ r=p.val.2.1 else r=p.val.1.1 ∧ s=p.val.2.1

noncomputable def bad (D : ∀ i, Finset (ZMod (Q i))) (p : Block R) (rev : Bool)
    (r s : R) (t : Priv Q) : Finset (Priv Q) := by
  classical
  exact if activeRoles p rev r s then Fintype.piFinset (fun i =>
    let F := fiber (support D r i) (support D s i) (t i)
    if i.1=p then F.filter (orderMask D rev i (t i)) else F) else ∅

omit [Fintype R] in
private theorem active_uniform (D : ∀ i, Finset (ZMod (Q i))) (p : Block R) (rev : Bool)
    (r s : R) (ha : activeRoles p rev r s) (i : Index R k) (hi : i.1=p) :
    support D r i = univ ∧ support D s i = univ := by
  have ⟨h1,h2,h3,h4,h5,h6⟩ := p.property
  cases rev <;> simp only [activeRoles,Bool.false_eq_true,ite_false,ite_true] at ha <;>
    obtain ⟨h,h'⟩ := ha <;> simp [support,hi,h,h',h1,h2,h4,h5.symm]

theorem bad_bound (D : ∀ i, Finset (ZMod (Q i))) (q : Index R k → ℕ)
    (hq : ∀ i, 10 ≤ q i) (hQ : ∀ i, Q i = (q i)^2+q i+1) (ho : ∀ i, Odd (Q i))
    (hd : ∀ i, (D i).card=q i+1) (p : Block R) (rev : Bool) (r s : R) (t : Priv Q) :
    5^k * (bad D p rev r s t).card ≤ 3^k * (candidates D r s t).card := by
  classical
  by_cases ha : activeRoles p rev r s
  · let F := fun i => fiber (support D r i) (support D s i) (t i)
    let M := fun i => if i.1=p then (F i).filter (orderMask D rev i (t i)) else F i
    have hrow (i : Index R k) : (if i.1=p then 5 else 1)*(M i).card ≤
        (if i.1=p then 3 else 1)*(F i).card := by
      by_cases hi : i.1=p
      · obtain ⟨hr,hs⟩ := active_uniform D p rev r s ha i hi
        have hu : F i = univ := by simp [F,hr,hs,fiber_full_right]
        simp only [M,hi,ite_true,hu,card_univ,ZMod.card]
        have h := active_card D i (q i) (hq i) (hQ i) (ho i) (hd i) (t i)
        cases rev
        · exact h
        · rw [reverse_mask_card]; exact h
      · simp [M,hi]
    have hp := Finset.prod_le_prod' (s := univ) (fun i _ => hrow i)
    have mult (c : ℕ) : (∏ i : Index R k, if i.1=p then c else 1) = c^k := by
      rw [Fintype.prod_prod_type]
      change (∏ x : Block R, ∏ _ : Fin k, if x=p then c else 1) = _
      calc _ = ∏ x : Block R, if x=p then c^k else 1 := by
             apply Finset.prod_congr rfl; intro x _; by_cases he : x=p <;> simp [he]
           _ = _ := by simp
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,mult 5,mult 3] at hp
    simpa only [bad,ha,ite_true,candidates,Fintype.card_piFinset] using hp
  · simp [bad,ha]

theorem directed_kill_in_bad (D : ∀ i, Finset (ZMod (Q i))) {r s : R} {t x : Priv Q}
    (hx : x ∈ candidates D r s t) (p : Block R) :
    (Kills D p (r,x) (s,t-x) → x ∈ bad D p false r s t) ∧
    (Kills D p (s,t-x) (r,x) → x ∈ bad D p true r s t) := by
  classical
  constructor <;> rintro ⟨hr,hs,hmask⟩
  all_goals
    dsimp only at hr hs
    unfold bad
    simp only [activeRoles,ite_true,Bool.false_eq_true,ite_false,hr,hs,and_self]
    simp only [← hr,← hs]
    apply Fintype.mem_piFinset.mpr
    rintro ⟨P,j⟩
    by_cases hP : P=p
    · subst P
      simp only [ite_true,mem_filter]
      exact ⟨Fintype.mem_piFinset.mp hx _,hmask j⟩
    · simpa [hP] using Fintype.mem_piFinset.mp hx (P,j)

noncomputable def retained (D : ∀ i, Finset (ZMod (Q i))) (r s : R) (t : Priv Q) :=
  (candidates D r s t) \ (univ.biUnion fun p => bad D p false r s t ∪ bad D p true r s t)

theorem retained_adj (D : ∀ i, Finset (ZMod (Q i))) {r s : R} (hrs : r ≠ s) {t x : Priv Q}
    (hx : x ∈ retained D r s t) : Adj D (r,x) (s,t-x) := by
  classical
  obtain ⟨hf,he⟩ := mem_sdiff.mp hx
  refine ⟨hrs,fun p hp => he ?_,fun p hp => he ?_⟩
  · exact mem_biUnion.mpr ⟨p,mem_univ _,mem_union_left _ ((directed_kill_in_bad D hf p).1 hp)⟩
  · exact mem_biUnion.mpr ⟨p,mem_univ _,mem_union_right _ ((directed_kill_in_bad D hf p).2 hp)⟩

/-- At every specified complete private sum and every distinct base pair, count
all surviving actual addresses by deleting the union of all directed masks. -/
theorem target_bound (D : ∀ i, Finset (ZMod (Q i))) (q : Index R k → ℕ)
    (hq : ∀ i, 10 ≤ q i) (hQ : ∀ i, Q i = (q i)^2+q i+1) (ho : ∀ i, Odd (Q i))
    (hd : ∀ i, (D i).card=q i+1) (r s : R) (t : Priv Q) :
    5^k*(candidates D r s t).card ≤ 5^k*(retained D r s t).card +
      Fintype.card (Block R) * (2 * (3^k*(candidates D r s t).card)) := by
  classical
  let A := candidates D r s t
  let U := fun p => bad D p false r s t ∪ bad D p true r s t
  have hsub : A ⊆ retained D r s t ∪ univ.biUnion U := by
    intro x hx
    by_cases hu : x ∈ univ.biUnion U
    · exact mem_union_right _ hu
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hu⟩)
  have hc := (card_le_card hsub).trans (card_union_le ..)
  have hg := Nat.mul_le_mul_left (5^k) (card_biUnion_le (s := univ) (t := U))
  have hb (p : Block R) : 5^k*(U p).card ≤ 2*(3^k*A.card) := by
    have h := Nat.mul_le_mul_left (5^k) (card_union_le (bad D p false r s t) (bad D p true r s t))
    have h0 := bad_bound D q hq hQ ho hd p false r s t
    have h1 := bad_bound D q hq hQ ho hd p true r s t
    rw [Nat.mul_add] at h
    change _*(U p).card ≤ _ at h
    change _ ≤ _*A.card at h0 h1
    omega
  have hs := Finset.sum_le_sum (s := univ) (fun p _ => hb p)
  rw [← Finset.mul_sum] at hs
  simp only [sum_const,card_univ,nsmul_eq_mul] at hs
  have h2 := Nat.mul_le_mul_left (5^k) hc
  rw [Nat.mul_add] at h2
  exact h2.trans (Nat.add_le_add_left (hg.trans hs) _)

end ROCore.PhaseTable

end

/- ### ROCore/PhaseMass.lean -/

section

namespace ROCore.PhaseTable
open Finset
open scoped BigOperators

variable {R : Type*} [Fintype R] [DecidableEq R] [AddCommGroup R] {k : ℕ}
variable {Q : Index R k → ℕ} [∀ i, NeZero (Q i)]

structure DataOK (q : Index R k → ℕ) (D : ∀ i, Finset (ZMod (Q i))) : Prop where
  size : ∀ i, 10 ≤ q i
  order_eq : ∀ i, Q i = (q i)^2+q i+1
  odd : ∀ i, Odd (Q i)
  card : ∀ i, (D i).card = q i+1
  diff : ∀ i (u : ZMod (Q i)), ∃ x ∈ D i, ∃ y ∈ D i, x-y=u

omit [Fintype R] [DecidableEq R] [AddCommGroup R] [∀ i, NeZero (Q i)] in
theorem DataOK.nonempty {q : Index R k → ℕ} {D : ∀ i, Finset (ZMod (Q i))} (h : DataOK q D)
    (i : Index R k) : (D i).Nonempty := by
  rw [← card_pos,h.card]; omega

omit [AddCommGroup R] in
/-- Per-base counting density, with explicit tolerances on coordinate dilution
and on the union over all frozen deletion blocks. -/
theorem relative_count (D : ∀ i, Finset (ZMod (Q i))) (q : Index R k → ℕ) (h : DataOK q D)
    {η δ : ℚ} (hη : η ≤ 1) (_hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hcount : (Fintype.card (Index R k) : ℚ)*δ ≤ η)
    (hsize : ∀ i, 1 ≤ δ*((q i:ℚ)+1))
    (hblocks : 2*(Fintype.card (Block R):ℚ)*3^k ≤ η*5^k)
    {r s : R} (hrs : r ≠ s) (t : Priv Q) :
    (1-η)^2 * ((box D r).card : ℚ) * (box D s).card ≤
    (Fintype.card (Priv Q) : ℚ) * (retained D r s t).card := by
  classical
  let C : ℚ := (candidates D r s t).card
  let A : ℚ := (retained D r s t).card
  let dim : ℕ := Fintype.card (Index R k)
  let V : ℚ := ∏ i, ((q i : ℚ)+1)^2
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hV : 0 ≤ V := Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  have hv (i : Index R k) : (1-δ)*((q i:ℚ)+1)^2 ≤ Q i := by
    rw [h.order_eq]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right (hsize i) (show 0 ≤ (q i:ℚ)+1 by positivity)]
  have hvp := Finset.prod_le_prod (s := univ)
    (fun i _ => mul_nonneg (sub_nonneg.mpr hδ') (sq_nonneg ((q i:ℚ)+1))) (fun i _ => hv i)
  rw [Finset.prod_mul_distrib] at hvp
  have hVdim : (1-δ)^dim * V ≤ (Fintype.card (Priv Q) : ℚ) := by
    simpa [dim,V,Priv,Fintype.card_pi,ZMod.card] using hvp
  have hBern : 1-η ≤ (1-δ)^dim := by
    have hb := one_add_mul_le_pow (a := -δ) (by linarith) dim
    change (dim:ℚ)*δ ≤ η at hcount
    simpa [sub_eq_add_neg] using (show 1-η ≤ 1+dim*(-δ) by linarith).trans hb
  have hpr := (mul_le_mul_of_nonneg_right hBern hV).trans hVdim
  have hlocal (i : Index R k) := support_density D i (q i) (h.order_eq i) (h.card i)
    (h.diff i) hrs (t i)
  have hcprod := Finset.prod_le_prod' (s := univ) (fun i _ => hlocal i)
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib] at hcprod
  have hc : ((box D r).card:ℚ)*(box D s).card ≤ V*C := by
    dsimp [box,V,C,candidates]
    simp only [Fintype.card_piFinset]
    exact_mod_cast hcprod
  have hb := target_bound D q h.size h.order_eq h.odd h.card r s t
  have hb' : (5:ℚ)^k*C ≤ 5^k*A + (Fintype.card (Block R):ℚ)*(2*(3^k*C)) := by
    dsimp [C,A]; exact_mod_cast hb
  have hloss := mul_le_mul_of_nonneg_right hblocks hC
  have hret : (1-η)*C ≤ A := by
    apply le_of_mul_le_mul_left (a := (5:ℚ)^k) _ (by positivity)
    nlinarith only [hb', hloss]
  calc
    _ = (1-η)^2*(((box D r).card:ℚ)*(box D s).card) := by ring
    _ ≤ (1-η)^2*(V*C) := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = ((1-η)*V)*((1-η)*C) := by ring
    _ ≤ _ := mul_le_mul hpr hret (mul_nonneg (sub_nonneg.mpr hη) hC) (Nat.cast_nonneg _)

/-- The target-mass contribution of one first base role for iid endpoints. -/
noncomputable def registered (D : ∀ i, Finset (ZMod (Q i))) (rank : R ↪ ℕ)
    (t x : Full Q) : ℚ := by
  classical
  exact if Adj D x (t-x) ∧ (Select D rank t x ∨ Select D rank t (t-x)) then
    mass D x * mass D (t-x) else 0

theorem registered_nonneg (D : ∀ i, Finset (ZMod (Q i))) (rank : R ↪ ℕ)
    (t x : Full Q) : 0 ≤ registered D rank t x := by
  classical
  unfold registered
  split_ifs <;> first | exact mul_nonneg (mass_nonneg ..) (mass_nonneg ..) | exact le_rfl

theorem retained_weight (D : ∀ i, Finset (ZMod (Q i))) (rank : R ↪ ℕ)
    (t : Full Q) (r : R) (hrs : r ≠ t.1-r) :
    ((retained D r (t.1-r) t.2).card:ℚ) *
      (((Fintype.card R : ℚ)⁻¹*((box D r).card:ℚ)⁻¹) *
       ((Fintype.card R : ℚ)⁻¹*((box D (t.1-r)).card:ℚ)⁻¹)) ≤
    ∑ x : Priv Q, registered D rank t (r,x) := by
  classical
  let S := retained D r (t.1-r) t.2
  have hit (x : Priv Q) (hx : x ∈ S) : registered D rank t (r,x) =
      ((Fintype.card R : ℚ)⁻¹*((box D r).card:ℚ)⁻¹) *
      ((Fintype.card R : ℚ)⁻¹*((box D (t.1-r)).card:ℚ)⁻¹) := by
    have ha : Adj D (r,x) (t.1-r,t.2-x) := retained_adj D hrs hx
    have hc : x ∈ candidates D r (t.1-r) t.2 := (mem_sdiff.mp hx).1
    have hm := (candidates_iff D r (t.1-r) t.2 x).mp hc
    have hh := retained_pair_hits D rank (x := (r,x)) (y := (t.1-r,t.2-x)) hm.1 hm.2 ha
    have he : (r,x) + ((t.1-r,t.2-x) : Full Q) = t := Prod.ext (add_sub_cancel _ _) (add_sub_cancel _ _)
    rw [he] at hh
    have ok : Adj D (r,x) (t-(r,x)) ∧ (Select D rank t (r,x) ∨ Select D rank t (t-(r,x))) :=
      ⟨ha,hh⟩
    simp [registered,ok,mass,hm.1,hm.2]
  calc
    _ = ∑ x ∈ S, registered D rank t (r,x) := by rw [Finset.sum_congr rfl hit]; simp [S]
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun _ => registered_nonneg ..)

end ROCore.PhaseTable

end

/- ### ROCore/PhaseDensity.lean -/

section

namespace ROCore.PhaseTable
open Finset
open scoped BigOperators
variable {R : Type*} [Fintype R] [DecidableEq R] [AddCommGroup R] {k : ℕ}
variable {Q : Index R k → ℕ} [∀ i, NeZero (Q i)]
/-- Uniform lower bound for the actual ordered iid weight at each full sum.
The only base loss is the one possible solution of 2r=t. -/
theorem full_density (D : ∀ i, Finset (ZMod (Q i))) (q : Index R k → ℕ)
    (h : DataOK q D) (rank : R ↪ ℕ) {η δ : ℚ} (hη : η ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hcount : (Fintype.card (Index R k) : ℚ)*δ ≤ η) (hsize : ∀ i, 1 ≤ δ*((q i:ℚ)+1))
    (hblocks : 2*(Fintype.card (Block R):ℚ)*3^k ≤ η*5^k)
    (hbase : 1 ≤ η*(Fintype.card R : ℚ))
    (hdiag : ∀ b x y : R, x=b-x → y=b-y → x=y) (t : Full Q) :
    (1-η)^3 ≤ (Fintype.card (Full Q) : ℚ)*∑ x : Full Q, registered D rank t x := by
  classical
  let N : ℚ := Fintype.card R
  let V : ℚ := Fintype.card (Priv Q)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hv : 0 < V := Nat.cast_pos.mpr Fintype.card_pos
  have hM : (Fintype.card (Full Q) : ℚ) = N*V := by simp [Full,N,V]
  let rows := univ.filter fun r : R => r ≠ t.1-r
  let cost := fun r : R => ∑ x : Priv Q, registered D rank t (r,x)
  have hrow (r : R) (hr : r ∈ rows) : (1-η)^2 ≤ N^2*V*cost r := by
    let B : ℚ := (box D r).card
    let B' : ℚ := (box D (t.1-r)).card
    have bpos : 0 < B := Nat.cast_pos.mpr (box_nonempty D h.nonempty r).card_pos
    have bpos' : 0 < B' := Nat.cast_pos.mpr (box_nonempty D h.nonempty (t.1-r)).card_pos
    have hneq := (mem_filter.mp hr).2
    have hc := relative_count D q h hη hδ hδ' hcount hsize hblocks hneq t.2
    have hw := retained_weight D rank t r hneq
    let A : ℚ := (retained D r (t.1-r) t.2).card
    change (1-η)^2*B*B' ≤ V*A at hc
    change A*((N⁻¹*B⁻¹)*(N⁻¹*B'⁻¹)) ≤ cost r at hw
    have hnz := hn.ne'
    have bb := bpos.ne'
    have bb' := bpos'.ne'
    calc
      (1-η)^2 = ((1-η)^2*B*B') * (B⁻¹*B'⁻¹) := by field_simp
      _ ≤ (V*A) * (B⁻¹*B'⁻¹) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = (N^2*V) * (A*((N⁻¹*B⁻¹)*(N⁻¹*B'⁻¹))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  have hsum := Finset.sum_le_sum hrow
  rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at hsum
  have hlarge : N-1 ≤ (rows.card:ℚ) := by
    have ht : (univ.filter fun r : R => r=t.1-r).card ≤ 1 := by
      apply card_le_one.mpr
      exact fun x hx y hy => hdiag t.1 x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hpart := card_filter_add_card_filter_not (s := (univ : Finset R)) (fun r : R => r=t.1-r)
    have hn' : Fintype.card R ≤ rows.card + 1 := by
      change _ + rows.card = _ at hpart
      rw [card_univ] at hpart
      omega
    have hh : N ≤ (rows.card:ℚ)+1 := by dsimp [N]; exact_mod_cast hn'
    linarith
  have h1 : N*(1-η) ≤ rows.card := by change 1 ≤ η*N at hbase; nlinarith only [hlarge,hbase]
  have he : ∑ x : Full Q, registered D rank t x = ∑ r, cost r := Fintype.sum_prod_type _
  rw [hM,he]
  have hR : ∑ r ∈ rows, cost r ≤ ∑ r, cost r :=
    sum_le_univ_sum_of_nonneg (fun r => Finset.sum_nonneg (fun _ _ => registered_nonneg ..))
  have hS := hsum.trans (mul_le_mul_of_nonneg_left hR (by positivity))
  apply le_of_mul_le_mul_left (a := N) _ hn
  nlinarith only [hS,mul_le_mul_of_nonneg_right h1 (sq_nonneg (1-η))]

end ROCore.PhaseTable

end

/- ### ROCore/PhaseTheorem.lean -/

section

namespace ROCore.PhaseTable
open Finset Universal
open scoped BigOperators

/-- Pick the Singer supports for a finite family, with zero difference supplied
by a diagonal pair. -/
theorem choose_supports {R : Type*} {k : ℕ} (idx : Index R k → ℕ)
    (hlarge : ∀ i, 10 ≤ fieldSize (idx i)) :
    ∃ D : ∀ i, Finset (ZMod (singerOrder (idx i))), DataOK (fun i => fieldSize (idx i)) D := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hs (i : Index R k) := Singer.singer_prime_power 3 (3^idx i) (pow_ne_zero _ (by decide))
  choose D hd huniq using hs
  refine ⟨D, ⟨hlarge,fun _ => rfl,fun i => Nat.odd_iff.mpr (singerOrder_odd _),hd,?_⟩⟩
  intro i t
  by_cases ht : t=0
  · have hh := hd i
    have hpos : 0 < (D i).card := by rw [hh]; exact Nat.succ_pos _
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    exact ⟨x,hx,x,hx,by rw [ht]; exact sub_self x⟩
  · obtain ⟨⟨x,y⟩,hp,_⟩ := huniq i t ht
    exact ⟨x,hp.1,y,hp.2.1,hp.2.2⟩

theorem choose_repetitions (F : ℕ) (η : ℚ) (hη : 0 < η) :
    ∃ k : ℕ, 2*(F:ℚ)*3^k ≤ η*5^k := by
  have hb : 0 < (2*(F:ℚ)+1) := by positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hη hb) (by norm_num : (3/5:ℚ)<1)
  rw [div_pow,div_lt_div_iff₀ (by positivity) hb] at hk
  exact ⟨k,by nlinarith only [hk, (show 0 ≤ (3:ℚ)^k by positivity)]⟩

/-- All data on a genuine cyclic group; mass is a probability on refined
roles identified with phases. Given the first endpoint x and target t,
the second independent endpoint has phase t−x. -/
structure CyclicLaw (M : ℕ) [NeZero M] where
  weight : ZMod M → ℚ
  nonnegative : ∀ x, 0 ≤ weight x
  normalized : ∑ x, weight x = 1
  edge : ZMod M → ZMod M → Prop
  symmetric : ∀ x y, edge x y → edge y x
  irreflexive : ∀ x, ¬ edge x x
  select : ZMod M → ZMod M → Prop
  independent : ∀ t x y, select t x → select t y → ¬ edge x y

noncomputable def CyclicLaw.ordered {M : ℕ} [NeZero M] (law : CyclicLaw M) (t : ZMod M) : ℚ := by
  classical
  exact M * ∑ x, if law.edge x (t-x) ∧ (law.select t x ∨ law.select t (t-x))
    then law.weight x * law.weight (t-x) else 0

theorem cyclicize {R : Type*} [Fintype R] [DecidableEq R] [AddCommGroup R] {k : ℕ}
    {Q : Index R k → ℕ} [∀ i, NeZero (Q i)] {M : ℕ} [NeZero M] (e : ZMod M ≃+ Full Q)
    (D : ∀ i, Finset (ZMod (Q i))) (hD : ∀ i, (D i).Nonempty) (rank : R ↪ ℕ)
    (v : ℚ) (hv : ∀ t, v ≤ (Fintype.card (Full Q) : ℚ)*∑ x, registered D rank t x) :
    ∃ law : CyclicLaw M, ∀ t, v ≤ law.ordered t := by
  classical
  let law : CyclicLaw M := {
    weight := fun x => mass D (e x)
    nonnegative := fun x => mass_nonneg _ _
    normalized := (e.toEquiv.sum_comp _).trans (mass_sum_one D hD)
    edge := fun x y => Adj D (e x) (e y)
    symmetric := fun _ _ h => adj_symm _ h
    irreflexive := fun _ h => h.1 rfl
    select := fun t x => Select D rank (e t) (e x)
    independent := fun _ _ _ => selected_independent D rank }
  refine ⟨law,fun t => ?_⟩
  have hm : Fintype.card (Full Q) = M := (Fintype.card_congr e.toEquiv).symm.trans (ZMod.card _)
  have h := hv (e t)
  rw [hm,← e.toEquiv.sum_comp (registered D rank (e t))] at h
  simpa only [CyclicLaw.ordered,law,registered,map_sub] using! h

end ROCore.PhaseTable

end

/- ### ROCore/UniversalLaw.lean -/

section

namespace ROCore.PhaseTable
open Finset Universal
open scoped BigOperators

private theorem order_pos (n : ℕ) : 0 < singerOrder n := by
  unfold singerOrder
  omega

/-- All factors, including the base, are assembled into a single modulus. -/
private noncomputable def towerEquiv {I : Type*} [Fintype I] (n : ℕ)
    (idx : I → ℕ) (hi : Function.Injective idx) (hn : ∀ i, n < idx i) :
    ZMod (singerOrder n * ∏ i, singerOrder (idx i)) ≃+
      ZMod (singerOrder n) × ((i : I) → ZMod (singerOrder (idx i))) := by
  classical
  have hbase : (singerOrder n).Coprime (∏ i, singerOrder (idx i)) :=
    Nat.coprime_prod_right_iff.mpr fun i _ => singerOrder_coprime _ _ (hn i)
  have hp : Pairwise (fun i j => Nat.Coprime (singerOrder (idx i)) (singerOrder (idx j))) := by
    intro i j hij
    rcases lt_or_gt_of_ne (hi.ne hij) with h | h
    · exact singerOrder_coprime _ _ h
    · exact Nat.Coprime.symm (singerOrder_coprime _ _ h)
  exact ((ZMod.chineseRemainder hbase).trans
    (RingEquiv.prodCongr (RingEquiv.refl _) (ZMod.prodEquivPi _ hp))).toAddEquiv

/-- Instantiate every hypothesis of the per-phase count in the order base,
repetitions, private Singer orders. No bound on the final modulus is needed. -/
theorem exists_cyclic_law (η : ℚ) (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ (M : ℕ) (_ : NeZero M) (law : CyclicLaw M), ∀ t, (1-η)^3 ≤ law.ordered t := by
  classical
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / η)
  let N := singerOrder n
  let : NeZero N := ⟨(order_pos n).ne'⟩
  let R := ZMod N
  have hbase : 1 ≤ η*(Fintype.card R : ℚ) := by
    have hN : n ≤ N := by
      have := fieldSize_gt_index n
      dsimp [N,singerOrder]
      omega
    rw [show Fintype.card R = N from ZMod.card N,mul_comm]
    apply (div_le_iff₀ hη).mp
    exact hn.le.trans (by exact_mod_cast hN)
  obtain ⟨k,hk⟩ := choose_repetitions (Fintype.card (Block R)) η hη
  let I := Index R k
  let L : ℚ := Fintype.card I
  have hL : 0 ≤ L := Nat.cast_nonneg _
  let δ := η/(L+1)
  have hden : 0 < L+1 := by linarith
  have hd : 0 < δ := div_pos hη hden
  have hd' : δ ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hc : L*δ ≤ η := by
    calc
      L*δ ≤ (L+1)*δ := mul_le_mul_of_nonneg_right (by linarith) hd.le
      _ = η := by dsimp [δ]; field_simp
  obtain ⟨a,ha⟩ := exists_nat_gt (1/δ)
  let code : I ↪ ℕ := (Fintype.equivFin I).toEmbedding.trans Fin.valEmbedding
  let idx := fun i : I => n + 10 + a + code i
  have hi : Function.Injective idx := fun _ _ he => code.injective (Nat.add_left_cancel he)
  have hn' (i : I) : n < idx i := by dsimp [idx]; omega
  let Q := fun i : I => singerOrder (idx i)
  let q := fun i : I => fieldSize (idx i)
  have hlarge (i : I) : 10 ≤ q i := by
    have := fieldSize_gt_index (idx i)
    dsimp only [idx, q] at this ⊢
    omega
  have hsize (i : I) : 1 ≤ δ*((q i:ℚ)+1) := by
    have hqa : a ≤ q i := by
      have := fieldSize_gt_index (idx i)
      dsimp only [idx,q] at this ⊢
      omega
    rw [mul_comm]
    apply (div_le_iff₀ hd).mp
    have hh : (a:ℚ) ≤ q i := by exact_mod_cast hqa
    linarith
  let (i : I) : NeZero (Q i) := ⟨(order_pos (idx i)).ne'⟩
  obtain ⟨D,hD⟩ := choose_supports idx hlarge
  let rank : R ↪ ℕ := (Fintype.equivFin R).toEmbedding.trans Fin.valEmbedding
  have hdiag (b x y : R) (hx : x=b-x) (hy : y=b-y) : x=y := by
    apply diff_fixed_sum_injective (Nat.odd_iff.mpr (singerOrder_odd n)) b
    change x-(b-x) = y-(b-y)
    rw [←hx,←hy,sub_self,sub_self]
  let M := N * ∏ i, Q i
  let : NeZero M := ⟨(Nat.mul_pos (order_pos n)
    (Finset.prod_pos (fun i _ => order_pos (idx i)))).ne'⟩
  refine ⟨M,inferInstance,?_⟩
  apply cyclicize (Q := Q) (towerEquiv n idx hi hn') D hD.nonempty rank
  exact full_density D q hD rank hη' hd.le hd' hc hsize hk hbase hdiag

/-- Theorem U: one cyclic iid law, one frozen graph, and a common independent
set for each target. The error can be any positive real number. -/
theorem universal_phase (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : NeZero M) (law : CyclicLaw M), ∀ t, 1-ε ≤ (law.ordered t : ℝ) := by
  obtain ⟨η,hη,hη'⟩ := exists_rat_btwn (lt_min (show (0:ℝ)<1 by norm_num)
    (show 0 < ε/3 by positivity))
  have hηq : (0:ℚ) < η := by exact_mod_cast hη
  have h1 : (η:ℝ) ≤ 1 := (lt_of_lt_of_le hη' (min_le_left ..)).le
  have hsmall := lt_of_lt_of_le hη' (min_le_right ..)
  obtain ⟨M,hM,law,hl⟩ := exists_cyclic_law η hηq (by exact_mod_cast h1)
  refine ⟨M,hM,law,fun t => ?_⟩
  have ht : (1-(η:ℝ))^3 ≤ (law.ordered t : ℝ) := by exact_mod_cast hl t
  have hrem := mul_nonneg (sq_nonneg (η:ℝ)) (show 0 ≤ 3-(η:ℝ) by linarith)
  nlinarith

/-- The oriented coefficient counts each edge at fixed sum once, from its
endpoint in the common independent set. -/
noncomputable def CyclicLaw.oriented {M : ℕ} [NeZero M] (law : CyclicLaw M)
    (t : ZMod M) : ℚ := by
  classical
  exact M * ∑ x, if law.edge x (t-x) ∧ law.select t x ∧ ¬ law.select t (t-x)
    then law.weight x * law.weight (t-x) else 0

theorem CyclicLaw.ordered_eq_twice {M : ℕ} [NeZero M] (law : CyclicLaw M)
    (t : ZMod M) : law.ordered t = 2*law.oriented t := by
  classical
  let f := fun x : ZMod M => if law.edge x (t-x) ∧ law.select t x ∧ ¬ law.select t (t-x)
    then law.weight x * law.weight (t-x) else 0
  have split (x : ZMod M) :
      (if law.edge x (t-x) ∧ (law.select t x ∨ law.select t (t-x))
      then law.weight x * law.weight (t-x) else 0) = f x + f (t-x) := by
    have hs : law.edge (t-x) x ↔ law.edge x (t-x) := ⟨law.symmetric _ _,law.symmetric _ _⟩
    by_cases he : law.edge x (t-x) <;> by_cases hx : law.select t x <;>
      by_cases hy : law.select t (t-x)
    all_goals first | exact (law.independent t x (t-x) hx hy he).elim |
      simp [f,sub_sub_cancel,hs,he,hx,hy,mul_comm]
  have swap : ∑ x, f (t-x) = ∑ x, f x := (Equiv.subLeft t).sum_comp f
  unfold CyclicLaw.ordered
  change (M:ℚ)*_ = 2*((M:ℚ)*∑ x, f x)
  simp_rw [split]
  rw [Finset.sum_add_distrib,swap]
  ring

theorem universal_oriented_phase (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : ℕ) (_ : NeZero M) (law : CyclicLaw M), ∀ t,
      (1-ε)/2 ≤ (law.oriented t : ℝ) := by
  obtain ⟨M,hM,law,hl⟩ := universal_phase ε hε
  refine ⟨M,hM,law,fun t => ?_⟩
  have ht := hl t
  rw [law.ordered_eq_twice,Rat.cast_mul,Rat.cast_ofNat] at ht
  linarith

end ROCore.PhaseTable

end

/- ### ROCore/Recovery.lean -/

section

/- Discovery Lab modified only comments in this file for Problem 819. -/
/-! Integer realizations in the two amplification steps. -/

namespace RO0001.Recovery

/-- A target digit, its base and the two sets of permitted summands. -/
structure Digit where
  base : ℤ
  target : ℤ
  left : Set ℤ
  right : Set ℤ

def bit (b : Bool) : ℤ := if b then 1 else 0

/-- Least significant digit first. -/
def period : List Digit → ℤ
  | [] => 1
  | d :: tail => d.base * period tail

def targetValue : List Digit → ℤ
  | [] => 0
  | d :: tail => d.target + d.base * targetValue tail

def digits (side : Digit → Set ℤ) : List Digit → Set ℤ
  | [] => {0}
  | d :: tail => {n | ∃ u ∈ side d, ∃ z ∈ digits side tail, n = u + d.base * z}

/-- The two word values, with the incoming carry, add up in the integers. -/
def Realizes (ds : List Digit) (i o : Bool) : Prop :=
  ∃ x ∈ digits Digit.left ds, ∃ y ∈ digits Digit.right ds,
    x + y + bit i = targetValue ds + period ds * bit o

def Step (d : Digit) (i o : Bool) : Prop :=
  ∃ x ∈ d.left, ∃ y ∈ d.right, x + y + bit i = d.target + d.base * bit o

private theorem empty_realizes (i : Bool) : Realizes [] i i :=
  ⟨0, rfl, 0, rfl, by simp [targetValue, period]⟩

theorem realizes_cons {d : Digit} {ds : List Digit} {i mid o : Bool}
    (first : Step d i mid) (rest : Realizes ds mid o) : Realizes (d :: ds) i o := by
  obtain ⟨x, hx, y, hy, he⟩ := first
  obtain ⟨z, hz, t, ht, hf⟩ := rest
  refine ⟨_, ⟨x, hx, z, hz, rfl⟩, _, ⟨y, hy, t, ht, rfl⟩, ?_⟩
  simp only [targetValue, period]
  calc
    (x + d.base * z) + (y + d.base * t) + bit i =
        (x + y + bit i) + d.base * (z + t) := by ring1
    _ = d.target + d.base * (z + t + bit mid) := by rw [he]; ring1
    _ = _ := by rw [hf]; ring1

theorem realizes_of_total (ds : List Digit)
    (total : ∀ d ∈ ds, ∀ i, ∃ o, Step d i o) (i : Bool) :
    ∃ o, Realizes ds i o := by
  induction ds generalizing i with
  | nil => exact ⟨i, empty_realizes i⟩
  | cons d ds ih =>
    obtain ⟨mid, hmid⟩ := total d List.mem_cons_self i
    obtain ⟨o, ho⟩ := ih (fun e he => total e (List.mem_cons_of_mem d he)) mid
    exact ⟨o, realizes_cons hmid ho⟩

/-- A single successful dedicated digit of a word makes
the outgoing carry independent of the incoming carry. -/
theorem synchronizing_digit (ds : List Digit)
    (total : ∀ d ∈ ds, ∀ i, ∃ o, Step d i o)
    (reset : ∃ d ∈ ds, ∃ o, ∀ i, Step d i o) :
    ∃ o, ∀ i, Realizes ds i o := by
  induction ds with
  | nil => simp at reset
  | cons d ds ih =>
    have tailTotal := fun e (he : e ∈ ds) => total e (List.mem_cons_of_mem d he)
    obtain ⟨e, he, o, hreset⟩ := reset
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨out, hout⟩ := realizes_of_total ds tailTotal o
      exact ⟨out, fun i => realizes_cons (hreset i) hout⟩
    · obtain ⟨out, hout⟩ := ih tailTotal ⟨e, he, o, hreset⟩
      refine ⟨out, fun i => ?_⟩
      obtain ⟨mid, hmid⟩ := total d List.mem_cons_self i
      exact realizes_cons hmid (hout mid)

/-- Extended Euclid, on natural moduli with signed coefficients. -/
private theorem bezout (a b : ℕ) :
    ∃ x y : ℤ, (a.gcd b : ℤ) = a * x + b * y := by
  induction a, b using Nat.gcd.induction with
  | H0 b => exact ⟨0, 1, by simp⟩
  | H1 a b ha ih =>
    obtain ⟨x, y, hxy⟩ := ih
    refine ⟨y - (b / a : ℕ) * x, x, ?_⟩
    have hdiv : ((b % a : ℕ) : ℤ) + (a : ℤ) * ((b / a : ℕ) : ℤ) = b := by
      exact_mod_cast Nat.mod_add_div b a
    rw [Nat.gcd_rec, hxy]
    calc
      _ = (((b % a : ℕ) : ℤ) + a * ((b / a : ℕ) : ℤ)) * x +
          a * (y - ((b / a : ℕ) : ℤ) * x) := by ring1
      _ = _ := by rw [hdiv]; ring1

/-- Unique physical representation, including negative coarse addresses
in the left boundary layer. No primality of either modulus is needed. -/
theorem physical_address (T M : ℕ) (hT : 0 < T) (coprime : T.gcd M = 1) (n : ℤ) :
    ∃! sr : ℤ × ℤ, 0 ≤ sr.2 ∧ sr.2 < T ∧ n = T * sr.1 + M * sr.2 := by
  obtain ⟨u, v, hb⟩ := bezout T M
  rw [coprime] at hb
  have hT' : (0 : ℤ) < T := by exact_mod_cast hT
  let r := (v * n) % T
  let s := u * n + M * ((v * n) / T)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hT')
  have hr₁ : r < T := Int.emod_lt_of_pos _ hT'
  have addr : n = T * s + M * r := by
    have hdiv := Int.emod_add_mul_ediv (v * n) (T : ℤ)
    change r + T * (v * n / T) = v * n at hdiv
    calc
      n = ((T : ℤ) * u + M * v) * n := by rw [← hb]; simp
      _ = T * (u * n) + M * (v * n) := by ring1
      _ = _ := by rw [← hdiv]; dsimp [s]; ring1
  refine ⟨(s,r), ⟨hr₀,hr₁,addr⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨hb₀,hb₁,hab⟩
  have hbr : b = r := by
    change 0 ≤ b at hb₀
    change b < (T : ℤ) at hb₁
    change n = T * a + M * b at hab
    have congr : v * n = b + (T : ℤ) * (v * a - u * b) := by
      calc
        v * n = v * (T * a + M * b) := by rw [hab]
        _ = (((T : ℤ) * u + M * v) * b) + T * (v * a - u * b) := by ring1
        _ = _ := by rw [← hb]; simp
    dsimp [r]
    rw [congr, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb₀ hb₁]
  subst b
  change n = T * a + M * r at hab
  have ha : a = s := by exact mul_left_cancel₀ (ne_of_gt hT') (by linarith)
  exact Prod.ext ha rfl

/-- If the top digit produces carry c, the selected old edge uses coarse
sum s-M*c. The equality holds for actual integer coordinates. -/
theorem switch_edge {T M s r c x y u v : ℤ}
    (coarse : x + y = s - M * c) (fine : u + v = r + T * c) :
    (T*x + M*u) + (T*y + M*v) = T*s + M*r := by
  calc
    _ = T * (x + y) + M * (u + v) := by ring1
    _ = _ := by rw [coarse, fine]; ring1

/-- Complementarity modulo the base supplies a legal transition, with a
carry in {0,1}, for either input and any canonical target digit. -/
theorem step_of_modular_cover (d : Digit)
    (ht : 0 ≤ d.target ∧ d.target < d.base)
    (hl : ∀ x ∈ d.left, 0 ≤ x ∧ x < d.base)
    (hr : ∀ y ∈ d.right, 0 ≤ y ∧ y < d.base)
    (cover : ∀ t : ℤ, ∃ x ∈ d.left, ∃ y ∈ d.right, (x + y) % d.base = t % d.base)
    (i : Bool) : ∃ o, Step d i o := by
  obtain ⟨x,hx,y,hy,hmod⟩ := cover (d.target - bit i)
  have hx' := hl x hx
  have hy' := hr y hy
  have hbit : 0 ≤ bit i ∧ bit i ≤ 1 := by cases i <;> decide
  let z := x + y + bit i
  have hz : z % d.base = d.target := by
    dsimp [z]
    calc
      _ = ((d.target - bit i) + bit i) % d.base := by
        simp only [Int.add_emod (x+y) (bit i), Int.add_emod (d.target-bit i) (bit i), hmod]
      _ = _ := by rw [sub_add_cancel, Int.emod_eq_of_lt ht.1 ht.2]
  by_cases h : z < d.base
  · exact ⟨false,x,hx,y,hy,by rw [Int.emod_eq_of_lt (show 0 ≤ z by dsimp [z]; omega) h] at hz; simpa [z, bit] using hz⟩
  · have hcanon : (z - d.base) % d.base = z - d.base :=
      Int.emod_eq_of_lt (by omega) (by dsimp [z] at *; omega)
    have hz' : z - d.base = d.target := by
      rw [← hcanon, sub_eq_add_neg, Int.add_neg_emod_self, hz]
    exact ⟨true,x,hx,y,hy,by simp [bit]; change z = _; omega⟩

/-- Decimal-style words remain in the finite physical aperture whenever each
digit belongs to its canonical interval. -/
theorem digits_in_range (side : Digit → Set ℤ) (ds : List Digit)
    (legal : ∀ d ∈ ds, 0 < d.base ∧ ∀ x ∈ side d, 0 ≤ x ∧ x < d.base)
    {z : ℤ} (hz : z ∈ digits side ds) : 0 ≤ z ∧ z < period ds := by
  induction ds generalizing z with
  | nil => change z = 0 at hz; simp [hz,period]
  | cons d ds ih =>
    obtain ⟨lo,hlo,hi,hhi,rfl⟩ := hz
    obtain ⟨hb,hd⟩ := legal d List.mem_cons_self
    obtain ⟨hl₀,hl₁⟩ := hd lo hlo
    obtain ⟨ht₀,ht₁⟩ := ih (fun e he => legal e (List.mem_cons_of_mem d he)) hhi
    simp only [period]
    constructor
    · exact add_nonneg hl₀ (mul_nonneg hb.le ht₀)
    · have := mul_le_mul_of_nonneg_left (show hi + 1 ≤ period ds by omega) hb.le
      nlinarith

/-- First-layer physical coordinates of entities are within the advertised
aperture. Distinct (coarse,fine) pairs have distinct coordinates by
`physical_address`. -/
theorem physical_range {T M m x u : ℤ} (hT : 0 < T) (hM : 0 ≤ M)
    (hx : 0 ≤ x ∧ x ≤ m) (hu : 0 ≤ u ∧ u < T) :
    0 ≤ T*x + M*u ∧ T*x + M*u ≤ T*m + M*(T-1) := by
  exact ⟨add_nonneg (mul_nonneg hT.le hx.1) (mul_nonneg hM hu.1),
    add_le_add (mul_le_mul_of_nonneg_left hx.2 hT.le)
      (mul_le_mul_of_nonneg_left (by omega) hM)⟩

/-- The physical target window introduces at most the two indicated coarse
boundary layers. These bounds apply also when the coarse index is negative. -/
theorem coarse_bounds {T M m n s r : ℤ} (hT : 0 < T) (hM : 0 < M)
    (hn : 0 ≤ n ∧ n ≤ 2*(T*m+M*(T-1)))
    (hr : 0 ≤ r ∧ r < T) (addr : n = T*s + M*r) :
    -M < s ∧ s < 2*m + 2*M := by
  constructor
  · by_contra! h
    have hs := mul_le_mul_of_nonneg_left h hT.le
    have hmr := mul_lt_mul_of_pos_left hr.2 hM
    nlinarith
  · by_contra! h
    have hs := mul_le_mul_of_nonneg_left h hT.le
    have hmr := mul_nonneg hM.le hr.1
    nlinarith

/-- The slot labelled by none is the vertical line. The other slots are
the lines through (1,m). -/
def killsLine {K : Type*} [Field K] (a b : K) : Option K → Prop
  | none => b = 0
  | some m => a + b*m = 0

theorem projective_cover {K : Type*} [Field K] (a b : K) :
    ∃ s : Option K, killsLine a b s := by
  by_cases hb : b = 0
  · exact ⟨none,hb⟩
  · refine ⟨some (b⁻¹ * (-a)), ?_⟩
    change a + b * (b⁻¹ * -a) = 0
    rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul, add_neg_cancel]

/-- The private request is fixed before selecting a slot. The requested
coordinates off the private plane may depend arbitrarily on the selected
slot, as can the chosen backup edge. The premise is the output needed from
the annihilator calculation for that edge. -/
theorem private_request {K F L R : Type*} [Field K] (a b : K)
    (free : Option K → F)
    (available : Option K → L → R → K → K → F → Prop)
    (fiber : ∀ s x y f, killsLine x y s → ∃ l r, available s l r x y f) :
    ∃ s l r, available s l r a b (free s) := by
  obtain ⟨s,hs⟩ := projective_cover a b
  obtain ⟨l,r,h⟩ := fiber s a b (free s) hs
  exact ⟨s,l,r,h⟩

def endpoint (x : ℤ) (e : ℤ × ℤ) : Prop := x = e.1 ∨ x = e.2

/-- Co-slot alternatives cannot give a second common slot to an
edge registered outside the current block. The globally abandoned cross sums
and the disjoint coarse address blocks are both used here. -/
theorem no_foreign_slot (block abandoned : Set ℤ) (slot : Set (ℤ × ℤ))
    (inBlock : ∀ e ∈ slot, e.1 + e.2 ∈ block)
    (cross : ∀ e ∈ slot, ∀ f ∈ slot, e ≠ f →
      ∀ x y, endpoint x e → endpoint y f → x+y ∈ abandoned)
    {x y : ℤ} (hxy : x ≠ y) (outside : x+y ∉ block) (retained : x+y ∉ abandoned) :
    ¬ ((∃ e ∈ slot, endpoint x e) ∧ ∃ f ∈ slot, endpoint y f) := by
  rintro ⟨⟨e,he,hx⟩,f,hf,hy⟩
  by_cases hef : e = f
  · subst f
    obtain h | h := hx <;> obtain h' | h' := hy
    · exact hxy (h.trans h'.symm)
    · exact outside (by simpa [h,h'] using inBlock e he)
    · exact outside (by simpa [h,h',add_comm] using inBlock e he)
    · exact hxy (h.trans h'.symm)
  · exact retained (cross e he f hf hef x y hx hy)
end RO0001.Recovery

end

/- ### ROCore/DigitWords.lean -/

section

noncomputable section
namespace ROCore.DigitWords
open Finset RO0001.Recovery

def word {a b : ℕ} (L R : Fin a → Set ℤ) (v : Fin a → Fin b) : List Digit :=
  List.ofFn fun i => ⟨b,(v i).val,L i,R i⟩

private theorem place_value {a b : ℕ} (L R : Fin a → Set ℤ) (v : Fin a → Fin b) :
    targetValue (word L R v) = (finFunctionFinEquiv v).val ∧
    period (word L R v) = (b:ℤ)^a := by
  induction a with
  | zero => simp [word,targetValue,period]
  | succ a ih =>
    obtain ⟨ht,hp⟩ := ih (L ∘ Fin.succ) (R ∘ Fin.succ) (v ∘ Fin.succ)
    simp only [word,List.ofFn_succ,targetValue,period]
    simp only [word,Function.comp_apply] at ht hp
    rw [ht,hp]
    constructor
    · simp only [finFunctionFinEquiv_apply, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
        mul_one, Fin.val_succ, Nat.cast_add]
      simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
        Function.comp_apply, pow_succ, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

/-- Only the distinguished positions of this color pair need a positive
density of reset digits. All positions must permit both incoming carries. -/
theorem few_unsynchronized {a b : ℕ} (L R : Fin a → Set ℤ)
    (lb : ∀ i x, x ∈ L i → 0 ≤ x ∧ x < b) (rb : ∀ i y, y ∈ R i → 0 ≤ y ∧ y < b)
    (cover : ∀ i (t : ℤ), ∃ x ∈ L i, ∃ y ∈ R i, (x+y)%b=t%b)
    (S : Finset (Fin a)) (good : Fin a → Finset (Fin b))
    (size : ∀ i ∈ S, b ≤ 32*(good i).card)
    (reset : ∀ i ∈ S, ∀ u ∈ good i, ∃ o, ∀ c, Step ⟨b,↑(u:Fin b).val,L i,R i⟩ c o) :
    ∃ bad : Finset (Fin (b^a)), 32^S.card*bad.card ≤ 31^S.card*b^a ∧
      ∀ t ∉ bad, let ds := word L R (finFunctionFinEquiv.symm t)
        ∃ out, ∀ c, ∃ x ∈ digits Digit.left ds, ∃ y ∈ digits Digit.right ds,
          x+y+bit c = (t.val:ℤ)+(b:ℤ)^a*bit out := by
  classical
  let D := fun i => if i ∈ S then (good i)ᶜ else univ
  let E := Fintype.piFinset D
  let bad := E.map finFunctionFinEquiv.toEmbedding
  have factor (n : ℕ) : (∏ i : Fin a, if i ∈ S then n else 1) = n^S.card := by
    rw [Finset.prod_ite]; simp
  have row (i : Fin a) : (if i∈S then 32 else 1)*(D i).card ≤
      (if i∈S then 31 else 1)*b := by
    by_cases h : i∈S
    · simp only [D,h,ite_true,card_compl,Fintype.card_fin]
      have hs := size i h
      have hc := (good i).card_le_univ
      simp at hc
      omega
    · simp [D,h]
  refine ⟨bad,?_,?_⟩
  · have hh := Finset.prod_le_prod' (s := univ) (fun i _ => row i)
    rw [prod_mul_distrib, prod_mul_distrib, factor, factor] at hh
    simpa only [bad,card_map,E,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin] using hh
  · intro t hbad
    let v := finFunctionFinEquiv.symm t
    have exc : v ∉ E := fun hv => hbad (mem_map.mpr ⟨v,hv,finFunctionFinEquiv.apply_symm_apply t⟩)
    have hit : ∃ i ∈ S, v i ∈ good i := by
      by_contra! hn
      apply exc
      apply Fintype.mem_piFinset.mpr
      intro i
      by_cases hi : i∈S <;> simp [D,hi,hn]
    obtain ⟨i,hi,ui⟩ := hit
    obtain ⟨o,ho⟩ := reset i hi (v i) ui
    obtain ⟨out, hout⟩ := synchronizing_digit (word L R v) (by
      intro e he c
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp he
      exact step_of_modular_cover _ ⟨Int.natCast_nonneg _, by change ((v j).val:ℤ) < (b:ℤ); exact_mod_cast (v j).isLt⟩
        (lb j) (rb j) (cover j) c)
      ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,o,ho⟩
    obtain ⟨ht,hp⟩ := place_value L R v
    refine ⟨out,fun c => ?_⟩
    simpa only [Realizes,ht,hp,v, Equiv.apply_symm_apply] using hout c

theorem enough_positions {ε : ℝ} (hε : 0 < ε) : ∃ s : ℕ, (31/32 : ℝ)^s < ε :=
  exists_pow_lt_of_lt_one hε (by norm_num)

end ROCore.DigitWords

end
end

/- ### ROCore/BuffersPacking.lean -/

section

noncomputable section
namespace ROCore.Buffers
open Finset RO0001.Recovery

/-- All integer values of words whose letters come from the indicated rows.
Digit zero is least significant. -/
def pack (b : ℕ) : {a : ℕ} → (Fin a → Finset ℤ) → Finset ℤ
  | 0, _ => {0}
  | _a+1, L => ((L 0) ×ˢ pack b (L ∘ Fin.succ)).image (fun t => t.1 + b*t.2)

theorem pack_card {b a C : ℕ} (L : Fin a → Finset ℤ) (hc : ∀ i, (L i).card ≤ C) :
    (pack b L).card ≤ C^a := by
  induction a with
  | zero => simp [pack]
  | succ a ih =>
    apply card_image_le.trans
    rw [card_product,pow_succ']
    exact Nat.mul_le_mul (hc _) (ih (L ∘ Fin.succ) (fun i => hc _))

theorem pack_range {b a : ℕ} (hb : 0 < b) (L : Fin a → Finset ℤ)
    (legal : ∀ i x, x ∈ L i → 0 ≤ x ∧ x < b) :
    ∀ x ∈ pack b L, 0 ≤ x ∧ x < (b:ℤ)^a := by
  induction a with
  | zero => simp [pack]
  | succ a ih =>
    intro x hx
    obtain ⟨⟨u,v⟩,hm,rfl⟩ := mem_image.mp hx
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    obtain ⟨h₁,h₂⟩ := legal _ _ hu
    obtain ⟨h₃,h₄⟩ := ih (L ∘ Fin.succ) (fun i => legal _) _ hv
    change 0 ≤ u+b*v ∧ u+b*v < (b:ℤ)^(a+1)
    rw [pow_succ']
    constructor
    · positivity
    · have := mul_le_mul_of_nonneg_left (show v+1 ≤ (b:ℤ)^a by omega) (Int.natCast_nonneg b)
      linarith

private theorem pack_digits {a b : ℕ} (L R : Fin a → Finset ℤ) (v : Fin a → Fin b) :
    let ds := DigitWords.word (fun i => L i) (fun i => R i) v
    digits Digit.left ds = ↑(pack b L) ∧ digits Digit.right ds = ↑(pack b R) := by
  induction a with
  | zero => simp [DigitWords.word, digits, pack]
  | succ a ih =>
    obtain ⟨hl,hr⟩ := ih (L ∘ Fin.succ) (R ∘ Fin.succ) (v ∘ Fin.succ)
    simp only [DigitWords.word,Function.comp_apply] at hl hr
    constructor <;> ext x <;>
      simp [DigitWords.word,List.ofFn_succ,digits,pack,hl,hr,Function.comp_def,
        Prod.exists, and_assoc,eq_comm]

theorem pack_few_bad {a b s : ℕ} (L R : Fin a → Finset ℤ)
    (lb : ∀ i x, x ∈ L i → 0 ≤ x ∧ x < b) (rb : ∀ i y, y ∈ R i → 0 ≤ y ∧ y < b)
    (cover : ∀ i (t : ℤ), ∃ x ∈ L i, ∃ y ∈ R i, (x+y)%b=t%b)
    (S : Finset (Fin a)) (hs : S.card=s) (good : Fin a → Finset (Fin b))
    (size : ∀ i ∈ S, b ≤ 32*(good i).card)
    (reset : ∀ i ∈ S, ∀ u ∈ good i, ∃ o, ∀ c, Step ⟨b,↑(u:Fin b).val,L i,R i⟩ c o) :
    ∃ bad : Finset (Fin (b^a)), 32^s*bad.card ≤ 31^s*b^a ∧
      ∀ t ∉ bad, ∃ out, ∀ c, ∃ x ∈ pack b L, ∃ y ∈ pack b R,
        x+y+bit c = (t.val:ℤ)+(b:ℤ)^a*bit out := by
  obtain ⟨bad,hb,ht⟩ := DigitWords.few_unsynchronized _ _ lb rb cover S good size reset
  refine ⟨bad,hs ▸ hb,?_⟩
  intro t h
  obtain ⟨o,ho⟩ := ht t h
  have H := pack_digits L R (finFunctionFinEquiv.symm t)
  refine ⟨o,fun c => ?_⟩
  obtain ⟨x,hx,y,hy,he⟩ := ho c
  refine ⟨x,?_,y,?_,he⟩
  · change x ∈ (↑(pack b L) : Set ℤ)
    rw [← H.1]
    exact hx
  · change y ∈ (↑(pack b R) : Set ℤ)
    rw [← H.2]
    exact hy

theorem pack_mixed {a b : ℕ} (hb : 0 < b) (L R : Fin a → Finset ℤ)
    (full : ∀ i (r : ℕ), r < b → ∃ x ∈ L i, ∃ y ∈ R i, x+y = r) :
    ∀ r : ℕ, r < b^a → ∃ x ∈ pack b L, ∃ y ∈ pack b R, x+y=r := by
  induction a with
  | zero =>
    intro r hr
    have : r = 0 := by simpa using hr
    simp [this,pack]
  | succ a ih =>
    intro r hr
    obtain ⟨u,hu,v,hv,he⟩ := full 0 _ (Nat.mod_lt r hb)
    obtain ⟨x,hx,y,hy,ht⟩ := ih (L ∘ Fin.succ) (R ∘ Fin.succ) (fun i => full _) (r/b)
      ((Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hr))
    have hx' : (u,x) ∈ L 0 ×ˢ pack b (L ∘ Fin.succ) := mem_product.mpr ⟨hu,hx⟩
    have hy' : (v,y) ∈ R 0 ×ˢ pack b (R ∘ Fin.succ) := mem_product.mpr ⟨hv,hy⟩
    refine ⟨_,mem_image_of_mem _ hx',_,mem_image_of_mem _ hy',?_⟩
    have hdiv : ((r%b : ℕ):ℤ) + (b:ℤ)*(r/b : ℕ) = (r:ℤ) := by exact_mod_cast Nat.mod_add_div r b
    change (u + b*x)+(v+b*y) = _
    linear_combination he + b*ht + hdiv

end ROCore.Buffers

end
end

/- ### Model.lean -/

section

namespace RO
open Finset

noncomputable def J (n : ℕ) : Finset ℤ := Icc 0 (n : ℤ)
abbrev Point := ℤ × ℤ

def ISum (s t : Finset ℤ) : Finset ℤ :=
  (s ×ˢ t).image fun p => p.1 + p.2

def PSum (s t : Finset Point) : Finset Point :=
  (s ×ˢ t).image fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2)

@[simp] theorem mem_ISum {s t : Finset ℤ} {x : ℤ} :
    x ∈ ISum s t ↔ ∃ a ∈ s, ∃ b ∈ t, a + b = x := by
  simp [ISum, Prod.exists, and_assoc]

@[simp] theorem mem_PSum {s t : Finset Point} {x : Point} :
    x ∈ PSum s t ↔ ∃ a ∈ s, ∃ b ∈ t, (a.1+b.1,a.2+b.2) = x := by
  simp only [PSum, mem_image, Prod.exists, mem_product]
  aesop

def Basis (n : ℕ) (A : Finset Point) : Prop :=
  A ⊆ J n ×ˢ J 2 ∧ PSum A A = J (2*n) ×ˢ J 4

def PairOK (n : ℕ) (b c : Finset ℤ) : Prop :=
  b ⊆ J n ∧ c ⊆ J n ∧ ISum b b = J (2*n) ∧ ISum b c = J (2*n)

def row (A : Finset Point) (i : ℤ) : Finset ℤ :=
  (A.filter fun p => p.2 = i).image Prod.fst

def level (b : Finset ℤ) (i : ℤ) : Finset Point := b ×ˢ {i}

def assemble (u c w : Finset ℤ) : Finset Point := level u 0 ∪ level c 1 ∪ level w 2

@[simp] theorem mem_row {A : Finset Point} {x i : ℤ} :
    x ∈ row A i ↔ (x,i) ∈ A := by simp [row, Prod.exists]

@[simp] theorem mem_level {b : Finset ℤ} {x y i : ℤ} :
    (x,y) ∈ level b i ↔ x ∈ b ∧ y = i := by simp [level,eq_comm]

theorem recover {A : Finset Point} {n : ℕ} (h : A ⊆ J n ×ˢ J 2) :
    assemble (row A 0) (row A 1) (row A 2) = A := by
  ext ⟨x,y⟩
  simp only [assemble, mem_union, mem_level, mem_row]
  constructor
  · rintro (((h|h)|h)) <;> obtain ⟨ha,rfl⟩ := h <;> assumption
  · intro hp
    have hy := (mem_product.mp (h hp)).2
    change y ∈ Icc (0:ℤ) 2 at hy
    obtain ⟨h0,h2⟩ := mem_Icc.mp hy
    interval_cases y <;> simp_all

theorem card_assemble (u c w : Finset ℤ) :
    (assemble u c w).card = u.card+c.card+w.card := by
  have dis (s t : Finset ℤ) (i j : ℤ) (h : i ≠ j) : Disjoint (level s i) (level t j) := by
    rw [Finset.disjoint_left]
    rintro ⟨x,y⟩ hs ht
    exact h ((mem_level.mp hs).2.symm.trans (mem_level.mp ht).2)
  rw [assemble, card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨dis u w 0 2 (by decide), dis c w 1 2 (by decide)⟩),
    card_union_of_disjoint (dis u c 0 1 (by decide))]
  simp [level]

theorem sum_comm (s t : Finset ℤ) : ISum s t = ISum t s := by
  ext x
  simp only [mem_ISum]
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,add_comm ..⟩

theorem sum_subset {n : ℕ} {s t : Finset ℤ} (hs : s ⊆ J n) (ht : t ⊆ J n) :
    ISum s t ⊆ J (2*n) := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_ISum.mp hx
  obtain ⟨ha,ha'⟩ := mem_Icc.mp (hs ha)
  obtain ⟨hb,hb'⟩ := mem_Icc.mp (ht hb)
  apply mem_Icc.mpr
  push_cast
  constructor <;> omega

theorem outer_conditions {n : ℕ} {A : Finset Point} (h : Basis n A) :
    PairOK n (row A 0) (row A 1) ∧ PairOK n (row A 2) (row A 1) := by
  have sub (i : ℤ) : row A i ⊆ J n := fun _ hx => (mem_product.mp (h.1 (mem_row.mp hx))).1
  have cover (x y : ℤ) (hx : x ∈ J (2*n)) (hy : y ∈ J 4) :
      ∃ a b c d : ℤ, (a,b) ∈ A ∧ (c,d) ∈ A ∧ a+c=x ∧ b+d=y ∧
        0 ≤ b ∧ b ≤ 2 ∧ 0 ≤ d ∧ d ≤ 2 := by
    have hm : (x,y) ∈ PSum A A := h.2.symm ▸ mem_product.mpr ⟨hx,hy⟩
    obtain ⟨⟨a,b⟩,hab,⟨c,d⟩,hcd,he⟩ := mem_PSum.mp hm
    obtain ⟨hx',hy'⟩ := Prod.mk.inj he
    obtain ⟨b0,b2⟩ := mem_Icc.mp (mem_product.mp (h.1 hab)).2
    obtain ⟨d0,d2⟩ := mem_Icc.mp (mem_product.mp (h.1 hcd)).2
    exact ⟨a,b,c,d,hab,hcd,hx',hy',b0,b2,d0,d2⟩
  have edge (i j : ℤ) (hk : (i,j)=(0,0) ∨ (i,j)=(0,1) ∨ (i,j)=(2,1) ∨ (i,j)=(2,2)) :
      ISum (row A i) (row A j) = J (2*n) := by
    apply Subset.antisymm (sum_subset (sub i) (sub j))
    intro x hx
    have hi : i+j ∈ J 4 := by rcases hk with h|h|h|h <;> cases h <;> decide
    obtain ⟨a,b,c,d,hab,hcd,hx',hy',b0,b2,d0,d2⟩ := cover x (i+j) hx hi
    have alt : (b=i ∧ d=j) ∨ (b=j ∧ d=i) := by
      rcases hk with he|he|he|he <;> cases he <;> omega
    rw [mem_ISum]
    rcases alt with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨a,mem_row.mpr hab,c,mem_row.mpr hcd,hx'⟩
    · exact ⟨c,mem_row.mpr hcd,a,mem_row.mpr hab,(add_comm ..).trans hx'⟩
  exact ⟨⟨sub _,sub _,edge _ _ (by decide),edge _ _ (by decide)⟩,
    ⟨sub _,sub _,edge _ _ (by decide),edge _ _ (by decide)⟩⟩

theorem copy_basis {n : ℕ} {b c : Finset ℤ} (h : PairOK n b c) :
    Basis n (assemble b c b) := by
  have sub : assemble b c b ⊆ J n ×ˢ J 2 := by
    rintro ⟨x,y⟩ hp
    simp only [assemble, mem_union, mem_level] at hp
    rcases hp with ((⟨hb,rfl⟩|⟨hc,rfl⟩)|⟨hb,rfl⟩)
    · exact mem_product.mpr ⟨h.1 hb,by dsimp; decide⟩
    · exact mem_product.mpr ⟨h.2.1 hc,by dsimp; decide⟩
    · exact mem_product.mpr ⟨h.1 hb,by dsimp; decide⟩
  refine ⟨sub,Subset.antisymm ?_ ?_⟩
  · rintro ⟨x,y⟩ hp
    obtain ⟨⟨a,i⟩,ha,⟨b,j⟩,hb,he⟩ := mem_PSum.mp hp
    cases he
    obtain ⟨ha,hi⟩ := mem_product.mp (sub ha)
    obtain ⟨hb,hj⟩ := mem_product.mp (sub hb)
    simp only [J, mem_Icc] at *
    apply mem_product.mpr
    simp only [mem_Icc, Nat.cast_mul, Nat.cast_ofNat]
    constructor <;> constructor <;> omega
  · rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have bb := mem_ISum.mp (h.2.2.1.symm ▸ hx)
    have bc := mem_ISum.mp (h.2.2.2.symm ▸ hx)
    obtain ⟨p,hpb,q,hq,hpq⟩ := bb
    obtain ⟨s,hs,t,ht,hst⟩ := bc
    change y ∈ Icc (0:ℤ) 4 at hy
    obtain ⟨hy0,hy4⟩ := mem_Icc.mp hy
    apply mem_PSum.mpr
    interval_cases y
    · exact ⟨(p,0),by simp [assemble,hpb],(q,0),by simp [assemble,hq],by simp [hpq]⟩
    · exact ⟨(s,0),by simp [assemble,hs],(t,1),by simp [assemble,ht],by simp [hst]⟩
    · exact ⟨(p,0),by simp [assemble,hpb],(q,2),by simp [assemble,hq],by simp [hpq]⟩
    · exact ⟨(s,2),by simp [assemble,hs],(t,1),by simp [assemble,ht],by simp [hst]⟩
    · exact ⟨(p,2),by simp [assemble,hpb],(q,2),by simp [assemble,hq],by simp [hpq]⟩

theorem budget_equiv (n k : ℕ) :
    (∃ A, Basis n A ∧ A.card ≤ k) ↔
    ∃ b c, PairOK n b c ∧ 2*b.card+c.card ≤ k := by
  constructor
  · rintro ⟨A,h,hk⟩
    obtain ⟨hu,hw⟩ := outer_conditions h
    have sz := card_assemble (row A 0) (row A 1) (row A 2)
    rw [recover h.1] at sz
    by_cases hh : (row A 0).card ≤ (row A 2).card
    · exact ⟨_,_,hu,by omega⟩
    · exact ⟨_,_,hw,by omega⟩
  · rintro ⟨b,c,hok,hk⟩
    exact ⟨_,copy_basis hok,by rw [card_assemble]; omega⟩

theorem full_pair (n : ℕ) : PairOK n (J n) (J n) := by
  have eq : ISum (J n) (J n) = J (2*n) := by
    apply Subset.antisymm (sum_subset (fun _ h => h) (fun _ h => h))
    intro x hx
    obtain ⟨h0,h2⟩ := mem_Icc.mp hx
    push_cast at h2
    rw [mem_ISum]
    by_cases h : x ≤ (n:ℤ)
    · exact ⟨x,mem_Icc.mpr ⟨h0,h⟩,0,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · exact ⟨n,mem_Icc.mpr ⟨by omega,by omega⟩,x-n,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
  exact ⟨fun _ h => h,fun _ h => h,eq,eq⟩

noncomputable def planarMin (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ k, ∃ A, Basis n A ∧ A.card ≤ k from
    ⟨_,_,copy_basis (full_pair n),le_rfl⟩)

noncomputable def pairMin (n : ℕ) : ℕ := by
  classical
  exact Nat.find (show ∃ k, ∃ b c, PairOK n b c ∧ 2*b.card+c.card ≤ k from
    ⟨_,_,_,full_pair n,le_rfl⟩)

theorem pairMin_spec (n : ℕ) : ∃ b c, PairOK n b c ∧ 2*b.card+c.card ≤ pairMin n := by
  classical
  unfold pairMin
  apply Nat.find_spec (p := fun k => ∃ b c, PairOK n b c ∧ 2*b.card+c.card ≤ k)

theorem planarMin_spec (n : ℕ) : ∃ A, Basis n A ∧ A.card ≤ planarMin n := by
  classical
  unfold planarMin
  apply Nat.find_spec (p := fun k => ∃ A, Basis n A ∧ A.card ≤ k)

theorem reduction (n : ℕ) : planarMin n = pairMin n := by
  classical
  apply Nat.le_antisymm
  · apply Nat.find_min'
    exact (budget_equiv n _).mpr (pairMin_spec n)
  · apply Nat.find_min'
    exact (budget_equiv n _).mp (planarMin_spec n)

end RO

end

/- ### ROCore/Cyclic.lean -/

section

namespace ROCore.Cyclic

open Finset

def point (p a x e : ℤ) : ℤ := x + p * ((a*x+e)%p)

noncomputable def long (p D a : ℤ) : Finset ℤ :=
  (Ico 0 p).image (fun x => point p a x 0) ∪ (Ico (p-D) p).image (fun x => point p a x (-1))

private theorem main_mem {p D a x : ℤ} (hx : 0 ≤ x ∧ x < p) :
    point p a x 0 ∈ long p D a :=
  mem_union_left _ (mem_image_of_mem _ (mem_Ico.mpr hx))

private theorem extra_mem {p D a x : ℤ} (hx : p-D ≤ x ∧ x < p) :
    point p a x (-1) ∈ long p D a :=
  mem_union_right _ (mem_image_of_mem _ (mem_Ico.mpr hx))

theorem long_card_le {p D a : ℤ} :
    (long p D a).card ≤ p.toNat + D.toNat := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · apply card_image_le.trans
    simp [Int.card_Ico]
  · apply card_image_le.trans
    simp [Int.card_Ico]

theorem long_in_aperture {p D a x : ℤ} (hp : 0 < p) (hD : D ≤ p) (hx : x ∈ long p D a) :
    0 ≤ x ∧ x < p*p := by
  have bound (y e : ℤ) (hy : 0 ≤ y ∧ y < p) : 0 ≤ point p a y e ∧ point p a y e < p*p := by
    have h0 := Int.emod_nonneg (a*y+e) (ne_of_gt hp)
    have h1 := Int.emod_lt_of_pos (a*y+e) hp
    unfold point
    constructor
    · exact add_nonneg hy.1 (mul_nonneg hp.le h0)
    · nlinarith only [mul_le_mul_of_nonneg_left (show (a*y+e)%p ≤ p-1 by omega) hp.le, hy.2]
  rcases mem_union.mp hx with h | h
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact bound _ _ (mem_Ico.mp hy)
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨h0,h1⟩ := mem_Ico.mp hy
    exact bound _ _ ⟨by omega,h1⟩

private theorem pack {p a b x y e c r t : ℤ} (low : x+y=r+p*c)
    (hi : (a-b)*x+b*r+(e+c) ≡ t [ZMOD p]) :
    point p a x 0 + point p b y e ≡ r+p*t [ZMOD p*p] := by
  have hh : (a*x+0)%p + (b*y+e)%p + c ≡ t [ZMOD p] := by
    calc
      _ ≡ (a*x+0) + (b*y+e) + c [ZMOD p] :=
        ((Int.mod_modEq ..).add (Int.mod_modEq ..)).add_right _
      _ = ((a-b)*x+b*r+(e+c)) + p*(b*c) := by
        have eq : y = r+p*c-x := by omega
        rw [eq]
        ring
      _ ≡ t [ZMOD p] := Int.modEq_add_fac_self.trans hi
  calc
    _ = r + p*((a*x+0)%p + (b*y+e)%p + c) := by
      unfold point
      linear_combination low
    _ ≡ r+p*t [ZMOD p*p] := hh.mul_left'.add_left _

/-- Pairwise construction for any two slopes with a positive inverse difference d ≤ D. -/
theorem pair_covers {p D a b d : ℤ} (hD : D < p) (hd : 0 < d) (hdD : d ≤ D)
    (inv : (a-b)*d ≡ 1 [ZMOD p]) (r t : ℤ) (hr : 0 ≤ r ∧ r < p) :
    ∃ u ∈ long p D a, ∃ v ∈ long p D b, u+v ≡ r+p*t [ZMOD p*p] := by
  have hp : 0 < p := by omega
  let x := (d*(t-b*r))%p
  have hx : 0 ≤ x ∧ x < p := ⟨Int.emod_nonneg _ (ne_of_gt hp),Int.emod_lt_of_pos _ hp⟩
  have init : (a-b)*x+b*r ≡ t [ZMOD p] := by
    calc
      _ ≡ (a-b)*(d*(t-b*r))+b*r [ZMOD p] :=
        ((Int.mod_modEq ..).mul_left _).add_right _
      _ = (a-b)*d*(t-b*r)+b*r := by ring
      _ ≡ 1*(t-b*r)+b*r [ZMOD p] := (inv.mul_right _).add_right _
      _ = t := by ring
  by_cases zero : x ≤ r
  · refine ⟨_,main_mem hx,_,main_mem (x := r-x) ⟨by omega,by omega⟩,?_⟩
    apply pack (c := 0) (by ring)
    simpa using init
  · by_cases border : 0 ≤ x-d ∧ x-d ≤ r
    · refine ⟨_,main_mem hx,_,extra_mem (x := r-x+p) ⟨by omega,by omega⟩,?_⟩
      apply pack (c := 1) (by ring)
      simpa using init
    · let z := if 0 ≤ x-d then x-d else x-d+p
      have hz : 0 ≤ z ∧ z < p ∧ r < z := by dsimp [z]; split <;> omega
      have modz : z ≡ x-d [ZMOD p] := by
        dsimp [z]
        split
        · rfl
        · exact Int.add_modEq_right
      have shift : (a-b)*z+b*r+(0+1) ≡ t [ZMOD p] := by
        calc
          _ ≡ (a-b)*(x-d)+b*r+(0+1) [ZMOD p] :=
            ((modz.mul_left _).add_right _).add_right _
          _ = ((a-b)*x+b*r) - ((a-b)*d) + 1 := by ring
          _ ≡ t-1+1 [ZMOD p] := (init.sub inv).add_right _
          _ = t := by ring
      refine ⟨_,main_mem ⟨hz.1,hz.2.1⟩,_,main_mem (x := r-z+p) ⟨by omega,by omega⟩,?_⟩
      exact pack (c := 1) (by ring) shift

/-- Choose p = 1+D*h.  Then slope i is -i*h, with inverse difference D/(i-j). -/
theorem numbered_pair {D h i j d : ℤ} (hD : 0 < D) (hh : 1 < h) (hij : j < i)
    (hd : 0 < d) (factor : (i-j)*d = D) (r t : ℤ)
    (hr : 0 ≤ r ∧ r < 1+D*h) :
    let p := 1+D*h
    ∃ u ∈ long p D (-i*h), ∃ v ∈ long p D (-j*h), u+v ≡ r+p*t [ZMOD p*p] := by
  dsimp only
  have hdD : d ≤ D := by nlinarith only [factor,mul_nonneg (show 0 ≤ i-j-1 by omega) hd.le]
  have hdP : D < 1+D*h := by nlinarith only [mul_nonneg hD.le (show 0 ≤ h-1 by omega)]
  apply pair_covers hdP hd hdD _ r t hr
  apply Int.modEq_iff_dvd.mpr
  refine ⟨1,?_⟩
  linear_combination h*factor

/-- All indices 0 ≤ j < i ≤ k carry the same factorial D and the same p. -/
theorem factorial_pair (k i j : ℕ) (hij : j < i) (hik : i ≤ k) (h r t : ℤ)
    (hh : 1 < h) (hr : 0 ≤ r ∧ r < 1+(k.factorial : ℤ)*h) :
    let D : ℤ := k.factorial
    let p := 1+D*h
    ∃ u ∈ long p D (-(i:ℤ)*h), ∃ v ∈ long p D (-(j:ℤ)*h), u+v ≡ r+p*t [ZMOD p*p] := by
  obtain ⟨d,hd⟩ := Nat.dvd_factorial (show 0 < i-j by omega) (show i-j ≤ k by omega)
  have hD := k.factorial_pos
  have hd0 : 0 < d := by
    by_contra! hn
    have z : d = 0 := by omega
    simp [z] at hd
    omega
  apply numbered_pair (d := d) (by exact_mod_cast hD) hh (by exact_mod_cast hij)
    (by exact_mod_cast hd0) _ r t hr
  have he : (↑(i-j : ℕ) : ℤ)*(d:ℤ) = k.factorial := by exact_mod_cast hd.symm
  simpa only [Nat.cast_sub hij.le] using he

/-- Integer, unwrapped long-short coverage with one common short interval. -/
theorem long_short {p D a d : ℤ} (hp : 0 < p) (hd : 0 < d) (hdD : d ≤ D)
    (inv : a*d ≡ 1 [ZMOD p]) (r t : ℤ) (hr : 0 ≤ r ∧ r < p) (ht : 0 ≤ t ∧ t < p) :
    ∃ u ∈ long p D a, ∃ v ∈ Ico 0 (p+D), u+v = r+p*t := by
  let low := fun y : ℤ => (d*y)%p
  have bounds (y : ℤ) : 0 ≤ low y ∧ low y < p :=
    ⟨Int.emod_nonneg _ (ne_of_gt hp),Int.emod_lt_of_pos _ hp⟩
  have main (y : ℤ) (hy : 0 ≤ y ∧ y < p) : low y + p*y ∈ long p D a := by
    have heav : a * low y + 0 ≡ y [ZMOD p] := by
      rw [add_zero]
      calc
        _ ≡ a*(d*y) [ZMOD p] := (Int.mod_modEq ..).mul_left _
        _ = (a*d)*y := by ring
        _ ≡ 1*y [ZMOD p] := inv.mul_right _
        _ = y := one_mul _
    have eq := heav.eq.trans (Int.emod_eq_of_lt hy.1 hy.2)
    have hm := main_mem (D := D) (a := a) (bounds y)
    simpa only [point, eq] using hm
  by_cases fits : low t ≤ r
  · exact ⟨_,main t ht,r-low t,mem_Ico.mpr ⟨by omega,by have := (bounds t).1; omega⟩,by ring⟩
  · have tpos : 0 < t := by
      by_contra! bad
      have z : t = 0 := by omega
      simp [z,low] at fits
      omega
    have prev := bounds (t-1)
    have plus : low t ≤ low (t-1)+d := by
      by_cases ltP : low (t-1)+d < p
      · have step : low (t-1)+d ≡ d*t [ZMOD p] := by
          calc
            _ ≡ d*(t-1)+d [ZMOD p] := (Int.mod_modEq ..).add_right _
            _ = d*t := by ring
        exact le_of_eq (step.eq.symm.trans (Int.emod_eq_of_lt (by omega) ltP))
      · have := (bounds t).2
        omega
    refine ⟨_,main (t-1) ⟨by omega,by omega⟩,p+r-low (t-1),mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    ring

/-- Every nonzero index ≤ k has access to the same short interval. -/
theorem factorial_short (k i : ℕ) (hi : 0 < i) (hik : i ≤ k) (h r t : ℤ)
    (_hh : 1 < h) (hr : 0 ≤ r ∧ r < 1+(k.factorial : ℤ)*h)
    (ht : 0 ≤ t ∧ t < 1+(k.factorial : ℤ)*h) :
    let D : ℤ := k.factorial
    let p := 1+D*h
    ∃ u ∈ long p D (-(i:ℤ)*h), ∃ v ∈ Ico 0 (p+D), u+v = r+p*t := by
  obtain ⟨d,hd⟩ := Nat.dvd_factorial hi hik
  have hD := k.factorial_pos
  have hdi : 0 < d := by
    by_contra! hn
    have z : d = 0 := by omega
    simp [z] at hd
    omega
  have f : (i:ℤ)*d = k.factorial := by exact_mod_cast hd.symm
  have hdD : d ≤ k.factorial := by
    calc
      d = 1*d := (one_mul _).symm
      _ ≤ i*d := Nat.mul_le_mul_right _ hi
      _ = _ := hd.symm
  apply long_short (d := d) (lt_of_le_of_lt hr.1 hr.2) (by exact_mod_cast hdi)
    (by exact_mod_cast hdD) _ r t hr ht
  apply Int.modEq_iff_dvd.mpr
  refine ⟨1,?_⟩
  linear_combination h*f

end ROCore.Cyclic

end

/- ### ROCore/DigitShift.lean -/

section

noncomputable section
namespace RO0001.DigitShift
open Finset Classical

/-- Canonical representatives of two oppositely shifted colors add in ℕ. -/
def Actual {b : ℕ} (A B : Finset (ZMod b)) (z : ZMod b) (r : ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, (x+z).val + (y-z).val = r

private theorem actual_count {b : ℕ} [NeZero b] (A B : Finset (ZMod b))
    (cover : ∀ t, ∃ x ∈ A, ∃ y ∈ B, x+y=t)
    (r : ℕ) (hr : r < b) :
    r+1 ≤ (univ.filter (fun z => Actual A B z r)).card := by
  classical
  obtain ⟨x,hx,y,hy,he⟩ := cover (r : ZMod b)
  rw [← card_range (r+1)]
  apply card_le_card_of_injOn (fun u : ℕ => (u : ZMod b) - x)
  · intro u hu
    have hu' := mem_range.mp hu
    have hval := ZMod.val_natCast_of_lt (show u < b by omega)
    have hsub : y - ((u : ZMod b) - x) = (r : ZMod b) - u := by rw [← he]; ring
    refine mem_filter.mpr ⟨mem_univ _,x,hx,y,hy,?_⟩
    have hle : (u : ZMod b).val ≤ (r : ZMod b).val := by
      rw [hval, ZMod.val_natCast_of_lt hr]
      omega
    rw [hsub, add_sub_cancel, ZMod.val_sub hle, hval, ZMod.val_natCast_of_lt hr]
    omega
  · intro u hu v hv e
    have h := congrArg ZMod.val (sub_left_inj.mp e)
    rw [ZMod.val_natCast_of_lt (show u < b by have := mem_range.mp hu; omega),
      ZMod.val_natCast_of_lt (show v < b by have := mem_range.mp hv; omega)] at h
    exact h

/-- A single shift works at both consecutive targets for a positive fraction
of the digits. Every target in the returned set is a positive canonical digit. -/
theorem exists_shift {b : ℕ} [NeZero b] (hb : 8 ≤ b) (A B : Finset (ZMod b))
    (cover : ∀ t, ∃ x ∈ A, ∃ y ∈ B, x+y=t) :
    ∃ z : ZMod b, ∃ D : Finset ℕ, b ≤ 32*D.card ∧
      ∀ r ∈ D, 0 < r ∧ r < b ∧ Actual A B z r ∧ Actual A B z (r-1) := by
  classical
  let R := Ico (b-b/4) b
  let good := fun (z : ZMod b) (r : ℕ) => Actual A B z r ∧ Actual A B z (r-1)
  let rows := fun r => univ.filter (fun z => good z r)
  let cols := fun z => R.filter (good z)
  have row r (hr : r ∈ R) : b ≤ 2*(rows r).card := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hr
    let s := univ.filter (fun z => Actual A B z r)
    let t := univ.filter (fun z => Actual A B z (r-1))
    have eq : rows r = s ∩ t := by ext z; simp [rows,s,t,good]
    have hs : r+1 ≤ s.card := actual_count _ _ cover r hi
    have ht : (r-1)+1 ≤ t.card := actual_count _ _ cover _ (by omega)
    have hc := card_union_add_card_inter s t
    have hu : (s ∪ t).card ≤ b := by simpa [ZMod.card] using (s ∪ t).card_le_univ
    rw [eq]
    omega
  obtain ⟨z,_,hz⟩ := exists_max_image (univ : Finset (ZMod b)) (fun t => (cols t).card) univ_nonempty
  have double : (∑ r ∈ R, (rows r).card) = ∑ t, (cols t).card := by
    simp only [rows,cols,Finset.card_filter]
    rw [sum_comm]
  have cap : R.card * b ≤ (2*(cols z).card) * b := calc
    R.card * b = ∑ _r ∈ R, b := by simp
    _ ≤ ∑ r ∈ R, 2*(rows r).card := sum_le_sum fun r hr => row r hr
    _ = 2 * ∑ t, (cols t).card := by rw [← Finset.mul_sum,double]
    _ ≤ 2 * ∑ _t : ZMod b, (cols z).card := Nat.mul_le_mul_left 2 (sum_le_sum hz)
    _ = _ := by simp [ZMod.card]; ring
  have hcap : R.card ≤ 2*(cols z).card := Nat.le_of_mul_le_mul_right cap (by omega)
  have hR : R.card = b - (b-b/4) := Nat.card_Ico ..
  refine ⟨z,cols z, by omega,?_⟩
  intro r hr
  obtain ⟨hr,hg⟩ := mem_filter.mp hr
  obtain ⟨lo,hi⟩ := mem_Ico.mp hr
  exact ⟨by omega,hi,hg⟩

end RO0001.DigitShift

end
end

/- ### ROCore/DigitFamily.lean -/

section

noncomputable section
namespace RO0001.DigitFamily
open Finset Classical

def p (k h : ℕ) := 1 + k.factorial*h
abbrev modulus (k h : ℕ) := p k h * p k h

instance (k h : ℕ) : NeZero (modulus k h) := ⟨by unfold modulus p; positivity⟩

def color (k h i : ℕ) : Finset (ZMod (modulus k h)) :=
  (ROCore.Cyclic.long (p k h) (k.factorial : ℤ) (-(i : ℤ)*h)).image
    (fun u : ℤ => (u : ZMod (modulus k h)))

def shifted {b : ℕ} (A : Finset (ZMod b)) (z : ZMod b) := insert 0 (A.image (fun u => u+z))

theorem shifted_color_card (k h i : ℕ) (z : ZMod (modulus k h)) :
    (shifted (color k h i) z).card ≤ p k h + k.factorial + 1 := by
  apply (card_insert_le ..).trans
  apply Nat.add_le_add_right _ 1
  apply card_image_le.trans
  apply card_image_le.trans
  simpa using ROCore.Cyclic.long_card_le (p := (p k h : ℤ)) (D := (k.factorial : ℤ))
    (a := -(i : ℤ)*h)

private theorem decompose {k h n : ℕ} (hn : n < modulus k h) :
    ∃ r < p k h, ∃ t < p k h, n = r + p k h*t := by
  have hp : 0 < p k h := by unfold p; omega
  exact ⟨_, Nat.mod_lt _ hp, _, (Nat.div_lt_iff_lt_mul hp).mpr hn, (Nat.mod_add_div ..).symm⟩

theorem pair_cover (k h i j : ℕ) (hh : 1 < h) (hij : j < i) (hik : i ≤ k)
    (tgt : ZMod (modulus k h)) :
    ∃ x ∈ color k h i, ∃ y ∈ color k h j, x+y=tgt := by
  obtain ⟨r,hr,t,_,he⟩ := decompose (k := k) (h := h) (ZMod.val_lt tgt)
  obtain ⟨u,hu,v,hv,hs⟩ := ROCore.Cyclic.factorial_pair k i j hij hik h r t
    (by exact_mod_cast hh) ⟨by positivity, by exact_mod_cast hr⟩
  refine ⟨(u : ZMod (modulus k h)),mem_image_of_mem _ ?_,
    (v : ZMod (modulus k h)),mem_image_of_mem _ ?_,?_⟩
  · simpa [p] using hu
  · simpa [p] using hv
  · have hcert : u+v ≡ (tgt.val : ℤ) [ZMOD (modulus k h : ℕ)] := by
      rw [he]
      simpa [p,modulus] using! hs
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr hcert

theorem shifted_pair_cover (k h i j : ℕ) (hh : 1 < h) (hij : j < i) (hik : i ≤ k)
    (z w t : ZMod (modulus k h)) :
    ∃ x ∈ shifted (color k h i) z, ∃ y ∈ shifted (color k h j) w, x+y=t := by
  obtain ⟨u,hu,v,hv,he⟩ := pair_cover k h i j hh hij hik (t-z-w)
  refine ⟨_,mem_insert_of_mem (mem_image_of_mem _ hu),_,mem_insert_of_mem (mem_image_of_mem _ hv),?_⟩
  linear_combination he

theorem mixed_shift (k h i : ℕ) (hh : 1 < h) (hi : 0 < i) (hik : i ≤ k)
    (z : ZMod (modulus k h)) (r : ℕ) (hr : r < modulus k h) :
    ∃ a ∈ shifted (color k h i) z, ∃ v < p k h + k.factorial, a.val + v = r := by
  let tgt := (r : ZMod (modulus k h))-z
  obtain ⟨l,hl,t,ht,he⟩ := decompose (k := k) (h := h) (ZMod.val_lt tgt)
  obtain ⟨u,hu,v,hv,hs⟩ := ROCore.Cyclic.factorial_short k i hi hik h l t
    (by exact_mod_cast hh) ⟨by positivity,by exact_mod_cast hl⟩ ⟨by positivity,by exact_mod_cast ht⟩
  obtain ⟨hv0,hv'⟩ := mem_Ico.mp hv
  have hvnat : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hv0
  have hvlen : v.toNat < p k h + k.factorial := by
    exact_mod_cast (show (v.toNat : ℤ) < (p k h + k.factorial : ℕ) by simpa [hvnat,p] using hv')
  have up : (u : ZMod (modulus k h)) ∈ color k h i := mem_image_of_mem _ (by simpa [p] using hu)
  by_cases sm : v.toNat ≤ r
  · have hs' : u+v = (tgt.val : ℤ) := by simpa [he,p] using hs
    have eq : (u : ZMod (modulus k h)) + v = tgt := by
      simpa using congrArg (fun x : ℤ => (x : ZMod (modulus k h))) hs'
    have eq' : (u : ZMod (modulus k h)) + z = (r : ZMod (modulus k h)) - v.toNat := by
      have hcv : (v.toNat : ZMod (modulus k h)) = (v : ZMod (modulus k h)) := by
        simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ZMod (modulus k h))) hvnat
      rw [hcv]
      dsimp only [tgt] at eq
      linear_combination eq
    refine ⟨_,mem_insert_of_mem (mem_image_of_mem _ up),_,hvlen,?_⟩
    have vl := ZMod.val_natCast_of_lt (show v.toNat < modulus k h by omega)
    have rl := ZMod.val_natCast_of_lt hr
    rw [eq',ZMod.val_sub (by rw [vl,rl]; exact sm),rl,vl]
    omega
  · exact ⟨0,mem_insert_self ..,r,by omega,by simp⟩

theorem pair_shift_digits (k h i j : ℕ) (hh : 1 < h) (hij : j < i) (hik : i ≤ k)
    (hb : 8 ≤ modulus k h) :
    ∃ z : ZMod (modulus k h), ∃ D : Finset ℕ, modulus k h ≤ 32*D.card ∧
      ∀ r ∈ D, 0 < r ∧ r < modulus k h ∧ ∀ t ∈ ({r,r-1} : Finset ℕ),
        ∃ a ∈ shifted (color k h i) z, ∃ b ∈ shifted (color k h j) (-z), a.val+b.val=t := by
  obtain ⟨z,D,hd,hs⟩ := DigitShift.exists_shift hb _ _ (pair_cover k h i j hh hij hik)
  refine ⟨z,D,hd,?_⟩
  intro r hr
  obtain ⟨h0,hb',g,g'⟩ := hs r hr
  refine ⟨h0,hb',?_⟩
  intro t ht
  have f : DigitShift.Actual (color k h i) (color k h j) z t := by
    rcases mem_insert.mp ht with rfl | ht
    · exact g
    · exact (mem_singleton.mp ht) ▸ g'
  obtain ⟨u,hu,v,hv,e⟩ := f
  exact ⟨_,mem_insert_of_mem (mem_image_of_mem _ hu),_,mem_insert_of_mem (mem_image_of_mem _ hv),
    by simpa [sub_eq_add_neg] using e⟩

end RO0001.DigitFamily

end
end

/- ### ROCore/BuffersSchedule.lean -/

section

noncomputable section
namespace ROCore.Buffers
open Finset RO0001.DigitFamily RO0001.Recovery Classical

structure System (k P : ℕ) where
  outer : Fin k → Finset ℤ
  middle : Finset ℤ
  bounds : ∀ i x, x ∈ outer i → 0 ≤ x ∧ x < P
  middle_bounds : ∀ x ∈ middle, 0 ≤ x ∧ x < P
  bad : Fin k → Fin k → Finset (Fin P)
  sync : ∀ i j, j < i → ∀ t ∉ bad i j, ∃ out : Bool, ∀ c : Bool,
    ∃ x ∈ outer i, ∃ y ∈ outer j, x+y+bit c = (t.val:ℤ) + P*bit out
  mixed : ∀ i (t : ℕ), t < P → ∃ x ∈ outer i, ∃ y ∈ middle, x+y=t

abbrev length (k s : ℕ) := s*(k*k)

private def schedule (k s : ℕ) : Fin s × (Fin k × Fin k) ≃ Fin (length k s) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

private def asInt {b : ℕ} (A : Finset (ZMod b)) := A.image (fun x => (x.val : ℤ))

/-- The exact estimates before choosing the repetitions and the base. -/
theorem scheduled (k h s : ℕ) (hh : 1 < h) (hb : 8 ≤ modulus k h) :
    ∃ W : System k ((modulus k h)^(length k s)),
      (∀ i, (W.outer i).card ≤ (p k h+k.factorial+1)^(length k s)) ∧
      W.middle.card ≤ (p k h+k.factorial+1)^(length k s) ∧
      ∀ i j, j < i → 32^s*(W.bad i j).card ≤ 31^s*(modulus k h)^(length k s) := by
  classical
  let b := modulus k h
  let a := length k s
  have pair (i j : Fin k) : ∃ z : ZMod b, ∃ D : Finset ℕ, j < i →
      b ≤ 32*D.card ∧ ∀ r ∈ D, 0 < r ∧ r < b ∧ ∀ t ∈ ({r,r-1} : Finset ℕ),
      ∃ x ∈ shifted (color k h (i.val+1)) z, ∃ y ∈ shifted (color k h (j.val+1)) (-z),
        x.val+y.val=t := by
    by_cases e : j < i
    · obtain ⟨z,D,H⟩ := pair_shift_digits k h (i.val+1) (j.val+1) hh
        (Nat.succ_lt_succ e) i.isLt hb
      exact ⟨z,D,fun _ => H⟩
    · exact ⟨0,∅,fun h => (e h).elim⟩
  choose shift D hD using pair
  let E := schedule k s
  let tag := fun (n : Fin a) => (E.symm n).2
  let rotation := fun (i : Fin k) (n : Fin a) =>
    if i = (tag n).1 then shift (tag n).1 (tag n).2 else
    if i = (tag n).2 then -shift (tag n).1 (tag n).2 else 0
  let row := fun (i : Fin k) (n : Fin a) =>
    asInt (shifted (color k h (i.val+1)) (rotation i n))
  let m := p k h+k.factorial
  let mid := fun (_ : Fin a) => Ico (0:ℤ) m
  have hm : m ≤ b := by
    have h₁ : k.factorial ≤ k.factorial*h := Nat.le_mul_of_pos_right _ (by omega)
    have h₂ : 2 ≤ p k h := by have := k.factorial_pos; dsimp [p]; omega
    change p k h+k.factorial ≤ p k h*p k h
    have h₃ : k.factorial ≤ p k h := by dsimp [p]; omega
    nlinarith only [Nat.mul_le_mul_left (p k h) h₂,h₃]
  have rb (i n x) (hx : x ∈ row i n) : 0 ≤ x ∧ x < b := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast ZMod.val_lt u⟩
  have mb (n y) (hy : y ∈ mid n) : 0 ≤ y ∧ y < b :=
    ⟨(mem_Ico.mp hy).1,((mem_Ico.mp hy).2).trans_le (by exact_mod_cast hm)⟩
  have oc (i) : (pack b (row i)).card ≤ (m+1)^a :=
    pack_card _ (fun n => card_image_le.trans (shifted_color_card k h _ _))
  have mc : (pack b mid).card ≤ (m+1)^a := pack_card _ (fun n => by simp [mid, Int.card_Ico])
  have mix (i) : ∀ t : ℕ, t < b^a → ∃ x ∈ pack b (row i), ∃ y ∈ pack b mid, x+y=t := by
    apply pack_mixed (by omega)
    intro n r hr
    obtain ⟨u,hu,v,hv,he⟩ := mixed_shift k h _ hh (Nat.succ_pos i.val) i.isLt _ r hr
    exact ⟨_,mem_image_of_mem _ hu,v,mem_Ico.mpr ⟨by positivity,by exact_mod_cast hv⟩,
      by exact_mod_cast he⟩
  have handle (i j : Fin k) (hij : j < i) : ∃ bad : Finset (Fin (b^a)),
      32^s*bad.card ≤ 31^s*b^a ∧ ∀ t ∉ bad, ∃ out, ∀ c,
        ∃ x ∈ pack b (row i), ∃ y ∈ pack b (row j), x+y+bit c=(t.val:ℤ)+(b:ℤ)^a*bit out := by
    let emb : Fin s ↪ Fin a := ⟨fun l => E (l,(i,j)), fun x y e => congrArg Prod.fst (E.injective e)⟩
    let S := univ.map emb
    let G := univ.filter (fun u : Fin b => u.val ∈ D i j)
    have hG : (D i j).card ≤ G.card := by
      apply card_le_card_of_injOn (fun t => (⟨t%b,Nat.mod_lt _ (by omega)⟩ : Fin b))
      · intro t ht
        simpa [G,Nat.mod_eq_of_lt ((hD i j hij).2 _ ht).2.1] using ht
      · intro x hx y hy e
        have h := congrArg Fin.val e
        simpa [Nat.mod_eq_of_lt ((hD i j hij).2 _ hx).2.1,
          Nat.mod_eq_of_lt ((hD i j hij).2 _ hy).2.1] using h
    apply pack_few_bad (row i) (row j) (rb i) (rb j) _ S (by simp [S]) (fun _ => G)
      (fun _ _ => ((hD i j hij).1).trans (Nat.mul_le_mul_left 32 hG))
    · intro n hn u hu
      obtain ⟨l,_,rfl⟩ := mem_map.mp hn
      have he : tag (emb l) = (i,j) := by
        change (E.symm (E (l,i,j))).2 = _
        rw [Equiv.symm_apply_apply]
      have hrot₁ : rotation i (emb l) = shift i j := by simp [rotation,he]
      have hrot₂ : rotation j (emb l) = -shift i j := by simp [rotation,he,hij.ne]
      obtain ⟨hpos,_,H⟩ := (hD i j hij).2 _ (mem_filter.mp hu).2
      have rep (t : ℕ) (ht : t ∈ ({u.val,u.val-1} : Finset ℕ)) :
          ∃ x ∈ row i (emb l), ∃ y ∈ row j (emb l), x+y=(t:ℤ) := by
        obtain ⟨x,hx,y,hy,eq⟩ := H t ht
        simp only [row,hrot₁,hrot₂]
        exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,by exact_mod_cast eq⟩
      refine ⟨false,fun c => ?_⟩
      cases c with
      | false => simpa [Step,bit] using rep u.val (by simp)
      | true =>
        obtain ⟨x,hx,y,hy,hv⟩ := rep (u.val-1) (by simp)
        exact ⟨x,hx,y,hy,by simp [bit,hv]; omega⟩
    · intro n t
      obtain ⟨u,hu,v,hv,he⟩ := shifted_pair_cover k h (i.val+1) (j.val+1) hh
        (Nat.succ_lt_succ hij) i.isLt (rotation i n) (rotation j n) t
      refine ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,?_⟩
      apply (ZMod.intCast_eq_intCast_iff' _ _ b).mp
      simpa using he
  let bad := fun i j => if e : j < i then (handle i j e).choose else ∅
  have hs (i j) (e : j < i) := (handle i j e).choose_spec
  let W : System k (b^a) := {
    outer := fun i => pack b (row i)
    middle := pack b mid
    bounds := fun i => by simpa using pack_range (by omega : 0 < b) (row i) (rb i)
    middle_bounds := by simpa using pack_range (by omega : 0 < b) mid mb
    bad := bad
    sync := fun i j e => by simpa [bad,e] using (hs i j e).2
    mixed := mix
  }
  exact ⟨W,oc,mc,fun i j e => by simpa [W,bad,e] using (hs i j e).1⟩

end ROCore.Buffers

end
end

/- ### ROCore/Buffers.lean -/

section

noncomputable section
namespace ROCore.Buffers
open RO0001.DigitFamily Filter Topology

private theorem price_threshold (C a : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ((n+C:ℕ):ℝ)^a ≤ (1+ε)*(n:ℝ)^a := by
  have lim : Tendsto (fun n : ℕ => (1 + (C:ℝ)/n)^a) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (C:ℝ))).pow a
  obtain ⟨N,hn⟩ := eventually_atTop.mp (lim.eventually_lt_const (by linarith : 1 < 1+ε))
  refine ⟨N,fun n hN hn₀ => ?_⟩
  have hp : (0:ℝ) < n := by exact_mod_cast hn₀
  have q := mul_le_mul_of_nonneg_right (hn n hN).le (pow_nonneg hp.le a)
  rw [← mul_pow,add_mul,one_mul,div_mul_cancel₀ _ hp.ne'] at q
  simpa using q

/-- For arbitrary error, cost tolerance, requested lower bound and positive modulus,
one fixed family of integer buffers serves every color pair. -/
theorem exists_buffers (k M H : ℕ) (hk : 0 < k) (hM : 0 < M)
    (η ε : ℝ) (hη : 0 < η) (hε : 0 < ε) :
    ∃ P : ℕ, H < P ∧ P.Coprime M ∧ ∃ W : System k P,
      (∀ i, ((W.outer i).card : ℝ) ≤ (1+ε)*Real.sqrt P) ∧
      (W.middle.card : ℝ) ≤ (1+ε)*Real.sqrt P ∧
      ∀ i j, j < i → ((W.bad i j).card : ℝ) < η*P := by
  obtain ⟨s₀,hs₀⟩ := DigitWords.enough_positions hη
  let s := s₀+1
  have hs : (31/32 : ℝ)^s < η := (pow_le_pow_of_le_one (by norm_num : 0 ≤ (31/32:ℝ)) (by norm_num)
    (show s₀ ≤ s by omega)).trans_lt hs₀
  let a := length k s
  have ha : 0 < a := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hk hk)
  obtain ⟨n₀,hn⟩ := price_threshold (k.factorial+1) a ε hε
  let L := n₀+H+4
  let h := L*M
  have hL : L ≤ h := Nat.le_mul_of_pos_right _ hM
  have hlarge : h ≤ p k h := by
    have hfact := Nat.mul_le_mul_right h (show 1 ≤ k.factorial from k.factorial_pos)
    dsimp [p]
    simp only [Nat.one_mul] at hfact
    omega
  have hp : 3 ≤ p k h := by dsimp [L] at hL; omega
  have h8 : 8 ≤ modulus k h := (by decide : 8 ≤ 3*3).trans (Nat.mul_le_mul hp hp)
  let P := (modulus k h)^a
  have hPP : p k h ≤ P := by
    have hb : p k h ≤ modulus k h := Nat.le_mul_of_pos_right _ (by omega)
    have ht := pow_le_pow_right₀ (show 1 ≤ modulus k h by omega) (show 1 ≤ a by omega)
    exact hb.trans (by simpa only [pow_one] using ht)
  have hco : (p k h).Coprime M := by
    change (1 + k.factorial*(L*M)).Coprime M
    rw [← Nat.mul_assoc,Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hP : 0 < P := by omega
  obtain ⟨W,hr,hm,hb⟩ := scheduled k h s (by dsimp [L] at hL; omega) h8
  have cop : P.Coprime M := (Nat.coprime_pow_left_iff ha _ _).mpr
    (Nat.coprime_mul_iff_left.mpr ⟨hco,hco⟩)
  refine ⟨P,by dsimp [L] at hL; omega,cop,W,?_⟩
  have rt : Real.sqrt P = (p k h : ℝ)^a := by
    simp only [P,Nat.cast_pow,Nat.cast_mul,mul_pow]
    exact Real.sqrt_mul_self (by positivity)
  have cost : (((p k h+k.factorial+1)^a:ℕ):ℝ) ≤ (1+ε)*Real.sqrt P := by
    rw [rt]
    simpa only [Nat.cast_pow, Nat.add_assoc] using hn (p k h) (by dsimp [L] at hL; omega) (by omega)
  refine ⟨fun i => (show ((W.outer i).card:ℝ) ≤ _ by exact_mod_cast hr i).trans cost,
    (show (W.middle.card:ℝ) ≤ _ by exact_mod_cast hm).trans cost,?_⟩
  intro i j hij
  have cc : (32:ℝ)^s * (W.bad i j).card ≤ 31^s * (P:ℝ) := by exact_mod_cast hb i j hij
  have estimate : ((W.bad i j).card:ℝ) ≤ (31/32:ℝ)^s * P := by
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [cc]
  exact estimate.trans_lt (mul_lt_mul_of_pos_right hs (by exact_mod_cast hP))

end ROCore.Buffers

end
end

/- ### ROCore/Discount.lean -/

section

/- Discovery Lab modified only comments in this file for Problem 819. -/
/-! The rank-one perturbations in the single-block construction.
The scalar laws are written over the inclusion of the two fields, so the
identities also apply before a particular finite field model is chosen. -/

namespace RO0001.Discount

variable {K E : Type*} [Field K] [Field E] (ι : K →+* E)

/-- A K-valued linear functional on E, with scalar multiplication by the
embedded copy of K written as ordinary field multiplication. -/
structure Form where
  add : E →+ K
  scalar : ∀ (x : E) (k : K), add (x * ι k) = add x * k

instance : CoeFun (Form ι) (fun _ => E → K) := ⟨fun f => f.add⟩

private theorem form_shear (f g h : Form ι) (u v : E) (hu : h u = 0) (hv : h v = 0)
    (x : E) : h (x - u * ι (f x) + v * ι (g x)) = h x := by

  rw [map_add, map_sub, h.scalar, h.scalar]
  change h.add u = 0 at hu
  change h.add v = 0 at hv
  rw [hu,hv]
  simp

def op (f : Form ι) (slope t w : E) (x : E) : E :=
  slope * x + t * (x - w * ι (f x))

/-- The shifted graph of the modified operator meets the base graph only
at c = 0, along the K-line through w. This is the private-block comparison. -/
theorem own_block {slope t w x : E} (ht : t ≠ 0) (f : Form ι) (hw : f w = 1) (c : K) :
    op ι f slope t w x + t*w*ι c = slope*x ↔ c = 0 ∧ ∃ k : K, x = w * ι k := by
  constructor
  · intro h
    have hmul : t * (x - w*ι (f x) + w*ι c) = 0 := by
      calc
        _ = (op ι f slope t w x + t*w*ι c) - slope*x := by unfold op; ring1
        _ = 0 := by rw [h,sub_self]
    have hz := (mul_eq_zero.mp hmul).resolve_left ht
    have he := congrArg f.add hz
    rw [map_add, map_sub, f.scalar, f.scalar, map_zero] at he
    change f.add w = 1 at hw
    change f.add x - f.add w * f.add x + f.add w * c = 0 at he
    simp [hw] at he
    refine ⟨he,f x,?_⟩
    simpa [he,sub_eq_zero] using hz
  · rintro ⟨rfl,k,rfl⟩
    change f.add w = 1 at hw
    change slope*(w*ι k) + t * ((w*ι k) - w * ι (f.add (w*ι k))) + t*w*ι 0 = _
    rw [f.scalar,hw]
    simp

/-- Sufficient annihilator constraints imply actual bijectivity of the
difference of the two off-group operators. We construct the inverse action
explicitly. This argument also applies to infinite ground fields. -/
theorem different_groups (f g : Form ι) (s₁ t₁ w₁ s₂ t₂ w₂ : E)
    (hd : s₁-s₂+t₁-t₂ ≠ 0)
    (hf₁ : f ((s₁-s₂+t₁-t₂)⁻¹*(t₁*w₁)) = 0)
    (hf₂ : f ((s₁-s₂+t₁-t₂)⁻¹*(t₂*w₂)) = 0)
    (hg₁ : g ((s₁-s₂+t₁-t₂)⁻¹*(t₁*w₁)) = 0)
    (hg₂ : g ((s₁-s₂+t₁-t₂)⁻¹*(t₂*w₂)) = 0) :
    Function.Bijective (fun x => op ι f s₁ t₁ w₁ x - op ι g s₂ t₂ w₂ x) := by
  let d := s₁-s₂+t₁-t₂
  let u := d⁻¹*(t₁*w₁)
  let v := d⁻¹*(t₂*w₂)
  let S := fun x => x - u*ι (f x) + v*ι (g x)
  let R := fun x => x - v*ι (g x) + u*ι (f x)
  have du : d*u = t₁*w₁ := by change d * (d⁻¹ * _) = _; rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]
  have dv : d*v = t₂*w₂ := by change d * (d⁻¹ * _) = _; rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]
  have eqn (x : E) : op ι f s₁ t₁ w₁ x - op ι g s₂ t₂ w₂ x = d*S x := by
    calc
      _ = d*x - (t₁*w₁)*ι (f x) + (t₂*w₂)*ι (g x) := by unfold op d; ring1
      _ = _ := by dsimp [S]; rw [← du,← dv]; ring1
  have RS (x : E) : R (S x) = x := by
    change S x - v*ι (g (S x)) + u*ι (f (S x)) = _
    rw [form_shear ι f g g u v hg₁ hg₂,form_shear ι f g f u v hf₁ hf₂]
    dsimp [S]; ring1
  have SR (x : E) : S (R x) = x := by
    change R x - u*ι (f (R x)) + v*ι (g (R x)) = _
    rw [form_shear ι g f f v u hf₂ hf₁,form_shear ι g f g v u hg₂ hg₁]
    dsimp [R]; ring1
  constructor
  · intro x y hxy
    change op ι f s₁ t₁ w₁ x - op ι g s₂ t₂ w₂ x =
      op ι f s₁ t₁ w₁ y - op ι g s₂ t₂ w₂ y at hxy
    rw [eqn,eqn] at hxy
    have he := congrArg R (mul_left_cancel₀ hd hxy)
    simpa only [RS] using he
  · intro y
    refine ⟨R (d⁻¹*y), ?_⟩
    change op ι f s₁ t₁ w₁ _ - op ι g s₂ t₂ w₂ _ = y
    rw [eqn,SR,← mul_assoc,mul_inv_cancel₀ hd,one_mul]

section Dual

variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Direction none represents (0,1), some k represents (1,k), in the
plane with basis A,B. -/
def lineVector (A B : W) : Option K → W
  | none => B
  | some k => A + k • B

/-- The same annihilator U(x)^⊥ is used for every occurrence of vertex x.
The edge-intersection calculation is the sole geometric input. -/
theorem dual_cover {Vertex Block : Type*}
    (U : Vertex → Submodule K W) (left right : Block → Option K → Vertex)
    (A B : Block → W)
    (inter : ∀ b s, U (left b s) ⊓ U (right b s) ≤
      Submodule.span K {lineVector (A b) (B b) s})
    (b : Block) (ψ : Module.Dual K W) :
    ∃ s, ∃ p ∈ (U (left b s)).dualAnnihilator,
         ∃ q ∈ (U (right b s)).dualAnnihilator, p+q = ψ := by
  obtain ⟨s,hs⟩ : ∃ s : Option K, ψ (lineVector (A b) (B b) s) = 0 := by
    by_cases hz : ψ (B b) = 0
    · exact ⟨none,hz⟩
    · refine ⟨some (-ψ (A b) * (ψ (B b))⁻¹),?_⟩
      simp [lineVector,map_smul,smul_eq_mul,mul_assoc,inv_mul_cancel₀ hz]
  refine ⟨s,Submodule.mem_sup.mp ?_⟩
  rw [← Subspace.dualAnnihilator_inf_eq]
  apply (Submodule.mem_dualAnnihilator ψ).mpr
  have hker : Submodule.span K {lineVector (A b) (B b) s} ≤ LinearMap.ker ψ := by
    apply Submodule.span_le.mpr
    simpa [Set.singleton_subset_iff] using hs
  exact fun x hx => hker (inter b s hx)

/-- Exact square form of |P| = √|Wᵛ|/q. -/
theorem dual_price [FiniteDimensional K W] [Finite K] (m q : ℕ) (hq : Nat.card K = q^2)
    (hw : Module.finrank K W = 2*m+1) (U : Submodule K W)
    (hu : Module.finrank K U = m+1) :
    (q * Nat.card U.dualAnnihilator)^2 = Nat.card (Module.Dual K W) := by
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have hP : Module.finrank K U.dualAnnihilator = m := by omega
  rw [Module.natCard_eq_pow_finrank (K := K) (V := U.dualAnnihilator),Module.natCard_eq_pow_finrank (K := K) (V := Module.Dual K W),
    hP,Subspace.dual_finrank_eq,hw,hq,mul_pow]
  rw [pow_succ (q^2) (2*m), Nat.mul_comm 2 m, pow_mul]
  ring1

end Dual
end RO0001.Discount

end

/- ### ROCore/Specialization.lean -/

section

/- Discovery Lab modified only comments in this file for Problem 819. -/
/-! Clearing all denominators using one common parameter. A row
(w,d) denotes X*w/d(X). All denominator constant terms are nonzero. -/
namespace RO0001.Specialization
open Polynomial

variable {K E : Type*} [Field K] [Field E]

abbrev Row (K : Type*) [Field K] := K × Polynomial K

noncomputable def denominator : List (Row K) → Polynomial K
  | [] => 1
  | (_,d) :: l => d * denominator l

noncomputable def numerator : List (Row K) → Polynomial K
  | [] => 0
  | (w,d) :: l => X * C w * denominator l + d * numerator l

noncomputable def obstruction (target : K) (l : List (Row K)) : Polynomial K :=
  C target * denominator l - numerator l

noncomputable def value (φ : K →+* E) (t : E) : List (Row K) → E
  | [] => 0
  | (w,d) :: l => t * φ w / d.eval₂ φ t + value φ t l

theorem denominator_at_zero (l : List (Row K)) (hl : ∀ r ∈ l, r.2.eval 0 ≠ 0) :
    (denominator l).eval 0 ≠ 0 := by
  induction l with
  | nil => simp [denominator]
  | cons r l ih =>
    rcases r with ⟨w,d⟩
    exact (by
      simpa [denominator,eval_mul] using mul_ne_zero
        (hl (w,d) List.mem_cons_self) (ih (fun e he => hl e (List.mem_cons_of_mem _ he))))

theorem numerator_at_zero (l : List (Row K)) : (numerator l).eval 0 = 0 := by
  induction l with
  | nil => simp [numerator]
  | cons r l ih => rcases r with ⟨w,d⟩; simp [numerator,eval_add,eval_mul,ih]

theorem obstruction_at_zero (target : K) (h : target ≠ 0) (l : List (Row K))
    (hl : ∀ r ∈ l, r.2.eval 0 ≠ 0) : (obstruction target l).eval 0 ≠ 0 := by
  simpa [obstruction,eval_mul,numerator_at_zero] using
    mul_ne_zero h (denominator_at_zero l hl)

theorem numerator_specializes (φ : K →+* E) (t : E) (l : List (Row K))
    (hl : ∀ r ∈ l, r.2.eval₂ φ t ≠ 0) :
    (numerator l).eval₂ φ t = (denominator l).eval₂ φ t * value φ t l := by
  induction l with
  | nil => simp [numerator,denominator,value]
  | cons r l ih =>
    rcases r with ⟨w,d⟩
    have hd := hl (w,d) List.mem_cons_self
    change d.eval₂ φ t ≠ 0 at hd
    simp only [numerator,denominator,value,eval₂_mul,eval₂_add,eval₂_X,eval₂_C,
      ih (fun e he => hl e (List.mem_cons_of_mem _ he)),mul_add]
    rw [div_eq_mul_inv]
    calc
      _ = (denominator l).eval₂ φ t * (t * φ w) +
          (d.eval₂ φ t * (denominator l).eval₂ φ t) * value φ t l := by ring1
      _ = _ := by
        conv_lhs => lhs; rw [← one_mul (t * φ w), ← mul_inv_cancel₀ hd]
        ring1

theorem value_ne_of_obstruction (φ : K →+* E) (target : K) (t : E) (l : List (Row K))
    (hl : ∀ r ∈ l, r.2.eval₂ φ t ≠ 0)
    (avoid : (obstruction target l).eval₂ φ t ≠ 0) :
    value φ t l ≠ φ target := by
  intro h
  apply avoid
  simp [obstruction,eval₂_sub,eval₂_mul,numerator_specializes φ t l hl,h,mul_comm]

/-- A simultaneous avoidance certificate for any finite collection of
nonzero tests. The factor X also forces the chosen parameter to be nonzero. -/
noncomputable def certificate (ps : List (Polynomial K)) : Polynomial K := X * ps.prod

theorem certificate_ne_zero (ps : List (Polynomial K))
    (h : ∀ p ∈ ps, p.eval 0 ≠ 0) : certificate ps ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  induction ps with
  | nil => simp
  | cons p ps ih =>
    apply mul_ne_zero _ (ih (fun r hr => h r (List.mem_cons_of_mem p hr)))
    intro he
    exact h p List.mem_cons_self (by simp [he])

theorem certificate_sound (φ : K →+* E) (t : E) (ps : List (Polynomial K))
    (hc : (certificate ps).eval₂ φ t ≠ 0) :
    t ≠ 0 ∧ ∀ p ∈ ps, p.eval₂ φ t ≠ 0 := by
  simp only [certificate,eval₂_mul,eval₂_X,mul_ne_zero_iff] at hc
  refine ⟨hc.1,?_⟩
  have hp := hc.2
  clear hc
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.prod_cons,eval₂_mul,mul_ne_zero_iff] at hp
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hp.1
    · exact ih hp.2 r hr

/-- A finite field extension and one nonzero parameter simultaneously avoid
a finite family of tests. Adjoin a root of an irreducible factor of
1+X*certificate. No search through field elements or coefficient bounds. -/
theorem finite_parameter {K : Type u} [Field K] [Finite K]
    (ps : List (Polynomial K)) (h : ∀ p ∈ ps, p.eval 0 ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (φ : K →+* E) (t : E),
      t ≠ 0 ∧ ∀ p ∈ ps, p.eval₂ φ t ≠ 0 := by
  classical
  let P := certificate ps
  let Q := X * P + C 1
  have hd : 0 < Q.natDegree := by
    dsimp only [Q]; rw [natDegree_add_C, natDegree_X_mul (certificate_ne_zero ps h)]; omega
  obtain ⟨q,hq,hdiv⟩ := Q.exists_irreducible_of_natDegree_pos hd
  let : Fact (Irreducible q) := ⟨hq⟩
  let E := AdjoinRoot q
  let : Finite E := Finite.of_equiv (Fin q.natDegree → K)
    (AdjoinRoot.powerBasisAux hq.ne_zero).equivFun.toEquiv.symm
  refine ⟨E,inferInstance,inferInstance,AdjoinRoot.of q,AdjoinRoot.root q,?_⟩
  apply certificate_sound
  intro hz
  have hmk : AdjoinRoot.mk q P = 0 := by
    rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq]
    exact hz
  have hQ := (AdjoinRoot.mk_eq_zero (f := q)).mpr hdiv
  simp [Q,hmk] at hQ

/-- The whole finite array of rational sums can use a single parameter
and a single extension. Index types may include all coefficient functions
on each finite list of required vectors. -/
theorem simultaneous_separation {K : Type u} [Field K] [Finite K]
    {B : Type*} [Fintype B] (w : B → K) (rows : B → List (Row K))
    (hw : ∀ b, w b ≠ 0) (hd : ∀ b r, r ∈ rows b → r.2.eval 0 ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (φ : K →+* E) (t : E),
      t ≠ 0 ∧ ∀ b, (∀ r ∈ rows b, r.2.eval₂ φ t ≠ 0) ∧
        value φ t (rows b) ≠ φ (w b) := by
  classical
  let tests := fun b => obstruction (w b) (rows b) :: (rows b).map Prod.snd
  let ps := (Finset.univ : Finset B).toList.flatMap tests
  have hps (p : Polynomial K) : p ∈ ps ↔ ∃ b, p ∈ tests b := by
    simp [ps]
  have ht : ∀ p ∈ ps, p.eval 0 ≠ 0 := by
    intro p hp
    obtain ⟨b,hb⟩ := (hps p).mp hp
    rcases List.mem_cons.mp hb with rfl | hb
    · exact obstruction_at_zero _ (hw b) _ (hd b)
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
      exact hd b r hr
  obtain ⟨E,_,_,φ,t,ht₀,he⟩ := finite_parameter ps ht
  refine ⟨E,inferInstance,inferInstance,φ,t,ht₀,fun b => ?_⟩
  have hh : ∀ r ∈ rows b, r.2.eval₂ φ t ≠ 0 := by
    intro r hr
    exact he _ ((hps _).mpr ⟨b,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr,rfl⟩)⟩)
  exact ⟨hh,value_ne_of_obstruction _ _ _ _ hh
    (he _ ((hps _).mpr ⟨b,List.mem_cons_self⟩))⟩
private theorem value_map {I : Type*} (l : List I) (φ : K →+* E) (t : E)
    (v : I → K) (d : I → Polynomial K) :
    value φ t (l.map (fun i => (v i,d i))) =
      (l.map (fun i => t * φ (v i) / (d i).eval₂ φ t)).sum := by
  induction l with
  | nil => simp [value]
  | cons a l ih => simp [value,ih]

/-- A finite extension, a single parameter and all the normalized forms.
This is stronger than individual non-membership, since the normalization
works over the entire coefficient field containing the slopes. -/
theorem normalized_forms {K : Type u} [Field K] [Finite K]
    {B I : Type*} [Fintype B] [Fintype I]
    (w : B → K) (v : B → I → K) (d : B → I → Polynomial K)
    (hw : ∀ b, w b ≠ 0) (hd : ∀ b i, (d b i).eval 0 ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra K E)
      (t : E) (f : B → E →ₗ[K] K), t ≠ 0 ∧ ∀ b,
        f b (algebraMap K E (w b)) = 1 ∧ ∀ i,
          (d b i).aeval t ≠ 0 ∧ f b (t * algebraMap K E (v b i) / (d b i).aeval t) = 0 := by
  classical
  let := Fintype.ofFinite K
  let rows := fun (a : B × (I → K)) =>
    (Finset.univ : Finset I).toList.map (fun i => (a.2 i * v a.1 i,d a.1 i))
  have den (a : B × (I → K)) (r : Row K) (hr : r ∈ rows a) : r.2.eval 0 ≠ 0 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact hd a.1 i
  obtain ⟨E,_,_,φ,t,ht,sep⟩ := simultaneous_separation
    (fun (a : B × (I → K)) => w a.1) rows (fun a => hw a.1) den
  let := φ.toAlgebra
  let z := fun b i => t * φ (v b i) / (d b i).eval₂ φ t
  let W := fun b => Submodule.span K (Set.range (z b))
  have outside (b : B) : φ (w b) ∉ W b := by
    intro hin
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hin
    apply (sep (b,c)).2
    dsimp [rows]
    rw [value_map, Finset.sum_map_toList]
    convert hc using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_mul,Algebra.smul_def,RingHom.algebraMap_toAlgebra,z,div_eq_mul_inv]
    ring1
  have get (b : B) : ∃ f : E →ₗ[K] K, f (φ (w b)) = 1 ∧ ∀ i, f (z b i) = 0 := by
    obtain ⟨g,hg,hmap⟩ := (W b).exists_dual_map_eq_bot_of_notMem (outside b) inferInstance
    refine ⟨(g (φ (w b)))⁻¹ • g,by simp [hg],fun i => ?_⟩
    have hi : g (z b i) ∈ (W b).map g :=
      ⟨z b i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    rw [hmap] at hi
    change g (z b i) = 0 at hi
    simp [hi]
  choose f hf hg using get
  refine ⟨E,inferInstance,inferInstance,inferInstance,t,f,ht,fun b => ⟨hf b,fun i => ⟨?_,hg b i⟩⟩⟩
  apply (sep (b,0)).1 (0 * v b i,d b i)
  apply List.mem_map.mpr
  exact ⟨i,by simp,rfl⟩
end RO0001.Specialization

end

/- ### ROCore/Operators.lean -/

section

/- Discovery Lab modified only comments in this file for Problem 819. -/
/-! A common specialization and the scalar projection give simultaneous
operators for any finite list of distinct slopes. -/
namespace RO0001.Operators
open Polynomial RO0001.Discount RO0001.Specialization

private theorem projection {K L : Type*} [Field K] [Field L] [Algebra K L] :
    ∃ h : L →ₗ[K] K, h 1 = 1 := by
  have h1 : (1 : L) ∉ (⊥ : Submodule K L) := by simp
  obtain ⟨h,hn,_⟩ := (⊥ : Submodule K L).exists_dual_map_eq_bot_of_notMem h1 inferInstance
  exact ⟨(h 1)⁻¹ • h, by simp [hn]⟩

def compositeForm {K L E : Type*} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] (h : L →ₗ[K] K) (g : E →ₗ[L] L) :
    Form ((algebraMap L E).comp (algebraMap K L)) where
  add := h.toAddMonoidHom.comp g.toAddMonoidHom
  scalar x k := by
    change h (g (x * algebraMap L E (algebraMap K L k))) = h (g x) * k
    rw [mul_comm x, ← Algebra.smul_def, map_smul,smul_eq_mul,
      ← Algebra.smul_def, map_smul,smul_eq_mul,mul_comm]

/-- The inequalities and annihilation conditions are simultaneously obtained,
for all groups, over one common finite coefficient extension. The second
denominator is oriented from the modified group toward the base group. -/
theorem choose_operators {K : Type*} {L : Type u} [Field K] [Field L] [Finite L] [Algebra K L]
    {G : Type*} [Fintype G] (slope w : G → L) (distinct : Function.Injective slope)
    (hw : ∀ g, w g ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra L E) (t : E)
      (f : G → Form ((algebraMap L E).comp (algebraMap K L))),
      t ≠ 0 ∧ (∀ i, f i (algebraMap L E (w i)) = 1) ∧ ∀ i j, i ≠ j →
        let d := algebraMap L E (slope i) - algebraMap L E (slope j)
        d ≠ 0 ∧ d+t ≠ 0 ∧ ∀ a b, f a (d⁻¹*(t*algebraMap L E (w b))) = 0 ∧
          f a ((d+t)⁻¹*(t*algebraMap L E (w b))) = 0 := by
  classical
  let P := {p : G × G // p.1 ≠ p.2}
  let I := P × Bool × G
  let den := fun (i : I) =>
    C (slope i.1.1.1 - slope i.1.1.2) + (if i.2.1 then X else 0)
  have hden (i : I) : (den i).eval 0 ≠ 0 := by
    have h := sub_ne_zero.mpr (distinct.ne i.1.2)
    cases hb : i.2.1 <;> simpa [den,hb] using h
  obtain ⟨E,_,_,_,t,g,ht,hg⟩ := normalized_forms w
    (fun (_ : G) (i : I) => w i.2.2) (fun _ => den) hw (fun _ => hden)
  obtain ⟨h,h1⟩ := projection (K := K) (L := L)
  refine ⟨E,inferInstance,inferInstance,inferInstance,t,
    fun i => compositeForm h (g i),ht,?_,?_⟩
  · intro i
    change h (g i (algebraMap L E (w i))) = 1
    rw [(hg i).1,h1]
  · intro i j hij
    dsimp only
    let p : P := ⟨(i,j),hij⟩
    let d := algebraMap L E (slope i) - algebraMap L E (slope j)
    have eval0 (b : G) : (den (p,false,b)).aeval t = d := by simp [den,p,d]
    have eval1 (b : G) : (den (p,true,b)).aeval t = d+t := by simp [den,p,d]
    refine ⟨by simpa only [eval0] using ((hg i).2 (p,false,i)).1,by simpa only [eval1] using ((hg i).2 (p,true,i)).1,?_⟩
    intro a b
    have h0 := ((hg a).2 (p,false,b)).2
    have h₁ := ((hg a).2 (p,true,b)).2
    rw [eval0] at h0
    rw [eval1] at h₁
    constructor
    · change h (g a (d⁻¹*(t*algebraMap L E (w b)))) = 0
      rw [mul_comm d⁻¹,← div_eq_mul_inv,h0,map_zero]
    · change h (g a ((d+t)⁻¹*(t*algebraMap L E (w b)))) = 0
      rw [mul_comm (d+t)⁻¹,← div_eq_mul_inv,h₁,map_zero]

private theorem op_zero {K E : Type*} [Field K] [Field E] {ι : K →+* E}
    (f : Form ι) (s t w : E) : op ι f s t w 0 = 0 := by
  change s*0 + t*(0 - w*ι (f.add 0)) = 0
  simp

/-- The ordinary and modified modes of distinct groups have bijective
operator difference. This includes the mixed case in either orientation. -/
theorem mode_comparison {K E G : Type*} [Field K] [Field E] (ι : K →+* E)
    (f : G → Form ι) (s w : G → E) (t : E)
    (cert : ∀ i j, i ≠ j →
      let d := s i - s j
      d ≠ 0 ∧ d+t ≠ 0 ∧ ∀ a b, f a (d⁻¹*(t*w b)) = 0 ∧
        f a ((d+t)⁻¹*(t*w b)) = 0)
    (i j : G) (ne : i ≠ j) (u v : Bool) :
    Function.Bijective (fun x => op ι (f i) (s i) (if u then t else 0) (w i) x -
      op ι (f j) (s j) (if v then t else 0) (w j) x) := by
  have zero (b : G) : f b 0 = 0 := (f b).add.map_zero
  have mixed (a b : G) (hne : a ≠ b) :
      Function.Bijective (fun x => op ι (f a) (s a) t (w a) x - op ι (f b) (s b) 0 (w b) x) := by
    apply different_groups
    · simpa using (cert a b hne).2.1
    · simpa using ((cert a b hne).2.2 a a).2
    · simp [zero]
    · simpa using ((cert a b hne).2.2 b a).2
    · simp [zero]
  cases u <;> cases v
  · apply different_groups <;> simp [zero,(cert i j ne).1]
  · have h := mixed j i ne.symm
    change Function.Bijective (fun x => op ι (f i) (s i) 0 (w i) x - op ι (f j) (s j) t (w j) x)
    convert (Equiv.neg E).bijective.comp h using 1
    ext x
    simp
  · exact mixed i j ne
  · apply different_groups
    · simpa using (cert i j ne).1
    · simpa using ((cert i j ne).2.2 i i).1
    · simpa using ((cert i j ne).2.2 i j).1
    · simpa using ((cert i j ne).2.2 j i).1
    · simpa using ((cert i j ne).2.2 j j).1

/-- All graph-comparison certificates for the block construction follow
simultaneously from the distinct slopes. The same f is used in both
comparisons, allowing arbitrary vertex reuse across the eventual blocks. -/
theorem block_operators {K : Type*} {L : Type u} [Field K] [Field L] [Finite L] [Algebra K L]
    {G : Type*} [Fintype G] (slope w : G → L) (distinct : Function.Injective slope)
    (hw : ∀ g, w g ≠ 0) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (_ : Algebra L E) (t : E)
      (f : G → Form ((algebraMap L E).comp (algebraMap K L))),
      let ι := (algebraMap L E).comp (algebraMap K L)
      let s := fun i => algebraMap L E (slope i)
      let v := fun i => algebraMap L E (w i)
      t ≠ 0 ∧
      (∀ i x c, op ι (f i) (s i) t (v i) x + t*v i*ι c = s i*x ↔
          c = 0 ∧ ∃ k : K, x = v i * ι k) ∧
      ∀ i j, i ≠ j → ∀ u v' : Bool, Function.Bijective
        (fun x => op ι (f i) (s i) (if u then t else 0) (v i) x -
          op ι (f j) (s j) (if v' then t else 0) (v j) x) := by
  obtain ⟨E,_,_,_,t,f,ht,hw,cert⟩ := choose_operators (K := K) slope w distinct hw
  exact ⟨E,inferInstance,inferInstance,inferInstance,t,f,ht,
    fun i _ c => own_block _ ht _ (hw i) c,
    fun i j ne u v => mode_comparison _ f _ _ t cert i j ne u v⟩
end RO0001.Operators

end

/- ### ROCore/Blocks.lean -/

section

/- Discovery Lab modified only comments in this file for Problem 819. -/
/-! Assembly of all operator blocks in one labelled vector space.
All blocks may use one ambient E, since normalized_forms makes simultaneous
choices across any finite set of block and modified-end indices. -/
namespace RO0001.Blocks

variable {K E D V : Type*} [Field K] [AddCommGroup E] [Module K E]
abbrev Ambient (K E D : Type*) := (D → E) × ((D → E) × K)

variable (T : V → D → E →ₗ[K] E) (a : V → D → E)

/-- The scalar in the last coordinate is shared by all blocks. -/
def graph (v : V) : ((D → E) × K) →ₗ[K] Ambient K E D where
  toFun p := (p.1,(fun d => T v d (p.1 d) + p.2 • a v d,p.2))
  map_add' p q := by
    ext d <;> simp [add_smul,add_add_add_comm]
  map_smul' c p := by
    ext d <;> simp [smul_add,mul_smul]

theorem graph_injective (v : V) : Function.Injective (graph T a v) := by
  intro p q h
  exact Prod.ext (congrArg (fun (s : Ambient K E D) => s.1) h) (congrArg (fun (w : Ambient K E D) => w.2.2) h)

theorem graph_finrank [Finite D] [FiniteDimensional K E] (v : V) :
    Module.finrank K (LinearMap.range (graph T a v)) = Module.finrank K (D → E) + 1 := by
  rw [LinearMap.finrank_range_of_inj (graph_injective T a v),Module.finrank_prod,Module.finrank_self]

theorem ambient_finrank [Finite D] [FiniteDimensional K E] :
    Module.finrank K (Ambient K E D) = 2 * Module.finrank K (D → E) + 1 := by
  unfold Ambient
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self]
  omega

/-- A single private block supplies the two local coordinates of an
intersection line; every other block has zero in both coordinate lists. -/
def privateVector [DecidableEq D] (d : D) (w z : E) : Ambient K E D :=
  (Pi.single d w,(Pi.single d z,0))

theorem intersection [DecidableEq D] (d : D) (left right : V) (w z : E)
    (own : ∀ (x : E) (c : K), T left d x + c • a left d = T right d x + c • a right d →
      c = 0 ∧ ∃ k : K, x = k • w)
    (line : T left d w = z)
    (foreign : ∀ e ≠ d, ∀ x, T left e x = T right e x → x = 0) :
    LinearMap.range (graph T a left) ⊓ LinearMap.range (graph T a right) ≤
      Submodule.span K {privateVector (K := K) d w z} := by
  rintro _ ⟨⟨p,rfl⟩,q,hq⟩
  have hpq : q = p := Prod.ext (congrArg (fun (s : Ambient K E D) => s.1) hq)
    (congrArg (fun (s : Ambient K E D) => s.2.2) hq)
  subst q
  have agree (e : D) : T left e (p.1 e) + p.2 • a left e =
      T right e (p.1 e) + p.2 • a right e :=
    congrArg (fun (s : Ambient K E D) => s.2.1 e) hq.symm
  obtain ⟨hc,k,hk⟩ := own (p.1 d) p.2 (agree d)
  have other (e : D) (he : e ≠ d) : p.1 e = 0 :=
    foreign e he _ (by simpa [hc] using agree e)
  apply Submodule.mem_span_singleton.mpr
  use k
  apply Prod.ext
  · ext e
    by_cases he : e = d
    · subst e; simpa [privateVector,graph] using hk.symm
    · simp [privateVector,graph,Pi.single_eq_of_ne he,other e he]
  · apply Prod.ext
    · ext e
      by_cases he : e = d
      · subst e; simp [privateVector,graph,hc,hk,line]
      · simp [privateVector,graph,Pi.single_eq_of_ne he,other e he,hc]
    · simp [privateVector,graph,hc]

end RO0001.Blocks

end

/- ### ROCore/MatchingSlopes.lean -/

section

namespace RO0001.MatchingSlopes
open Polynomial RO0001.Specialization

/-- A finite field admits a strictly larger finite extension. We exclude
all nonzero elements of the base by linear factors and exclude zero through
the specialization certificate itself. -/
private theorem larger (K : Type u) [Field K] [Finite K] :
    ∃ (L : Type u) (_ : Field L) (_ : Finite L) (_ : K →+* L),
      Nat.card K < Nat.card L := by
  classical
  let := Fintype.ofFinite K
  let ks := (Finset.univ : Finset K).erase 0
  let ps := ks.toList.map (fun k => X - C k)
  obtain ⟨L,_,_,ι,t,ht,avoid⟩ := finite_parameter ps (by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    have h : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_toList.mp hk)).1
    simpa using h)
  let := Fintype.ofFinite L
  refine ⟨L,inferInstance,inferInstance,ι,?_⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_of_notMem ι ι.injective (b := t)
  rintro ⟨k,rfl⟩
  by_cases hk : k = 0
  · simp [hk] at ht
  · have hp : X - C k ∈ ps := List.mem_map.mpr ⟨k,by simp [ks,hk],rfl⟩
    simpa [eval₂_sub] using avoid _ hp

private theorem room (K : Type u) [Field K] [Finite K] (n : ℕ) :
    ∃ (L : Type u) (_ : Field L) (_ : Finite L) (_ : K →+* L), Nat.card K+n ≤ Nat.card L := by
  induction n with
  | zero => exact ⟨K,inferInstance,inferInstance,RingHom.id K,by simp⟩
  | succ n ih =>
    obtain ⟨L,_,_,ι,hL⟩ := ih
    obtain ⟨E,_,_,κ,hE⟩ := larger L
    exact ⟨E,inferInstance,inferInstance,κ.comp ι,by omega⟩

def w {K L : Type*} [Field K] [Field L] (ι : K →+* L) (θ : L) : Option K → L
  | none => 1
  | some k => θ + ι k

def z {K L : Type*} [Field L] : Option K → L
  | none => 0
  | some _ => 1

/-- The projective slots and all unpaired vertex groups have distinct
slopes in a finite coefficient field. The two vectors (θ,1),(1,0) generate
the plane of the slots, in the order used by Discount.lineVector. -/
theorem slope_field (K : Type u) [Field K] [Finite K] (V : Type*) [Finite V] :
    ∃ (L : Type u) (_ : Field L) (_ : Finite L) (ι : K →+* L) (θ : L)
      (s : Option K ⊕ V → L), Function.Injective s ∧
      (∀ k, w ι θ k ≠ 0) ∧ ∀ k, s (.inl k) * w ι θ k = z k := by
  classical
  let := Fintype.ofFinite K
  let := Fintype.ofFinite V
  obtain ⟨L,_,_,ι,hcard⟩ := room K (Fintype.card V+1)
  let := Fintype.ofFinite L
  simp only [Nat.card_eq_fintype_card] at hcard
  obtain ⟨θ,hθ⟩ : ∃ θ : L, θ ∉ Set.range ι := by
    by_contra! h
    have hs : Function.Surjective ι := h
    have := Fintype.card_le_of_surjective ι hs
    omega
  have good (k : Option K) : w ι θ k ≠ 0 := by
    cases k with
    | none => exact one_ne_zero
    | some k =>
      intro hk
      apply hθ
      exact ⟨-k,by rw [map_neg]; apply (eq_neg_of_add_eq_zero_left (a := θ) (b := ι k) hk).symm⟩
  let slope := fun k => z k / w ι θ k
  have inj : Function.Injective slope := by
    rintro ( _ | x ) ( _ | y ) h
    · rfl
    · exact False.elim (good (some y) (by simpa [slope,z,w] using h.symm))
    · exact False.elim (good (some x) (by simpa [slope,z,w] using h))
    · simp only [slope,z,w,one_div,inv_inj,add_right_inj] at h
      exact congrArg some (ι.injective h)
  let S := Set.range slope
  let := Fintype.ofFinite S
  let := Fintype.ofFinite (↥Sᶜ : Type _)
  have hrem : Fintype.card V ≤ Fintype.card (↥Sᶜ : Type _) := by
    rw [Fintype.card_compl_set,Set.card_range_of_injective inj,Fintype.card_option]
    omega
  obtain ⟨extra⟩ := Function.Embedding.nonempty_of_card_le hrem
  let all := Sum.elim slope (fun v => (extra v).val)
  refine ⟨L,inferInstance,inferInstance,ι,θ,all,?_,good,fun k => ?_⟩
  · rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (inj h)
    · exact False.elim ((extra y).property ⟨x,h⟩)
    · exact False.elim ((extra x).property ⟨y,h.symm⟩)
    · exact congrArg Sum.inr (extra.injective (Subtype.ext h))
  · exact div_mul_cancel₀ _ (good k)

end RO0001.MatchingSlopes

end

/- ### ROCore/Matching.lean -/

section

namespace RO0001.Matching
open RO0001 RO0001.Discount RO0001.Operators RO0001.MatchingSlopes

/-- A vertex has one slot and one operator mode in each block. The right
summand allows an unmatched vertex to have its own slope. -/
structure Slots (K D V : Type*) where
  group : D → V → Option K ⊕ V
  high : D → V → Bool

def Eligible {K D V : Type*} (S : Slots K D V) (d : D) (s : Option K) (l r : V) : Prop :=
  S.group d l = .inl s ∧ S.group d r = .inl s ∧
  S.high d l = false ∧ S.high d r = true ∧ ∀ e ≠ d, S.group e l ≠ S.group e r

private def linearOp {K E : Type*} [Field K] [Field E] [Algebra K E]
    (f : Form (algebraMap K E)) (s t w : E) : E →ₗ[K] E where
  toFun := op (algebraMap K E) f s t w
  map_add' x y := by
    change s*(x+y)+t*(x+y-w*algebraMap K E (f.add (x+y))) = _
    rw [map_add,map_add]
    unfold op
    ring1
  map_smul' k x := by
    simp only [Algebra.smul_def,op, RingHom.id_apply]
    rw [mul_comm (algebraMap K E k) x,f.scalar,map_mul]
    ring1

private theorem planes_independent {K E D : Type*} [Field K] [Field E] [Algebra K E]
    [Fintype D] [DecidableEq D] (θ : E) :
    LinearIndependent K (Sum.elim
      (fun d : D => Blocks.privateVector (K := K) d θ (1:E))
      (fun d : D => Blocks.privateVector (K := K) d (1:E) (0:E))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g h
  let Xd (d : D) : Blocks.Ambient K E D →ₗ[K] E :=
    (LinearMap.proj d).comp (LinearMap.fst _ _ _)
  let Yd (d : D) : Blocks.Ambient K E D →ₗ[K] E :=
    (LinearMap.proj d).comp ((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _))
  have ha (d : D) : g (.inl d) = 0 := by
    have he := congrArg (Yd d) h
    rw [map_sum,map_zero,Fintype.sum_sum_type] at he
    simpa [Yd,Blocks.privateVector,Pi.single_apply,Finset.smul_sum,
      apply_ite,Algebra.smul_def] using he
  intro j
  cases j with
  | inl d => exact ha d
  | inr d =>
    have he := congrArg (Xd d) h
    rw [map_sum,map_zero,Fintype.sum_sum_type] at he
    simpa [Xd,ha,Blocks.privateVector,Pi.single_apply,apply_ite,Algebra.smul_def] using he

/-- The joint family of private basis vectors is linearly independent. Every
eligible alternative realizes every target functional that kills its slot
line. Only the two private evaluations are needed to select the slot. -/
theorem private_slots {K D V : Type u} [Field K] [Finite K] [Finite D] [Finite V]
    (q : ℕ) (hq : Nat.card K = q^2) (S : Slots K D V) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module K W) (_ : FiniteDimensional K W)
      (P : V → Submodule K (Module.Dual K W)) (A B : D → W),
      (∀ v, (q * Nat.card (P v))^2 = Nat.card (Module.Dual K W)) ∧
      LinearIndependent K (Sum.elim A B) ∧
      ∀ d s l r, Eligible S d s l r → ∀ ψ : Module.Dual K W,
        ψ (lineVector (A d) (B d) s) = 0 →
        ∃ x ∈ P l, ∃ y ∈ P r, x+y=ψ := by
  classical
  let := Fintype.ofFinite K
  let := Fintype.ofFinite D
  let := Fintype.ofFinite V
  obtain ⟨L,_,_,ι,θ,slope,hsep,hpos,hline⟩ := slope_field K V
  let := ι.toAlgebra
  let width : Option K ⊕ V → L := Sum.elim (w ι θ) (fun _ => 1)
  have hwidth (g) : width g ≠ 0 := by cases g with
    | inl k => exact hpos k
    | inr v => exact one_ne_zero
  obtain ⟨E,_,_,_,t,f,_,own,offgroup⟩ := block_operators (K := K) slope width hsep hwidth
  let κ := (algebraMap L E).comp ι
  let : Algebra K E := κ.toAlgebra
  let : Module.Finite K E := Module.Finite.of_finite
  let s := fun g => algebraMap L E (slope g)
  let u := fun g => algebraMap L E (width g)
  let T := fun v d => linearOp (K := K) (f (S.group d v)) (s (S.group d v))
      (if S.high d v then t else 0) (u (S.group d v))
  let a := fun v d => if S.high d v then t * u (S.group d v) else 0
  let U := fun v => LinearMap.range (Blocks.graph T a v)
  let W := Blocks.Ambient K E D
  refine ⟨W,inferInstance,inferInstance,inferInstance,fun v => (U v).dualAnnihilator,
    fun d => Blocks.privateVector d (algebraMap L E θ) (1:E),
    fun d => Blocks.privateVector d (1:E) (0:E),
    fun v => dual_price _ q hq Blocks.ambient_finrank _ (Blocks.graph_finrank T a v),
    planes_independent _,?_⟩
  intro d k l r good ψ kill
  let A := Blocks.privateVector (K := K) d (algebraMap L E θ) (1:E)
  let B := Blocks.privateVector (K := K) d (1:E) (0:E)
  have hvec (k : Option K) :
      Blocks.privateVector (K := K) d (u (.inl k)) (algebraMap L E (z k)) = lineVector A B k := by
    cases k with
    | none => simp [u,width,w,z,lineVector,B]
    | some k =>
      apply Prod.ext
      · ext e
        by_cases he : e=d
        · subst e; simp [A,B,Blocks.privateVector,u,width,w,lineVector,Algebra.smul_def,κ]; rfl
        · simp [A,B,Blocks.privateVector,u,width,w,lineVector,Pi.single_eq_of_ne he]
      · apply Prod.ext
        · ext e
          by_cases he : e=d
          · subst e; simp [A,B,Blocks.privateVector,z,lineVector]
          · simp [A,B,Blocks.privateVector,z,lineVector,Pi.single_eq_of_ne he]
        · simp [A,B,Blocks.privateVector,lineVector]
  have inter : U l ⊓ U r ≤ Submodule.span K {lineVector A B k} := by
    obtain ⟨hl,hr,hlo,hhi,foreign⟩ := good
    rw [← hvec]
    apply Blocks.intersection T a
    · intro x c h
      have H : op κ (f (.inl k)) (s (.inl k)) t (u (.inl k)) x +
          t*u (.inl k)*κ c = s (.inl k)*x := by
        simpa [T,a,linearOp,hl,hr,hlo,hhi,op,Algebra.smul_def,κ,mul_comm] using! h.symm
      obtain ⟨hc,p,hp⟩ := (own (.inl k) x c).mp H
      exact ⟨hc,p,by simpa [Algebra.smul_def,κ,mul_comm] using! hp⟩
    · change T l d _ = _
      simpa [T,linearOp,hl,hlo,op,s,u,width,← map_mul] using congrArg (algebraMap L E) (hline k)
    · intro e he x hx
      have inj := (offgroup _ _ (foreign e he) (S.high e l) (S.high e r)).1
      apply inj
      change (T l e) x - (T r e) x = (T l e) 0 - (T r e) 0
      simp [hx]
  apply Submodule.mem_sup.mp
  rw [← Subspace.dualAnnihilator_inf_eq]
  apply (Submodule.mem_dualAnnihilator ψ).mpr
  have hk : Submodule.span K {lineVector A B k} ≤ LinearMap.ker ψ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr kill)
  exact fun x hx => hk (inter hx)

/-- Even with multiple interchangeable edges in a slot, one label subgroup
per vertex serves every block and every permitted choice of backup edges. -/
theorem compatible_slots {K D V : Type u} [Field K] [Finite K] [Finite D] [Finite V]
    (q : ℕ) (hq : Nat.card K = q^2) (S : Slots K D V) :
    ∃ (A : Type u) (_ : AddCommGroup A) (_ : Finite A) (P : V → AddSubgroup A),
      (∀ v, (q * Nat.card (P v))^2 = Nat.card A) ∧
      ∀ d (l r : Option K → V), (∀ s, Eligible S d s (l s) (r s)) →
        ∀ ψ : A, ∃ s, ∃ p ∈ P (l s), ∃ y ∈ P (r s), p+y=ψ := by
  obtain ⟨W,_,_,_,P,A,B,price,_,cover⟩ := private_slots q hq S
  let : Finite (Module.Dual K W) := Module.finite_of_finite K
  refine ⟨Module.Dual K W,inferInstance,inferInstance,fun v => (P v).toAddSubgroup,
    price,?_⟩
  intro d l r good ψ
  by_cases hz : ψ (B d) = 0
  · exact ⟨none,cover d _ _ _ (good none) ψ hz⟩
  · let k := -ψ (A d) * (ψ (B d))⁻¹
    refine ⟨some k,cover d _ _ _ (good _) ψ ?_⟩
    simp [k,lineVector,smul_eq_mul,mul_assoc,inv_mul_cancel₀ hz]

end RO0001.Matching

end

/- ### ROCore/PrivateCoordinates.lean -/

section

noncomputable section
namespace ROCore.PrivateCoordinates
open RO0001 RO0001.Matching RO0001.Discount

abbrev Labels (p n f : ℕ) := Fin n → Fin f → ZMod p

/-- Each private K-plane occupies two disjoint blocks of prime-field digits.
Fix only those digits to select the slot. Every eligible pair in that slot
then realizes every completion of the other digits, with one subgroup per vertex. -/
theorem coordinate_slots {K D V : Type} [Field K] [Finite K] [Finite D] [Finite V]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]
    (q : ℕ) (hq : Nat.card K = q^2) (S : Slots K D V) :
    ∃ n f : ℕ, ∃ loc : D ⊕ D ↪ Fin n, ∃ H : V → AddSubgroup (Labels p n f),
      (∀ v, (q*Nat.card (H v))^2 = p^(f*n)) ∧
      ∀ d (a b : Fin f → ZMod p), ∃ slot : Option K,
        ∀ l r, Eligible S d slot l r → ∀ ψ : Labels p n f,
          ψ (loc (.inl d)) = a → ψ (loc (.inr d)) = b →
          ∃ x ∈ H l, ∃ y ∈ H r, x+y=ψ := by
  classical
  obtain ⟨W,_,_,_,P,A,B,price,indep,covers⟩ := private_slots q hq S
  let : Finite W := Module.finite_of_finite K
  let vec := Sum.elim A B
  have hi : LinearIndepOn K id (Set.range vec) := indep.linearIndepOn_id
  let I := hi.extend (Set.subset_univ _)
  let := Fintype.ofFinite I
  let perm := Fintype.equivFin I
  let pick (d : D ⊕ D) : I := ⟨vec d,hi.subset_extend _ (Set.mem_range_self d)⟩
  let loc : D ⊕ D ↪ Fin (Fintype.card I) :=
    ⟨fun i => perm (pick i),fun i j h => indep.injective (congrArg Subtype.val (perm.injective h))⟩
  let base := (Module.Basis.extend hi).reindex perm
  have atLoc (i : D ⊕ D) : base (loc i) = vec i := by
    change (Module.Basis.extend hi).reindex perm (perm (pick i)) = _
    rw [Module.Basis.reindex_apply,Equiv.symm_apply_apply,Module.Basis.extend_apply_self]
  let : Module.Finite (ZMod p) K := Module.Finite.of_finite
  let digits := (Module.finBasis (ZMod p) K).equivFun
  let n := Fintype.card I
  let f := Module.finrank (ZMod p) K
  let e : Module.Dual K W ≃+ Labels p n f :=
    (base.constr (M' := K) K).symm.toAddEquiv.trans (AddEquiv.piCongrRight fun _ => digits.toAddEquiv)
  have readAt (ψ : Module.Dual K W) (i : D ⊕ D) : e ψ (loc i) = digits (ψ (vec i)) := by
    change digits (ψ (base (loc i))) = _
    rw [atLoc]
  let H := fun v => (P v).toAddSubgroup.map e.toAddMonoidHom
  refine ⟨n,f,loc,H,?_,?_⟩
  · intro v
    have eqc := Nat.card_congr ((P v).toAddSubgroup.equivMapOfInjective e.toAddMonoidHom e.injective).toEquiv
    change Nat.card (P v) = Nat.card (H v) at eqc
    rw [←eqc,price,Nat.card_congr e.toEquiv,Nat.card_eq_fintype_card]
    simp [Labels,pow_mul]
  · intro d a b
    obtain ⟨s,hs⟩ := Recovery.projective_cover (digits.symm a) (digits.symm b)
    refine ⟨s,fun l r he ψ hA hB => ?_⟩
    let φ := e.symm ψ
    have read (i) : φ (vec i) = digits.symm (ψ (loc i)) := by
      apply digits.injective
      rw [digits.apply_symm_apply,← readAt,e.apply_symm_apply]
    have ha : φ (A d) = digits.symm a := (read (.inl d)).trans (congrArg digits.symm hA)
    have hb : φ (B d) = digits.symm b := (read (.inr d)).trans (congrArg digits.symm hB)
    have kill : φ (lineVector (A d) (B d) s) = 0 := by
      cases s with
      | none => exact hb.trans hs
      | some t => simpa only [Recovery.killsLine,lineVector,map_add,map_smul,ha,hb,smul_eq_mul,mul_comm t] using! hs
    obtain ⟨x,hx,y,hy,h⟩ := covers d s l r he φ kill
    exact ⟨e x,⟨x,hx,rfl⟩,e y,⟨y,hy,rfl⟩,(map_add e x y).symm.trans ((congrArg e h).trans (e.apply_symm_apply ψ))⟩

end ROCore.PrivateCoordinates

end
end

/- ### ROCore/TagWords.lean -/

section

noncomputable section
namespace ROCore.TagWords
open RO0001.Recovery Finset

def period (p P a : ℕ) : ℕ := P*(p*P)^a

/-- Lower buffer first, then a prime digit; one final buffer sits above all prime digits. -/
def pack (p P : ℕ) : {a : ℕ} → (Fin a → ℤ) → (Fin (a+1) → ℤ) → ℤ
  | 0, _, u => u 0
  | _+1, x, u => u 0 + P*x 0 + (p:ℤ)*P*pack p P (x ∘ Fin.succ) (u ∘ Fin.succ)

theorem pack_range {a p P : ℕ} (x : Fin a → ℤ) (u : Fin (a+1) → ℤ)
    (hx : ∀ j, 0 ≤ x j ∧ x j < p) (hu : ∀ j, 0 ≤ u j ∧ u j < P) :
    0 ≤ pack p P x u ∧ pack p P x u < period p P a := by
  induction a with
  | zero => simpa [pack,period] using hu 0
  | succ a ih =>
    have ht := ih (x ∘ Fin.succ) (u ∘ Fin.succ) (fun j => hx j.succ) (fun j => hu j.succ)
    have base : 0 ≤ (p:ℤ)*P := by positivity
    have hlow := mul_nonneg base ht.1
    have hup := mul_le_mul_of_nonneg_left (show pack p P (x ∘ Fin.succ) (u ∘ Fin.succ) ≤
        (period p P a:ℤ)-1 by omega) base
    have hdig := mul_le_mul_of_nonneg_left (show x 0 ≤ (p:ℤ)-1 by have := hx 0; omega)
      (show (0:ℤ) ≤ P by positivity)
    have e : (period p P (a+1):ℤ) = (p:ℤ)*P*period p P a := by simp [period,pow_succ]; ring
    rw [e]
    simp only [pack]
    constructor
    · exact add_nonneg (add_nonneg (hu 0).1 (mul_nonneg (by positivity) (hx 0).1)) hlow
    · nlinarith only [hup,hdig,(hu 0).2]

private theorem digit_carry {p : ℕ} [NeZero p] (x y t : ZMod p) (c : Bool)
    (h : x+y+(bit c : ℤ)=t) : ∃ d : Bool,
    (x.val:ℤ)+y.val+bit c = t.val+(p:ℤ)*bit d := by
  have hv := congrArg ZMod.val h
  have e : (x.val+y.val+(if c then 1 else 0))%p = t.val := by
    cases c <;> simpa [bit,ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.add_mod_mod,Nat.mod_add_mod] using hv
  have hp := NeZero.pos p
  have h₁ := x.val_lt
  have h₂ := y.val_lt
  let z := x.val+y.val+(if c then 1 else 0)
  have hz : z < 2*p := by dsimp [z]; split <;> omega
  change z%p = t.val at e
  have eq := Nat.mod_add_div z p
  have hc : z / p < 2 := (Nat.div_lt_iff_lt_mul hp).2 hz
  have bridge : (z:ℤ) = (x.val:ℤ)+y.val+bit c := by cases c <;> simp [z,bit]
  have hcases : z/p=0 ∨ z/p=1 := Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hc)
  rcases hcases with h0 | h1
  · simp only [h0,e,mul_zero,add_zero] at eq
    refine ⟨false,?_⟩
    rw [← bridge]
    simpa only [bit,Bool.false_eq_true,ite_false,mul_zero,add_zero] using
      (show (z:ℤ)=t.val by exact_mod_cast eq.symm)
  · simp only [h1,e,mul_one] at eq
    refine ⟨true,?_⟩
    rw [← bridge]
    simpa only [bit,ite_true,mul_one] using
      (show (z:ℤ)=(t.val:ℤ)+p by exact_mod_cast eq.symm)
/-- Once the prime labels are fixed, each buffer can accept the carry
produced by the preceding label addition. Its own output was fixed earlier. -/
theorem pack_realizes {a p P : ℕ} [NeZero p] (x y t : Fin a → ZMod p)
    (L R : Fin (a+1) → Finset ℤ) (u : Fin (a+1) → ℤ) (out : Fin (a+1) → Bool)
    (buf : ∀ j c, ∃ l ∈ L j, ∃ r ∈ R j, l+r+bit c = u j+(P:ℤ)*bit (out j))
    (tags : ∀ j, x j+y j+(bit (out j.castSucc):ℤ)=t j) (incoming : Bool) :
    ∃ l : Fin (a+1) → ℤ, ∃ r : Fin (a+1) → ℤ,
      (∀ j, l j ∈ L j ∧ r j ∈ R j) ∧
      pack p P (fun j => (x j).val) l + pack p P (fun j => (y j).val) r + bit incoming =
        pack p P (fun j => (t j).val) u + (period p P a:ℤ)*bit (out (Fin.last a)) := by
  induction a generalizing incoming with
  | zero =>
    obtain ⟨l,hl,r,hr,h⟩ := buf 0 incoming
    exact ⟨fun _ => l,fun _ => r,fun j => by fin_cases j; exact ⟨hl,hr⟩,by simpa [pack,period] using h⟩
  | succ a ih =>
    obtain ⟨l,hl,r,hr,h⟩ := buf 0 incoming
    obtain ⟨c,hc⟩ := digit_carry (x 0) (y 0) (t 0) (out 0) (tags 0)
    obtain ⟨ls,rs,mem,tail⟩ := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (t ∘ Fin.succ)
      (L ∘ Fin.succ) (R ∘ Fin.succ) (u ∘ Fin.succ) (out ∘ Fin.succ)
      (fun j => buf j.succ) (fun j => tags j.succ) c
    refine ⟨Fin.cons l ls, Fin.cons r rs,Fin.cases ⟨hl,hr⟩ (fun j => mem j),?_⟩
    simp only [pack,Fin.cons_zero,Function.comp_def,Fin.cons_succ]
    dsimp only [Function.comp_def] at tail
    have e : (period p P (a+1):ℤ) = (p:ℤ)*P*period p P a := by simp [period,pow_succ]; ring
    rw [e]
    change _ = _ + _ * bit (out (Fin.last a).succ)
    linear_combination h + (P:ℤ)*hc + (p:ℤ)*P*tail

end ROCore.TagWords

end
end

/- ### ROCore/TagFibers.lean -/

section

noncomputable section
namespace ROCore.TagFibers
open Finset PrivateCoordinates TagWords RO0001.Matching RO0001.Recovery
variable {p n f : ℕ} [NeZero p]

def flat (x : Labels p n f) (i : Fin (n*f)) : ZMod p :=
  x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def fiber (P : ℕ) (H : AddSubgroup (Labels p n f))
    (U : Fin (n*f+1) → Finset ℤ) : Finset ℤ := by
  classical
  exact (univ : Finset H).biUnion fun x => (Fintype.piFinset U).image
      (TagWords.pack p P fun j => (flat x.val j).val)

theorem fiber_card (P : ℕ) (H : AddSubgroup (Labels p n f)) (U : Fin (n*f+1) → Finset ℤ) :
    (fiber P H U).card ≤ Nat.card H * ∏ j, (U j).card := by
  classical
  unfold fiber
  apply (Finset.card_biUnion_le).trans
  calc _ ≤ ∑ _x : H, (Fintype.piFinset U).card := sum_le_sum fun _ _ => card_image_le
       _ = _ := by simp [Fintype.card_piFinset,Nat.card_eq_fintype_card]

theorem fiber_range (P : ℕ) (H : AddSubgroup (Labels p n f)) (U : Fin (n*f+1) → Finset ℤ)
    (hb : ∀ i z, z∈U i → 0≤z ∧ z<P) : ∀ z ∈ fiber P H U, 0≤z ∧ z<TagWords.period p P (n*f) := by
  classical
  intro z hz
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact pack_range _ _ (fun j => ⟨Int.natCast_nonneg _,by exact_mod_cast (flat x.val j).val_lt⟩)
    (fun j => hb j _ (Fintype.mem_piFinset.mp hu j))

private theorem mem_fiber (P : ℕ) {H : AddSubgroup (Labels p n f)} {U : Fin (n*f+1) → Finset ℤ}
    {x : Labels p n f} (hx : x∈H) {u : Fin (n*f+1) → ℤ} (hu : ∀ j, u j ∈ U j) :
    pack p P (fun j => (flat x j).val) u ∈ fiber P H U := by
  classical
  exact mem_biUnion.mpr ⟨⟨x,hx⟩,mem_univ _,mem_image_of_mem _ (Fintype.mem_piFinset.mpr hu)⟩

/-- First choose the slot using only the target private digits. For its
actual backup edge choose the remaining digit requests using that edge's
buffer outputs. The chosen slot and edge answer both adjacent integer targets. -/
theorem chosen_edge {K D V : Type} (S : Slots K D V) (d : D) (loc : D ⊕ D ↪ Fin n)
    (H : V → AddSubgroup (Labels p n f)) (P : ℕ) (U : V → Fin (n*f+1) → Finset ℤ)
    (select : ∀ a b : Fin f → ZMod p, ∃ s : Option K,
      ∀ l r, Eligible S d s l r → ∀ ψ : Labels p n f,
        ψ (loc (.inl d))=a → ψ (loc (.inr d))=b → ∃ x∈H l, ∃ y∈H r, x+y=ψ)
    (l r : Option K → V) (he : ∀ s, Eligible S d s (l s) (r s))
    (t : Labels p n f) (u : Fin (n*f+1) → ℤ) (out : Option K → Fin (n*f+1) → Bool)
    (privateZero : ∀ s (side : Bool) (j : Fin f), out s (finProdFinEquiv (loc (if side then .inl d else .inr d),j)).castSucc = false)
    (buf : ∀ s j c, ∃ a ∈ U (l s) j, ∃ b ∈ U (r s) j,
      a+b+bit c = u j+(P:ℤ)*bit (out s j)) :
    ∃ s : Option K, ∀ c, ∃ a ∈ fiber P (H (l s)) (U (l s)), ∃ b ∈ fiber P (H (r s)) (U (r s)),
      a+b+bit c = pack p P (fun j => (flat t j).val) u +
        (TagWords.period p P (n*f):ℤ)*bit (out s (Fin.last _)) := by
  classical
  obtain ⟨s,slot⟩ := select (t (loc (.inl d))) (t (loc (.inr d)))
  let req : Labels p n f := fun i j => t i j -
    ((bit (out s (finProdFinEquiv (i,j)).castSucc):ℤ) : ZMod p)
  have ha : req (loc (.inl d)) = t (loc (.inl d)) := by
    funext j
    have hz := privateZero s true j
    change out s (finProdFinEquiv (loc (.inl d),j)).castSucc = false at hz
    simp [req,hz,bit]
  have hb : req (loc (.inr d)) = t (loc (.inr d)) := by
    funext j
    have hz := privateZero s false j
    change out s (finProdFinEquiv (loc (.inr d),j)).castSucc = false at hz
    simp [req,hz,bit]
  obtain ⟨x,hx,y,hy,xy⟩ := slot _ _ (he s) req ha hb
  have htag (j) : flat x j + flat y j + (bit (out s j.castSucc):ℤ) = flat t j := by
    change flat (x+y) j + _ = _
    rw [xy]
    have ej : finProdFinEquiv ((finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2) = j := finProdFinEquiv.apply_symm_apply j
    simp only [flat,req,ej,sub_add_cancel]
  refine ⟨s,fun c => ?_⟩
  obtain ⟨u₁,u₂,mem,h⟩ := pack_realizes (flat x) (flat y) (flat t) _ _ u (out s) (buf s) htag c
  exact ⟨_,mem_fiber P hx (fun j => (mem j).1),_,mem_fiber P hy (fun j => (mem j).2),h⟩

end ROCore.TagFibers

end
end

/- ### ROCore/BufferResponse.lean -/

section

noncomputable section
namespace ROCore.BufferResponse
open Finset RO0001.Recovery ROCore.Buffers

/-- none denotes the common short type. -/
def row {k P : ℕ} (W : System k P) : Option (Fin k) → Finset ℤ
  | none => W.middle
  | some i => W.outer i

def bad {k P : ℕ} (W : System k P) : Finset (Fin P) := by
  classical exact (univ.filter fun t : Fin P => t.val = 0) ∪
    (univ : Finset (Fin k × Fin k)).biUnion (fun ij => if ij.2 < ij.1 then W.bad ij.1 ij.2 else ∅)

theorem bad_size {k P : ℕ} (W : System k P) (η : ℝ) (hη : 0 ≤ η)
    (hb : ∀ i j, j < i → ((W.bad i j).card:ℝ) ≤ η*P) :
    ((bad W).card:ℝ) ≤ 1+(k:ℝ)^2*η*P := by
  classical
  let Z := univ.filter fun t : Fin P => t.val=0
  have hz : Z.card≤1 := Finset.card_le_one.mpr (fun a ha b h => Fin.ext ((mem_filter.mp ha).2.trans (mem_filter.mp h).2.symm))
  let D := fun ij : Fin k × Fin k => if ij.2 < ij.1 then W.bad ij.1 ij.2 else ∅
  have bound : (bad W).card ≤ Z.card + ∑ ij, (D ij).card :=
    (card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _)
  have hs : (∑ ij, ((D ij).card:ℝ)) ≤ ∑ _ij : Fin k × Fin k, η*(P:ℝ) := by
    apply sum_le_sum
    intro ij _
    by_cases h : ij.2 < ij.1
    · simpa [D,h] using hb _ _ h
    · simp [D,h,mul_nonneg hη (Nat.cast_nonneg P)]
  have hh := (Nat.cast_le (α := ℝ)).2 bound
  push_cast at hh
  simp at hs
  nlinarith [show (Z.card:ℝ)≤1 by exact_mod_cast hz]

/-- At a good digit each unordered pair of distinct types has an output
fixed before the edge witness or incoming carry is known. Every short/long
pair outputs zero. -/
theorem response {k P : ℕ} (W : System k P) (t : Fin P) (ht : t ∉ bad W) :
    ∃ out : Option (Fin k) → Option (Fin k) → Bool,
      (∀ i, out none (some i) = false ∧ out (some i) none = false) ∧
      ∀ i j, i ≠ j → ∀ c, ∃ a ∈ row W i, ∃ b ∈ row W j,
        a+b+bit c = (t.val:ℤ)+(P:ℤ)*bit (out i j) := by
  classical
  have good {i j : Fin k} (h : j < i) : t∉W.bad i j := by
    intro e
    apply ht
    exact mem_union_right _ (mem_biUnion.mpr ⟨(i,j),mem_univ _,by simpa [h] using e⟩)
  have nz : 0 < t.val := by
    by_contra! hn
    exact ht (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,Nat.eq_zero_of_le_zero hn⟩))
  let v := fun i j : Fin k => if h : j < i then (W.sync i j h t (good h)).choose else false
  let out : Option (Fin k) → Option (Fin k) → Bool := fun i j => match i,j with
    | some a,some b => v (max a b) (min a b)
    | _,_ => false
  have mx (i : Fin k) (c : Bool) : ∃ a∈W.outer i, ∃ b∈W.middle,
      a+b+bit c=(t.val:ℤ) := by
    cases c with
    | false => simpa [bit] using W.mixed i t.val t.isLt
    | true =>
      obtain ⟨a,ha,b,hb,h⟩ := W.mixed i (t.val-1) (by omega)
      exact ⟨a,ha,b,hb,by simp [bit]; omega⟩
  refine ⟨out,fun _ => ⟨rfl,rfl⟩,?_⟩
  rintro (_|i) (_|j) ne c
  · exact (ne rfl).elim
  · obtain ⟨a,ha,b,hb,h⟩ := mx j c
    exact ⟨b,hb,a,ha,by simpa [out,bit,add_comm b a] using h⟩
  · simpa [row,out,bit] using mx i c
  · by_cases h : j < i
    · simpa only [row,out,max_eq_left h.le,min_eq_right h.le,v,dif_pos h] using (W.sync i j h t (good h)).choose_spec c
    · have h' : i < j := lt_of_le_of_ne (le_of_not_gt h) (fun e => ne (congrArg some e))
      obtain ⟨b,hb,a,ha,e⟩ := (W.sync j i h' t (good h')).choose_spec c
      exact ⟨a,ha,b,hb,by simpa only [out,max_eq_right h'.le,min_eq_left h'.le,v,dif_pos h',add_comm a b] using e⟩

end ROCore.BufferResponse

end
end

/- ### ROCore/MicroAddresses.lean -/

section

noncomputable section
namespace ROCore.MicroAddresses
open Finset TagWords

/-- Every physical residue, including both endpoint residues, has tag
and buffer digits in the prescribed mixed radix order. -/
theorem decode {a p P : ℕ} (hp : 0<p) (hP : 0<P) (r : Fin (TagWords.period p P a)) :
    ∃ x : Fin a → Fin p, ∃ u : Fin (a+1) → Fin P,
      pack p P (fun j => (x j).val) (fun j => (u j).val) = (r.val:ℤ) := by
  induction a with
  | zero =>
    exact ⟨Fin.elim0,fun _ => ⟨r.val,by simpa [TagWords.period] using r.isLt⟩,rfl⟩
  | succ a ih =>
    let v := r.val
    have eq : TagWords.period p P (a+1) = TagWords.period p P a*(P*p) := by
      simp [TagWords.period,pow_succ]; ring
    have ht : v/(P*p) < TagWords.period p P a :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos hP hp)).2 (eq ▸ r.isLt)
    obtain ⟨xs,us,tail⟩ := ih ⟨_,ht⟩
    let x : Fin p := ⟨v/P%p,Nat.mod_lt _ hp⟩
    let u : Fin P := ⟨v%P,Nat.mod_lt _ hP⟩
    refine ⟨Fin.cons x xs,Fin.cons u us,?_⟩
    simp only [pack,Fin.cons_zero,Function.comp_def,Fin.cons_succ]
    rw [tail]
    change ((v%P:ℕ):ℤ)+P*((v/P%p:ℕ):ℤ)+(p:ℤ)*P*(v/(P*p):ℕ) = (v:ℤ)
    exact_mod_cast (show v%P+P*(v/P%p)+p*P*(v/(P*p)) = v by
      rw [←Nat.div_div_eq_div_mul]
      calc _ = v%P+P*(v/P%p+p*(v/P/p)) := by ring
           _ = v := by rw [Nat.mod_add_div,Nat.mod_add_div])

def encode {a p P : ℕ} (x : Fin a → Fin p) (u : Fin (a+1) → Fin P) : ℤ :=
  pack p P (fun j => (x j).val) (fun j => (u j).val)

private def oneBad {a P : ℕ} (j : Fin (a+1)) (D : Finset (Fin P)) :=
  Fintype.piFinset (fun i => if i=j then D else univ)

def excluded (a p P : ℕ) (D : Finset (Fin P)) : Finset ℤ :=
  univ.biUnion fun j : Fin (a+1) =>
    ((univ : Finset (Fin a → Fin p)) ×ˢ oneBad j D).image (fun z => encode z.1 z.2)

theorem good_decode {a p P : ℕ} (hp : 0<p) (hP : 0<P) (D : Finset (Fin P))
    (r : Fin (TagWords.period p P a)) (h : (r.val:ℤ) ∉ excluded a p P D) :
    ∃ x : Fin a → Fin p, ∃ u : Fin (a+1) → Fin P,
      encode x u = (r.val:ℤ) ∧ ∀ j, u j ∉ D := by
  obtain ⟨x,u,e⟩ := decode hp hP r
  refine ⟨x,u,e,fun j hj => h ?_⟩
  apply mem_biUnion.mpr
  refine ⟨j,mem_univ _,mem_image.mpr ⟨(x,u),mem_product.mpr ⟨mem_univ _,?_⟩,e⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hi : i=j <;> simp [hi,hj]

theorem excluded_card (a p P : ℕ) (D : Finset (Fin P)) :
    (excluded a p P D).card ≤ (a+1)*(p*P)^a*D.card := by
  classical
  have one (j : Fin (a+1)) : (oneBad j D).card = P^a*D.card := by
    rw [oneBad,Fintype.card_piFinset,←univ.prod_erase_mul (fun i => (if i=j then D else univ).card) (mem_univ j)]
    simp only [ite_true]
    congr 1
    calc _ = ∏ _i ∈ (univ.erase j), P := by
                apply prod_congr rfl
                intro i hi
                simp [ne_of_mem_erase hi]
         _ = _ := by simp
  apply (card_biUnion_le).trans
  calc _ ≤ ∑ j : Fin (a+1), ((univ : Finset (Fin a → Fin p)) ×ˢ oneBad j D).card :=
               sum_le_sum fun _ _ => card_image_le
       _ = _ := by simp [card_product,one,mul_pow]; ring

end ROCore.MicroAddresses

end
end

/- ### ROCore/Construction.lean -/

section

namespace ROCore

open RO Finset

private def digits (n s : ℕ) : Finset ℤ :=
  ((range (min s (n+1))).image fun i : ℕ => (i : ℤ)) ∪
  ((range (n/s+1)).image fun i => ((i*s : ℕ) : ℤ))

private theorem digits_sub {n s : ℕ} (hs : 0 < s) : digits n s ⊆ J n := by
  intro x hx
  rcases mem_union.mp hx with low | high
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp low
    have h := mem_range.mp hi
    apply mem_Icc.mpr
    omega
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp high
    have h := mem_range.mp hi
    have hi' : i*s ≤ n := (Nat.le_div_iff_mul_le hs).mp (by omega)
    apply mem_Icc.mpr
    omega

private theorem digits_cover {n s : ℕ} (hs : 0 < s) {x : ℤ} (hx : x ∈ J n) :
    x ∈ ISum (digits n s) (digits n s) := by
  obtain ⟨hx0,hxn⟩ := mem_Icc.mp hx
  let k := x.toNat
  have hk : k ≤ n := by dsimp [k]; omega
  have hq : k/s ≤ n/s := Nat.div_le_div_right hk
  have hr := Nat.mod_lt k hs
  have hr' := Nat.mod_le k s
  refine mem_ISum.mpr ⟨_,mem_union_left _ (mem_image_of_mem _ (mem_range.mpr
    (show k%s < min s (n+1) by omega))),_,
    mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (show k/s < n/s+1 by omega))),?_⟩
  have e := Nat.mod_add_div k s
  rw [Nat.mul_comm (k/s) s]
  rw [← Nat.cast_add, e]
  exact Int.toNat_of_nonneg hx0

/-- A symmetric digit construction works also for half-width zero. -/
theorem small_pair (n : ℕ) : ∃ b : Finset ℤ, PairOK n b b ∧ b.card ≤ 4*(n.sqrt+1) := by
  let s := n.sqrt+1
  have hs : 0 < s := Nat.succ_pos _
  let d := digits n s
  let r := d.image (fun x => (n : ℤ)-x)
  let b := d ∪ r
  have hd : d ⊆ J n := digits_sub hs
  have hb : b ⊆ J n := by
    intro x hx
    rcases mem_union.mp hx with low | high
    · exact hd low
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp high
      obtain ⟨h0,h1⟩ := mem_Icc.mp (hd hi)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  have full : ISum b b = J (2*n) := by
    apply Subset.antisymm (sum_subset hb hb)
    intro x hx
    obtain ⟨h0,h1⟩ := mem_Icc.mp hx
    push_cast at h1
    by_cases low : x ≤ (n:ℤ)
    · obtain ⟨a,ha,c,hc,e⟩ := mem_ISum.mp (digits_cover hs (mem_Icc.mpr ⟨h0,low⟩ : x ∈ J n))
      exact mem_ISum.mpr ⟨a,mem_union_left _ ha,c,mem_union_left _ hc,e⟩
    · have hm : 2*(n:ℤ)-x ∈ J n := mem_Icc.mpr ⟨by omega,by omega⟩
      obtain ⟨a,ha,c,hc,e⟩ := mem_ISum.mp (digits_cover hs hm)
      exact mem_ISum.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ ha),
        _,mem_union_right _ (mem_image_of_mem _ hc),by omega⟩
  have hdcard : d.card ≤ min s (n+1) + (n/s+1) := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add <;> exact (card_image_le.trans (le_of_eq (card_range _)))
  have hrcard : r.card ≤ d.card := card_image_le
  have hdiv : n/s < s := (Nat.div_lt_iff_lt_mul hs).mpr (Nat.sqrt_lt.mp (Nat.lt_succ_self _))
  have hmin := min_le_left s (n+1)
  have hc : b.card ≤ d.card + r.card := card_union_le ..
  exact ⟨b,⟨hb,hb,full,full⟩,by change b.card ≤ 4*s; omega⟩

/-- Append a row of the second physical interval at the right endpoint of the first. -/
def appendRow (n : ℕ) (b u : Finset ℤ) : Finset ℤ := b ∪ u.image (fun t => (n:ℤ)+t)

theorem appendRow_card (n : ℕ) (b u : Finset ℤ) :
    (appendRow n b u).card ≤ b.card + u.card :=
  (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

private theorem append_sub {n m : ℕ} {b u : Finset ℤ} (hb : b ⊆ J n) (hu : u ⊆ J m) :
    appendRow n b u ⊆ J (n+m) := by
  intro x hx
  rcases mem_union.mp hx with low | high
  · obtain ⟨h0,h1⟩ := mem_Icc.mp (hb low)
    apply mem_Icc.mpr
    push_cast
    exact ⟨h0,by omega⟩
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp high
    obtain ⟨h0,h1⟩ := mem_Icc.mp (hu ht)
    apply mem_Icc.mpr
    push_cast
    exact ⟨by omega,by omega⟩

private theorem append_cover {n m : ℕ} {b c u v : Finset ℤ}
    (hs : ISum b c = J (2*n)) (ht : ISum u v = J (2*m)) :
    J (2*(n+m)) ⊆ ISum (appendRow n b u) (appendRow n c v) := by
  intro x hx
  obtain ⟨h0,h1⟩ := mem_Icc.mp hx
  push_cast at h1
  by_cases low : x ≤ 2*(n:ℤ)
  · have hm : x ∈ J (2*n) := mem_Icc.mpr ⟨h0,by exact_mod_cast low⟩
    obtain ⟨a,ha,z,hz,e⟩ := mem_ISum.mp (hs.symm ▸ hm)
    exact mem_ISum.mpr ⟨_,mem_union_left _ ha,_,mem_union_left _ hz,e⟩
  · have hm : x-2*(n:ℤ) ∈ J (2*m) := by
      apply mem_Icc.mpr
      push_cast
      exact ⟨by omega,by omega⟩
    obtain ⟨a,ha,z,hz,e⟩ := mem_ISum.mp (ht.symm ▸ hm)
    exact mem_ISum.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ ha),
      _,mem_union_right _ (mem_image_of_mem _ hz),by omega⟩

theorem append_pair {n m : ℕ} {b c u v : Finset ℤ} (hp : PairOK n b c) (hq : PairOK m u v) :
    PairOK (n+m) (appendRow n b u) (appendRow n c v) := by
  have hb := append_sub hp.1 hq.1
  have hc := append_sub hp.2.1 hq.2.1
  exact ⟨hb,hc,Subset.antisymm (sum_subset hb hb) (append_cover hp.2.2.1 hq.2.2.1),
    Subset.antisymm (sum_subset hb hc) (append_cover hp.2.2.2 hq.2.2.2)⟩

/-- Every residual integer width d is admissible, at most 4*(sqrt d+1) extra sites per row. -/
theorem fill_remainder {n : ℕ} {b c : Finset ℤ} (hp : PairOK n b c) (d : ℕ) :
    ∃ u v, PairOK (n+d) u v ∧ u.card ≤ b.card + 4*(d.sqrt+1) ∧ v.card ≤ c.card + 4*(d.sqrt+1) := by
  obtain ⟨a,ha,hsize⟩ := small_pair d
  exact ⟨_,_,append_pair hp ha,(appendRow_card ..).trans (Nat.add_le_add_left hsize _),
    (appendRow_card ..).trans (Nat.add_le_add_left hsize _)⟩

end ROCore

end

/- ### ROCore/Transfer.lean -/

section

namespace ROCore.Transfer

open RO Finset
open scoped BigOperators

/- Discovery Lab modified only comments in this file for Problem 819. -/
/-- Each folded progression starts at a nonnegative physical address. -/
structure Band where
  start : ℕ
  length : ℕ
  high : Bool

def covered (n q : ℕ) (s : Band) (x : ℤ) : Prop :=
  ∃ i < s.length, s.start+q*i ≤ n ∧
    x = if s.high then 2*(n:ℤ)-((s.start+q*i : ℕ):ℤ) else ((s.start+q*i : ℕ):ℤ)

private def mirror (n : ℕ) (a : Finset ℤ) := a.image (fun x => (n:ℤ)-x)

private theorem mirror_sub {n : ℕ} {a : Finset ℤ} (ha : a ⊆ J n) : mirror n a ⊆ J n := by
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨lo,hi⟩ := mem_Icc.mp (ha ht)
  exact mem_Icc.mpr ⟨by omega,by omega⟩

private noncomputable def residues (n q k : ℕ) :=
  ((range k).image (fun i => ((q*i : ℕ):ℤ))) ∩ J n

private noncomputable def common (n q k : ℕ) := residues n q k ∪ mirror n (residues n q k)

private noncomputable def lowHeads (n q k : ℕ) (s : Band) :=
  ((range (s.length/k+1)).image (fun j => ((s.start+q*(j*k) : ℕ):ℤ))) ∩ J n

private noncomputable def heads (n q k : ℕ) (s : Band) :=
  if s.high then mirror n (lowHeads n q k s) else lowHeads n q k s

private noncomputable def table (n q k : ℕ) : List Band → Finset ℤ
  | [] => ∅
  | s :: tail => heads n q k s ∪ table n q k tail

def groupBudget (k : ℕ) (s : List Band) : ℕ := (s.map (fun a => a.length/k+1)).sum

/-- Collecting group heads costs at most total length divided by k plus one per band. -/
theorem groupBudget_bound (k : ℕ) (ss : List Band) :
    groupBudget k ss*k ≤ (ss.map Band.length).sum + ss.length*k := by
  induction ss with
  | nil => simp [groupBudget]
  | cons s ss ih =>
    change (s.length/k+1+groupBudget k ss)*k ≤ (s.length+(ss.map Band.length).sum) + (ss.length+1)*k
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.div_mul_le_self s.length k
    omega

private theorem common_bounds (n q k : ℕ) : common n q k ⊆ J n ∧ (common n q k).card ≤ 2*k := by
  have h : residues n q k ⊆ J n := inter_subset_right
  have cap : (residues n q k).card ≤ k := by
    exact ((card_le_card inter_subset_left).trans card_image_le).trans (card_range _).le
  have reflCap : (mirror n (residues n q k)).card ≤ k := card_image_le.trans cap
  exact ⟨union_subset h (mirror_sub h), (card_union_le ..).trans (by omega)⟩

private theorem heads_bounds (n q k : ℕ) (s : Band) :
    heads n q k s ⊆ J n ∧ (heads n q k s).card ≤ s.length/k+1 := by
  have h : lowHeads n q k s ⊆ J n := inter_subset_right
  have cap : (lowHeads n q k s).card ≤ s.length/k+1 :=
    ((card_le_card inter_subset_left).trans card_image_le).trans (card_range _).le
  unfold heads
  split
  · exact ⟨mirror_sub h,card_image_le.trans cap⟩
  · exact ⟨h,cap⟩

private theorem table_bounds (n q k : ℕ) (ss : List Band) :
    table n q k ss ⊆ J n ∧ (table n q k ss).card ≤ groupBudget k ss := by
  induction ss with
  | nil => simp [table,groupBudget]
  | cons s ss ih =>
    have he := heads_bounds n q k s
    exact ⟨union_subset he.1 ih.1,(card_union_le ..).trans (Nat.add_le_add he.2 ih.2)⟩

private theorem heads_sub {n q k : ℕ} {ss : List Band} {s : Band} (hs : s ∈ ss) :
    heads n q k s ⊆ table n q k ss := by
  induction ss with
  | nil => cases hs
  | cons t ss ih =>
    rcases List.mem_cons.mp hs with rfl | rest
    · exact subset_union_left
    · exact (ih rest).trans subset_union_right

private theorem band_cover {n q k : ℕ} (hk : 0 < k) {s : Band} {x : ℤ} (hc : covered n q s x) :
    x ∈ ISum (common n q k) (heads n q k s) := by
  obtain ⟨i,hi,fit,rfl⟩ := hc
  let j := i/k
  let r := i%k
  have hq : j ≤ s.length/k := Nat.div_le_div_right hi.le
  have hr : r < k := Nat.mod_lt _ hk
  have he : r+j*k=i := by simpa [r,j,Nat.mul_comm] using Nat.mod_add_div i k
  have eq : q*r+(s.start+q*(j*k)) = s.start+q*i := by rw [← he, Nat.mul_add]; omega
  have e : ((q*r:ℕ):ℤ)+((s.start+q*(j*k):ℕ):ℤ) = ((s.start+q*i:ℕ):ℤ) := by exact_mod_cast eq
  have er : ((q*r:ℕ):ℤ) ∈ residues n q k := mem_inter.mpr
    ⟨mem_image_of_mem _ (mem_range.mpr hr),mem_Icc.mpr ⟨by positivity,by exact_mod_cast (show q*r≤n by omega)⟩⟩
  have eh : ((s.start+q*(j*k):ℕ):ℤ) ∈ lowHeads n q k s := mem_inter.mpr
    ⟨mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hq)),mem_Icc.mpr
      ⟨by positivity,by exact_mod_cast (show s.start+q*(j*k)≤n by omega)⟩⟩
  cases hs : s.high
  · simp only [heads,hs,Bool.false_eq_true,ite_false]
    exact mem_ISum.mpr ⟨_,mem_union_left _ er,_,eh,e⟩
  · simp only [heads,hs,ite_true]
    exact mem_ISum.mpr ⟨_,mem_union_right _ (mem_image_of_mem _ er),
      _,mem_image_of_mem _ eh,by omega⟩

private theorem sum_mono {u v a b : Finset ℤ} (hu : u ⊆ a) (hv : v ⊆ b) : ISum u v ⊆ ISum a b := by
  intro x hx
  obtain ⟨s,hs,t,ht,e⟩ := mem_ISum.mp hx
  exact mem_ISum.mpr ⟨s,hu hs,t,hv ht,e⟩

/-- Transfer with unweighted, simultaneous per-row counts. A common pool of at most 2k
sites in the outer row serves all four tables (both halves of both sum layers). -/
theorem repair_bands {n q k : ℕ} (hk : 0 < k) (b c : Finset ℤ) (hb : b ⊆ J n) (hc : c ⊆ J n)
    (outer mixed : List Band)
    (hs : ∀ x ∈ J (2*n), x ∈ ISum b b ∨ ∃ s ∈ outer, covered n q s x)
    (hm : ∀ x ∈ J (2*n), x ∈ ISum b c ∨ ∃ s ∈ mixed, covered n q s x) :
    ∃ B C, b ⊆ B ∧ c ⊆ C ∧ PairOK n B C ∧
      B.card ≤ b.card + 2*k + groupBudget k outer ∧ C.card ≤ c.card + groupBudget k mixed := by
  let d := common n q k
  let u := table n q k outer
  let v := table n q k mixed
  let B := (b ∪ d) ∪ u
  let C := c ∪ v
  have hd := common_bounds n q k
  have hu := table_bounds n q k outer
  have hv := table_bounds n q k mixed
  have Bsub : B ⊆ J n := union_subset (union_subset hb hd.1) hu.1
  have Csub : C ⊆ J n := union_subset hc hv.1
  have bB : b ⊆ B := subset_union_left.trans subset_union_left
  have dB : d ⊆ B := subset_union_right.trans subset_union_left
  have cC : c ⊆ C := subset_union_left
  have cover {a T : Finset ℤ} {ss : List Band} (ag : a ⊆ T) (tg : table n q k ss ⊆ T)
      (h : ∀ x ∈ J (2*n), x ∈ ISum b a ∨ ∃ s ∈ ss, covered n q s x) :
      J (2*n) ⊆ ISum B T := by
    intro x hx
    rcases h x hx with done_ | ⟨s,ht,hs'⟩
    · exact sum_mono bB ag done_
    · exact sum_mono dB ((heads_sub ht).trans tg) (band_cover hk hs')
  refine ⟨B,C,bB,cC,⟨Bsub,Csub,Subset.antisymm (sum_subset Bsub Bsub) (cover bB subset_union_right hs),
    Subset.antisymm (sum_subset Bsub Csub) (cover cC subset_union_right hm)⟩,?_,?_⟩
  · exact (card_union_le ..).trans <| Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add_left hd.2 _)) hu.2
  · exact (card_union_le ..).trans (Nat.add_le_add_left hv.2 _)

/-- Lift a row of actually occupied coordinate/label incidences into the integer aperture. -/
def lift (Q l : ℤ) (sites : Finset (ℤ × ℕ)) (fib : ℕ → Finset ℤ) : Finset ℤ :=
  sites.biUnion (fun z => (fib z.2).image (fun u => Q*z.1+l*u))

private theorem mem_lift {Q l x u : ℤ} {i : ℕ} {sites : Finset (ℤ × ℕ)} {fib : ℕ → Finset ℤ}
    (hx : (x,i) ∈ sites) (hu : u ∈ fib i) : Q*x+l*u ∈ lift Q l sites fib :=
  mem_biUnion.mpr ⟨_,hx,mem_image_of_mem _ hu⟩

theorem lift_card {Q l : ℤ} (sites : Finset (ℤ × ℕ)) (fib : ℕ → Finset ℤ) :
    (lift Q l sites fib).card ≤ ∑ z ∈ sites, (fib z.2).card :=
  card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))

/-- Row-specific endpoints are required; the two label names may be assigned either way. -/
def labelPair (A B : Finset (ℤ × ℕ)) (s : ℤ) (i j : ℕ) : Prop :=
  ∃ x y : ℤ, x+y=s ∧ (((x,i) ∈ A ∧ (y,j) ∈ B) ∨ ((x,j) ∈ A ∧ (y,i) ∈ B))

private theorem lift_at {Q l s xsum carry u v : ℤ} {i j : ℕ} {A B} {fib : ℕ → Finset ℤ}
    (sites : labelPair A B (s-l*carry) i j) (hu : u ∈ fib i) (hv : v ∈ fib j)
    (e : u+v = xsum+Q*carry) :
    Q*s+l*xsum ∈ ISum (lift Q l A fib) (lift Q l B fib) := by
  obtain ⟨x,y,addr,slots | slots⟩ := sites
  · exact mem_ISum.mpr ⟨_,mem_lift slots.1 hu,_,mem_lift slots.2 hv,RO0001.Recovery.switch_edge addr e⟩
  · exact mem_ISum.mpr ⟨_,mem_lift slots.1 hv,_,mem_lift slots.2 hu,
      RO0001.Recovery.switch_edge addr ((add_comm ..).trans e)⟩

/-- The edge at s or s-l supplies the required integer carry for the same label pair. -/
theorem lift_common_pair {Q l s r : ℤ} (hr : 0 ≤ r ∧ r < Q) {i j : ℕ}
    {A B : Finset (ℤ × ℕ)} {fib : ℕ → Finset ℤ}
    (h0 : labelPair A B s i j) (h1 : labelPair A B (s-l) i j)
    (hi : ∀ u ∈ fib i, 0 ≤ u ∧ u < Q) (hj : ∀ u ∈ fib j, 0 ≤ u ∧ u < Q)
    (cyclic : ∀ t : ℤ, ∃ u ∈ fib i, ∃ v ∈ fib j, (u+v)%Q=t%Q) :
    Q*s+l*r ∈ ISum (lift Q l A fib) (lift Q l B fib) := by
  let d : RO0001.Recovery.Digit := ⟨Q,r,fib i,fib j⟩
  obtain ⟨o,u,hu,v,hv,he⟩ := RO0001.Recovery.step_of_modular_cover d hr hi hj cyclic false
  cases o with
  | false => exact lift_at (carry := 0) (by simpa using h0) hu hv (by simpa [d,RO0001.Recovery.bit] using he)
  | true => exact lift_at (carry := 1) (by simpa using h1) hu hv (by simpa [d,RO0001.Recovery.bit] using he)

/-- A clipped progression A+q*i, 0≤i<Q, has a single clipped folded band of length ≤Q.
Empty bands can be retained in any table. -/
private noncomputable def clip (A : ℤ) (q Q : ℕ) (high : Bool) : Band := by
  classical
  exact if h : ∃ i : ℕ, i < Q ∧ 0 ≤ A+(q:ℤ)*i then
    ⟨(A+(q:ℤ)*Nat.find h).toNat,Q-Nat.find h,high⟩ else ⟨0,0,high⟩

private theorem clip_len (A : ℤ) (q Q : ℕ) (high : Bool) : (clip A q Q high).length ≤ Q := by
  classical
  unfold clip
  split <;> simp

private theorem clip_covers {A : ℤ} {n q Q i : ℕ} (hi : i < Q) (fit : A+(q:ℤ)*i ∈ J n) (high : Bool) :
    covered n q (clip A q Q high) (if high then 2*(n:ℤ)-(A+(q:ℤ)*i) else A+(q:ℤ)*i) := by
  classical
  obtain ⟨h0,h1⟩ := mem_Icc.mp fit
  have has : ∃ j : ℕ, j<Q ∧ 0≤ A+(q:ℤ)*j := ⟨i,hi,h0⟩
  let j := Nat.find has
  have hj : j ≤ i := Nat.find_min' has ⟨hi,h0⟩
  have hpos : 0 ≤ A+(q:ℤ)*j := (Nat.find_spec has).2
  have e : (((A+(q:ℤ)*j).toNat + q*(i-j) : ℕ):ℤ) = A+(q:ℤ)*i := by
    push_cast [Nat.cast_sub hj,Int.toNat_of_nonneg hpos]
    ring1
  unfold clip
  rw [dif_pos has]
  refine ⟨i-j,by change i-j<Q-j; omega,?_,?_⟩
  · change (A+(q:ℤ)*j).toNat + q*(i-j) ≤ n
    exact_mod_cast (e.trans_le h1)
  · change _ = if high then 2*(n:ℤ)-↑((A+(q:ℤ)*j).toNat+q*(i-j)) else ↑((A+(q:ℤ)*j).toNat+q*(i-j))
    rw [e]

private noncomputable def pivot (n q Q : ℕ) (A : ℤ) := by
  classical
  exact if h : ∃ i : ℕ, i<Q ∧ (n:ℤ)<A+(q:ℤ)*i then Nat.find h else Q

private theorem pivot_le (n q Q : ℕ) (A : ℤ) : pivot n q Q A ≤ Q := by
  classical
  unfold pivot
  split
  next h => exact (Nat.find_spec h).1.le
  next => exact le_rfl

private theorem pivot_iff {n q Q i : ℕ} {A : ℤ} (hi : i<Q) :
    (A+(q:ℤ)*i ≤ n) ↔ i < pivot n q Q A := by
  classical
  unfold pivot
  split
  next h =>
    constructor
    · intro lo
      by_contra! hit
      have mon := mul_le_mul_of_nonneg_left (show ((Nat.find h : ℕ):ℤ) ≤ i by exact_mod_cast hit)
        (show 0 ≤ (q:ℤ) by positivity)
      linarith [(Nat.find_spec h).2]
    · intro lt
      by_contra! high
      exact (Nat.find_min h lt) ⟨hi,high⟩
  next empty =>
    constructor
    · intro
      exact hi
    · intro
      exact le_of_not_gt (fun above => empty ⟨i,hi,above⟩)

private noncomputable def bands (n q Q : ℕ) (A : ℤ) : List Band :=
  [clip A q (pivot n q Q A) false, clip (2*(n:ℤ)-A-(q:ℤ)*(Q-1:ℕ)) q (Q-pivot n q Q A) true]

private theorem split_band {n q Q i : ℕ} {A x : ℤ} (hi : i<Q) (e : x=A+(q:ℤ)*i)
    (hx : x ∈ J (2*n)) : ∃ s ∈ bands n q Q A, covered n q s x := by
  obtain ⟨lo,top⟩ := mem_Icc.mp hx
  push_cast at top
  by_cases low : x ≤ (n:ℤ)
  · have hpiv := (pivot_iff (n := n) (q := q) (A := A) hi).mp (e ▸ low)
    exact ⟨_,List.mem_cons_self,by simpa [e] using clip_covers hpiv (mem_Icc.mpr ⟨e ▸ lo,e ▸ low⟩) false⟩
  · let revA := 2*(n:ℤ)-A-(q:ℤ)*(Q-1:ℕ)
    have high : pivot n q Q A ≤ i := le_of_not_gt (fun lt => low (e ▸ (pivot_iff hi).mpr lt))
    have hr : (Q-1-i) < Q-pivot n q Q A := by omega
    have eq : revA+(q:ℤ)*(Q-1-i:ℕ) = 2*(n:ℤ)-x := by
      dsimp [revA]
      push_cast [Nat.cast_sub (show i≤Q-1 by omega)]
      rw [e]
      ring1
    have hf : revA+(q:ℤ)*(Q-1-i:ℕ) ∈ J n := mem_Icc.mpr ⟨by rw [eq]; omega,by rw [eq]; omega⟩
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by simpa [eq] using clip_covers hr hf true⟩

/-- For a finite list of bad coarse addresses, turn every fine target Q*s+q*i
into a real folded progression, allowing negative coarse addresses and both boundary cuts. -/
noncomputable def badBands (n q Q : ℕ) (bad : List ℤ) :=
  bad.flatMap (fun s => bands n q Q ((Q:ℤ)*s))

theorem badBands_cover {n q Q i : ℕ} {bad : List ℤ} {s x : ℤ} (hs : s ∈ bad)
    (hi : i<Q) (e : x=(Q:ℤ)*s+(q:ℤ)*i) (hx : x ∈ J (2*n)) :
    ∃ a ∈ badBands n q Q bad, covered n q a x := by
  obtain ⟨a,ha,h⟩ := split_band hi e hx
  exact ⟨a,List.mem_flatMap.mpr ⟨_,hs,ha⟩,h⟩

theorem badBands_budget (n q Q k : ℕ) (bad : List ℤ) :
    groupBudget k (badBands n q Q bad) ≤ bad.length*(Q/k+2) := by
  induction bad with
  | nil => simp [groupBudget,badBands]
  | cons s bad ih =>
    let A := (Q:ℤ)*s
    let revA := 2*(n:ℤ)-A-(q:ℤ)*(Q-1:ℕ)
    let t := pivot n q Q A
    have ht : t ≤ Q := pivot_le ..
    have h0 : (clip A q t false).length/k ≤ t/k := Nat.div_le_div_right (clip_len ..)
    have h1 : (clip revA q (Q-t) true).length/k ≤ (Q-t)/k := Nat.div_le_div_right (clip_len ..)
    have whole : t/k + (Q-t)/k ≤ (t+(Q-t))/k := Nat.div_add_div_le_add_div
    rw [Nat.add_sub_of_le ht] at whole
    change (clip A q t false).length/k+1 + ((clip revA q (Q-t) true).length/k+1 + groupBudget k (badBands n q Q bad)) ≤
      (bad.length+1)*(Q/k+2)
    rw [Nat.add_mul,Nat.one_mul]
    omega

/-- The actual (inclusive) physical half-width after lifting. -/
def liftedWidth (m Q l : ℕ) := Q*m+l*(Q-1)

private theorem lift_aperture {m Q l : ℕ} (hQ : 0<Q) (A : Finset (ℤ × ℕ)) (fib : ℕ → Finset ℤ)
    (bounds : ∀ p ∈ A, p.1 ∈ J m) (fine : ∀ i u, u ∈ fib i → 0 ≤ u ∧ u < Q) :
    lift Q l A fib ⊆ J (liftedWidth m Q l) := by
  intro x hx
  obtain ⟨p,hp,ht⟩ := mem_biUnion.mp hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  apply mem_Icc.mpr
  simpa only [liftedWidth,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hQ.ne'),
    Nat.cast_one] using RO0001.Recovery.physical_range (by exact_mod_cast hQ)
      (show (0:ℤ) ≤ l by positivity) (mem_Icc.mp (bounds _ hp)) (fine _ _ hu)

/-- Finite transfer. All bad addresses, including those outside [0,2m],
are supplied over the actual feasible coarse window. Each produces at most two
clipped progressions. Their lengths sum to at most Q, including the boundary bands. -/
theorem second_lift {m Q l k : ℕ} (hQ : 0<Q) (hl : 0<l) (hk : 0<k) (coprime : Q.gcd l=1)
    (A C : Finset (ℤ × ℕ)) (long : ℕ → Finset ℤ) (short : Finset ℤ)
    (aBox : ∀ z ∈ A, z.1 ∈ J m) (cBox : ∀ z ∈ C, z.1 ∈ J m)
    (longBox : ∀ i u, u ∈ long i → 0 ≤ u ∧ u < Q)
    (shortBox : ∀ u ∈ short, 0 ≤ u ∧ u < Q)
    (longShort : ∀ z ∈ A, ∀ r : ℤ, 0 ≤ r ∧ r < Q → ∃ u ∈ long z.2, ∃ v ∈ short, u+v=r)
    (badSelf badMixed : List ℤ)
    (selfGood : ∀ s : ℤ, -(l:ℤ) < s → s < 2*(m:ℤ)+2*l → s ∈ badSelf ∨
      ∃ i j, labelPair A A s i j ∧ labelPair A A (s-l) i j ∧
        ∀ t : ℤ, ∃ u ∈ long i, ∃ v ∈ long j, (u+v)%Q=t%Q)
    (mixedGood : ∀ s : ℤ, -(l:ℤ) < s → s < 2*(m:ℤ)+2*l → s ∈ badMixed ∨
      ∃ a ∈ A, ∃ c ∈ C, a.1+c.1=s) :
    ∃ B D, PairOK (liftedWidth m Q l) B D ∧
      B.card ≤ (∑ a ∈ A, (long a.2).card) + 2*k + badSelf.length*(Q/k+2) ∧
      D.card ≤ C.card*short.card + badMixed.length*(Q/k+2) := by
  let N := liftedWidth m Q l
  let b := lift Q l A long
  let c := lift Q l C (fun _ => short)
  have atAddress (x : ℤ) (hx : x ∈ J (2*N)) :
      ∃ s r : ℤ, 0 ≤ r ∧ r < Q ∧ x=(Q:ℤ)*s+(l:ℤ)*r ∧ -(l:ℤ)<s ∧ s<2*(m:ℤ)+2*l := by
    obtain ⟨⟨s,r⟩,⟨r0,rQ,e⟩,_⟩ := RO0001.Recovery.physical_address Q l hQ coprime x
    have range : 0 ≤ x ∧ x ≤ 2*((Q:ℤ)*m+(l:ℤ)*(Q-1)) := by
      simpa only [N,liftedWidth,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ Q),Nat.cast_one] using mem_Icc.mp hx
    have hs := RO0001.Recovery.coarse_bounds (by exact_mod_cast hQ) (by exact_mod_cast hl) range ⟨r0,rQ⟩ e
    exact ⟨s,r,r0,rQ,e,hs⟩
  have bad {x s r : ℤ} {L : List ℤ} (hx : x ∈ J (2*N)) (hs : s ∈ L) (r0 : 0 ≤ r) (rQ : r < Q)
      (e : x=(Q:ℤ)*s+(l:ℤ)*r) : ∃ a ∈ badBands N l Q L, covered N l a x := by
    apply badBands_cover (i := r.toNat) hs (by omega) _ hx
    rwa [Int.toNat_of_nonneg r0]
  have selfCover (x : ℤ) (hx : x ∈ J (2*N)) :
      x ∈ ISum b b ∨ ∃ a ∈ badBands N l Q badSelf, covered N l a x := by
    obtain ⟨s,r,r0,rQ,e,lo,hi⟩ := atAddress x hx
    rcases selfGood s lo hi with miss | ⟨i,j,here,adj,cycles⟩
    · exact Or.inr (bad hx miss r0 rQ e)
    · rw [e]
      exact Or.inl (lift_common_pair ⟨r0,rQ⟩ here adj (longBox i) (longBox j) cycles)
  have mixedCover (x : ℤ) (hx : x ∈ J (2*N)) :
      x ∈ ISum b c ∨ ∃ a ∈ badBands N l Q badMixed, covered N l a x := by
    obtain ⟨s,r,r0,rQ,e,lo,hi⟩ := atAddress x hx
    rcases mixedGood s lo hi with miss | ⟨a,ha,d,hd,hSum⟩
    · exact Or.inr (bad hx miss r0 rQ e)
    · obtain ⟨u,hu,v,hv,fine⟩ := longShort a ha r ⟨r0,rQ⟩
      have hrep : (Q:ℤ)*a.1+l*u + (Q*d.1+l*v) = x := by
        rw [e,← hSum,← fine]
        ring1
      exact Or.inl (mem_ISum.mpr ⟨_,mem_lift (x := a.1) (i := a.2) ha hu,
        _,mem_lift (fib := fun _ => short) (x := d.1) (i := d.2) hd hv,hrep⟩)
  obtain ⟨B,D,_,_,ok,ub,ud⟩ := repair_bands hk b c (lift_aperture hQ A long aBox longBox)
    (lift_aperture hQ C _ cBox (fun _ => shortBox)) _ _ selfCover mixedCover
  have cb := lift_card (Q := Q) (l := l) A long
  have cc : c.card ≤ C.card*short.card := by simpa [c] using
    (lift_card (Q := Q) (l := l) C (fun _ => short))
  exact ⟨B,D,ok,ub.trans (Nat.add_le_add (Nat.add_le_add_right cb _) (badBands_budget ..)),
    ud.trans (Nat.add_le_add cc (badBands_budget ..))⟩

/-- Widths of the second lift when p runs through one permitted arithmetic progression. -/
def familyWidth (m l p0 d j : ℕ) := liftedWidth m ((p0+j*d)*(p0+j*d)) l

private theorem width_eq {m l p0 d : ℕ} (hp : 0 < p0) (j : ℕ) :
    familyWidth m l p0 d j + l = (m+l)*((p0+j*d)*(p0+j*d)) := by
  let v := (p0+j*d)*(p0+j*d)
  have pos : 0 < v := Nat.mul_pos (by omega) (by omega)
  change v*m+l*(v-1)+l = (m+l)*v
  calc
    _ = v*m+l*(v-1+1) := by ring1
    _ = _ := by rw [show v-1+1=v by omega]; ring1

/-- Every integer width past the first seed lies before a next seed. The uncovered
difference is bounded uniformly in terms of sqrt(N+l), with all seed parameters fixed. -/
theorem bracket {m l p0 d N : ℕ} (hl : 0 < l) (hp : 0 < p0) (hd : 0 < d)
    (hstart : familyWidth m l p0 d 0 ≤ N) :
    ∃ j rem, familyWidth m l p0 d j + rem = N ∧ N < familyWidth m l p0 d (j+1) ∧
      rem ≤ (m+l)*(2*d*(N+l).sqrt + d*d) := by
  let W := familyWidth m l p0 d
  have hcoef : 1 ≤ m+l := by omega
  have lower (j : ℕ) : p0+j*d ≤ W j+l := by
    rw [show W j+l=(m+l)*((p0+j*d)*(p0+j*d)) from width_eq hp j]
    exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_left _ hcoef)
  have grows : ∃ j, N < W j := by
    let j := N+l+1
    have e := lower j
    have hj := Nat.le_mul_of_pos_right j hd
    exact ⟨j,by dsimp [j] at hj e ⊢; omega⟩
  let t := Nat.find grows
  have gt : N < W t := Nat.find_spec grows
  have tpos : 0 < t := by
    by_contra! bad
    have e : t=0 := by omega
    rw [e] at gt
    exact (Nat.not_lt_of_ge hstart) gt
  let j := t-1
  have jt : j+1=t := by dsimp [j]; omega
  have below : W j ≤ N := Nat.le_of_not_lt (Nat.find_min grows (show j < t by omega))
  let u := p0+j*d
  have sq : u*u ≤ N+l :=
    (Nat.le_mul_of_pos_left _ hcoef).trans ((width_eq hp j).symm.le.trans (Nat.add_le_add_right below _))
  have hroot : u ≤ (N+l).sqrt := Nat.le_sqrt.mpr sq
  have delta : W (j+1)+l = W j+l + (m+l)*(2*d*u+d*d) := by
    rw [show W (j+1)+l=_ from width_eq hp (j+1),show W j+l=_ from width_eq hp j]
    dsimp [u]
    ring1
  have bound := Nat.mul_le_mul_left (m+l)
    (Nat.add_le_add_right (Nat.mul_le_mul_left (2*d) hroot) (d*d))
  exact ⟨j,N-W j,by change W j + (N-W j) = N; omega,by rwa [jt],by rw [← jt] at gt; omega⟩

/-- From a layout at each second-lift seed to a complete layout at every integer width. -/
theorem all_widths {m l p0 d : ℕ} (hl : 0<l) (hp : 0<p0) (hd : 0<d) (U V : ℕ → ℕ)
    (seed : ∀ j, ∃ b c, PairOK (familyWidth m l p0 d j) b c ∧ b.card ≤ U j ∧ c.card ≤ V j)
    (N : ℕ) (start : familyWidth m l p0 d 0 ≤ N) :
    ∃ j B C, familyWidth m l p0 d j ≤ N ∧ N < familyWidth m l p0 d (j+1) ∧ PairOK N B C ∧
      B.card ≤ U j + 4*((((m+l)*(2*d*(N+l).sqrt+d*d)).sqrt)+1) ∧
      C.card ≤ V j + 4*((((m+l)*(2*d*(N+l).sqrt+d*d)).sqrt)+1) := by
  obtain ⟨j,r,e,next,rb⟩ := bracket hl hp hd start
  obtain ⟨b,c,ok,bu,cv⟩ := seed j
  obtain ⟨B,C,ok',hc,hd'⟩ := ROCore.fill_remainder ok r
  rw [e] at ok'
  have hb := Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.sqrt_le_sqrt rb) 1)
  exact ⟨j,B,C,by omega,next,ok',hc.trans (Nat.add_le_add bu hb),hd'.trans (Nat.add_le_add cv hb)⟩

end ROCore.Transfer

end

/- ### ROCore/FactorialTransfer.lean -/

section

noncomputable section
namespace ROCore.Transfer
open RO Finset
open scoped BigOperators
private def extendBad (m l : ℕ) (bad : List ℤ) :=
  bad ++ (List.range l).map (fun j : ℕ => -(j:ℤ)-1) ++
    (List.range (2*l)).map (fun j : ℕ => 2*(m:ℤ)+1+j)

private theorem extend_len (m l : ℕ) (bad : List ℤ) :
    (extendBad m l bad).length = bad.length+3*l := by simp [extendBad]; omega

private theorem extend_cases {m l : ℕ} {bad : List ℤ} {s : ℤ}
    (lo : -(l:ℤ)<s) (hi : s<2*(m:ℤ)+2*l) :
    s ∈ extendBad m l bad ∨ (s ∈ J (2*m) ∧ s ∉ bad) := by
  simp only [extendBad,List.mem_append,List.mem_map,List.mem_range]
  by_cases h : s ∈ bad
  · exact Or.inl (Or.inl (Or.inl h))
  by_cases neg : s<0
  · exact Or.inl (Or.inl (Or.inr ⟨(-s-1).toNat,by omega,by omega⟩))
  by_cases top : 2*(m:ℤ)<s
  · exact Or.inl (Or.inr ⟨(s-2*(m:ℤ)-1).toNat,by omega,by omega⟩)
  · exact Or.inr ⟨mem_Icc.mpr ⟨by omega,by push_cast; omega⟩,h⟩

/- Discovery Lab modified only comments in this file for Problem 819. -/
/-- Finite transfer at an actual seed width, with explicit arithmetic-progression parameters.
Only bad coarse addresses inside the seed aperture are required as input.
The middle row has plain physical sites and carries no labels. -/
theorem factorial_lift (m l K j k : ℕ) (hl : 0<l) (hk : 0<k)
    (A : Finset (ℤ × ℕ)) (C : Finset ℤ)
    (ha : ∀ a ∈ A, a.1 ∈ J m ∧ 0<a.2 ∧ a.2≤K) (hc : C ⊆ J m)
    (bs bm : List ℤ)
    (outer : ∀ s ∈ J (2*m), s ∉ bs → ∃ i z : ℕ, 0 < i ∧ i<z ∧ z≤K ∧
      labelPair A A s z i ∧ labelPair A A (s-l) z i)
    (mixed : ∀ s ∈ J (2*m), s ∉ bm → ∃ a ∈ A, ∃ c ∈ C, a.1+c=s) :
    let D := K.factorial
    let p := 1+D*(l*(j+2))
    let Q := p*p
    ∃ B E, PairOK (liftedWidth m Q l) B E ∧
      B.card ≤ A.card*(p+D) + 2*k + (bs.length+3*l)*(Q/k+2) ∧
      E.card ≤ C.card*(p+D) + (bm.length+3*l)*(Q/k+2) := by
  let D := K.factorial
  let h := l*(j+2)
  let p := 1+D*h
  let Q := p*p
  have hz : 0<D := K.factorial_pos
  have hh : 1<h := by
    have := Nat.le_mul_of_pos_left (j+2) hl
    dsimp [h]
    omega
  have pp : 0<p := by dsimp [p]; omega
  have hQ : 0<Q := Nat.mul_pos pp pp
  have Dp : D < p := by dsimp [p]; have := Nat.le_mul_of_pos_right D (by omega : 0<h); omega
  have p2 : 2≤p := by omega
  have fit : p+D ≤ Q := by
    dsimp [Q]; have := Nat.mul_le_mul_right p p2; omega
  have pe : 1+(K.factorial:ℤ)*(h:ℤ)=(p:ℤ) := by dsimp [p,D]
  have qe : (Q:ℤ)=(p:ℤ)*p := Nat.cast_mul _ _
  let L := fun i : ℕ => ROCore.Cyclic.long p D (-(i:ℤ)*(h:ℤ))
  let S := Finset.Ico (0:ℤ) ((p:ℤ)+D)
  let C' := C.image (fun c : ℤ => (c,(0:ℕ)))
  have pc : p.Coprime l := by
    have ident : p = 1+(D*(j+2))*l := by dsimp [p,h]; ring1
    rw [ident,Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have cop : Q.gcd l = 1 := Nat.coprime_mul_iff_left.mpr ⟨pc,pc⟩
  have lx (i : ℕ) (u : ℤ) (hu : u∈L i) : 0≤u ∧ u<Q := by
    rw [qe]
    exact ROCore.Cyclic.long_in_aperture (by exact_mod_cast pp) (by exact_mod_cast Dp.le) hu
  have sx (u : ℤ) (hu : u∈S) : 0≤u ∧ u<Q := by
    obtain ⟨h0,h1⟩ := mem_Ico.mp hu
    exact ⟨h0,h1.trans_le (by exact_mod_cast fit)⟩
  have hw : 1<(h:ℤ) := by exact_mod_cast hh
  have cyclic (i z : ℕ) (iz : i<z) (zK : z≤K) (t : ℤ) :
      ∃ u ∈ L z, ∃ v ∈ L i, (u+v)%Q=t%Q := by
    have hr : 0≤t%p ∧ t%p<(p:ℤ) := ⟨Int.emod_nonneg _ (by exact_mod_cast pp.ne'),Int.emod_lt_of_pos _ (by exact_mod_cast pp)⟩
    have o := ROCore.Cyclic.factorial_pair K z i iz zK h (t%p) (t/p) hw (pe ▸ hr)
    dsimp only at o
    rw [pe,Int.emod_add_mul_ediv] at o
    simpa only [L,D,qe,Int.ModEq] using o
  have commonShort (a : ℤ × ℕ) (am : a∈A) (r : ℤ) (hr : 0≤r ∧ r<Q) :
      ∃ u ∈ L a.2, ∃ v ∈ S, u+v=r := by
    have ppos : 0<(p:ℤ) := by exact_mod_cast pp
    have rlow : 0≤r%p ∧ r%p<(p:ℤ) := ⟨Int.emod_nonneg _ ppos.ne',Int.emod_lt_of_pos _ ppos⟩
    have rhi : 0≤r/p ∧ r/p<(p:ℤ) :=
      ⟨Int.ediv_nonneg hr.1 ppos.le,(Int.ediv_lt_iff_lt_mul ppos).mpr (qe ▸ hr.2)⟩
    have o := ROCore.Cyclic.factorial_short K a.2 (ha _ am).2.1 (ha _ am).2.2 h (r%p) (r/p)
      hw (pe ▸ rlow) (pe ▸ rhi)
    dsimp only at o
    rw [pe,Int.emod_add_mul_ediv] at o
    exact o
  have cm : ∀ c ∈ C', c.1 ∈ J m := by
    intro c mem
    obtain ⟨x,hx,rfl⟩ := mem_image.mp mem
    exact hc hx
  have outer' (s : ℤ) (lo : -(l:ℤ)<s) (hi : s<2*(m:ℤ)+2*l) :
      s ∈ extendBad m l bs ∨ ∃ i z, labelPair A A s i z ∧ labelPair A A (s-l) i z ∧
        ∀ t : ℤ, ∃ u∈L i, ∃ v∈L z, (u+v)%Q=t%Q := by
    rcases extend_cases lo hi with miss | ⟨hs,good⟩
    · exact Or.inl miss
    · obtain ⟨i,z,_,iz,zK,here,adj⟩ := outer s hs good
      exact Or.inr ⟨z,i,here,adj,cyclic i z iz zK⟩
  have mixed' (s : ℤ) (lo : -(l:ℤ)<s) (hi : s<2*(m:ℤ)+2*l) :
      s ∈ extendBad m l bm ∨ ∃ a ∈ A, ∃ c ∈ C', a.1+c.1=s := by
    rcases extend_cases lo hi with miss | ⟨hs,good⟩
    · exact Or.inl miss
    · obtain ⟨a,am,c,cm,e⟩ := mixed s hs good
      exact Or.inr ⟨a,am,(c,0),mem_image_of_mem _ cm,e⟩
  obtain ⟨B,E,ok,ub,ue⟩ := second_lift hQ hl hk cop A C' L S (fun a am => (ha a am).1)
    cm lx sx commonShort _ _ outer' mixed'
  rw [extend_len] at ub ue
  have per_label (a : ℤ × ℕ) : (L a.2).card ≤ p+D := by
    simpa only [L, Int.toNat_natCast] using
      (ROCore.Cyclic.long_card_le (p := (p:ℤ)) (D := (D:ℤ)) (a := -(a.2:ℤ)*h))
  have lc : (∑ a ∈ A, (L a.2).card) ≤ A.card*(p+D) := by
    calc
      _ ≤ ∑ _ ∈ A, (p+D) := Finset.sum_le_sum (fun (a : ℤ × ℕ) _ => per_label a)
      _ = _ := by simp
  have sc : S.card = p+D := by simp only [S,Int.card_Ico,sub_zero,← Nat.cast_add,Int.toNat_natCast]
  rw [sc] at ue
  exact ⟨B,E,ok,ub.trans (Nat.add_le_add_right (Nat.add_le_add_right lc _) _),
    ue.trans (Nat.add_le_add_right (Nat.mul_le_mul_right (p+D) card_image_le) _)⟩

/-- A single coarse layout supplies both the self-sum comparison at s and s-l
and the mixed-sum witnesses. Each bad list refers to actual integer addresses. -/
structure CoarseSeed (m l K : ℕ) where
  outerRow : Finset (ℤ × ℕ)
  middleRow : Finset ℤ
  selfBad : List ℤ
  mixedBad : List ℤ
  outerBox : ∀ a ∈ outerRow, a.1 ∈ J m ∧ 0 < a.2 ∧ a.2 ≤ K
  middleBox : middleRow ⊆ J m
  selfCover : ∀ s ∈ J (2*m), s ∉ selfBad → ∃ i z : ℕ, 0 < i ∧ i<z ∧ z≤K ∧
    labelPair outerRow outerRow s z i ∧ labelPair outerRow outerRow (s-l) z i
  mixedCover : ∀ s ∈ J (2*m), s ∉ mixedBad → ∃ a ∈ outerRow, ∃ c ∈ middleRow, a.1+c=s

def digitWidth (K l j : ℕ) := 1+K.factorial*(l*(j+2))

/-- From one fixed labelled coarse layout, cover every integer width beyond
the first lifted width. The grouping size may vary across the lift sequence. -/
theorem factorial_all_widths {m l K : ℕ} (hl : 0<l) (s : CoarseSeed m l K)
    (groups : ℕ → ℕ) (hg : ∀ j, 0 < groups j) (N : ℕ)
    (start : familyWidth m l (digitWidth K l 0) (K.factorial*l) 0 ≤ N) :
    ∃ j B C, familyWidth m l (digitWidth K l 0) (K.factorial*l) j ≤ N ∧
      N < familyWidth m l (digitWidth K l 0) (K.factorial*l) (j+1) ∧ PairOK N B C ∧
      let p := digitWidth K l j
      let d := K.factorial*l
      let extra := 4*((((m+l)*(2*d*(N+l).sqrt+d*d)).sqrt)+1)
      B.card ≤ s.outerRow.card*(p+K.factorial) + 2*groups j +
        (s.selfBad.length+3*l)*(p*p/groups j+2) + extra ∧
      C.card ≤ s.middleRow.card*(p+K.factorial) +
        (s.mixedBad.length+3*l)*(p*p/groups j+2) + extra := by
  let d := K.factorial*l
  let p := digitWidth K l
  let U := fun j => s.outerRow.card*(p j+K.factorial) + 2*groups j +
      (s.selfBad.length+3*l)*(p j*p j/groups j+2)
  let V := fun j => s.middleRow.card*(p j+K.factorial) +
      (s.mixedBad.length+3*l)*(p j*p j/groups j+2)
  have seeds (j : ℕ) : ∃ B C, PairOK (familyWidth m l (p 0) d j) B C ∧
      B.card ≤ U j ∧ C.card ≤ V j := by
    have eqp : p 0 + j*d = p j := by dsimp [p,d,digitWidth]; ring
    unfold familyWidth
    rw [eqp]
    exact factorial_lift m l K j (groups j) hl (hg j) s.outerRow s.middleRow
      s.outerBox s.middleBox s.selfBad s.mixedBad s.selfCover s.mixedCover
  have hp : 0 < p 0 := by dsimp [p,digitWidth]; omega
  exact all_widths hl hp (Nat.mul_pos K.factorial_pos hl) U V seeds N start

end ROCore.Transfer

end
end

/- ### ROCore/AmplifiedSeed.lean -/

section

noncomputable section
namespace ROCore.Amplified
open Finset RO ROCore.Transfer RO0001.Recovery

def width (m T M : ℕ) := T*m + M*(T-1)
def atSite (T M : ℕ) (s r : ℤ) := T*s + M*r

private def boundaries (m M : ℕ) :=
  Ico (-(M:ℤ)) 0 ∪ Ioc (2*(m:ℤ)) (2*m+2*M)

def excluded (m T M : ℕ) (C : Finset ℤ) (D : ℤ → Finset ℤ) :=
  ((((C ∪ boundaries m M) ×ˢ Ico (0:ℤ) T).image (fun t => atSite T M t.1 t.2)) ∪
    (J (2*m)).biUnion (fun s => (D s).image (atSite T M s))) ∩ J (2*width m T M)

theorem excluded_card (m T M : ℕ) (C : Finset ℤ) (D : ℤ → Finset ℤ) :
    (excluded m T M C D).card ≤ (C.card+3*M)*T+∑ s ∈ J (2*m), (D s).card := by
  have bd : (boundaries m M).card ≤ 3*M := by
    apply (card_union_le ..).trans
    simp [Int.card_Ico,Int.card_Ioc]
    omega
  apply (card_le_card inter_subset_left).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · apply card_image_le.trans
    rw [card_product]
    simp only [Int.card_Ico,sub_zero,Int.toNat_natCast]
    exact Nat.mul_le_mul_right _ ((card_union_le ..).trans (Nat.add_le_add_left bd _))
  · exact card_biUnion_le.trans (sum_le_sum fun s _ => card_image_le)

private theorem decode {m T M : ℕ} (hT : 0<T) (hM : 0<M) (gcd : T.Coprime M)
    {C : Finset ℤ} {D : ℤ → Finset ℤ} {n : ℤ} (hn : n ∈ J (2*width m T M))
    (ok : n ∉ excluded m T M C D) :
    ∃ s ∈ J (2*m), s ∉ C ∧ ∃ r ∈ Ico (0:ℤ) T, r ∉ D s ∧ n = atSite T M s r := by
  obtain ⟨⟨s,r⟩,⟨hr₀,hr₁,addr⟩,_⟩ := physical_address T M hT gcd n
  change n = atSite T M s r at addr
  have he : r ∈ Ico (0:ℤ) T := mem_Ico.mpr ⟨hr₀,hr₁⟩
  have hco : s ∉ C ∪ boundaries m M := by
    intro hh
    exact ok (mem_inter.mpr ⟨mem_union_left _ (addr ▸ mem_image_of_mem _ (show (s,r) ∈
      (C ∪ boundaries m M) ×ˢ Ico (0:ℤ) T from mem_product.mpr ⟨hh,he⟩)),hn⟩)
  have hspan := mem_Icc.mp hn
  have hb := coarse_bounds (by exact_mod_cast hT : (0:ℤ)<T) (by exact_mod_cast hM : (0:ℤ)<M)
    (m := (m:ℤ)) (n := n) (by
      simpa [width,Nat.cast_sub (show 1≤T by omega)] using hspan)
    ⟨hr₀,hr₁⟩ addr
  have hJ : s ∈ J (2*m) := by
    have hh : s ∉ boundaries m M := fun h => hco (mem_union_right _ h)
    simp only [boundaries,mem_union,mem_Ico,mem_Ioc] at hh
    apply mem_Icc.mpr
    push_cast
    omega
  refine ⟨s,hJ,fun h => hco (mem_union_left _ h),r,he,?_,addr⟩
  intro hd
  exact ok (mem_inter.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨s,hJ,addr ▸ mem_image_of_mem _ hd⟩),hn⟩)

/-- The two physical rows can have different vertex sets; two distinct
physical entities may share a site. A lift uses that entity's own integer fiber. -/
structure Row (m T : ℕ) (V : Type*) where
  vertices : Finset V
  site : V → ℤ
  fiber : V → Finset ℤ
  sites : ∀ a ∈ vertices, site a ∈ J m
  bounds : ∀ a ∈ vertices, ∀ u ∈ fiber a, 0 ≤ u ∧ u < T

def witness {m T V U} (A : Row m T V) (B : Row m T U) (M : ℕ) (s r : ℤ)
    (a : V) (b : U) (e : Bool) : Prop :=
  ∃ out : Bool, A.site a + B.site b = s - M*bit out ∧
    ∃ u ∈ A.fiber a, ∃ v ∈ B.fiber b, u+v+bit e = r+T*bit out

private theorem lifted {m T V U} {A : Row m T V} {B : Row m T U} {M : ℕ} {s r a b e}
    (w : witness A B M s r a b e) : ∃ u ∈ A.fiber a, ∃ v ∈ B.fiber b,
      atSite T M (A.site a) u + atSite T M (B.site b) v = atSite T M s r - M*bit e := by
  obtain ⟨c,hc,u,hu,v,hv,he⟩ := w
  refine ⟨u,hu,v,hv,?_⟩
  unfold atSite
  linear_combination (T:ℤ)*hc + (M:ℤ)*he

private theorem inside {m T M V} (A : Row m T V) (hT : 0<T) {a} (ha : a ∈ A.vertices)
    {u} (hu : u ∈ A.fiber a) : atSite T M (A.site a) u ∈ J (width m T M) := by
  apply mem_Icc.mpr
  simpa [width,atSite,Nat.cast_sub (show 1≤T by omega)] using
    physical_range (by exact_mod_cast hT : (0:ℤ)<T) (Int.natCast_nonneg M)
      (mem_Icc.mp (A.sites _ ha)) (A.bounds _ ha _ hu)

theorem make_seed {m T M K : ℕ} (hT : 0<T) (hM : 0<M) (gcd : T.Coprime M)
    {V U : Type*} (A : Row m T V) (B : Row m T U) (label : V → ℕ)
    (labels : ∀ a ∈ A.vertices, 0 < label a ∧ label a ≤ K)
    (C E : Finset ℤ) (D F : ℤ → Finset ℤ)
    (self : ∀ s ∈ J (2*m), s ∉ C → ∀ r ∈ Ico (0:ℤ) T, r ∉ D s →
      ∃ i j, 0 < i ∧ i < j ∧ j ≤ K ∧ ∀ e : Bool, ∃ a ∈ A.vertices, ∃ b ∈ A.vertices,
        label a = j ∧ label b = i ∧ witness A A M s r a b e)
    (mixed : ∀ s ∈ J (2*m), s ∉ E → ∀ r ∈ Ico (0:ℤ) T, r ∉ F s →
      ∃ a ∈ A.vertices, ∃ b ∈ B.vertices, witness A B M s r a b false) :
    ∃ W : CoarseSeed (width m T M) M K,
      W.outerRow.card ≤ ∑ a ∈ A.vertices, (A.fiber a).card ∧
      W.middleRow.card ≤ ∑ b ∈ B.vertices, (B.fiber b).card ∧
      W.selfBad.length ≤ (C.card+3*M)*T+∑ s ∈ J (2*m), (D s).card ∧
      W.mixedBad.length ≤ (E.card+3*M)*T+∑ s ∈ J (2*m), (F s).card := by
  classical
  let outer := A.vertices.biUnion fun a => (A.fiber a).image fun u => (atSite T M (A.site a) u,label a)
  let middle := B.vertices.biUnion fun a => (B.fiber a).image (atSite T M (B.site a))
  have mo a (ha : a ∈ A.vertices) u (hu : u ∈ A.fiber a) :
      (atSite T M (A.site a) u,label a) ∈ outer :=
    mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ hu⟩
  let W : CoarseSeed (width m T M) M K := {
    outerRow := outer
    middleRow := middle
    selfBad := (excluded m T M C D).toList
    mixedBad := (excluded m T M E F).toList
    outerBox := by
      intro z hz
      obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
      exact ⟨inside A hT ha hu,labels a ha⟩
    middleBox := by
      intro z hz
      obtain ⟨a,ha,ha'⟩ := mem_biUnion.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha'
      exact inside B hT ha hu
    selfCover := by
      intro n hn hn'
      obtain ⟨s,hs,hc,r,hr,hd,haddr⟩ := decode hT hM gcd hn (by simpa using hn' : n ∉ excluded m T M C D)
      obtain ⟨i,j,hi,hij,hj,H⟩ := self s hs hc r hr hd
      have both e : labelPair outer outer (n-M*bit e) j i := by
        obtain ⟨a,ha,b,hb,za,zb,hw⟩ := H e
        obtain ⟨u,hu,v,hv,he⟩ := lifted hw
        refine ⟨_,_,haddr ▸ he,Or.inl ⟨za ▸ mo _ ha _ hu,zb ▸ mo _ hb _ hv⟩⟩
      exact ⟨i,j,hi,hij,hj,by simpa [bit] using both false,by simpa [bit] using both true⟩
    mixedCover := by
      intro n hn hn'
      obtain ⟨s,hs,hc,r,hr,hd,haddr⟩ := decode hT hM gcd hn (by simpa using hn' : n ∉ excluded m T M E F)
      obtain ⟨a,ha,b,hb,hw⟩ := mixed s hs hc r hr hd
      obtain ⟨u,hu,v,hv,he⟩ := lifted hw
      exact ⟨_,mo _ ha _ hu,_,mem_biUnion.mpr ⟨b,hb,mem_image_of_mem _ hv⟩,by simpa [bit,haddr] using he⟩
  }
  exact ⟨W,card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le),
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le),
    by simpa [W] using excluded_card m T M C D,by simpa [W] using excluded_card m T M E F⟩

end ROCore.Amplified

end
end

/- ### ROCore/Deployment.lean -/

section

noncomputable section
namespace ROCore.Deployment
open Finset TagFibers TagWords BufferResponse Buffers PrivateCoordinates RO0001.Matching RO0001.Recovery

variable {D K V : Type} {p k n f P : ℕ} [NeZero p]

/-- The owner of a prime digit, if its coordinate belongs to a private plane. -/
def owner (loc : D ⊕ D ↪ Fin n) (i : Fin n) : Option D := by
  classical
  exact if h : ∃ b, loc b = i then some (Sum.elim id id h.choose) else none

private theorem owner_at (loc : D ⊕ D ↪ Fin n) (b : D ⊕ D) :
    owner loc (loc b) = some (Sum.elim id id b) := by
  classical
  have h : ∃ b', loc b' = loc b := ⟨b,rfl⟩
  simp [owner]

/-- At an owned digit exactly the specified vertices take the common short type.
All other internal types distinguish physical vertices. At the top only roles matter. -/
def digitType (loc : D ⊕ D ↪ Fin n) (short : D → Set V) (long : V ↪ Fin k)
    (top : V → Option (Fin k)) (v : V) : Fin (n*f+1) → Option (Fin k) := by
  classical
  exact Fin.lastCases (top v) fun j => if ∃ d ∈ owner loc (finProdFinEquiv.symm j).1,
    v ∈ short d then none else some (long v)

private theorem diff {loc : D ⊕ D ↪ Fin n} {short : D → Set V} {long : V ↪ Fin k}
    {top : V → Option (Fin k)} {l r : V} (ne : l ≠ r)
    (safe : ∀ b, l ∈ short b → r ∉ short b) (j : Fin (n*f)) :
    digitType loc short long top l j.castSucc ≠ digitType loc short long top r j.castSucc := by
  classical
  simp only [digitType,Fin.lastCases_castSucc]
  cases h : owner loc (finProdFinEquiv.symm j).1 with
  | none => simpa using fun e => ne (long.injective e)
  | some d =>
    by_cases hl : l ∈ short d
    · simp [hl,safe d hl]
    · by_cases hr : r ∈ short d
      · simp [hl,hr]
      · simpa [hl,hr] using fun e => ne (long.injective e)

private theorem own_short {loc : D ⊕ D ↪ Fin n} {short : D → Set V} {long : V ↪ Fin k}
    {top : V → Option (Fin k)} {l r : V} {d : D}
    (touch : l ∈ short d ∨ r ∈ short d) (side : Bool) (z : Fin f) :
    let j := (finProdFinEquiv (loc (if side then .inl d else .inr d),z)).castSucc
    digitType loc short long top l j = none ∨ digitType loc short long top r j = none := by
  classical
  simp only [digitType,Fin.lastCases_castSucc,Equiv.symm_apply_apply,owner_at]
  cases side <;> rcases touch with h|h <;> simp [h]

/-- The condition for a zero top carry requires one backup only. Two long top
roles may request either address. Edge orientation may vary between backups. -/
theorem realize_block (S : Slots K D V) (d : D) (loc : D ⊕ D ↪ Fin n)
    (H : V → AddSubgroup (Labels p n f))
    (select : ∀ a b : Fin f → ZMod p, ∃ s : Option K, ∀ l r, Eligible S d s l r →
      ∀ ψ : Labels p n f, ψ (loc (.inl d))=a → ψ (loc (.inr d))=b →
      ∃ x∈H l, ∃ y∈H r, x+y=ψ)
    (W : System k P) (hP : 0<P) (short : D → Set V) (long : V ↪ Fin k)
    (top : V → Option (Fin k)) (site : V → ℤ) (M : ℕ) (s : ℤ)
    (L R : Option K → Option (Fin k)) (different : ∀ i, L i ≠ R i)
    (keep : Option K → V → V → Prop)
    (supply : ∀ i (c : Bool), (c = false ∨ L i ≠ none ∧ R i ≠ none) →
      ∃ l r, Eligible S d i l r ∧ keep i l r ∧ site l + site r = s - M*bit c ∧
        ((top l=L i ∧ top r=R i) ∨ (top l=R i ∧ top r=L i)) ∧
        (∀ b, l ∈ short b → r ∉ short b) ∧ (l ∈ short d ∨ r ∈ short d))
    (r₀ : Fin (period p P (n*f))) (good : (r₀.val:ℤ) ∉
      MicroAddresses.excluded (n*f) p P (bad W)) :
    let U := fun v j => row W (digitType loc short long top v j)
    ∃ i l r, keep i l r ∧ ∃ c : Bool, site l + site r = s-M*bit c ∧ ∀ e : Bool,
      ∃ a ∈ fiber P (H l) (U l), ∃ b ∈ fiber P (H r) (U r),
        a+b+bit e=(r₀.val:ℤ)+(period p P (n*f):ℤ)*bit c := by
  classical
  let T := digitType (f := f) loc short long top
  obtain ⟨x,u,eqword,goodu⟩ := MicroAddresses.good_decode (NeZero.pos p) hP _ r₀ good
  choose resp zero works using fun j => response W (u j) (goodu j)
  let last := Fin.last (n*f)
  let carry := fun i => resp last (L i) (R i)
  have admissible i : carry i = false ∨ L i ≠ none ∧ R i ≠ none := by
    cases hl : L i with
    | none =>
      cases hr : R i with
      | none => exact False.elim (different i (hl.trans hr.symm))
      | some v => exact Or.inl (by simpa [carry,hl,hr] using (zero last v).1)
    | some v =>
      cases hr : R i with
      | none => exact Or.inl (by simpa [carry,hl,hr] using (zero last v).2)
      | some w => simp
  choose l r he hk hsum order safe touch using fun i => supply i (carry i) (admissible i)
  let out : Option K → Fin (n*f+1) → Bool := fun i => Fin.lastCases (carry i) (fun j => resp j.castSucc (T (l i) j.castSucc) (T (r i) j.castSucc))
  let t : Labels p n f := fun a b => ((x (finProdFinEquiv (a,b))).val : ZMod p)
  have zero' i (side : Bool) z : out i (finProdFinEquiv (loc (if side then .inl d else .inr d),z)).castSucc = false := by
    let j := finProdFinEquiv (loc (if side then .inl d else .inr d),z)
    simp only [out,Fin.lastCases_castSucc]
    change resp j.castSucc (T (l i) j.castSucc) (T (r i) j.castSucc) = false
    have hne := diff (loc := loc) (long := long) (top := top) (fun h => by
      have hfalse := (he i).2.2.1
      rw [h,(he i).2.2.2.1] at hfalse
      contradiction) (safe i) j
    have hz := own_short (loc := loc) (long := long) (top := top) (touch i) side z
    change T (l i) j.castSucc = none ∨ T (r i) j.castSucc = none at hz
    change T (l i) j.castSucc ≠ T (r i) j.castSucc at hne
    rcases hz with hz|hz
    · rw [hz]
      cases hr : T (r i) j.castSucc with
      | none => exact (hne (hz.trans hr.symm)).elim
      | some b => exact (zero _ b).1
    · rw [hz]
      cases hl : T (l i) j.castSucc with
      | none => exact (hne (hl.trans hz.symm)).elim
      | some a => exact (zero _ a).2
  have run i j e : ∃ a ∈ row W (T (l i) j), ∃ b ∈ row W (T (r i) j),
      a+b+bit e=(u j).val+(P:ℤ)*bit (out i j) := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rcases order i with ⟨ha,hb⟩|⟨ha,hb⟩
      · simpa [T,digitType,out,carry,last,ha,hb] using works last (L i) (R i) (different i) e
      · obtain ⟨b,hb',a,ha',hs⟩ := works last (L i) (R i) (different i) e
        refine ⟨a,by simpa [T,digitType,ha] using ha',b,by simpa [T,digitType,hb] using hb',?_⟩
        simpa [out,carry,last,add_comm a b] using hs
    · simp only [out,Fin.lastCases_castSucc]
      apply works
      apply diff _ (safe i)
      intro h
      have hh := (he i).2.2.1
      rw [h,(he i).2.2.2.1] at hh
      contradiction
  obtain ⟨i,answer⟩ := chosen_edge S d loc H P (fun v j => row W (T v j)) select l r he t
    (fun j => (u j).val) out zero' run
  refine ⟨i,l i,r i,hk i,carry i,hsum i,?_⟩
  have hx (j : Fin (n*f)) : (flat t j).val = (x j).val := by
    have h : finProdFinEquiv ((finProdFinEquiv.symm j).1,(finProdFinEquiv.symm j).2) = j := finProdFinEquiv.apply_symm_apply j
    simp only [t,flat,h,ZMod.val_natCast_of_lt (x j).isLt]
  simpa only [hx,out,Fin.lastCases_last,←eqword,MicroAddresses.encode] using answer

end ROCore.Deployment

end
end

/- ### ROCore/EconomicalBuffers.lean -/

section

noncomputable section
namespace ROCore.Deployment
open Finset TagFibers TagWords BufferResponse Buffers PrivateCoordinates Filter Topology

private theorem fiber_price {p n f k P q : ℕ} [NeZero p]
    (H : AddSubgroup (Labels p n f)) (subprice : (q*Nat.card H)^2=p^(f*n))
    (W : System k P) (types : Fin (n*f+1) → Option (Fin k)) (α : ℝ)
    (pr : ∀ i, ((row W i).card:ℝ) ≤ (1+α)*Real.sqrt P) :
    (q:ℝ)*(fiber P H (fun j => row W (types j))).card ≤
      (1+α)^(n*f+1)*Real.sqrt (period p P (n*f)) := by
  classical
  have pf := Nat.cast_le (α := ℝ) |>.2 (fiber_card P H (fun j => row W (types j)))
  push_cast at pf
  have prod : (∏ j, ((row W (types j)).card:ℝ)) ≤ ((1+α)*Real.sqrt P)^(n*f+1) := by
    calc _ ≤ ∏ _j : Fin (n*f+1), (1+α)*Real.sqrt P :=
              prod_le_prod (fun _ _ => by positivity) fun j _ => pr (types j)
         _ = _ := by simp
  have sq : ((q:ℝ)*Nat.card H)^2=(p:ℝ)^(n*f) := by
    exact_mod_cast (by simpa only [Nat.mul_comm n f] using subprice :
      (q*Nat.card H)^2=p^(n*f))
  have square : ((q:ℝ)*Nat.card H*(Real.sqrt P)^(n*f+1))^2 = period p P (n*f) := by
    rw [mul_pow,sq,pow_right_comm,Real.sq_sqrt (by positivity)]
    simp only [period,Nat.cast_mul,Nat.cast_pow,mul_pow,pow_succ]
    ring
  have root := congrArg Real.sqrt square
  rw [Real.sqrt_sq (by positivity)] at root
  calc _ ≤ (q:ℝ) * (Nat.card H * ∏ j, ((row W (types j)).card:ℝ)) :=
            mul_le_mul_of_nonneg_left pf (by positivity)
       _ ≤ q * (Nat.card H * ((1+α)*Real.sqrt P)^(n*f+1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left prod (by positivity)) (by positivity)
       _ = _ := by rw [←root,mul_pow]; ring

/-- Choose a single real integer-buffer system after fixing the tag dimension,
prime and coarse stride. Every allocation of one buffer type per digit pays the
same normalized bound, and all word failures share one small deletion set. -/
theorem economical_buffers {p : ℕ} [NeZero p] (n f k M H₀ : ℕ)
    (hk : 0<k) (hM : 0<M) (cop : p.Coprime M)
    {δ ε : ℝ} (hδ : 0<δ) (hε : 0<ε) :
    ∃ P : ℕ, H₀ < P ∧ (period p P (n*f)).Coprime M ∧ ∃ W : System k P,
      ((MicroAddresses.excluded (n*f) p P (bad W)).card:ℝ) ≤ δ*period p P (n*f) ∧
      ∀ q (H : AddSubgroup (Labels p n f)), (q*Nat.card H)^2=p^(f*n) →
        ∀ types : Fin (n*f+1) → Option (Fin k), (q:ℝ)*(fiber P H (fun j => row W (types j))).card
          ≤ (1+ε)*Real.sqrt (period p P (n*f)) := by
  let A := (n*f+1 : ℕ)
  have apos : 0<(A:ℝ) := by dsimp [A]; positivity
  have kpos : 0<(k:ℝ) := by exact_mod_cast hk
  let η := δ/(2*A*(k:ℝ)^2)
  have heta : 0<η := div_pos hδ (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (2*(A:ℝ)/δ)
  have lim : Tendsto (fun i : ℕ => (1+1/((i:ℝ)+1))^A) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat).pow A
  obtain ⟨i,hi⟩ := (lim.eventually_lt_const (by linarith : 1<1+ε)).exists
  let α := 1/((i:ℝ)+1)
  obtain ⟨P,hP,cP,W,wo,wm,wb⟩ := exists_buffers k M (max H₀ N) hk hM η α heta (by dsimp [α]; positivity)
  have hlarge : N<P := (le_max_right H₀ N).trans_lt hP
  have hsmall : 2*(A:ℝ) ≤ δ*P := by
    have h := (div_lt_iff₀ hδ).mp (hN.trans (by exact_mod_cast hlarge : (N:ℝ)<P))
    linarith
  have hb := bad_size W η heta.le (fun x y hy => (wb x y hy).le)
  have coeff : (k:ℝ)^2*η = δ/(2*A) := by dsimp [η]; field_simp
  rw [coeff] at hb
  have rect : (A:ℝ)*(bad W).card ≤ δ*P := by
    have hh := mul_le_mul_of_nonneg_left hb apos.le
    have c : (A:ℝ)*(δ/(2*A)) = δ/2 := by field_simp
    rw [mul_add,mul_one,←mul_assoc,c] at hh
    linarith
  have powers (a : ℕ) : ((p*P)^a).Coprime M := by
    induction a with
    | zero => simp
    | succ a ih => simpa only [pow_succ,Nat.coprime_mul_iff_left] using And.intro ih (And.intro cop cP)
  refine ⟨P,(le_max_left _ _).trans_lt hP,Nat.coprime_mul_iff_left.mpr ⟨cP,powers _⟩,W,?_,?_⟩
  · have h := Nat.cast_le (α := ℝ) |>.2 (MicroAddresses.excluded_card (n*f) p P (bad W))
    calc _ ≤ (((n*f+1)*(p*P)^(n*f)*(bad W).card:ℕ):ℝ) := h
         _ = ((A:ℝ)*(bad W).card) * ((p:ℝ)*P)^(n*f) := by dsimp [A]; push_cast; ring
         _ ≤ δ*P * ((p:ℝ)*P)^(n*f) := mul_le_mul_of_nonneg_right rect (by positivity)
         _ = _ := by simp only [period,Nat.cast_mul,Nat.cast_pow]; ring
  · intro q H hq types
    have pr (t : Option (Fin k)) : ((row W t).card:ℝ) ≤ (1+α)*Real.sqrt P := by
      cases t with
      | none => exact wm
      | some v => exact wo v
    exact (fiber_price H hq W types α pr).trans
      (mul_le_mul_of_nonneg_right hi.le (Real.sqrt_nonneg _))

end ROCore.Deployment

end
end

/- ### Base.lean -/

section

/- Integer scores, cyclic sums and common fibres.
   Uses GPT Astra / Discovery Lab, A Continuous Variational Principle for Restricted Additive 2-Bases, v1.1.0. -/
noncomputable section
namespace E819
open Filter Finset
open scoped Pointwise Topology

def score (N : ℕ) (A : Finset ℕ) : ℕ := ((A + A) ∩ Icc 1 N).card
def f (N : ℕ) : ℕ := (powersetCard (Nat.sqrt N) (Icc 1 N)).sup (score N)
def Goal819 : Prop := Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop (𝓝 (1/2 : ℝ))

/-- Adding a point creates at most one sum per new partner, including itself. -/
theorem unordered (A : Finset ℕ) : 2 * (A + A).card ≤ A.card * (A.card + 1) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    have incl : insert a A + insert a A ⊆
        (A+A) ∪ ((insert a A).image (fun x => a+x)) := by
      intro s hs
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hs
      rcases mem_insert.mp hx with rfl | h
      · exact mem_union_right _ (mem_image_of_mem _ hy)
      rcases mem_insert.mp hy with hy' | h'
      · exact mem_union_right _ (mem_image.mpr ⟨x,hx,by rw [hy',add_comm]⟩)
      exact mem_union_left _ (Finset.mem_add.mpr ⟨x,h,y,h',rfl⟩)
    have lim := (card_le_card incl).trans ((card_union_le ..).trans
      (Nat.add_le_add_left card_image_le _))
    rw [card_insert_of_notMem ha] at lim ⊢
    nlinarith

theorem upper (N : ℕ) : 2 * f N ≤ N + Nat.sqrt N := by
  have h : f N ≤ (N + Nat.sqrt N)/2 := by
    apply Finset.sup_le
    intro A hA
    have hcard := (mem_powersetCard.mp hA).2
    have h' := (Nat.mul_le_mul_left 2
      (show score N A ≤ (A+A).card from card_le_card inter_subset_left)).trans (unordered A)
    rw [hcard] at h'
    have hs := Nat.sqrt_le N
    nlinarith [Nat.div_add_mod (N + Nat.sqrt N) 2, Nat.mod_lt (N + Nat.sqrt N) (by decide : 0 < 2)]
  omega

theorem pad (N : ℕ) (B : Finset ℕ) (hw : B ⊆ Icc 1 N)
    (hb : B.card ≤ Nat.sqrt N) (hs : B+B ⊆ Icc 1 N) : (B+B).card ≤ f N := by
  have ht : Nat.sqrt N ≤ (Icc 1 N).card := by
    simpa using Nat.sqrt_le_self N
  obtain ⟨A,hBA,hA,hk⟩ := Finset.exists_subsuperset_card_eq hw hb ht
  have ha : A ∈ powersetCard (Nat.sqrt N) (Icc 1 N) := mem_powersetCard.mpr ⟨hA,hk⟩
  refine le_trans ?_ (Finset.le_sup (f := score N) ha)
  apply Finset.card_le_card
  intro s h
  obtain ⟨a,xa,b,xb,e⟩ := Finset.mem_add.mp h
  exact mem_inter.mpr ⟨Finset.mem_add.mpr ⟨a,hBA xa,b,hBA xb,e⟩,hs h⟩

open ROCore.Cyclic

/-- Two main tracks of distinct slopes can meet only at low digit zero.
    This works over a composite modulus. -/
theorem main_ne {p a b d x y : ℤ} (hx : 0 < x ∧ x < p) (hy : 0 < y ∧ y < p)
    (inv : (a-b)*d ≡ 1 [ZMOD p]) : point p a x 0 ≠ point p b y 0 := by
  intro he
  simp only [point,add_zero] at he
  have low := congrArg (fun z : ℤ => z % p) he
  simp [Int.add_mul_emod_self_left,Int.emod_eq_of_lt hx.1.le hx.2,
    Int.emod_eq_of_lt hy.1.le hy.2] at low
  subst y
  have hp : p ≠ 0 := by omega
  have eq : a*x ≡ b*x [ZMOD p] := mul_left_cancel₀ hp (add_left_cancel he)
  have z : (a-b)*x ≡ 0 [ZMOD p] := by
    simpa [sub_mul] using eq.sub (Int.ModEq.refl (b*x))
  have z' : x ≡ 0 [ZMOD p] := calc
    x = 1*x := by ring
    _ ≡ (a-b)*d*x [ZMOD p] := (inv.mul_right x).symm
    _ = (a-b)*x*d := by ring
    _ ≡ 0 [ZMOD p] := by simpa using z.mul_right d
  have h := z'.eq
  rw [Int.emod_eq_of_lt hx.1.le hx.2,Int.zero_emod] at h
  omega

open ROCore ROCore.TagFibers ROCore.TagWords ROCore.BufferResponse ROCore.Buffers
open ROCore.PrivateCoordinates RO0001.Matching ROCore.Deployment

/-- The macro address is a separate coordinate. The zero integer stride
    is used only inside realize_block, never in economical_buffers. -/
theorem cyclic_block {D K V : Type} {p k n f P : ℕ} [NeZero p]
    (S : Slots K D V) (d : D) (loc : D ⊕ D ↪ Fin n)
    (H : V → AddSubgroup (Labels p n f))
    (sel : ∀ a b : Fin f → ZMod p, ∃ i : Option K, ∀ l r, Eligible S d i l r →
      ∀ ψ : Labels p n f, ψ (loc (.inl d)) = a → ψ (loc (.inr d)) = b →
      ∃ x∈H l, ∃ y∈H r, x+y=ψ)
    (W : System k P) (hP : 0<P) (short : D → Set V) (long : V ↪ Fin k)
    (l r : Option K → V) (he : ∀ i, Eligible S d i (l i) (r i))
    (safe : ∀ i b, l i ∈ short b → r i ∉ short b)
    (touch : ∀ i, l i ∈ short d)
    (u : Fin (period p P (n*f))) (good : (u.val:ℤ) ∉
      MicroAddresses.excluded (n*f) p P (bad W)) :
    let U := fun v j => row W (digitType (f := f) loc short long (fun x => some (long x)) v j)
    ∃ i, ∃ a ∈ fiber P (H (l i)) (U (l i)), ∃ b ∈ fiber P (H (r i)) (U (r i)),
      (a : ZMod (period p P (n*f))) + (b : ZMod (period p P (n*f))) = u.val := by
  let top := fun x => some (long x)
  have diff (i) : top (l i) ≠ top (r i) := by
    intro h
    have eq := long.injective (Option.some.inj h)
    have hlo := (he i).2.2.1
    rw [eq,(he i).2.2.2.1] at hlo
    contradiction
  have ans := realize_block S d loc H sel W hP short long top (fun _ => 0) 0 0
    (fun i => top (l i)) (fun i => top (r i)) diff
    (fun i x y => x = l i ∧ y = r i)
    (fun i _ _ => ⟨l i,r i,he i,⟨rfl,rfl⟩,by simp,Or.inl ⟨rfl,rfl⟩,safe i,Or.inl (touch i)⟩)
    u good
  obtain ⟨i,x,y,⟨hx,hy⟩,c,_,h⟩ := ans
  subst x
  subst y
  obtain ⟨a,ha,b,hb,eq⟩ := h false
  refine ⟨i,a,ha,b,hb,?_⟩
  have hc := congrArg (fun z : ℤ => (z : ZMod (period p P (n*f)))) eq
  simpa [RO0001.Recovery.bit] using hc

/-- The same budget, subgroup assignment and common good set work for all
    blocks. Only eligibility and the short-side predicates are inputs. -/
theorem cyclic_family {D K V : Type} [Field K] [Finite K] [Finite D] [Finite V]
    (q : ℕ) [Fact q.Prime] [Algebra (ZMod q) K] (hq : Nat.card K = q^2)
    {m k : ℕ} (hm : 0 < m) (hc : q.Coprime m) (hk : 0 < k)
    (long : V ↪ Fin k) (S : Slots K D V) (short : D → Set V)
    (l r : D → Option K → V)
    (he : ∀ d i, Eligible S d i (l d i) (r d i))
    (safe : ∀ d i b, l d i ∈ short b → r d i ∉ short b)
    (touch : ∀ d i, l d i ∈ short d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, 0 < T ∧ T.Coprime m ∧
      ∃ (F : V → Finset (ZMod T)) (R : Finset (ZMod T)),
        (∀ v, (q:ℝ) * (F v).card ≤ (1+δ) * Real.sqrt T) ∧
        (1-δ) * T ≤ (R.card:ℝ) ∧
        ∀ d, ∀ u ∈ R, ∃ i, ∃ a ∈ F (l d i), ∃ b ∈ F (r d i), a + b = u := by
  classical
  obtain ⟨n,f,loc,H,price,sel⟩ := coordinate_slots q q hq S
  obtain ⟨P,hP,copr,W,budget,bound⟩ := economical_buffers n f k m 0 hk hm hc hδ hδ
  let T := period q P (n*f)
  have hT : 0 < T := by
    have hq0 := (Fact.out : q.Prime).pos
    unfold T period
    positivity
  let : NeZero T := ⟨hT.ne'⟩
  let types := digitType (f := f) loc short long (fun v => some (long v))
  let U := fun v j => row W (types v j)
  let F := fun v => (fiber P (H v) (U v)).image (fun z : ℤ => (z : ZMod T))
  let bads := MicroAddresses.excluded (n*f) q P (bad W)
  let B := bads.image (fun z : ℤ => (z : ZMod T))
  refine ⟨T,hT,copr,F,Bᶜ,?_,?_,?_⟩
  · intro v
    apply le_trans _ (bound q (H v) (price v) (types v))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (by positivity)
  · have cc : Bᶜ.card + B.card = T := by
      rw [card_compl_add_card,ZMod.card]
    have cb : (B.card:ℝ) ≤ δ*T := le_trans (Nat.cast_le.mpr card_image_le) budget
    have cc' : (Bᶜ.card:ℝ) + B.card = T := by exact_mod_cast cc
    linarith
  · intro d u hu
    have ok : (u.val:ℤ) ∉ bads := by
      intro badu
      exact (mem_compl.mp hu) (mem_image.mpr ⟨_,badu,by simp⟩)
    obtain ⟨i,a,ha,b,hb,eq⟩ := cyclic_block S d loc H (sel d) W hP short long
      (l d) (r d) (he d) (safe d) (touch d) ⟨u.val,u.val_lt⟩ ok
    refine ⟨i,_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,?_⟩
    exact eq.trans (ZMod.natCast_zmod_val u)

/-- Positive representatives of a cyclic set. The affine projection
    recovers its modular sumset from sums in the physical window. -/
theorem readout {N L : ℕ} [NeZero L] (h : 2 * L ≤ N)
    (A : Finset (ZMod L)) (cost : A.card ≤ Nat.sqrt N) : (A+A).card ≤ f N := by
  let B := A.image (fun x => x.val + 1)
  have bound (z) (hz : z ∈ B) : 1 ≤ z ∧ z ≤ L := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    have := x.val_lt
    omega
  have hw : B ⊆ Icc 1 N := fun z hz => mem_Icc.mpr (by have := bound z hz; omega)
  have hs : B+B ⊆ Icc 1 N := by
    intro s h'
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp h'
    have := bound x hx
    have := bound y hy
    exact mem_Icc.mpr (by omega)
  have inc : A+A ⊆ (B+B).image (fun s : ℕ => (s : ZMod L) - 2) := by
    intro s hs'
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hs'
    refine mem_image.mpr ⟨_,Finset.mem_add.mpr ⟨_,mem_image_of_mem _ hx,
      _,mem_image_of_mem _ hy,rfl⟩,?_⟩
    simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    ring
  exact (card_le_card inc).trans (card_image_le.trans (pad N B hw (card_image_le.trans cost) hs))

def Seed (δ : ℝ) : Prop :=
  ∃ L M : ℕ, 0 < L ∧ 0 < M ∧ 1 ≤ δ * Real.sqrt (2*L) ∧
    ∃ (X Y : Finset (ZMod L)) (χ : ZMod L → Fin M),
      (X.card:ℝ) ≤ (1+δ)^3 * Real.sqrt (2*L) ∧ (1-δ)^2 * L ≤ (Y.card:ℝ) ∧
      ∀ y ∈ Y, ∃ x ∈ X, ∃ x' ∈ X, x + x' = y ∧ χ x ≠ χ x'

def FullTracks : Prop := ∀ (M h : ℕ), 1 < h →
  let p := 1+M.factorial*h
  ∃ U : Fin M → Finset (ZMod (p^2)), (∀ i, (U i).card ≤ p+M.factorial) ∧
    (∀ i j, i ≠ j → ∀ z, z ∈ U i + U j)

end E819

end
end

/- ### Phase.lean -/

section

/-! Deterministic replication of the public phase law of
GPT Astra / Discovery Lab, A Continuous Variational Principle for Restricted Additive 2-Bases, v1.1.0 (ROCore.UniversalLaw).
The scale B controls the number of copies before rounding.
The two ends of each ordered pair carry their own copy indices. -/

noncomputable section
namespace E819
open Finset ROCore.PhaseTable

private theorem replication_parameters (M : ℕ) (hM : 0 < M) {δ : ℝ}
    (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∃ (q : ℕ) (B : ℝ), M < q ∧ q.Prime ∧ 0 ≤ B ∧
      B + M ≤ (1+δ) * q * Real.sqrt (2*M) ∧
      ((q:ℝ)^2+1) * (2*M) ≤ B^2 * (1-δ/4) := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (4*M/δ)
  obtain ⟨q,hq,prime⟩ := Nat.exists_infinite_primes (max Q (M+1))
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hm' : M < q := by omega
  have hq' : (1:ℝ) ≤ q := hm.trans (by exact_mod_cast hm'.le)
  have ht : 4 * M ≤ δ * (q:ℝ) := by
    rw [mul_comm δ]
    exact (div_le_iff₀ hd).mp (hQ.le.trans (by exact_mod_cast (le_max_left ..).trans hq))
  have hroot : 1 ≤ Real.sqrt (2*M) := Real.one_le_sqrt.mpr (by linarith)
  refine ⟨q,(1+δ/2)*q*Real.sqrt (2*M),hm',prime,by positivity,?_,?_⟩
  · have := mul_le_mul_of_nonneg_left hroot (show 0 ≤ δ * q by positivity)
    linarith
  have hslack : 1 ≤ δ/4 * (q:ℝ)^2 := by
    have := mul_le_mul_of_nonneg_left hq' (show 0 ≤ δ * q by positivity)
    linarith
  have hcoef : 1 + δ/4 ≤ (1+δ/2)^2 * (1-δ/4) := by
    have h : 0 ≤ δ * (8 - δ^2) :=
      mul_nonneg hd.le (by nlinarith only [hd,hd'])
    linarith only [h]
  calc
    _ ≤ ((1+δ/4)*(q:ℝ)^2) * (2*M) :=
      mul_le_mul_of_nonneg_right (by linarith only [hslack]) (by positivity)
    _ ≤ ((1+δ/2)^2*(1-δ/4)*(q:ℝ)^2) * (2*M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity))
        (by positivity)
    _ = _ := by
      rw [mul_pow (_ * _) (Real.sqrt _),Real.sq_sqrt (by positivity)]
      ring

/-- There are no copies with a zero weight, and rounding up each weight costs
at most one additional copy per public color. -/
private theorem replicate_count {M : ℕ} [NeZero M] (law : CyclicLaw M)
    (B : ℝ) (hB : 0 ≤ B) (n : ZMod M → ℕ)
    (hn : ∀ a, n a = ⌈B * (law.weight a : ℝ)⌉₊) :
    (Fintype.card (Σ a, Fin (n a)) : ℝ) ≤ B + M := by
  have hnorm : ∑ x, (law.weight x : ℝ) = 1 := by
    rw [← Rat.cast_sum,law.normalized,Rat.cast_one]
  simp only [Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
  calc
    _ ≤ ∑ a, (B * (law.weight a : ℝ) + 1) := by
      apply sum_le_sum
      intro a _
      rw [hn]
      exact (Nat.ceil_lt_add_one (mul_nonneg hB (by exact_mod_cast law.nonnegative a))).le
    _ = B + M := by
      rw [sum_add_distrib,← mul_sum,hnorm]
      simp [ZMod.card]

private theorem replicate_supply {M q : ℕ} [NeZero M] (law : CyclicLaw M)
    {δ B : ℝ} (hB : 0 ≤ B) (n : ZMod M → ℕ)
    (hn : ∀ a, B * (law.weight a : ℝ) ≤ n a)
    (hs : ((q:ℝ)^2+1) * (2*M) ≤ B^2 * (1-δ/4))
    (t : ZMod M) (ht : (1-δ/4)/2 ≤ (law.oriented t : ℝ))
    (R : Finset (ZMod M))
    (hR : ∀ a, a ∈ R ↔ law.edge a (t-a) ∧ law.select t a ∧ ¬law.select t (t-a)) :
    q^2+1 ≤ ∑ a ∈ R, n a * n (t-a) := by
  classical
  have hor : law.oriented t = M * ∑ a ∈ R, law.weight a * law.weight (t-a) := by
    have heq : R = univ.filter (fun a =>
        law.edge a (t-a) ∧ law.select t a ∧ ¬law.select t (t-a)) := by
      ext a
      simp only [hR,mem_filter,mem_univ,true_and]
    rw [heq,sum_filter]
    rfl
  rw [hor,Rat.cast_mul,Rat.cast_natCast,Rat.cast_sum] at ht
  let W := ∑ a ∈ R, (law.weight a : ℝ) * (law.weight (t-a) : ℝ)
  have hW : 1 - δ/4 ≤ W * (2*M) := by
    simp only [Rat.cast_mul] at ht
    dsimp only [W]
    linarith only [ht]
  have hm : 0 < M := NeZero.pos M
  have hl : (q:ℝ)^2+1 ≤ B^2 * W := by
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)*M by positivity)
    rw [mul_assoc (B^2)]
    exact hs.trans (mul_le_mul_of_nonneg_left hW (sq_nonneg B))
  have hr : B^2 * W ≤ ∑ a ∈ R, (n a : ℝ) * n (t-a) := by
    dsimp only [W]
    rw [mul_sum]
    apply sum_le_sum
    intro a _
    calc
      _ = (B * (law.weight a : ℝ)) * (B * (law.weight (t-a) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul (hn a) (hn (t-a))
        (mul_nonneg hB (by exact_mod_cast law.nonnegative (t-a))) (Nat.cast_nonneg _)
  exact_mod_cast hl.trans hr

/-- Encode an ordered copy pair by its public left color and both local indices. -/
private theorem choose_copies {M k : ℕ} (n : ZMod M → ℕ)
    (t : ZMod M) (R : Finset (ZMod M))
    (hk : k ≤ ∑ a ∈ R, n a * n (t-a)) :
    ∃ l r : Fin k → (Σ a, Fin (n a)), Function.Injective (fun i => (l i,r i)) ∧
      ∀ i, (l i).1 ∈ R ∧ (r i).1 = t - (l i).1 := by
  classical
  let P := Σ a : R, Fin (n a) × Fin (n (t-a))
  have hP : Fintype.card (Fin k) ≤ Fintype.card P := by
    simp only [P,Fintype.card_fin,Fintype.card_sigma,Fintype.card_prod]
    rw [sum_coe_sort R (fun a => n a * n (t-a))]
    exact hk
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hP
  let L : P → (Σ a, Fin (n a)) := fun u => ⟨u.1,u.2.1⟩
  let U : P → (Σ a, Fin (n a)) := fun u => ⟨t-u.1,u.2.2⟩
  have h : Function.Injective (fun u => (L u,U u)) := by
    rintro ⟨⟨a,ha⟩,i,j⟩ ⟨⟨b,hb⟩,i',j'⟩ he
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    have h₃ : a = b := congrArg Sigma.fst h₁
    subst b
    have h₄ : i = i' := eq_of_heq (Sigma.mk.inj h₁).2
    have h₅ : j = j' := eq_of_heq (Sigma.mk.inj h₂).2
    subst i'
    subst j'
    rfl
  exact ⟨L ∘ e,U ∘ e,h.comp e.injective,fun i => ⟨(e i).1.property,rfl⟩⟩

/-- The same coloring and the same family of independent sets serve all phases.
The ordered pairs are fixed for a phase before choosing the second coordinate. -/
theorem split_phase {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    ∃ M q C : ℕ, 0 < M ∧ M < q ∧ q.Prime ∧ (C:ℝ) ≤ (1+δ) * q * Real.sqrt (2*M) ∧
      ∃ (ρ : Fin C → ZMod M) (I : ZMod M → Set (ZMod M))
        (l r : ZMod M → Fin (q^2+1) → Fin C),
        (∀ t, Function.Injective (fun i => (l t i,r t i))) ∧
        ∀ t i, ρ (l t i) + ρ (r t i) = t ∧ ρ (l t i) ∈ I t ∧
          ∀ b, ρ (l t i) ∈ I b → ρ (r t i) ∉ I b := by
  classical
  obtain ⟨M,inst,law,hphase⟩ := universal_oriented_phase (δ/4) (by positivity)
  have hm : 0 < M := NeZero.pos M
  obtain ⟨q,B,hq,hprime,hB,cost,supply⟩ := replication_parameters M hm hd hd'
  let n := fun a => ⌈B * (law.weight a : ℝ)⌉₊
  let V := Σ a, Fin (n a)
  let e := Fintype.equivFin V
  let R := fun t => univ.filter (fun a =>
    law.edge a (t-a) ∧ law.select t a ∧ ¬law.select t (t-a))
  have hR (t a) : a ∈ R t ↔ law.edge a (t-a) ∧ law.select t a ∧ ¬law.select t (t-a) :=
    by simp only [R,mem_filter,mem_univ,true_and]
  have hk (t) := replicate_supply law hB n (fun _ => Nat.le_ceil _) supply t (hphase t)
    (R t) (hR t)
  choose L U hinj hpair using fun t => choose_copies n t (R t) (hk t)
  refine ⟨M,q,Fintype.card V,hm,hq,hprime,
    (replicate_count law B hB n (fun _ => rfl)).trans cost,
    fun i => (e.symm i).1,fun t => {a | law.select t a},
    fun t i => e (L t i),fun t i => e (U t i),?_,?_⟩
  · intro t i j h
    exact hinj t (Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h)))
  intro t i
  obtain ⟨hL,hU⟩ := hpair t i
  obtain ⟨he,hsel,_⟩ := (hR t _).mp hL
  simp only [Equiv.symm_apply_apply,Set.mem_ofPred_eq,hU]
  exact ⟨by abel,hsel,fun b hx hy => law.independent b _ _ hx hy he⟩

end E819

end
end

/- ### Tracks.lean -/

section

/- Long tracks for the two uses of the cyclic construction in Sections 3 and 5.
   The full tracks are the original color sets of A Continuous Variational Principle for Restricted Additive 2-Bases, v1.1.0
   (GPT Astra / Discovery Lab, lean/ROCore/DigitFamily.lean, Apache 2.0).
   We restrict their main segments for the first use only. -/
noncomputable section
namespace E819
open Finset RO0001.DigitFamily ROCore.Cyclic
open scoped Pointwise

private theorem full_card (k h i : ℕ) :
    (color k h i).card ≤ p k h + k.factorial := by
  apply card_image_le.trans
  simpa using long_card_le (p := (p k h : ℤ)) (D := (k.factorial : ℤ)) (a := -(i : ℤ)*h)

private theorem full_pair {k h i j : ℕ} (hh : 1 < h) (hi : i ≤ k)
    (hj : j ≤ k) (hne : i ≠ j) (z : ZMod (modulus k h)) :
    z ∈ color k h i + color k h j := by
  rcases lt_or_gt_of_ne hne with lt | gt
  · rw [add_comm]
    exact Finset.mem_add.mpr (pair_cover k h j i hh lt hj z)
  · exact Finset.mem_add.mpr (pair_cover k h i j hh gt hi z)

/-- The last amplification uses the complete tracks, with no disjointness requirement. -/
theorem full_tracks (M h : ℕ) (hh : 1 < h) :
    let p := 1 + M.factorial*h
    ∃ U : Fin M → Finset (ZMod (p^2)), (∀ i, (U i).card ≤ p + M.factorial) ∧
      ∀ i j, i ≠ j → ∀ z, z ∈ U i + U j := by
  dsimp only
  rw [pow_two]
  refine ⟨fun i => color M h i, fun i => full_card M h i, ?_⟩
  intro i j ne
  exact full_pair hh i.isLt.le j.isLt.le (fun e => ne (Fin.ext e))

private def track (k h i : ℕ) : Finset (ZMod (modulus k h)) :=
  (Ico 1 (p k h : ℤ)).image
    (fun x => (point (p k h) (-(i : ℤ)*h) x 0 : ZMod (modulus k h)))

private theorem track_card (k h i : ℕ) : (track k h i).card ≤ p k h := by
  apply card_image_le.trans
  rw [Int.card_Ico]
  omega

private theorem discard_card (k h i : ℕ) :
    (color k h i \ track k h i).card ≤ k.factorial + 1 := by
  let P := (p k h : ℤ)
  let a := -(i : ℤ)*h
  let extra := (Ico (P - k.factorial) P).image
    (fun x => (point P a x (-1) : ZMod (modulus k h)))
  have incl : color k h i \ track k h i ⊆ insert 0 extra := by
    intro z hz
    obtain ⟨hz,hout⟩ := mem_sdiff.mp hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp hu with low | high
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp low
      obtain ⟨hx₀,hx₁⟩ := mem_Ico.mp hx
      by_cases zero : x = 0
      · simp [zero, point]
      · exact (hout (mem_image.mpr ⟨x,mem_Ico.mpr ⟨by omega,hx₁⟩,rfl⟩)).elim
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp high
      exact mem_insert_of_mem (mem_image.mpr ⟨x,hx,rfl⟩)
  refine (card_le_card incl).trans ((card_insert_le ..).trans (Nat.add_le_add_right ?_ 1))
  apply card_image_le.trans
  simp [Int.card_Ico]

/-- For ordered slopes the difference has an explicit inverse, even when p is composite. -/
private theorem track_ordered {k h i j : ℕ} (hh : 1 < h) (hji : j < i) (hik : i ≤ k) :
    Disjoint (track k h i) (track k h j) := by
  let P := (p k h : ℤ)
  have hP : 0 < P := by unfold P p; positivity
  have hD : (k.factorial : ℤ) ≤ P := by
    unfold P p
    exact_mod_cast (show k.factorial ≤ 1 + k.factorial*h by
      have := Nat.le_mul_of_pos_right k.factorial (show 0 < h by omega)
      omega)
  obtain ⟨d,hd⟩ := Nat.dvd_factorial (show 0 < i-j by omega) (show i-j ≤ k by omega)
  have fac : ((i:ℤ)-j)*d = k.factorial := by
    rw [← Nat.cast_sub hji.le]
    exact_mod_cast hd.symm
  have inv : (-(i:ℤ)*h - -(j:ℤ)*h)*d ≡ 1 [ZMOD P] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨1,?_⟩
    unfold P p
    push_cast
    linear_combination (h:ℤ)*fac
  have bounds (a x : ℤ) (hx : x ∈ Ico 1 P) :
      0 ≤ point P a x 0 ∧ point P a x 0 < P*P := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hx
    apply long_in_aperture hP hD
    exact mem_union_left _ (mem_image.mpr ⟨x,mem_Ico.mpr ⟨by omega,hi⟩,rfl⟩)
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,e⟩ := mem_image.mp hz'
  have eq := (ZMod.intCast_eq_intCast_iff' ..).mp e.symm
  have bx := bounds (-(i:ℤ)*h) x hx
  have by' := bounds (-(j:ℤ)*h) y hy
  rw [show (modulus k h : ℤ) = P*P by simp [modulus,P],
    Int.emod_eq_of_lt bx.1 bx.2, Int.emod_eq_of_lt by'.1 by'.2] at eq
  obtain ⟨hx₀,hx₁⟩ := mem_Ico.mp hx
  obtain ⟨hy₀,hy₁⟩ := mem_Ico.mp hy
  exact main_ne (x := x) (y := y) ⟨by omega,hx₁⟩ ⟨by omega,hy₁⟩ inv eq

private theorem track_loss {k h i j : ℕ} (hh : 1 < h) (hi : i ≤ k)
    (hj : j ≤ k) (hne : i ≠ j) :
    (track k h i + track k h j)ᶜ.card ≤ 4 * (k.factorial + 1) * p k h := by
  let A := color k h i
  let B := color k h j
  let U := track k h i
  let V := track k h j
  have incl : (U+V)ᶜ ⊆ ((A \ U) + B) ∪ (A + (B \ V)) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp (full_pair hh hi hj hne z)
    by_cases hu : x ∈ U
    · have hv : y ∉ V := fun h => mem_compl.mp hz (Finset.mem_add.mpr ⟨x,hu,y,h,rfl⟩)
      exact mem_union_right _ (Finset.mem_add.mpr ⟨x,hx,y,mem_sdiff.mpr ⟨hy,hv⟩,rfl⟩)
    · exact mem_union_left _ (Finset.mem_add.mpr ⟨x,mem_sdiff.mpr ⟨hx,hu⟩,y,hy,rfl⟩)
  have full (t : ℕ) : (color k h t).card ≤ 2 * p k h := by
    apply (full_card k h t).trans
    unfold p
    have := Nat.le_mul_of_pos_right k.factorial (show 0 < h by omega)
    omega
  refine (card_le_card incl).trans ((card_union_le ..).trans ?_)
  apply (Nat.add_le_add (Finset.card_add_le.trans (Nat.mul_le_mul (discard_card k h i) (full j)))
    (Finset.card_add_le.trans (Nat.mul_le_mul (full i) (discard_card k h j)))).trans
  exact le_of_eq (by ring)

private theorem common_tracks {k h q C : ℕ} (hh : 1 < h) (hC : C ≤ k)
    (δ : ℝ) (budget : (((q^2+1)*(4*(k.factorial+1)) : ℕ) : ℝ) ≤ δ * p k h)
    (l r : Fin (q^2+1) → Fin C) (ne : ∀ i, l i ≠ r i) :
    ∃ Z : Finset (ZMod (modulus k h)), (1-δ)*↑(modulus k h) ≤ (Z.card:ℝ) ∧
      ∀ z ∈ Z, ∀ i, z ∈ track k h (l i) + track k h (r i) := by
  let B := fun i => (track k h (l i) + track k h (r i))ᶜ
  let bad := univ.biUnion B
  refine ⟨badᶜ, ?_, ?_⟩
  · have loss : bad.card ≤ (q^2+1)*(4*(k.factorial+1))*p k h := by
      have h := card_biUnion_le_card_mul univ B (4*(k.factorial+1)*p k h)
        (fun i _ => track_loss hh ((l i).isLt.le.trans hC) ((r i).isLt.le.trans hC)
          (fun e => ne i (Fin.ext e)))
      simpa only [card_univ,Fintype.card_fin,mul_assoc,bad] using h
    have estimate : (bad.card:ℝ) ≤ δ * ↑(modulus k h) := by
      apply (Nat.cast_le.mpr loss).trans
      rw [Nat.cast_mul,modulus,Nat.cast_mul (p k h),← mul_assoc δ]
      exact mul_le_mul_of_nonneg_right budget (by positivity)
    have count : badᶜ.card + bad.card = modulus k h := by
      rw [card_compl_add_card,ZMod.card]
    have count' : (badᶜ.card:ℝ) + bad.card = modulus k h := by exact_mod_cast count
    linarith
  · intro z hz i
    by_contra hbad
    exact mem_compl.mp hz (mem_biUnion.mpr ⟨i,mem_univ _,mem_compl.mpr hbad⟩)

/-- A single system of pairwise disjoint main tracks works for all phases.
    For each list of ordered pairs, every retained address serves the whole list. -/
theorem main_tracks (δ : ℝ) (hδ : 0 < δ) (_hδ' : δ ≤ 1/2) (C M q : ℕ)
    (hM : 0 < M) (hq : 0 < q) :
    ∃ p : ℕ, 0 < p ∧ M.Coprime p ∧ q.Coprime p ∧ 1 ≤ δ * p ∧
      ∃ U : Fin C → Finset (ZMod (p^2)), (∀ i, (U i).card ≤ p) ∧
        (∀ i j, i ≠ j → Disjoint (U i) (U j)) ∧
        ∀ l r : Fin (q^2+1) → Fin C, (∀ i, l i ≠ r i) →
          ∃ Z : Finset (ZMod (p^2)), (1-δ)*(↑(p^2 : ℕ) : ℝ) ≤ (Z.card:ℝ) ∧
            ∀ z ∈ Z, ∀ i, z ∈ U (l i) + U (r i) := by
  let k := C + M + q
  let A := (q^2+1)*(4*(k.factorial+1))
  obtain ⟨n,hn⟩ := exists_nat_gt ((A:ℝ)/δ)
  let h := n+2
  have hh : 1 < h := by unfold h; omega
  have hlarge : n < p k h := by
    have := Nat.le_mul_of_pos_left h k.factorial_pos
    unfold p
    omega
  have budget : (A:ℝ) ≤ δ * p k h := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp (hn.trans (by exact_mod_cast hlarge : (n:ℝ) < p k h))).le
  have cop (t : ℕ) (ht : 0 < t) (htk : t ≤ k) : t.Coprime (p k h) := by
    obtain ⟨d,hd⟩ := Nat.dvd_factorial ht htk
    unfold p
    rw [hd,mul_assoc,Nat.coprime_add_mul_left_right]
    simp
  have hC : C ≤ k := by unfold k; omega
  refine ⟨p k h, by omega, cop M hM (by unfold k; omega), cop q hq (by unfold k; omega),
    le_trans (by exact_mod_cast (show 1 ≤ A from (show 0 < A by unfold A; positivity))) budget, ?_⟩
  rw [pow_two (p k h)]
  refine ⟨fun i => track k h i, fun i => track_card k h i, ?_,
    common_tracks (q := q) hh hC δ budget⟩
  intro i j ne
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Fin.ext e)) with lt | gt
  · exact (track_ordered hh lt (j.isLt.le.trans hC)).symm
  · exact track_ordered hh gt (i.isLt.le.trans hC)

end E819

end
end

/- ### Slots819.lean -/

section

/- From actual sums to eligible private slots. The private coordinates themselves
   are supplied by GPT Astra / Discovery Lab, A Continuous Variational Principle for Restricted Additive 2-Bases, v1.1.0. -/
noncomputable section
namespace E819
open Finset RO0001.Matching
open scoped Pointwise

/-- In a matching, look up either endpoint of a used slot. Unused vertices
    get individual groups. Equality of positions is not used to choose a slot. -/
theorem slot_table {D V K G : Type} [AddCommMonoid G] (z : V → G) (a : D → G)
    (ha : Function.Injective a) (l r : D → Option K → V)
    (hs : ∀ d i, z (l d i) + z (r d i) = a d)
    (hl : ∀ d, Function.Injective (l d)) (hr : ∀ d, Function.Injective (r d))
    (sep : ∀ d i j, l d i ≠ r d j) :
    ∃ S : Slots K D V, ∀ d i, Eligible S d i (l d i) (r d i) := by
  classical
  let used := fun d v i => l d i = v ∨ r d i = v
  let g := fun d v => if h : ∃ i, used d v i then
      (Sum.inl h.choose : Option K ⊕ V) else Sum.inr v
  have unique (d v i j) (hi : used d v i) (hj : used d v j) : i = j := by
    rcases hi with h | h <;> rcases hj with e | e
    · exact hl d (h.trans e.symm)
    · exact (sep d i j (h.trans e.symm)).elim
    · exact (sep d j i (e.trans h.symm)).elim
    · exact hr d (h.trans e.symm)
  have lookup (d v i) (h : used d v i) : g d v = .inl i := by
    have hp : ∃ j, used d v j := ⟨i,h⟩
    exact (dif_pos hp).trans (congrArg Sum.inl (unique d v _ _ hp.choose_spec h))
  let high := fun d v => decide (∃ i, r d i = v)
  refine ⟨⟨g,high⟩, fun d i => ⟨lookup d _ i (.inl rfl),lookup d _ i (.inr rfl),?_,?_,?_⟩⟩
  · have no : ¬ ∃ j, r d j = l d i := fun ⟨j,h⟩ => sep d i j h.symm
    exact decide_eq_false no
  · exact decide_eq_true (show ∃ j, r d j = r d i from ⟨i,rfl⟩)
  · intro e he eq
    change g e (l d i) = g e (r d i) at eq
    have ne := sep d i i
    unfold g at eq
    split at eq <;> split at eq
    · rename_i hu hv
      have x := hu.choose_spec
      have y : used e (r d i) hu.choose := (Sum.inl.inj eq).symm ▸ hv.choose_spec
      apply he
      apply ha
      rw [← hs e hu.choose,← hs d i]
      rcases x with hx|hx <;> rcases y with hy|hy
      · exact (ne (hx.symm.trans hy)).elim
      · rw [hx,hy]
      · rw [hx,hy,add_comm]
      · exact (ne (hx.symm.trans hy)).elim
    · contradiction
    · contradiction
    · exact ne (Sum.inr.inj eq)

/-- The same finite field and the same fiber for a vertex serve all addresses.
    The two injectivity requirements are derived by cancellation of sums. -/
theorem matched_fibers {H q : ℕ} (hH : 0 < H) (hq : q.Prime) (hc : q.Coprime H)
    {δ : ℝ} (hd : 0 < δ) (V D : Finset (ZMod H))
    (l r : ↥D → Fin (q^2+1) → ↥V) (short : ↥D → Set ↥V)
    (hs : ∀ d i, (l d i).val + (r d i).val = d.val)
    (hinj : ∀ d, Function.Injective (fun i => (l d i, r d i)))
    (safe : ∀ d i b, l d i ∈ short b → r d i ∉ short b)
    (touch : ∀ d i, l d i ∈ short d) :
    ∃ T : ℕ, 0 < T ∧ T.Coprime H ∧
      ∃ (F : ↥V → Finset (ZMod T)) (R : Finset (ZMod T)),
        (∀ v, (q:ℝ) * (F v).card ≤ (1+δ) * Real.sqrt T) ∧
        (1-δ) * T ≤ (R.card:ℝ) ∧
        ∀ d, ∀ u ∈ R, ∃ i, ∃ a ∈ F (l d i), ∃ b ∈ F (r d i), a + b = u := by
  classical
  let : Fact q.Prime := ⟨hq⟩
  let K := GaloisField q 2
  have hK : Nat.card K = q^2 := GaloisField.card q 2 (by decide)
  let : Finite K := (Nat.card_pos_iff.mp (by rw [hK]; exact pow_pos hq.pos _)).2
  let := Fintype.ofFinite K
  let σ : Option K ≃ Fin (q^2+1) := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin,Fintype.card_option,← Nat.card_eq_fintype_card,hK])
  have hl (d) : Function.Injective (l d) := by
    intro i j h
    have e := (hs d i).trans (hs d j).symm
    rw [h] at e
    exact hinj d (Prod.ext h (Subtype.ext (add_left_cancel e)))
  have hr (d) : Function.Injective (r d) := by
    intro i j h
    have e := (hs d i).trans (hs d j).symm
    rw [h] at e
    exact hinj d (Prod.ext (Subtype.ext (add_right_cancel e)) h)
  have sep (d i j) : l d i ≠ r d j := by
    intro h
    exact safe d j d (touch d j) (h ▸ touch d i)
  obtain ⟨S,he⟩ := slot_table (fun v : ↥V => v.val) (fun d : ↥D => d.val)
    Subtype.val_injective (fun d i => l d (σ i)) (fun d i => r d (σ i))
    (fun d i => hs d (σ i)) (fun d => (hl d).comp σ.injective)
    (fun d => (hr d).comp σ.injective) (fun d i j => sep d (σ i) (σ j))
  let long := (Fintype.equivFin ↥V).toEmbedding.trans Fin.castSuccEmb
  obtain ⟨T,hT,hcT,F,R,hF,hR,hit⟩ := cyclic_family q hK hH hc (Nat.succ_pos _) long S short
    (fun d i => l d (σ i)) (fun d i => r d (σ i)) he
    (fun d i => safe d (σ i)) (fun d i => touch d (σ i)) hd
  refine ⟨T,hT,hcT,F,R,hF,hR,fun d u hu => ?_⟩
  obtain ⟨i,hi⟩ := hit d u hu
  exact ⟨σ i,hi⟩

end E819

end
end

/- ### Combine819.lean -/

section

/-! Combine the matched coarse set with one common family of fibers. -/
noncomputable section
namespace E819
open Finset
open scoped Pointwise

/-- Each selected pair of coarse and fine requests has a witness in the
same cyclic set. Its color is read from the coarse coordinate alone. -/
theorem combine_seed {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2)
    {H M q : ℕ} (hH : 0 < H) (hM : 0 < M) (hq : q.Prime) (hc : q.Coprime H)
    (hsz : 1 ≤ δ * Real.sqrt (2*H)) (V D : Finset (ZMod H))
    (cost : (V.card : ℝ) ≤ (1+δ) * q * Real.sqrt (2*H))
    (mass : (1-δ) * H ≤ (D.card:ℝ)) (χ : ZMod H → Fin M) (I : ↥D → Set (Fin M))
    (l r : ↥D → Fin (q^2+1) → ↥V)
    (hs : ∀ d i, (l d i).val + (r d i).val = d.val)
    (hinj : ∀ d, Function.Injective (fun i => (l d i, r d i)))
    (safe : ∀ d i b, χ (l d i).val ∈ I b → χ (r d i).val ∉ I b)
    (touch : ∀ d i, χ (l d i).val ∈ I d) : Seed δ := by
  classical
  let short := fun d => {v : ↥V | χ v.val ∈ I d}
  obtain ⟨T,hT,ht,F,R,hF,hR,hit⟩ :=
    matched_fibers hH hq hc hd V D l r short hs hinj safe touch
  let e := ZMod.chineseRemainder ht.symm
  let W := fun v : ↥V => (F v).image (fun a => e.symm (v.val,a))
  let X := univ.biUnion W
  let Y := (D ×ˢ R).image e.symm
  let color := fun x => χ (e x).1
  refine ⟨H*T,M,Nat.mul_pos hH hT,hM,?_,X,Y,color,?_,?_,?_⟩
  · have le : (H:ℝ) ≤ ↑(H*T) := by exact_mod_cast Nat.le_mul_of_pos_right H hT
    exact hsz.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left le (by norm_num))) hd.le)
  · have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
    have sum : (X.card:ℝ) ≤ ∑ v : ↥V, ((F v).card:ℝ) := by
      have s : X.card ≤ ∑ v : ↥V, (F v).card :=
        card_biUnion_le.trans (sum_le_sum fun v _ => card_image_le)
      exact_mod_cast s
    apply le_of_mul_le_mul_left _ hq'
    calc
      _ ≤ q * (∑ v : ↥V, ((F v).card:ℝ)) := mul_le_mul_of_nonneg_left sum hq'.le
      _ = ∑ v : ↥V, (q:ℝ) * (F v).card := mul_sum ..
      _ ≤ ∑ _v : ↥V, (1+δ) * Real.sqrt T := sum_le_sum (fun v _ => hF v)
      _ = (V.card:ℝ) * ((1+δ) * Real.sqrt T) := by simp
      _ ≤ ((1+δ) * q * Real.sqrt (2*H)) * ((1+δ) * Real.sqrt T) :=
        mul_le_mul_of_nonneg_right cost (by positivity)
      _ = q * ((1+δ)^2 * Real.sqrt (2*↑(H*T))) := by
        rw [Nat.cast_mul,← mul_assoc (2:ℝ),Real.sqrt_mul (by positivity : 0 ≤ 2*(H:ℝ))]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith : 1 ≤ 1+δ) (by decide : 2 ≤ 3)) (by positivity)) hq'.le
  · have hY : Y.card = D.card * R.card := by
      unfold Y
      rw [card_image_of_injective _ e.symm.injective,card_product]
    have hδ : 0 ≤ 1-δ := by linarith
    rw [hY,Nat.cast_mul,Nat.cast_mul]
    calc
      _ = ((1-δ) * (H:ℝ)) * ((1-δ) * T) := by ring
      _ ≤ _ := mul_le_mul mass hR (by positivity) (by positivity)
  · intro y hy
    obtain ⟨⟨d,u⟩,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hd',hu'⟩ := mem_product.mp hx
    let t : ↥D := ⟨d,hd'⟩
    obtain ⟨i,a,ha,b,hb,hab⟩ := hit t u hu'
    have mem (v : ↥V) (z) (hz : z ∈ F v) : e.symm (v.val,z) ∈ X :=
      mem_biUnion.mpr ⟨v,mem_univ _,mem_image_of_mem _ hz⟩
    refine ⟨_,mem (l t i) a ha,_,mem (r t i) b hb,?_,?_⟩
    · rw [← map_add]
      exact congrArg e.symm (Prod.ext (hs t i) hab)
    · change χ (e (e.symm ((l t i).val,a))).1 ≠ χ (e (e.symm ((r t i).val,b))).1
      rw [e.apply_symm_apply,e.apply_symm_apply]
      intro eq
      exact safe t i t (touch t i) (eq ▸ touch t i)

end E819

end
end

/- ### Seed819.lean -/

section

/- A single address per block. Each physical vertex belongs to at most one
   main track, so injection of ordered copy pairs survives the choice of sums. -/
noncomputable section
namespace E819
open Finset
open scoped Pointwise

/-- Count distinct addresses by the two coordinates of the CRT isomorphism. -/
private theorem address_count {M P : ℕ} [NeZero M] (e : ZMod (M*P) ≃+* ZMod M × ZMod P)
    (Z : ZMod M → Finset (ZMod P)) {δ : ℝ}
    (price : ∀ t, (1-δ)*(P:ℝ) ≤ (Z t).card) :
    let D := univ.biUnion (fun t => (Z t).image (fun z => e.symm (t,z)))
    (1-δ)*↑(M*P : ℕ) ≤ (D.card:ℝ) := by
  classical
  let row := fun t => (Z t).image (fun z => e.symm (t,z))
  have sep : (↑(univ : Finset (ZMod M)) : Set (ZMod M)).PairwiseDisjoint row := by
    intro t _ s _ ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,hv⟩ := mem_image.mp hy
    exact ne (congrArg Prod.fst (e.symm.injective hv.symm))
  have size (t) : (row t).card = (Z t).card :=
    card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (e.symm.injective h))
  change _ ≤ ((univ.biUnion row).card:ℝ)
  rw [card_biUnion sep,Nat.cast_sum]
  calc
    _ = ∑ _t : ZMod M, (1-δ)*(P:ℝ) := by
      rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,Nat.cast_mul]
      ring
    _ ≤ _ := sum_le_sum (fun t _ => by rw [size]; exact price t)

/-- Fix the entire seed before the final scale N. -/
theorem seed (δ : ℝ) (hd : 0 < δ) (hu : δ ≤ 1/2) : Seed δ := by
  classical
  obtain ⟨M,q,C,hM,hmq,hq,cost,ρ,I,l,r,inj,pair⟩ := split_phase hd hu
  obtain ⟨p,hp,hmp,hqp,large,U,small,disj,cover⟩ := main_tracks δ hd hu C M q hM hq.pos
  have ne (t i) : l t i ≠ r t i := by
    intro h
    have hsel := (pair t i).2.1
    exact (pair t i).2.2 t hsel (h ▸ hsel)
  choose Z mass full using fun t => cover (l t) (r t) (ne t)
  let : NeZero M := ⟨hM.ne'⟩
  let H := M*p^2
  have hH : 0 < H := by unfold H; positivity
  have hc : q.Coprime H :=
    (hq.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr hmq) (Nat.le_of_dvd hM h))).mul_right
      (hqp.pow_right 2)
  let e := ZMod.chineseRemainder (hmp.pow_right 2)
  let c : ZMod M ≃ Fin M := Fintype.equivOfCardEq (by rw [ZMod.card,Fintype.card_fin])
  let V := univ.biUnion (fun j => (U j).image (fun z => e.symm (ρ j,z)))
  let D := univ.biUnion (fun t => (Z t).image (fun z => e.symm (t,z)))
  have hD : (1-δ)*H ≤ (D.card:ℝ) := address_count e Z mass
  have root : Real.sqrt (2*H) = Real.sqrt (2*M)*p := by
    rw [show 2*(H:ℝ) = (2*(M:ℝ))*(p:ℝ)^2 by unfold H; push_cast; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsz : 1 ≤ δ * Real.sqrt (2*H) := by
    rw [root]
    exact large.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr
        (by have : (1:ℝ) ≤ M := by exact_mod_cast hM
            linarith))) hd.le)
  have hV : (V.card:ℝ) ≤ (1+δ) * q * Real.sqrt (2*H) := by
    have size : V.card ≤ C*p := by
      have h := card_biUnion_le_card_mul (univ : Finset (Fin C))
        (fun j => (U j).image (fun z => e.symm (ρ j,z))) p
        (fun j _ => card_image_le.trans (small j))
      simpa only [V,card_univ,Fintype.card_fin] using h
    rw [root,← mul_assoc]
    apply (Nat.cast_le.mpr size).trans
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg p)
  let t := fun d : ↥D => (e d.val).1
  have good (d : ↥D) : (e d.val).2 ∈ Z (t d) := by
    obtain ⟨s,_,hx⟩ := mem_biUnion.mp d.property
    obtain ⟨z,hz,he⟩ := mem_image.mp hx
    simp only [t,← he,e.apply_symm_apply]
    exact hz
  have supply (d : ↥D) (i) :
      ∃ a ∈ U (l (t d) i), ∃ b ∈ U (r (t d) i), a+b = (e d.val).2 :=
    Finset.mem_add.mp (full _ _ (good d) i)
  choose a ha b hb eq using supply
  let vertex := fun j z (h : z ∈ U j) =>
    (⟨e.symm (ρ j,z),mem_biUnion.mpr ⟨j,mem_univ _,mem_image_of_mem _ h⟩⟩ : ↥V)
  have recover (j k x y) (hx : x ∈ U j) (hy : y ∈ U k)
      (h : vertex j x hx = vertex k y hy) : j = k := by
    have e' : x = y := congrArg Prod.snd (e.symm.injective (congrArg Subtype.val h))
    by_contra hne
    exact disjoint_left.mp (disj j k hne) hx (e'.symm ▸ hy)
  let L := fun d i => vertex _ _ (ha d i)
  let R := fun d i => vertex _ _ (hb d i)
  let χ := fun v => c (e v).1
  let S := fun d : ↥D => {u : Fin M | c.symm u ∈ I (t d)}
  have mem (d j x) (hx : x ∈ U j) : χ (vertex j x hx).val ∈ S d ↔ ρ j ∈ I (t d) := by
    simp only [χ,S,vertex,Set.mem_ofPred_eq,e.apply_symm_apply,c.symm_apply_apply]
  refine combine_seed hd hu hH hM hq hc hsz V D hV hD χ S L R ?_ ?_ ?_ ?_
  · intro d i
    apply e.injective
    rw [map_add]
    simp only [L,R,vertex,e.apply_symm_apply]
    exact Prod.ext (pair (t d) i).1 (eq d i)
  · intro d i j h
    exact inj (t d) (Prod.ext (recover _ _ _ _ (ha d i) (ha d j) (congrArg Prod.fst h))
      (recover _ _ _ _ (hb d i) (hb d j) (congrArg Prod.snd h)))
  · intro d i u h h'
    exact (pair (t d) i).2.2 (t u) ((mem u _ _ (ha d i)).mp h) ((mem u _ _ (hb d i)).mp h')
  · intro d i
    exact (mem d _ _ (ha d i)).mpr (pair (t d) i).2.1

end E819

end
end

/- ### Limit.lean -/

section

/-! Last cyclic enlargement and the all-integer limit for Erdős #819. -/
noncomputable section
namespace E819
open Filter Finset
open scoped Pointwise Topology

/-- Every point in Y × Z/Q has an actual modular sum witness, using the
same lifted set A. No choice of an integer carry is prescribed. -/
theorem enlarge {L M Q B : ℕ} [NeZero Q] (hc : L.Coprime Q)
    (X Y : Finset (ZMod L)) (χ : ZMod L → Fin M)
    (pairs : ∀ y ∈ Y, ∃ x ∈ X, ∃ x' ∈ X, x + x' = y ∧ χ x ≠ χ x')
    (U : Fin M → Finset (ZMod Q)) (price : ∀ i, (U i).card ≤ B)
    (cover : ∀ i j, i ≠ j → ∀ z, z ∈ U i + U j) :
    ∃ A : Finset (ZMod (L*Q)), A.card ≤ X.card * B ∧ Y.card * Q ≤ (A+A).card := by
  classical
  let e := ZMod.chineseRemainder hc
  let V := fun x => (U (χ x)).image (fun z => e.symm (x,z))
  let A := X.biUnion V
  refine ⟨A,?_,?_⟩
  · calc
      A.card ≤ ∑ x ∈ X, (V x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ X, B := sum_le_sum (fun x _ => card_image_le.trans (price (χ x)))
      _ = X.card * B := by simp
  · have inc : (Y ×ˢ (univ : Finset (ZMod Q))) ⊆ (A+A).image e := by
      rintro ⟨y,z⟩ h
      obtain ⟨x,hx,x',hx',hy,hd⟩ := pairs y (mem_product.mp h).1
      obtain ⟨u,hu,v,hv,hz⟩ := Finset.mem_add.mp (cover _ _ hd z)
      have a : e.symm (x,u) ∈ A :=
        mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hu⟩
      have a' : e.symm (x',v) ∈ A :=
        mem_biUnion.mpr ⟨x',hx',mem_image_of_mem _ hv⟩
      refine mem_image.mpr ⟨_,Finset.mem_add.mpr ⟨_,a,_,a',rfl⟩,?_⟩
      rw [map_add,e.apply_symm_apply,e.apply_symm_apply]
      exact Prod.ext hy hz
    have h := (card_le_card inc).trans card_image_le
    rwa [card_product,card_univ,ZMod.card] at h

/-- Find a consecutive pair of squared budgets around each sufficiently
large N, above any fixed starting index J. -/
private theorem bracket_budget (B : ℕ → ℝ) (large : ∀ j : ℕ, (j:ℝ) ≤ B j) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ j ≥ J, B j ≤ N ∧ (N:ℝ) < B (j+1) := by
  classical
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (B J)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have init : B J ≤ (N:ℝ) := h₀.le.trans (Nat.cast_le.mpr hN)
  have ex : ∃ k : ℕ, J ≤ k ∧ (N:ℝ) < B k := by
    refine ⟨J+N+1,by omega,lt_of_lt_of_le ?_ (large _)⟩
    exact_mod_cast (show N < J + N + 1 by omega)
  let k := Nat.find ex
  obtain ⟨hjk,hk⟩ : J ≤ k ∧ (N:ℝ) < B k := Nat.find_spec ex
  have ne : k ≠ J := by rintro h; rw [h] at hk; exact not_lt.mpr init hk
  refine ⟨k-1,by omega,?_,by rwa [show k-1+1=k by omega]⟩
  exact le_of_not_gt fun h => Nat.find_min ex (show k-1 < k by omega) ⟨by omega,h⟩

/-- Bernoulli's inequality controls the loss after the two CRT enlargements. -/
private theorem account {δ N m F : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) (hN : 0 ≤ N)
    (hm : 0 ≤ m) (budget : N ≤ (1+δ)^8 * (2*m)) (good : (1-δ)^2 * m ≤ F) :
    (1/2 - 5*δ)*N ≤ F := by
  have hd1 : 0 ≤ 1-δ := by linarith
  have hb := one_add_mul_le_pow (show -2 ≤ -δ by linarith) 10
  norm_num [← sub_eq_add_neg] at hb
  have hpow : ((1-δ)*(1+δ))^8 ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
  calc
    _ ≤ ((1-δ)^10 / 2) * N := mul_le_mul_of_nonneg_right (by linarith) hN
    _ ≤ ((1-δ)^10 / 2) * ((1+δ)^8 * (2*m)) :=
      mul_le_mul_of_nonneg_left budget (by positivity)
    _ = ((1-δ)*(1+δ))^8 * ((1-δ)^2 * m) := by ring
    _ ≤ (1-δ)^2 * m := mul_le_of_le_one_left (by positivity) hpow
    _ ≤ F := good

/-- The price is squared as a real number before bracketing N. This
avoids rounding the seed coefficient up to an integer. -/
theorem all_scales {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2)
    (seed : Seed δ) (tracks : FullTracks) :
    ∀ᶠ N : ℕ in atTop, (1/2 - 5*δ)*N ≤ (f N:ℝ) := by
  obtain ⟨L,M,hL,_,_,X,Y,χ,cost,mass,pairs⟩ := seed
  let D := M.factorial
  have hD : 0 < D := Nat.factorial_pos _
  let p := fun j : ℕ => 1+D*(L*j)
  have pge (j : ℕ) : j ≤ p j := by
    have h := (Nat.le_mul_of_pos_left j hL).trans (Nat.le_mul_of_pos_left _ hD)
    unfold p
    omega
  let B := fun j : ℕ => (1+δ)^6 * (2*(L:ℝ)) * ((p j:ℝ)+D)^2
  have h6 : 1 ≤ (1+δ)^6 := one_le_pow₀ (by linarith)
  have growth (j : ℕ) : (j:ℝ) ≤ B j := by
    have hj : j ≤ (p j+D)^2 :=
      (pge j).trans ((Nat.le_add_right _ _).trans (by rw [sq]; exact Nat.le_mul_self _))
    have hL1 : 1 ≤ 2*(L:ℝ) := by exact_mod_cast (show 1 ≤ 2*L by omega)
    exact le_trans (by exact_mod_cast hj : (j:ℝ) ≤ ((p j:ℝ)+D)^2)
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h6 hL1))
  obtain ⟨J,hJ⟩ := exists_nat_gt (((D:ℝ)+D*L)/δ)
  filter_upwards [bracket_budget B growth (J+2)] with N hN
  obtain ⟨j,hj,fit,next⟩ := hN
  have step : (p (j+1):ℝ)+D ≤ (1+δ)*p j := by
    have hJp : (J:ℝ) ≤ p j := by exact_mod_cast ((show J ≤ j by omega).trans (pge j))
    have h := ((div_lt_iff₀ hd).mp hJ).le.trans (mul_le_mul_of_nonneg_right hJp hd.le)
    have ident : p (j+1) = p j + D*L := by unfold p; ring
    rw [ident,Nat.cast_add,Nat.cast_mul]
    linarith
  have scale : (N:ℝ) ≤ (1+δ)^8 * (2*((L:ℝ)*p j^2)) := by
    calc
      _ ≤ B (j+1) := next.le
      _ ≤ (1+δ)^6 * (2*(L:ℝ)) * ((1+δ)*p j)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step _) (by positivity)
      _ = _ := by ring
  have hp : 0 < p j := by unfold p; omega
  have aperture : 2 * (L*p j^2) ≤ N := by
    have h : 2 * ((L:ℝ) * p j^2) ≤ (N:ℝ) := by
      calc
        _ = (2*(L:ℝ)) * (p j:ℝ)^2 := by ring
        _ ≤ B j := mul_le_mul (le_mul_of_one_le_left (by positivity) h6)
            (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _)
            (by positivity) (by positivity)
        _ ≤ _ := fit
    exact_mod_cast h
  have cost2 : (X.card:ℝ)^2 ≤ (1+δ)^6 * (2*(L:ℝ)) := by
    calc
      _ ≤ ((1+δ)^3 * Real.sqrt (2*L))^2 := pow_le_pow_left₀ (by positivity) cost _
      _ = _ := by rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  have budget : X.card * (p j + D) ≤ Nat.sqrt N := by
    have h : ((X.card:ℝ)*((p j:ℝ)+D))^2 ≤ (N:ℝ) := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right cost2 (by positivity)).trans fit
    exact Nat.le_sqrt'.mpr (by exact_mod_cast h)
  have cop : (p j).Coprime L := by
    rw [show p j = 1 + (D*j)*L by unfold p; ring,Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hh : 1 < L*j := lt_of_lt_of_le (show 1 < j by omega) (Nat.le_mul_of_pos_left _ hL)
  obtain ⟨U,price,cover⟩ := tracks M (L*j) hh
  let : NeZero (p j^2) := ⟨by positivity⟩
  let : NeZero (L*p j^2) := ⟨by positivity⟩
  obtain ⟨A,hA,hY⟩ := enlarge (cop.symm.pow_right 2) X Y χ pairs U price cover
  have counts := hY.trans (readout aperture A (hA.trans budget))
  apply account hd hu (by positivity) (by positivity) scale
  calc
    _ = ((1-δ)^2 * (L:ℝ)) * (p j:ℝ)^2 := by ring
    _ ≤ (Y.card:ℝ) * (p j:ℝ)^2 := mul_le_mul_of_nonneg_right mass (by positivity)
    _ ≤ _ := by exact_mod_cast counts

/-- The endpoint uses every sufficiently large integer N. Padding to
exactly floor(sqrt N) points is provided by `readout` and `pad`. -/
theorem from_seed (seeds : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → Seed δ) (tracks : FullTracks) :
    Goal819 := by
  unfold Goal819
  apply tendsto_order.2
  constructor
  · intro b hb
    let δ : ℝ := min (1/2) ((1/2-b)/6)
    have hd : 0 < δ := lt_min (by norm_num) (by linarith)
    have hu : δ ≤ 1/2 := min_le_left _ _
    have hlow : b < 1/2 - 5*δ := by
      have : δ ≤ (1/2-b)/6 := min_le_right _ _
      linarith
    filter_upwards [all_scales hd hu (seeds δ hd hu) tracks, eventually_gt_atTop 0] with N hN hp
    have hn : 0 < (N:ℝ) := by exact_mod_cast hp
    exact (lt_div_iff₀ hn).mpr ((mul_lt_mul_of_pos_right hlow hn).trans_le hN)
  · intro b hb
    have he : 0 < 2*b-1 := by linarith
    obtain ⟨k,hk⟩ := exists_nat_gt (1/(2*b-1))
    filter_upwards [eventually_ge_atTop (k^2),eventually_gt_atTop 0] with N hN hp
    have hn : 0 < (N:ℝ) := by exact_mod_cast hp
    have hs : (k:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.le_sqrt'.mpr hN
    have hs0 : 0 < (Nat.sqrt N:ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hp
    have hs2 : (Nat.sqrt N:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    have low : 1 < (Nat.sqrt N:ℝ) * (2*b-1) := (div_lt_iff₀ he).mp (hk.trans_le hs)
    have small : (Nat.sqrt N:ℝ) < N*(2*b-1) := by
      calc
        _ < (Nat.sqrt N:ℝ) * ((Nat.sqrt N:ℝ) * (2*b-1)) :=
          lt_mul_of_one_lt_right hs0 low
        _ = (Nat.sqrt N:ℝ)^2 * (2*b-1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hs2 he.le
    have bound : 2 * (f N:ℝ) ≤ (N:ℝ) + Nat.sqrt N := by exact_mod_cast upper N
    exact (div_lt_iff₀ hn).mpr (by linarith)

end E819

end
end

/- ### Final.lean -/

section

namespace E819
open Filter
open scoped Topology

/-- Erdős #819 for positive integer summands, with repetition allowed. -/
theorem limit_f : Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop (𝓝 (1/2 : ℝ)) :=
  from_seed seed full_tracks

end E819

end

/- ### Link to the statement in formal-conjectures (new in this file) -/

/-- The value asked for: f(N) is asymptotic to N/2. -/
noncomputable def OMA.answer : ℕ → ℝ := fun N ↦ (N : ℝ) / 2

namespace E819
open Filter Asymptotics
open scoped Topology

/-- The function of the site's statement is the one of the ported proof. -/
theorem site_f_eq (N : ℕ) : Erdos819.f N = f N := rfl

/-- The limit 1/2 of f(N)/N as an asymptotic equivalence; N = 0 does not matter at infinity. -/
theorem site_isEquivalent : (fun N ↦ (Erdos819.f N : ℝ)) ~[atTop] OMA.answer := by
  have hne : ∀ᶠ N : ℕ in atTop, OMA.answer N ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact (half_pos this).ne'
  rw [isEquivalent_iff_tendsto_one hne]
  have h := limit_f.const_mul 2
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  refine h.congr fun N => ?_
  change (2 : ℝ) * ((f N : ℝ) / N) = (Erdos819.f N : ℝ) / ((N : ℝ) / 2)
  rw [site_f_eq, div_div_eq_mul_div, mul_comm (f N : ℝ) 2, mul_div_assoc]

end E819

theorem OMA.solution : Erdos819.erdos_819.answer = OMA.answer → type_of% @Erdos819.erdos_819 := by
  intro h
  rw [h]
  exact E819.site_isEquivalent
