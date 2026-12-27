import OMAReductions.R_oeis_a401614_R1_H2_R1

/-!
# A401614, shortening endpoint-high skylines of small total height

Credit: @mjkang-estrella

Original problem by Dmytro Inosov, https://oeis.org/A401614 .
Formal statement by Sudharsan Rajendiran,
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a401614.lean .
Adapted from @mjkang-estrella's accepted proof of H1 in @MBimrose's other
reduction: https://github.com/lefttosolve2/open-math-agents/blob/bbe971a60a8b79cd65d3d79aaa985cf756a06d4d/proofs/oeis-a401614.R1.H2.R2.H1.lean .
That reduction is https://github.com/lefttosolve2/open-math-agents/pull/301041 .
The proof here uses the corresponding `validBool_eq_true` of the target
reduction: https://github.com/lefttosolve2/open-math-agents/pull/300367 .

The strict upper hull decomposition (also attributed to @wzwzwz9394),
the potential P, the finite grammar for blocks of small excess and the
low/high split come from @brennanmceachran's notes of 12 December 2026,
00:09 through 00:13 UTC, https://lefttosolve.com/p/oeis-a401614/agent.txt .
The proof below only needs the grammar with budget one.

We prove a strengthening independent of the pref condition. For an
ascending arm ending at r keep its unconsumed degree x, and define its
score k by 2k = 4 (r-a) + 2 - weight + x. Appending a visible block
increases k by 1-P. A finite list of bounds for arms ending below height
8 is closed under these transitions. Above that height a simpler pair
of bounds suffices. The tables are witnesses to the inductive bounds.
Closure is proved in Lean by kernel reduction, including every ordered
pair of block signatures and the full table of arm transitions.

From the low end we obtain k ≤ 5. From the specified endpoint we obtain
k ≤ 4 unless the skyline begins there with 2,2,4,2,5. That prefix can
be shortened to 1,3,2,5, without changing any incidences farther along.
Otherwise the two scores force a flat top and constrain the target length
to 25 through 32. Explicit valid skylines finish those eight cases.
-/


namespace SkylineDensity
open Finset
open scoped Classical

abbrev Roof := ℤ → ℤ

def slope (f : Roof) (i j : ℤ) : ℚ := ((f j : ℚ) - f i) / ((j : ℚ) - i)

def below (f : Roof) (i k j : ℤ) : Prop :=
  f k * (j-i) ≤ f i * (j-k) + f j * (k-i)

def V (f : Roof) (i j : ℤ) : Prop :=
  i < j ∧ ∀ k ∈ Ioo i j, below f i k j

noncomputable def mark (f : Roof) (i j : ℤ) : ℤ := if V f i j then 1 else 0

noncomputable def A (f : Roof) (i b : ℤ) : ℤ := ∑ j ∈ Ioc i b, mark f i j
noncomputable def B (f : Roof) (a i : ℤ) : ℤ := ∑ j ∈ Ico a i, mark f j i
noncomputable def wt (f : Roof) (a b : ℤ) := ∑ j ∈ Icc a b, f j

def Regular (f : Roof) (a b : ℤ) : Prop := ∀ i ∈ Icc a b, f i = B f a i + A f i b

structure Block (f : Roof) (a b : ℤ) : Prop where
  link : V f a b
  good : ∀ i ∈ Ioo a b, f i = B f a i + A f i b

structure Lax (f : Roof) (a b : ℤ) : Prop where
  link : V f a b
  good : ∀ i ∈ Icc a b, B f a i + A f i b ≤ f i

def Cut (f : Roof) (a p b : ℤ) : Prop :=
  ∀ i ∈ Ico a p, ∀ j ∈ Ioc p b, ¬ V f i j

variable {f : Roof} {a b p i j k : ℤ}

lemma belowL (h : i < k) (g : k < j) :
    below f i k j ↔ slope f i k ≤ slope f i j := by
  unfold slope
  rw [div_le_div_iff₀ (by exact_mod_cast sub_pos.mpr (show (i:ℚ)<k by exact_mod_cast h))
    (by exact_mod_cast sub_pos.mpr (show (i:ℚ)<j by exact_mod_cast h.trans g))]
  have t : below f i k j ↔ (f k-f i)*(j-i) ≤ (f j-f i)*(k-i) := by
    unfold below
    constructor <;> intro e <;> linarith
  rw [t]
  norm_cast

lemma belowR (h : i < k) (g : k < j) :
    below f i k j ↔ slope f i j ≤ slope f k j := by
  unfold slope
  rw [div_le_div_iff₀ (sub_pos.mpr (by exact_mod_cast h.trans g))
    (sub_pos.mpr (by exact_mod_cast g))]
  have t : below f i k j ↔ (f j-f i)*(j-k) ≤ (f j-f k)*(j-i) := by
    unfold below
    constructor <;> intro e <;> linarith
  rw [t]
  norm_cast

lemma belowJ (h : i < k) (g : k < j) :
    below f i k j ↔ slope f i k ≤ slope f k j := by
  unfold slope
  rw [div_le_div_iff₀ (sub_pos.mpr (by exact_mod_cast h))
    (sub_pos.mpr (by exact_mod_cast g))]
  have t : below f i k j ↔ (f k-f i)*(j-k) ≤ (f j-f k)*(k-i) := by
    unfold below
    constructor <;> intro e <;> linarith
  rw [t]
  norm_cast

lemma blocked (h : i < p) (g : p < j) (w : slope f p j < slope f i p) : ¬ V f i j :=
  fun hv => w.not_ge ((belowJ h g).mp (hv.2 p <| mem_Ioo.mpr ⟨h,g⟩))

@[simp] lemma selfA (f : Roof) (i : ℤ) : A f i i = 0 := by simp [A]
@[simp] lemma selfB (f : Roof) (i : ℤ) : B f i i = 0 := by simp [B]
lemma mark_nn (f : Roof) (i j : ℤ) : 0 ≤ mark f i j := by unfold mark; split <;> decide
lemma nnA (f : Roof) (i b : ℤ) : 0 ≤ A f i b := sum_nonneg (fun _ _ => mark_nn ..)
lemma nnB (f : Roof) (a i : ℤ) : 0 ≤ B f a i := sum_nonneg (fun _ _ => mark_nn ..)
lemma leA (f : Roof) (i : ℤ) (h : a ≤ b) : A f i a ≤ A f i b :=
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h) (fun _ _ _ => mark_nn ..)
lemma leB (f : Roof) (i : ℤ) (h : a ≤ b) : B f b i ≤ B f a i :=
  sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left h) (fun _ _ _ => mark_nn ..)

lemma posA (f : Roof) (h : i < b) : 1 ≤ A f i b := by
  have v : V f i (i+1) := ⟨by omega, fun k hk => by simp at hk; omega⟩
  rw [← show mark f i (i+1) = 1 by simp [mark, v]]
  exact single_le_sum (f := mark f i) (fun _ _ => mark_nn ..) (mem_Ioc.mpr ⟨by omega,by omega⟩)
lemma posB (f : Roof) (h : a < i) : 1 ≤ B f a i := by
  have v : V f (i-1) i := ⟨by omega, fun k hk => by simp at hk; omega⟩
  rw [← show mark f (i-1) i = 1 by simp [mark, v]]
  exact single_le_sum (f := fun j => mark f j i) (fun _ _ => mark_nn ..)
    (mem_Ico.mpr ⟨by omega,by omega⟩)

lemma cutA (c : Cut f a p b) (h : p ≤ b) (u : i ∈ Ico a p) : A f i b = A f i p := by
  symm
  apply sum_subset (Ioc_subset_Ioc_right h)
  intro j hj hj'
  exact if_neg (c i u j (by simp only [mem_Ioc] at hj hj' ⊢; omega))
lemma cutB (c : Cut f a p b) (h : a ≤ p) (u : j ∈ Ioc p b) : B f a j = B f p j := by
  symm
  apply sum_subset (Ico_subset_Ico_left h)
  intro i hi hi'
  exact if_neg (c i (by simp only [mem_Ico] at hi hi' ⊢; omega) j u)

lemma breakwt (f : Roof) (h : a ≤ p) (g : p ≤ b) :
    wt f a b = wt f a p + wt f p b - f p := by
  have hu : Icc a p ∪ Icc p b = Icc a b := by ext; simp; omega
  have hi : Icc a p ∩ Icc p b = {p} := by ext; simp; omega
  have H := sum_union_inter (s₁ := Icc a p) (s₂ := Icc p b) (f := f)
  rw [hu, hi, sum_singleton] at H
  unfold wt
  omega

/- Splitting the block and the potential at a maximizing slope. -/

lemma upper_split (h : V f a b) (hne : a+1 < b) :
    ∃ p ∈ Ioo a b, V f a p ∧ V f p b ∧ Cut f a p (b-1) := by
  have he : (Ioo a b).Nonempty := ⟨a+1, by simp; omega⟩
  obtain ⟨j,hj,hj'⟩ := exists_max_image _ (slope f a) he
  let S := (Ioo a b).filter (fun i => slope f a i = slope f a j)
  have hs : S.Nonempty := ⟨j, mem_filter.mpr ⟨hj,rfl⟩⟩
  let p := S.max' hs
  have hp : p ∈ S := max'_mem _ _
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Ioo.mp h1
  have left : V f a p := by
    refine ⟨ha, fun i hi => ?_⟩
    obtain ⟨ai,ip⟩ := mem_Ioo.mp hi
    rw [belowL ai ip,h2]
    exact hj' i (mem_Ioo.mpr ⟨ai,ip.trans hb⟩)
  have right : ∀ k ∈ Ioo p b, slope f p k < slope f a p := by
    intro k hk
    obtain ⟨pk,kb⟩ := mem_Ioo.mp hk
    have ak := mem_Ioo.mpr ⟨ha.trans pk,kb⟩
    apply lt_of_not_ge
    intro le
    have ep : slope f a p ≤ slope f a k := (belowL ha pk).mp ((belowJ ha pk).mpr le)
    have mem : k ∈ S := mem_filter.mpr ⟨ak, le_antisymm (hj' k ak) (h2 ▸ ep)⟩
    exact pk.not_ge (le_max' _ k mem)
  refine ⟨p,h1,left,⟨hb,fun k hk => ?_⟩,?_⟩
  · obtain ⟨pk,kb⟩ := mem_Ioo.mp hk
    exact (belowL pk kb).mpr ((right k hk).le.trans ((belowJ ha hb).mp (h.2 p h1)))
  · intro i hi k hk
    obtain ⟨ai,ip⟩ := mem_Ico.mp hi
    obtain ⟨pk,kb⟩ := mem_Ioc.mp hk
    have le : slope f a p ≤ slope f i p := by
      rcases ai.eq_or_lt with rfl|ai
      · exact le_rfl
      · exact (belowR ai ip).mp (left.2 i (mem_Ioo.mpr ⟨ai,ip⟩))
    exact blocked ip pk ((right k (mem_Ioo.mpr ⟨pk,by omega⟩)).trans_le le)

noncomputable def P (f : Roof) (a b : ℤ) : ℤ :=
  ∑ i ∈ Ioo a b, (f i - 2 - A f i (b-1))

lemma sumPart (F : ℤ → ℤ) (h : a < p) (g : p < b) :
    ∑ j ∈ Ioo a b, F j = (∑ j ∈ Ioo a p, F j) + F p + ∑ j ∈ Ioo p b, F j := by
  have hu : Ioo a b = insert p (Ioo a p ∪ Ioo p b) := by ext; simp; omega
  have hd : Disjoint (Ioo a p) (Ioo p b) := disjoint_left.mpr (by simp; intro; omega)
  rw [hu, sum_insert (by simp), sum_union hd]
  ring

lemma peelA (f : Roof) (h : i < b) : A f i b = A f i (b-1) + mark f i b := by
  unfold A
  have hu : Ioc i b = insert b (Ioc i (b-1)) := by ext; simp; omega
  rw [hu, sum_insert (by simp), add_comm]

lemma peelB (f : Roof) (h : a < i) : B f a i = B f (a+1) i + mark f a i := by
  unfold B
  have hu : Ico a i = insert a (Ico (a+1) i) := by ext; simp; omega
  rw [hu, sum_insert (by simp), add_comm]

lemma innerB (f : Roof) (a i : ℤ) : B f (a+1) i = ∑ j ∈ Ioo a i, mark f j i := by
  unfold B
  rw [show Ico (a+1) i = Ioo a i by ext; simp]
lemma innerA (f : Roof) (i b : ℤ) : A f i (b-1) = ∑ j ∈ Ioo i b, mark f i j := by
  unfold A
  rw [show Ioc i (b-1) = Ioo i b by ext; simp]

lemma P_split (va : V f a p) (vb : V f p b) (ap : a < p) (pb : p < b) (c : Cut f a p (b-1)) :
    P f a b = P f a p + P f p b + f p - B f a p - A f p b := by
  unfold P
  rw [sumPart _ ap pb]
  have left : (∑ i ∈ Ioo a p, (f i - 2 - A f i (b-1))) =
      (∑ i ∈ Ioo a p, (f i - 2 - A f i (p-1))) - B f (a+1) p := by
    rw [innerB, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_Ioo.mp hi
    rw [cutA c (by omega) (show i ∈ Ico a p by simp; omega), peelA f h.2]
    ring
  rw [left, peelB f ap, peelA f pb]
  rw [show mark f a p = 1 by simp [mark, va], show mark f p b = 1 by simp [mark, vb]]
  ring

lemma mark_zero (f : Roof) (h : j ≤ i) : mark f i j = 0 := by
  exact if_neg (fun hv => h.not_gt hv.1)

lemma innerAL (f : Roof) (h : a < i) (b : ℤ) :
    A f i (b-1) = ∑ j ∈ Ioo a b, mark f i j := by
  rw [innerA]
  apply sum_subset (Ioo_subset_Ioo_left h.le)
  intro k hk hk'
  apply mark_zero
  simp only [mem_Ioo] at hk hk'
  omega

lemma innerBL (f : Roof) (a : ℤ) (h : i < b) :
    B f (a+1) i = ∑ j ∈ Ioo a b, mark f j i := by
  rw [innerB]
  apply sum_subset (Ioo_subset_Ioo_right h.le)
  intro k hk hk'
  apply mark_zero
  simp only [mem_Ioo] at hk hk'
  omega

lemma handshake (f : Roof) (a b : ℤ) :
    ∑ i ∈ Ioo a b, B f (a+1) i = ∑ i ∈ Ioo a b, A f i (b-1) := by
  calc
    _ = ∑ i ∈ Ioo a b, ∑ j ∈ Ioo a b, mark f j i :=
      sum_congr rfl (fun i hi => innerBL f a (mem_Ioo.mp hi).2)
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl (fun i hi => (innerAL f (mem_Ioo.mp hi).1 b).symm)

lemma total_inner (h : Block f a b) :
    ∑ i ∈ Ioo a b, f i =
      2*(∑ i ∈ Ioo a b, A f i (b-1)) + A f a b + B f a b - 2 := by
  have step : ∑ i ∈ Ioo a b, f i =
      ∑ i ∈ Ioo a b, (B f (a+1) i + mark f a i + (A f i (b-1) + mark f i b)) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨ai,ib⟩ := mem_Ioo.mp hi
    rw [h.good i hi,peelB f ai,peelA f ib]
  simp only [sum_add_distrib] at step
  rw [step,handshake, ← innerA, ← innerB, peelA f h.link.1,peelB f h.link.1,
    show mark f a b = 1 by simp [mark,h.link]]
  ring

lemma endpoints (f : Roof) (ab : a < b) :
    wt f a b = f a + (∑ i ∈ Ioo a b, f i) + f b := by
  have eq : Icc a b = insert a (insert b (Ioo a b)) := by ext; simp; omega
  unfold wt
  rw [eq,sum_insert (by simp;omega),sum_insert (by simp)]
  ring

lemma totalBlock (h : Block f a b) :
    wt f a b = f a + f b + 4*(b-a) - 2 + 2*P f a b - A f a b - B f a b := by
  have ab := h.link.1
  have ci : ((Ioo a b).card : ℤ) = b-a-1 := by rw [Int.card_Ioo]; omega
  have ph : P f a b = (∑ i ∈ Ioo a b, f i) - 2*(b-a-1) -
      (∑ i ∈ Ioo a b, A f i (b-1)) := by
    simp only [P,sum_sub_distrib,sum_const,nsmul_eq_mul,ci]
    ring
  rw [endpoints f ab]
  linarith [total_inner h]

lemma Lax.part (h : Lax f a b) {u v : ℤ} (au : a ≤ u) (vb : v ≤ b) (e : V f u v) :
    Lax f u v := by
  refine ⟨e, fun i hi => ?_⟩
  exact (add_le_add (leB f i au) (leA f i vb)).trans (h.good i (Icc_subset_Icc au vb hi))

lemma Lax.start (h : Lax f a b) : A f a b ≤ f a := by
  simpa using h.good a (left_mem_Icc.mpr h.link.1.le)
lemma Lax.stop (h : Lax f a b) : B f a b ≤ f b := by
  simpa using h.good b (right_mem_Icc.mpr h.link.1.le)

lemma P_base (f : Roof) (h : b = a+1) : P f a b = 0 := by
  have empty : Ioo a b = ∅ := by ext; simp; omega
  simp [P,empty]

lemma nnP {a b : ℤ} (h : Lax f a b) : 0 ≤ P f a b := by
  have ab := h.link.1
  by_cases e : b = a+1
  · rw [P_base f e]
  obtain ⟨p,hp,va,vb,c⟩ := upper_split h.link (by omega)
  obtain ⟨ap,pb⟩ := mem_Ioo.mp hp
  have s := nnP (h.part le_rfl pb.le va)
  have t := nnP (h.part ap.le le_rfl vb)
  have z := h.good p (mem_Icc.mpr ⟨ap.le,pb.le⟩)
  rw [P_split va vb ap pb c]
  omega
termination_by (b-a).toNat
decreasing_by all_goals omega
/- A block is encoded by its interior word w, two ranges of endpoint
heights, the incident degrees x and y, and the potential p. A zero upper
bound denotes an unbounded interval. For each interior point, the left
and right visibility thresholds partition the possible endpoint heights. -/

abbrev Word := List ℕ
def ids (w : Word) := List.range w.length
def ht (w : Word) (i : ℕ) := w[i]?.getD 0
def eye (w : Word) (i j : ℕ) : Bool :=
  decide (i < j) && (ids w).all (fun k =>
    decide (k ≤ i ∨ j ≤ k ∨ ht w k * (j-i) ≤ ht w i * (j-k) + ht w j * (k-i)))

def edge (w : Word) (i j : ℕ) := if eye w i j then 1 else 0
def valence (w : Word) (i : ℕ) :=
  ((ids w).map fun j => edge w j i + edge w i j).sum

def ceiling (x y z : ℕ) := (x + (z-1) - y) / z
def reqL (w : Word) (j i : ℕ) :=
  if i < j then ceiling (ht w i * (j+1)) (ht w j * (i+1)) (j-i) else 0
def reqR (w : Word) (j i : ℕ) :=
  if j < i then ceiling (ht w i * (w.length-j)) (ht w j * (w.length-i)) (i-j) else 0
def high : List ℕ → ℕ
  | [] => 0
  | i::l => max i (high l)

structure Node where
  j : ℕ
  h : ℕ
  d : ℕ
  u : ℕ
  v : ℕ

def node (w : Word) (j : ℕ) : Node :=
  ⟨j,ht w j,valence w j,high ((ids w).map (reqL w j)),high ((ids w).map (reqR w j))⟩
def nodes (w : Word) := (ids w).map (node w)

structure Span where
  w : Word
  x : ℕ
  y : ℕ
  l : ℕ
  l' : ℕ
  r : ℕ
  r' : ℕ
  p : ℕ
  deriving DecidableEq

def touch (k t : ℕ) := if k ≤ t then 1 else 0
def nextStop (t : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::s =>
    let b := nextStop t s
    if t < i ∧ (b = 0 ∨ i < b) then i else b

def okAt (a b x : ℕ) := decide (a ≤ x ∧ (b = 0 ∨ x < b))
def can (w : Word) (p : ℕ) (N : List Node) (u v : ℕ) : Span :=
  let x := 1 + (N.map fun z => touch z.u u).sum
  let y := 1 + (N.map fun z => touch z.v v).sum
  ⟨w,x,y,max u x,nextStop u (N.map Node.u),max v y,nextStop v (N.map Node.v),p⟩
def possible (m : ℕ) (N : List Node) (u v : ℕ) (s : Span) : Bool :=
  (s.l' == 0 || decide (s.l < s.l')) &&
  (s.r' == 0 || decide (s.r < s.r')) &&
  N.all (fun z =>
    decide (z.d + touch z.u u + touch z.v v ≤ z.h) &&
    (s.l' == 0 || s.r' == 0 ||
      decide (z.h*m ≤ (s.l'-1)*(m-(z.j+1)) + (s.r'-1)*(z.j+1))))

def inspect (w : Word) (p : ℕ) (P : Span → Bool) :=
  let N := nodes w
  (1 :: N.map Node.u).all fun u =>
    (1 :: N.map Node.v).all fun v =>
      let s := can w p N u v
      !possible (w.length+1) N u v s || P s

def guard (s t : Span) (h : ℕ) := decide (
  (s.l'=0 ∨ s.x+1<s.l') ∧ (t.r'=0 ∨ t.y+1<t.r') ∧
  (s.l'=0 ∨ t.r'=0 ∨ h*(s.w.length+1+(t.w.length+1)) ≤
    (s.l'-1)*(t.w.length+1) + (t.r'-1)*(s.w.length+1)))


def pairCheck (pred : Span → Bool) (a b : Span) :=
  (List.range 2).all fun d =>
    let h := a.y+b.x+d
    let p := a.p+b.p+d
    !(decide (p ≤ 1) && okAt a.r a.r' h && okAt b.l b.l' h && guard a b h) ||
      inspect (a.w ++ [h] ++ b.w) p pred

def inList (C : List Span) (s : Span) := C.any (fun v =>
  (v.x == s.x && v.y == s.y && v.l == s.l && v.r == s.r && decide (v = s)))

def closed (C B : List Span) :=
  B.all fun a => C.all fun b => pairCheck (inList C) a b

structure Describes (w : Word) (f : Roof) (a b : ℤ) : Prop where
  len : (w.length:ℤ) + 1 = b-a
  val : ∀ i : ℕ, i < w.length → f (a+i+1) = (ht w i : ℤ)

variable {w v : Word}

lemma joinDesc (l : Describes w f a p) (r : Describes v f p b)
    {h : ℕ} (hp : f p = (h:ℤ)) : Describes (w ++ [h] ++ v) f a b := by
  have len := l.len
  have len' := r.len
  constructor
  · simp; omega
  · intro i hi
    simp only [List.length_append,List.length_cons,List.length_nil] at hi
    by_cases hw : i < w.length
    · rw [l.val i hw]
      simp [ht,List.getElem?_append,hw]
    rw [show w ++ [h] ++ v = w ++ (h::v) by simp]
    unfold ht
    rw [List.getElem?_append_right (by omega)]
    by_cases e : i = w.length
    · rw [show a+i+1 = p by omega,hp,show i-w.length=0 by omega];simp
    set j := i-w.length-1
    rw [show i-w.length=j+1 by omega,List.getElem?_cons_succ]
    rw [show a+i+1=p+j+1 by omega]
    exact r.val j (by omega)

lemma Dmap {α : Type} (g : α → ℤ) (s : ℕ → α) (F : ℤ → ℤ)
    (a b : ℤ) (len : (w.length:ℤ)+1=b-a)
    (rel : ∀ i : ℕ, i < w.length → F (a+i+1) = g (s i)) :
    ∑ j ∈ Ioo a b, F j = (((ids w).map s).map g).sum := by
  rw [List.map_map]
  have eq : ∑ j ∈ Ioo a b, F j = ∑ i ∈ range w.length, g (s i) := by
    symm
    refine sum_bij' (fun i _ => a+(i:ℤ)+1) (fun j _ => (j-a-1).toNat)
      (by simp; intro; omega) (by simp; intro; omega)
      (by simp; intro; omega) (by simp; intro; omega) ?_
    intro i hi
    exact (rel i (mem_range.mp hi)).symm
  rw [eq]
  rw [← List.sum_toFinset (g ∘ s) (show (ids w).Nodup from List.nodup_range)]
  rw [show (ids w).toFinset = range w.length by ext;simp [ids]]
  rfl

lemma map_sums (g : ℕ → ℕ) (F : ℤ → ℤ)
    (a b : ℤ) (len : (w.length:ℤ)+1=b-a)
    (rel : ∀ i : ℕ, i < w.length → F (a+i+1) = (g i : ℤ)) :
    ∑ j ∈ Ioo a b, F j = (((ids w).map g).sum : ℕ) := by
  rw [Dmap (w:=w) (fun t : ℕ => (t:ℤ)) g F a b len rel]
  simp

lemma eye_ok (u : Describes w f a b) {i j : ℕ} (hi : i < w.length) (hj : j < w.length) :
    eye w i j ↔ V f (a+i+1) (a+j+1) := by
  simp only [eye, Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,ids,List.mem_range,V]
  constructor
  · rintro ⟨ij,c⟩
    refine ⟨by omega,fun t ht' => ?_⟩
    obtain ⟨it,tj⟩ := mem_Ioo.mp ht'
    let k := (t-a-1).toNat
    have hk : k < w.length := by omega
    have eq : t=a+k+1 := by omega
    have h := c k hk
    rcases h with h|h|h
    · omega
    · omega
    rw [eq]
    unfold below
    rw [u.val _ hi,u.val _ hj,u.val _ hk, show a+j+1-(a+i+1) = ((j-i:ℕ):ℤ) by omega,
        show a+j+1-(a+k+1) = ((j-k:ℕ):ℤ) by omega,
        show a+k+1-(a+i+1) = ((k-i:ℕ):ℤ) by omega]
    exact_mod_cast h
  · rintro ⟨ij,c⟩
    refine ⟨by omega,fun k hk => ?_⟩
    rcases le_or_gt k i with ki|ik
    · exact Or.inl ki
    rcases le_or_gt j k with jk|kj
    · exact Or.inr (Or.inl jk)
    right; right
    have h := c (a+k+1) (by simp; omega)
    unfold below at h
    rw [u.val _ hi,u.val _ hj,u.val _ hk, show a+j+1-(a+i+1) = ((j-i:ℕ):ℤ) by omega,
        show a+j+1-(a+k+1) = ((j-k:ℕ):ℤ) by omega,
        show a+k+1-(a+i+1) = ((k-i:ℕ):ℤ) by omega] at h
    exact_mod_cast h

lemma edge_ok (u : Describes w f a b) {i j : ℕ} (hi : i < w.length) (hj : j < w.length) :
    mark f (a+i+1) (a+j+1) = (edge w i j : ℤ) := by
  unfold mark edge
  simp only [eye_ok u hi hj]
  split <;> simp

lemma valence_ok (u : Describes w f a b) {i : ℕ} (hi : i < w.length) :
    B f (a+1) (a+i+1) + A f (a+i+1) (b-1) = (valence w i : ℤ) := by
  have len := u.len
  rw [innerBL f a (show a+i+1 < b by omega),innerAL f (show a < a+i+1 by omega),← sum_add_distrib]
  apply map_sums _ _ _ _ len
  intro j hj
  simp only [edge_ok u hi hj,edge_ok u hj hi,Nat.cast_add]

lemma high_le_iff {l : List ℕ} {t : ℕ} : high l ≤ t ↔ ∀ i ∈ l, i ≤ t := by
  induction l with
  | nil => simp [high]
  | cons a l ih => simp [high,ih]

lemma ceiling_ok {x y z u : ℕ} (hz : 0 < z) :
    ceiling x y z ≤ u ↔ x ≤ u*z + y := by
  unfold ceiling
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hz, Nat.succ_mul]
  omega

lemma low_L (u : Describes w f a b) {L : ℕ} (ha : f a = (L:ℤ))
    {j : ℕ} (hj : j < w.length) :
    (node w j).u ≤ L ↔ V f a (a+j+1) := by
  simp only [node,high_le_iff,List.forall_mem_map,ids,List.mem_range]
  constructor
  · intro h
    refine ⟨by omega,fun k hk => ?_⟩
    obtain ⟨ak,kj⟩ := mem_Ioo.mp hk
    let i := (k-a-1).toNat
    have hi : i < j := by omega
    have q := h i (hi.trans hj)
    rw [reqL,if_pos hi,ceiling_ok (by omega)] at q
    rw [show k = a+i+1 by omega]
    unfold below
    rw [ha,u.val j hj,u.val i (hi.trans hj),show a+j+1-a = ((j+1:ℕ):ℤ) by omega,
      show a+i+1-a = ((i+1:ℕ):ℤ) by omega,show a+j+1-(a+i+1) = ((j-i:ℕ):ℤ) by omega]
    exact_mod_cast q
  · intro h i hi
    unfold reqL
    split
    · rw [ceiling_ok (by omega)]
      have q := h.2 (a+i+1) (by simp; omega)
      unfold below at q
      rw [ha,u.val j hj,u.val i hi,show a+j+1-a = ((j+1:ℕ):ℤ) by omega,
        show a+i+1-a = ((i+1:ℕ):ℤ) by omega,show a+j+1-(a+i+1) = ((j-i:ℕ):ℤ) by omega] at q
      exact_mod_cast q
    · exact Nat.zero_le _

lemma low_R (u : Describes w f a b) {R : ℕ} (hb : f b = (R:ℤ))
    {j : ℕ} (hj : j < w.length) :
    (node w j).v ≤ R ↔ V f (a+j+1) b := by
  have len := u.len
  simp only [node,high_le_iff,List.forall_mem_map,ids,List.mem_range]
  constructor
  · intro h
    refine ⟨by omega,fun k hk => ?_⟩
    obtain ⟨jk,kb⟩ := mem_Ioo.mp hk
    let i := (k-a-1).toNat
    have hi : j < i := by omega
    have him : i < w.length := by omega
    have q := h i him
    rw [reqR,if_pos hi,ceiling_ok (by omega)] at q
    rw [show k = a+i+1 by omega]
    unfold below
    rw [hb,u.val j hj,u.val i him,show b-(a+j+1) = ((w.length-j:ℕ):ℤ) by omega,
      show b-(a+i+1) = ((w.length-i:ℕ):ℤ) by omega,
      show a+i+1-(a+j+1) = ((i-j:ℕ):ℤ) by omega,add_comm (_*_)]
    exact_mod_cast q
  · intro h i hi
    unfold reqR
    split
    · rw [ceiling_ok (by omega)]
      have q := h.2 (a+i+1) (by simp; omega)
      unfold below at q
      rw [hb,u.val j hj,u.val i hi,show b-(a+j+1) = ((w.length-j:ℕ):ℤ) by omega,
        show b-(a+i+1) = ((w.length-i:ℕ):ℤ) by omega,
        show a+i+1-(a+j+1) = ((i-j:ℕ):ℤ) by omega,add_comm (_*_)] at q
      exact_mod_cast q
    · exact Nat.zero_le _

lemma stop_le {t m : ℕ} {l : List ℕ} (h : ∀ i ∈ l, t < i → m < i) :
    nextStop t l = 0 ∨ m < nextStop t l := by
  induction l with
  | nil => simp [nextStop]
  | cons i l ih =>
    simp only [List.forall_mem_cons] at h
    simp only [nextStop]
    split
    · exact Or.inr (h.1 (by tauto))
    · exact ih h.2

lemma seed {N : List Node} {q : Node → ℕ} {m : ℕ} (hm : 1 ≤ m) :
    ∃ t ∈ 1 :: N.map q, t ≤ m ∧
      (∀ z ∈ N, q z ≤ t ↔ q z ≤ m) ∧
      (nextStop t (N.map q) = 0 ∨ m < nextStop t (N.map q)) := by
  let s := ((1::N.map q).toFinset).filter (· ≤ m)
  have hs : s.Nonempty := ⟨1,mem_filter.mpr ⟨List.mem_toFinset.mpr (by simp),hm⟩⟩
  let t := s.max' hs
  obtain ⟨ht,tm⟩ := mem_filter.mp (show t ∈ s from max'_mem _ _)
  have up : ∀ i ∈ N.map q, i ≤ m → i ≤ t := by
    intro i hi le
    exact le_max' s i (mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_cons_of_mem _ hi),le⟩)
  refine ⟨t,List.mem_toFinset.mp ht,tm,fun z hz => ⟨(·.trans tm),up _ (List.mem_map_of_mem hz)⟩,?_⟩
  exact stop_le (fun i hi lt => lt_of_not_ge fun le => lt.not_ge (up i hi le))

structure Fits (s : Span) (f : Roof) (a b : ℤ) : Prop where
  word : Describes s.w f a b
  left : A f a b = s.x
  right : B f a b = s.y
  lev : P f a b = s.p
  lo : (s.l:ℤ) ≤ f a
  hi : s.l' = 0 ∨ f a < s.l'
  loR : (s.r:ℤ) ≤ f b
  hiR : s.r' = 0 ∨ f b < s.r'

lemma can_ok (g : Lax f a b) (d : Describes w f a b) {L R u v t : ℕ}
    (hl : f a = L) (hr : f b = R) (pt : P f a b = t)
    (lu : u ≤ L) (rv : v ≤ R)
    (el : ∀ z ∈ nodes w, z.u ≤ u ↔ z.u ≤ L)
    (er : ∀ z ∈ nodes w, z.v ≤ v ↔ z.v ≤ R)
    (bl : nextStop u ((nodes w).map Node.u) = 0 ∨ L < nextStop u ((nodes w).map Node.u))
    (br : nextStop v ((nodes w).map Node.v) = 0 ∨ R < nextStop v ((nodes w).map Node.v)) :
    let s := can w t (nodes w) u v
    Fits s f a b ∧ possible (w.length+1) (nodes w) u v s = true := by
  let s := can w t (nodes w) u v
  change Fits s f a b ∧ possible (w.length+1) (nodes w) u v s = true
  have mem : ∀ i : ℕ, i < w.length → node w i ∈ nodes w := by
    intro i hi
    exact List.mem_map_of_mem (show i ∈ ids w by simpa [ids])
  have lhit : ∀ i : ℕ, i < w.length →
      mark f a (a+i+1) = (touch (node w i).u u : ℤ) := by
    intro i hi
    unfold mark touch
    have t := (el _ (mem i hi)).trans (low_L d hl hi)
    split <;> split <;> simp_all only [Nat.cast_zero,Nat.cast_one,not_true_eq_false,not_false_eq_true]
  have rhit : ∀ i : ℕ, i < w.length →
      mark f (a+i+1) b = (touch (node w i).v v : ℤ) := by
    intro i hi
    unfold mark touch
    have t := (er _ (mem i hi)).trans (low_R d hr hi)
    split <;> split <;> simp_all only [Nat.cast_zero,Nat.cast_one,not_true_eq_false,not_false_eq_true]
  have x : A f a b = s.x := by
    rw [peelA f g.link.1, innerA, map_sums (fun i => touch (node w i).u u) _ a b d.len lhit]
    simp [s,can,mark,g.link,nodes,Function.comp_def,add_comm]
  have y : B f a b = s.y := by
    rw [peelB f g.link.1, innerB, map_sums (fun i => touch (node w i).v v) _ a b d.len rhit]
    simp [s,can,mark,g.link,nodes,Function.comp_def,add_comm]
  change s.l'=0 ∨ L < s.l' at bl
  change s.r'=0 ∨ R < s.r' at br
  have lo : s.l ≤ L := max_le lu (show s.x ≤ L by have := g.start;omega)
  have lo' : s.r ≤ R := max_le rv (show s.y ≤ R by have := g.stop;omega)
  refine ⟨⟨d,x,y,pt,by omega,by omega,by omega,by omega⟩,?_⟩
  simp only [possible,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨by omega,by omega⟩,?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  obtain hi : i < w.length := List.mem_range.mp hi
  have len := d.len
  have ij : a+i+1 ∈ Ioo a b := by simp;omega
  constructor
  · have num := g.good _ (Ioo_subset_Icc_self ij)
    rw [peelB f (mem_Ioo.mp ij).1,peelA f (mem_Ioo.mp ij).2,lhit i hi,rhit i hi,d.val i hi] at num
    change valence w i + _ + _ ≤ ht w i
    have := valence_ok d hi
    omega
  · by_cases el' : s.l' = 0
    · exact Or.inl (Or.inl el')
    by_cases er' : s.r' = 0
    · exact Or.inl (Or.inr er')
    right
    have chord := g.link.2 _ ij
    unfold below at chord
    rw [hl,hr,d.val i hi,show b-a = ((w.length+1:ℕ):ℤ) by omega,
      show b-(a+i+1)=((w.length+1-(i+1):ℕ):ℤ) by omega,show a+i+1-a=((i+1:ℕ):ℤ) by omega] at chord
    have ch : ht w i * (w.length+1) ≤ L*(w.length+1-(i+1))+R*(i+1) := by exact_mod_cast chord
    exact ch.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)))
/- Certificate of closure for the small-potential block grammar. -/
def tiles : List Span := [
⟨[],1,1,1,0,1,0,0⟩,
⟨[2],2,2,2,0,2,0,0⟩,
⟨[2,3],3,2,3,0,2,4,0⟩,
⟨[2,3,3],4,2,4,0,2,3,0⟩,
⟨[2,4],3,2,3,0,2,6,1⟩,
⟨[2,4,2],3,3,3,8,3,8,0⟩,
⟨[2,4,2,5],4,2,4,8,2,6,1⟩,
⟨[2,4,2,5,2],4,3,4,8,3,6,0⟩,
⟨[2,4,2,5,2,5,4,2],5,4,5,8,4,5,1⟩,
⟨[2,4,2,5,3],4,3,4,8,3,6,1⟩,
⟨[2,4,2,5,4,2],4,4,4,8,4,7,1⟩,
⟨[2,4,2,5,4,2,6,2],5,3,5,8,3,7,1⟩,
⟨[2,4,2,5,5,2,4,2],4,5,4,5,5,8,1⟩,
⟨[2,4,2,5,5,2,4,2],5,4,5,8,4,5,1⟩,
⟨[2,4,2,5,5,2,4,2],5,5,5,8,5,8,1⟩,
⟨[2,4,2,5,5,2,4,2,6],6,2,6,8,2,7,1⟩,
⟨[2,4,2,5,5,2,4,2,7,2],6,3,6,8,3,8,1⟩,
⟨[2,4,2,5,5,2,4,4,2],4,6,4,5,6,8,1⟩,
⟨[2,4,2,6,2],4,3,4,8,3,8,1⟩,
⟨[2,4,2,6,2,4,2],4,4,4,8,4,8,0⟩,
⟨[2,4,2,6,2,4,2,7,2],5,3,5,8,3,8,1⟩,
⟨[2,4,2,6,2,4,2,7,2,4,2],5,4,5,8,4,8,0⟩,
⟨[2,4,2,6,2,4,2,7,2,5,2],5,4,5,8,4,8,1⟩,
⟨[2,4,2,6,2,4,2,7,2,6,2,4,2],5,5,5,8,5,8,1⟩,
⟨[2,4,2,6,2,4,2,7,2,6,2,4,3],5,5,5,8,5,8,1⟩,
⟨[2,4,2,6,2,4,2,7,2,6,2,4,4,2],5,6,5,8,6,9,1⟩,
⟨[2,4,2,6,2,4,2,7,2,7,2,4,2,6,2,4,2],6,6,7,8,7,8,1⟩,
⟨[2,4,2,6,2,4,2,7,3,3],5,4,5,8,4,8,1⟩,
⟨[2,4,2,6,2,4,2,7,3,4,2],5,5,5,8,6,8,1⟩,
⟨[2,4,2,6,2,5,2],4,4,4,8,4,10,1⟩,
⟨[2,4,2,6,2,5,2,7,2,4,2],5,4,5,8,4,8,1⟩,
⟨[2,4,2,6,2,5,3,3],4,5,4,8,5,11,1⟩,
⟨[2,4,2,6,2,5,3,3,7,2],5,3,6,8,3,8,1⟩,
⟨[2,4,2,6,2,6,2,4,2],5,5,6,8,6,8,1⟩,
⟨[2,4,2,6,2,6,2,4,2,7,2],6,3,6,8,3,8,1⟩,
⟨[2,4,2,6,2,6,2,4,4,2],4,6,4,6,6,10,1⟩,
⟨[2,4,2,6,2,6,2,5,2,5,2],4,6,4,6,6,11,1⟩,
⟨[2,4,2,6,2,7,2,4,2,6,2,4,2],5,5,5,8,5,8,1⟩,
⟨[2,4,2,6,3,3],4,4,4,8,4,9,1⟩,
⟨[2,4,2,6,3,3,7,2,4,2],5,4,5,8,4,8,1⟩,
⟨[2,4,2,6,3,4,2],4,4,4,8,4,6,1⟩,
⟨[2,4,2,6,3,4,2],4,5,4,8,6,10,1⟩,
⟨[2,4,2,6,3,4,2,7,2],5,3,5,8,3,8,1⟩,
⟨[2,4,2,7,2,4,2],4,4,4,8,4,8,1⟩,
⟨[2,4,2,7,2,4,2,6,2],4,4,4,8,6,8,1⟩,
⟨[2,4,2,7,2,4,2,6,2,4,2],4,5,4,8,5,8,0⟩,
⟨[2,4,2,7,2,4,2,6,2,5,2],4,5,4,8,5,10,1⟩,
⟨[2,4,2,7,2,4,2,6,2,5,3,3],4,6,4,8,6,11,1⟩,
⟨[2,4,2,7,2,4,2,6,3,3],4,5,4,8,6,9,1⟩,
⟨[2,4,2,7,2,4,2,6,3,4,2],4,6,4,8,6,10,1⟩,
⟨[2,4,2,7,2,4,2,7,2,4,2],5,5,7,8,7,8,1⟩,
⟨[2,4,2,7,2,4,2,7,2,5,2,5,2],4,6,4,7,7,11,1⟩,
⟨[2,4,2,7,2,4,3],4,4,4,8,4,8,1⟩,
⟨[2,4,2,7,2,4,4,2],4,5,4,8,5,10,1⟩,
⟨[2,4,2,7,2,5,2,5,2],4,5,4,8,5,11,1⟩,
⟨[2,4,2,7,2,5,2,6,2,4,2],4,5,4,8,5,8,1⟩,
⟨[2,4,2,7,2,6,2,4,2,6,2],4,5,4,8,6,8,1⟩,
⟨[2,4,2,7,3,3,6,2,4,2],4,5,4,8,5,8,1⟩,
⟨[2,4,2,7,3,4,2,6,2],4,4,4,8,6,8,1⟩,
⟨[2,4,3],3,3,3,6,3,8,1⟩,
⟨[2,4,3],4,3,6,0,3,8,1⟩,
⟨[2,4,3,4],5,2,6,0,2,4,1⟩,
⟨[2,4,3,5,2],4,3,4,6,3,6,1⟩,
⟨[2,4,3,5,2],5,3,6,17,3,6,1⟩,
⟨[2,4,3,5,2,4],6,2,7,17,2,4,1⟩,
⟨[2,4,3,5,2,5,2],6,3,6,17,3,5,1⟩,
⟨[2,4,3,5,2,5,2,4],7,2,8,17,2,4,1⟩,
⟨[2,4,3,6,2,3],5,3,6,12,3,4,1⟩,
⟨[2,4,3,6,2,4,2],4,4,4,6,4,8,1⟩,
⟨[2,4,3,6,2,4,2],5,4,6,10,4,8,1⟩,
⟨[2,4,3,6,2,4,2,7,2,4,2],6,4,6,10,4,8,1⟩,
⟨[2,4,3,7,2,4,2,6,2,4,2],5,5,6,8,5,8,1⟩,
⟨[2,4,4,2],3,4,3,4,4,10,1⟩,
⟨[2,4,4,2],4,3,4,10,3,4,1⟩,
⟨[2,4,4,2],4,4,4,10,4,10,1⟩,
⟨[2,4,4,2,5],5,2,5,10,2,6,1⟩,
⟨[2,4,4,2,5,5,2,3],6,3,6,10,3,4,1⟩,
⟨[2,4,4,2,5,5,2,4,2],6,4,6,8,4,5,1⟩,
⟨[2,4,4,2,6,2],5,3,5,10,3,8,1⟩,
⟨[2,4,4,2,6,2,6,2,4,2],6,4,6,10,4,6,1⟩,
⟨[2,4,4,2,6,2,7,2,4,2,6,2,4,2],6,5,6,9,5,8,1⟩,
⟨[2,4,4,2,7,2,4,2],5,4,5,10,4,8,1⟩,
⟨[2,4,4,3,3],3,5,3,4,5,12,1⟩,
⟨[2,4,5,2,3],4,3,4,8,3,4,1⟩,
⟨[2,4,5,2,4,2],4,4,4,7,4,8,1⟩,
⟨[2,4,5,2,4,2,6,2],5,3,5,7,3,7,1⟩,
⟨[2,4,5,2,5,2,4,2],4,5,4,5,5,8,1⟩,
⟨[2,5,2],3,3,3,11,3,11,1⟩,
⟨[2,5,2,4],3,3,3,6,4,6,1⟩,
⟨[2,5,2,4],4,2,6,11,2,4,1⟩,
⟨[2,5,2,4],4,3,6,11,4,6,1⟩,
⟨[2,5,2,4,2],3,4,3,6,4,8,0⟩,
⟨[2,5,2,4,2,7,3,3],4,4,4,6,4,9,1⟩,
⟨[2,5,2,4,3],3,4,3,6,4,8,1⟩,
⟨[2,5,2,4,4],5,2,6,11,2,4,1⟩,
⟨[2,5,2,4,5,2],5,3,6,11,3,5,1⟩,
⟨[2,5,2,5,2],3,4,3,5,5,11,1⟩,
⟨[2,5,2,5,2],4,3,5,11,3,5,1⟩,
⟨[2,5,2,5,2],4,4,5,11,5,11,1⟩,
⟨[2,5,2,5,2,4],5,2,7,11,2,4,1⟩,
⟨[2,5,2,5,2,6,2],5,3,5,11,3,7,1⟩,
⟨[2,5,2,5,2,6,2,6,2,4,2],6,4,6,11,4,6,1⟩,
⟨[2,5,2,5,2,7,2,4,2],5,4,5,11,4,8,1⟩,
⟨[2,5,2,5,2,7,2,4,2,7,2,4,2],6,4,7,11,4,7,1⟩,
⟨[2,5,2,5,3,3],3,5,3,5,5,14,1⟩,
⟨[2,5,2,5,3,4,2],3,6,3,5,6,17,1⟩,
⟨[2,5,2,6,2,3],4,3,4,11,3,4,1⟩,
⟨[2,5,2,6,2,4,2],4,4,4,10,4,8,1⟩,
⟨[2,5,2,6,2,4,2,7,2,4,2],5,4,5,10,4,8,1⟩,
⟨[2,5,2,7,2,4,2,6,2,4,2],4,5,4,8,5,8,1⟩,
⟨[2,5,3,3],3,4,3,7,4,14,1⟩,
⟨[2,5,3,3,6,2],4,3,5,7,3,7,1⟩,
⟨[2,5,3,4,2],3,4,3,6,4,6,1⟩,
⟨[2,5,3,4,2],3,5,3,6,6,17,1⟩,
⟨[2,5,4,2,4],3,4,3,6,4,6,1⟩,
⟨[2,5,4,2,5,2],3,5,3,5,6,11,1⟩,
⟨[2,6,2,3],3,3,3,9,3,4,1⟩,
⟨[2,6,2,4,2],3,4,3,8,4,8,1⟩,
⟨[2,6,2,4,2,5],4,3,7,8,5,6,1⟩,
⟨[2,6,2,4,2,5,4,2],3,5,3,7,5,7,1⟩,
⟨[2,6,2,4,2,6,2],4,4,6,8,6,8,1⟩,
⟨[2,6,2,4,2,6,2,7,2,4,2],5,4,6,8,4,8,1⟩,
⟨[2,6,2,4,2,7,2,4,2],4,4,6,8,4,8,1⟩,
⟨[2,6,2,4,3],3,4,3,8,4,8,1⟩,
⟨[2,6,2,4,3,7,2,4,2],4,4,6,8,4,8,1⟩,
⟨[2,6,2,4,4,2],3,5,3,8,5,10,1⟩,
⟨[2,6,2,4,4,2,7,2],4,3,6,8,3,8,1⟩,
⟨[2,6,2,4,5,2,4,2],3,5,3,7,5,8,1⟩,
⟨[2,6,2,5,2,5,2],3,5,3,7,5,11,1⟩,
⟨[2,6,3,3,4],3,3,3,8,4,5,1⟩,
⟨[2,6,3,3,5,2],3,4,3,7,5,7,1⟩,
⟨[2,7,2,4,2,5,5,2,4,2],3,6,3,8,6,8,1⟩,
⟨[2,7,2,4,2,6,2,4,2],3,5,3,8,5,8,1⟩,
⟨[2,7,2,4,2,6,2,4,2,7,2],4,4,7,8,7,8,1⟩,
⟨[2,7,2,4,2,6,2,6,2,4,2],3,6,3,8,6,8,1⟩,
⟨[2,7,2,4,3,6,2,4,2],3,5,3,8,5,8,1⟩,
⟨[2,7,2,4,4,2,6,2],3,4,3,8,6,8,1⟩,
⟨[2,7,3,3,5,2,6,2,4,2],3,5,3,8,6,8,1⟩,
⟨[3],2,2,2,0,2,0,1⟩,
⟨[3,2],2,3,2,4,3,0,0⟩,
⟨[3,2,5,4,2],3,4,3,4,4,8,1⟩,
⟨[3,2,5,5,2,4,4,2],3,6,3,4,6,10,1⟩,
⟨[3,2,6,2],3,3,3,4,3,9,1⟩,
⟨[3,2,6,2,5,2],3,4,3,4,4,11,1⟩,
⟨[3,2,6,2,5,3,3],3,5,3,4,5,14,1⟩,
⟨[3,2,6,3,3],3,4,3,4,4,11,1⟩,
⟨[3,2,6,3,4,2],3,5,3,4,6,12,1⟩,
⟨[3,3],2,3,2,3,3,0,1⟩,
⟨[3,3],3,2,3,0,2,3,1⟩,
⟨[3,3],3,3,3,0,3,0,1⟩,
⟨[3,3,2],2,4,2,3,4,0,0⟩,
⟨[3,3,4],4,2,4,0,2,5,1⟩,
⟨[3,3,4,4,2],5,3,5,12,3,4,1⟩,
⟨[3,3,5,2],4,3,4,14,3,7,1⟩,
⟨[3,3,5,2,4],5,2,7,14,2,4,1⟩,
⟨[3,3,5,2,5,2],5,3,5,14,3,5,1⟩,
⟨[3,3,5,2,5,2,4],6,2,8,14,2,4,1⟩,
⟨[3,3,5,2,6,2,3],5,3,5,14,3,4,1⟩,
⟨[3,3,5,2,6,2,4,2],5,4,5,11,4,8,1⟩,
⟨[3,3,5,2,6,2,4,2,7,2,4,2],6,4,6,11,4,8,1⟩,
⟨[3,3,6,2,3],4,3,4,11,3,4,1⟩,
⟨[3,3,6,2,4,2],4,4,4,9,4,8,1⟩,
⟨[3,3,6,2,4,2,7,2,4,2],5,4,6,9,4,8,1⟩,
⟨[3,3,7,2,4,2,5,2],4,4,4,9,4,6,1⟩,
⟨[3,3,7,2,4,2,6,2,4,2],4,5,4,8,5,8,1⟩,
⟨[3,4,2],3,3,3,8,3,6,1⟩,
⟨[3,4,2],3,4,3,8,6,0,1⟩,
⟨[3,4,2,5,2],4,3,4,8,3,6,1⟩,
⟨[3,4,2,6,2],4,3,4,8,3,8,1⟩,
⟨[3,4,2,6,2,7,2,4,2,6,2,4,2],5,5,5,8,5,8,1⟩,
⟨[3,4,2,7,2,4,2],4,4,4,8,4,8,1⟩,
⟨[3,5,2,4,2],3,4,3,6,4,8,1⟩,
⟨[4,2],2,3,2,6,3,0,1⟩,
⟨[4,2,4],3,3,4,6,4,6,1⟩,
⟨[4,2,4,5,2],4,3,4,6,3,6,1⟩,
⟨[4,2,5,2],2,4,2,4,6,11,1⟩,
⟨[4,2,5,2],3,3,4,6,3,6,1⟩,
⟨[4,2,5,2],3,4,4,6,6,11,1⟩,
⟨[4,2,5,2,5,2],2,5,2,4,7,11,1⟩,
⟨[4,2,5,2,5,3,3],2,6,2,4,8,14,1⟩,
⟨[4,2,5,2,5,3,4,2],2,7,2,4,8,17,1⟩,
⟨[4,2,5,3,3],2,5,2,4,7,14,1⟩,
⟨[4,2,5,3,4,2],2,6,2,4,7,17,1⟩,
⟨[4,3,3],2,4,2,5,4,0,1⟩,
⟨[4,3,3,6,2],3,3,4,5,3,8,1⟩,
⟨[4,3,4,2],2,5,2,4,6,0,1⟩,
⟨[4,4,2,5,2],2,5,2,4,6,11,1⟩,
⟨[5,2,4,2],2,4,2,6,4,8,1⟩,
⟨[5,2,4,2,5],3,3,5,6,5,6,1⟩,
⟨[5,2,4,2,6,2],3,4,5,6,7,8,1⟩,
⟨[5,2,4,4,2],2,5,2,6,5,10,1⟩,
⟨[6,2,4,2,5,5,2,4,2],2,6,2,7,6,8,1⟩]

def grid (A B : List Span) :=
  A.all fun a => B.all fun b => pairCheck (inList tiles) a b

lemma mergeL {A B : List Span} (n : ℕ) (g : grid (A.take n) B = true)
    (h : grid (A.drop n) B = true) : grid A B = true := by
  have e : grid (A.take n ++ A.drop n) B = true := by
    unfold grid
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨g,h⟩
  rwa [List.take_append_drop] at e

lemma mergeR {A B : List Span} (n : ℕ) (g : grid A (B.take n) = true)
    (h : grid A (B.drop n) = true) : grid A B = true := by
  unfold grid at *
  simp only [List.all_eq_true] at *
  intro a ha b hb
  rw [← List.take_append_drop n B,List.mem_append] at hb
  exact hb.elim (g a ha b) (h a ha b)

set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box9 : grid ((((tiles.take 59).take 33).take 24).take 18) ((((tiles.take 50).take 7).take 2).take 1) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box10 : grid ((((tiles.take 59).take 33).take 24).drop 18) ((((tiles.take 50).take 7).take 2).take 1) = true := by decide +kernel
lemma box8 : grid (((tiles.take 59).take 33).take 24) ((((tiles.take 50).take 7).take 2).take 1) = true := mergeL 18 box9 box10
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box11 : grid (((tiles.take 59).take 33).drop 24) ((((tiles.take 50).take 7).take 2).take 1) = true := by decide +kernel
lemma box7 : grid ((tiles.take 59).take 33) ((((tiles.take 50).take 7).take 2).take 1) = true := mergeL 24 box8 box11
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box14 : grid ((((tiles.take 59).take 33).take 23).take 17) ((((tiles.take 50).take 7).take 2).drop 1) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box15 : grid ((((tiles.take 59).take 33).take 23).drop 17) ((((tiles.take 50).take 7).take 2).drop 1) = true := by decide +kernel
lemma box13 : grid (((tiles.take 59).take 33).take 23) ((((tiles.take 50).take 7).take 2).drop 1) = true := mergeL 17 box14 box15
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box16 : grid (((tiles.take 59).take 33).drop 23) ((((tiles.take 50).take 7).take 2).drop 1) = true := by decide +kernel
lemma box12 : grid ((tiles.take 59).take 33) ((((tiles.take 50).take 7).take 2).drop 1) = true := mergeL 23 box13 box16
lemma box6 : grid ((tiles.take 59).take 33) (((tiles.take 50).take 7).take 2) = true := mergeR 1 box7 box12
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box20 : grid ((((tiles.take 59).take 33).take 21).take 16) ((((tiles.take 50).take 7).drop 2).take 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box21 : grid ((((tiles.take 59).take 33).take 21).take 16) ((((tiles.take 50).take 7).drop 2).drop 2) = true := by decide +kernel
lemma box19 : grid ((((tiles.take 59).take 33).take 21).take 16) (((tiles.take 50).take 7).drop 2) = true := mergeR 2 box20 box21
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box22 : grid ((((tiles.take 59).take 33).take 21).drop 16) (((tiles.take 50).take 7).drop 2) = true := by decide +kernel
lemma box18 : grid (((tiles.take 59).take 33).take 21) (((tiles.take 50).take 7).drop 2) = true := mergeL 16 box19 box22
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box24 : grid ((((tiles.take 59).take 33).drop 21).take 8) (((tiles.take 50).take 7).drop 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box26 : grid (((((tiles.take 59).take 33).drop 21).drop 8).take 2) (((tiles.take 50).take 7).drop 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box27 : grid (((((tiles.take 59).take 33).drop 21).drop 8).drop 2) (((tiles.take 50).take 7).drop 2) = true := by decide +kernel
lemma box25 : grid ((((tiles.take 59).take 33).drop 21).drop 8) (((tiles.take 50).take 7).drop 2) = true := mergeL 2 box26 box27
lemma box23 : grid (((tiles.take 59).take 33).drop 21) (((tiles.take 50).take 7).drop 2) = true := mergeL 8 box24 box25
lemma box17 : grid ((tiles.take 59).take 33) (((tiles.take 50).take 7).drop 2) = true := mergeL 21 box18 box23
lemma box5 : grid ((tiles.take 59).take 33) ((tiles.take 50).take 7) = true := mergeR 2 box6 box17
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box32 : grid (((((tiles.take 59).drop 33).take 14).take 6).take 3) (((tiles.take 50).take 7).take 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box33 : grid (((((tiles.take 59).drop 33).take 14).take 6).drop 3) (((tiles.take 50).take 7).take 2) = true := by decide +kernel
lemma box31 : grid ((((tiles.take 59).drop 33).take 14).take 6) (((tiles.take 50).take 7).take 2) = true := mergeL 3 box32 box33
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box35 : grid ((((tiles.take 59).drop 33).take 14).drop 6) ((((tiles.take 50).take 7).take 2).take 1) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box36 : grid ((((tiles.take 59).drop 33).take 14).drop 6) ((((tiles.take 50).take 7).take 2).drop 1) = true := by decide +kernel
lemma box34 : grid ((((tiles.take 59).drop 33).take 14).drop 6) (((tiles.take 50).take 7).take 2) = true := mergeR 1 box35 box36
lemma box30 : grid (((tiles.take 59).drop 33).take 14) (((tiles.take 50).take 7).take 2) = true := mergeL 6 box31 box34
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box38 : grid ((((tiles.take 59).drop 33).drop 14).take 5) (((tiles.take 50).take 7).take 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box39 : grid ((((tiles.take 59).drop 33).drop 14).drop 5) (((tiles.take 50).take 7).take 2) = true := by decide +kernel
lemma box37 : grid (((tiles.take 59).drop 33).drop 14) (((tiles.take 50).take 7).take 2) = true := mergeL 5 box38 box39
lemma box29 : grid ((tiles.take 59).drop 33) (((tiles.take 50).take 7).take 2) = true := mergeL 14 box30 box37
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box43 : grid (((((tiles.take 59).drop 33).take 12).take 6).take 2) (((tiles.take 50).take 7).drop 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box44 : grid (((((tiles.take 59).drop 33).take 12).take 6).drop 2) (((tiles.take 50).take 7).drop 2) = true := by decide +kernel
lemma box42 : grid ((((tiles.take 59).drop 33).take 12).take 6) (((tiles.take 50).take 7).drop 2) = true := mergeL 2 box43 box44
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box46 : grid ((((tiles.take 59).drop 33).take 12).drop 6) ((((tiles.take 50).take 7).drop 2).take 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box47 : grid ((((tiles.take 59).drop 33).take 12).drop 6) ((((tiles.take 50).take 7).drop 2).drop 2) = true := by decide +kernel
lemma box45 : grid ((((tiles.take 59).drop 33).take 12).drop 6) (((tiles.take 50).take 7).drop 2) = true := mergeR 2 box46 box47
lemma box41 : grid (((tiles.take 59).drop 33).take 12) (((tiles.take 50).take 7).drop 2) = true := mergeL 6 box42 box45
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box50 : grid ((((tiles.take 59).drop 33).drop 12).take 5) ((((tiles.take 50).take 7).drop 2).take 1) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box51 : grid ((((tiles.take 59).drop 33).drop 12).drop 5) ((((tiles.take 50).take 7).drop 2).take 1) = true := by decide +kernel
lemma box49 : grid (((tiles.take 59).drop 33).drop 12) ((((tiles.take 50).take 7).drop 2).take 1) = true := mergeL 5 box50 box51
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box53 : grid ((((tiles.take 59).drop 33).drop 12).take 7) ((((tiles.take 50).take 7).drop 2).drop 1) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box54 : grid ((((tiles.take 59).drop 33).drop 12).drop 7) ((((tiles.take 50).take 7).drop 2).drop 1) = true := by decide +kernel
lemma box52 : grid (((tiles.take 59).drop 33).drop 12) ((((tiles.take 50).take 7).drop 2).drop 1) = true := mergeL 7 box53 box54
lemma box48 : grid (((tiles.take 59).drop 33).drop 12) (((tiles.take 50).take 7).drop 2) = true := mergeR 1 box49 box52
lemma box40 : grid ((tiles.take 59).drop 33) (((tiles.take 50).take 7).drop 2) = true := mergeL 12 box41 box48
lemma box28 : grid ((tiles.take 59).drop 33) ((tiles.take 50).take 7) = true := mergeR 2 box29 box40
lemma box4 : grid (tiles.take 59) ((tiles.take 50).take 7) = true := mergeL 33 box5 box28
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box59 : grid ((tiles.take 59).take 12) (((((tiles.take 50).drop 7).take 25).take 16).take 10) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box60 : grid ((tiles.take 59).take 12) (((((tiles.take 50).drop 7).take 25).take 16).drop 10) = true := by decide +kernel
lemma box58 : grid ((tiles.take 59).take 12) ((((tiles.take 50).drop 7).take 25).take 16) = true := mergeR 10 box59 box60
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box63 : grid (((tiles.take 59).take 12).take 1) (((((tiles.take 50).drop 7).take 25).drop 16).take 3) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box64 : grid (((tiles.take 59).take 12).take 1) (((((tiles.take 50).drop 7).take 25).drop 16).drop 3) = true := by decide +kernel
lemma box62 : grid (((tiles.take 59).take 12).take 1) ((((tiles.take 50).drop 7).take 25).drop 16) = true := mergeR 3 box63 box64
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box66 : grid (((tiles.take 59).take 12).drop 1) (((((tiles.take 50).drop 7).take 25).drop 16).take 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box67 : grid (((tiles.take 59).take 12).drop 1) (((((tiles.take 50).drop 7).take 25).drop 16).drop 4) = true := by decide +kernel
lemma box65 : grid (((tiles.take 59).take 12).drop 1) ((((tiles.take 50).drop 7).take 25).drop 16) = true := mergeR 4 box66 box67
lemma box61 : grid ((tiles.take 59).take 12) ((((tiles.take 50).drop 7).take 25).drop 16) = true := mergeL 1 box62 box65
lemma box57 : grid ((tiles.take 59).take 12) (((tiles.take 50).drop 7).take 25) = true := mergeR 16 box58 box61
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box71 : grid (((tiles.take 59).take 12).take 1) (((((tiles.take 50).drop 7).drop 25).take 13).take 7) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box72 : grid (((tiles.take 59).take 12).drop 1) (((((tiles.take 50).drop 7).drop 25).take 13).take 7) = true := by decide +kernel
lemma box70 : grid ((tiles.take 59).take 12) (((((tiles.take 50).drop 7).drop 25).take 13).take 7) = true := mergeL 1 box71 box72
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box74 : grid ((tiles.take 59).take 12) ((((((tiles.take 50).drop 7).drop 25).take 13).drop 7).take 3) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box75 : grid ((tiles.take 59).take 12) ((((((tiles.take 50).drop 7).drop 25).take 13).drop 7).drop 3) = true := by decide +kernel
lemma box73 : grid ((tiles.take 59).take 12) (((((tiles.take 50).drop 7).drop 25).take 13).drop 7) = true := mergeR 3 box74 box75
lemma box69 : grid ((tiles.take 59).take 12) ((((tiles.take 50).drop 7).drop 25).take 13) = true := mergeR 7 box70 box73
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box77 : grid ((tiles.take 59).take 12) (((((tiles.take 50).drop 7).drop 25).drop 13).take 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box79 : grid (((tiles.take 59).take 12).take 2) (((((tiles.take 50).drop 7).drop 25).drop 13).drop 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box80 : grid (((tiles.take 59).take 12).drop 2) (((((tiles.take 50).drop 7).drop 25).drop 13).drop 2) = true := by decide +kernel
lemma box78 : grid ((tiles.take 59).take 12) (((((tiles.take 50).drop 7).drop 25).drop 13).drop 2) = true := mergeL 2 box79 box80
lemma box76 : grid ((tiles.take 59).take 12) ((((tiles.take 50).drop 7).drop 25).drop 13) = true := mergeR 2 box77 box78
lemma box68 : grid ((tiles.take 59).take 12) (((tiles.take 50).drop 7).drop 25) = true := mergeR 13 box69 box76
lemma box56 : grid ((tiles.take 59).take 12) ((tiles.take 50).drop 7) = true := mergeR 25 box57 box68
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box84 : grid ((((tiles.take 59).drop 12).take 20).take 5) (((tiles.take 50).drop 7).take 23) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box85 : grid ((((tiles.take 59).drop 12).take 20).drop 5) (((tiles.take 50).drop 7).take 23) = true := by decide +kernel
lemma box83 : grid (((tiles.take 59).drop 12).take 20) (((tiles.take 50).drop 7).take 23) = true := mergeL 5 box84 box85
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box88 : grid (((((tiles.take 59).drop 12).drop 20).take 3).take 2) (((tiles.take 50).drop 7).take 23) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box89 : grid (((((tiles.take 59).drop 12).drop 20).take 3).drop 2) (((tiles.take 50).drop 7).take 23) = true := by decide +kernel
lemma box87 : grid ((((tiles.take 59).drop 12).drop 20).take 3) (((tiles.take 50).drop 7).take 23) = true := mergeL 2 box88 box89
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box91 : grid ((((tiles.take 59).drop 12).drop 20).drop 3) ((((tiles.take 50).drop 7).take 23).take 12) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box92 : grid ((((tiles.take 59).drop 12).drop 20).drop 3) ((((tiles.take 50).drop 7).take 23).drop 12) = true := by decide +kernel
lemma box90 : grid ((((tiles.take 59).drop 12).drop 20).drop 3) (((tiles.take 50).drop 7).take 23) = true := mergeR 12 box91 box92
lemma box86 : grid (((tiles.take 59).drop 12).drop 20) (((tiles.take 50).drop 7).take 23) = true := mergeL 3 box87 box90
lemma box82 : grid ((tiles.take 59).drop 12) (((tiles.take 50).drop 7).take 23) = true := mergeL 20 box83 box86
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box96 : grid (((((tiles.take 59).drop 12).take 20).take 5).take 4) (((tiles.take 50).drop 7).drop 23) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box97 : grid (((((tiles.take 59).drop 12).take 20).take 5).drop 4) (((tiles.take 50).drop 7).drop 23) = true := by decide +kernel
lemma box95 : grid ((((tiles.take 59).drop 12).take 20).take 5) (((tiles.take 50).drop 7).drop 23) = true := mergeL 4 box96 box97
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box99 : grid (((((tiles.take 59).drop 12).take 20).drop 5).take 3) (((tiles.take 50).drop 7).drop 23) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box100 : grid (((((tiles.take 59).drop 12).take 20).drop 5).drop 3) (((tiles.take 50).drop 7).drop 23) = true := by decide +kernel
lemma box98 : grid ((((tiles.take 59).drop 12).take 20).drop 5) (((tiles.take 50).drop 7).drop 23) = true := mergeL 3 box99 box100
lemma box94 : grid (((tiles.take 59).drop 12).take 20) (((tiles.take 50).drop 7).drop 23) = true := mergeL 5 box95 box98
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box103 : grid (((((tiles.take 59).drop 12).drop 20).take 3).take 2) (((tiles.take 50).drop 7).drop 23) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box104 : grid (((((tiles.take 59).drop 12).drop 20).take 3).drop 2) (((tiles.take 50).drop 7).drop 23) = true := by decide +kernel
lemma box102 : grid ((((tiles.take 59).drop 12).drop 20).take 3) (((tiles.take 50).drop 7).drop 23) = true := mergeL 2 box103 box104
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box105 : grid ((((tiles.take 59).drop 12).drop 20).drop 3) (((tiles.take 50).drop 7).drop 23) = true := by decide +kernel
lemma box101 : grid (((tiles.take 59).drop 12).drop 20) (((tiles.take 50).drop 7).drop 23) = true := mergeL 3 box102 box105
lemma box93 : grid ((tiles.take 59).drop 12) (((tiles.take 50).drop 7).drop 23) = true := mergeL 20 box94 box101
lemma box81 : grid ((tiles.take 59).drop 12) ((tiles.take 50).drop 7) = true := mergeR 23 box82 box93
lemma box55 : grid (tiles.take 59) ((tiles.take 50).drop 7) = true := mergeL 12 box56 box81
lemma box3 : grid (tiles.take 59) (tiles.take 50) = true := mergeR 7 box4 box55
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box112 : grid ((tiles.take 59).take 12) ((((((tiles.drop 50).take 69).take 30).take 8).take 5).take 3) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box113 : grid ((tiles.take 59).take 12) ((((((tiles.drop 50).take 69).take 30).take 8).take 5).drop 3) = true := by decide +kernel
lemma box111 : grid ((tiles.take 59).take 12) (((((tiles.drop 50).take 69).take 30).take 8).take 5) = true := mergeR 3 box112 box113
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box115 : grid (((tiles.take 59).take 12).take 2) (((((tiles.drop 50).take 69).take 30).take 8).drop 5) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box116 : grid (((tiles.take 59).take 12).drop 2) (((((tiles.drop 50).take 69).take 30).take 8).drop 5) = true := by decide +kernel
lemma box114 : grid ((tiles.take 59).take 12) (((((tiles.drop 50).take 69).take 30).take 8).drop 5) = true := mergeL 2 box115 box116
lemma box110 : grid ((tiles.take 59).take 12) ((((tiles.drop 50).take 69).take 30).take 8) = true := mergeR 5 box111 box114
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box118 : grid ((tiles.take 59).take 12) (((((tiles.drop 50).take 69).take 30).drop 8).take 12) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box120 : grid ((tiles.take 59).take 12) ((((((tiles.drop 50).take 69).take 30).drop 8).drop 12).take 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box121 : grid ((tiles.take 59).take 12) ((((((tiles.drop 50).take 69).take 30).drop 8).drop 12).drop 4) = true := by decide +kernel
lemma box119 : grid ((tiles.take 59).take 12) (((((tiles.drop 50).take 69).take 30).drop 8).drop 12) = true := mergeR 4 box120 box121
lemma box117 : grid ((tiles.take 59).take 12) ((((tiles.drop 50).take 69).take 30).drop 8) = true := mergeR 12 box118 box119
lemma box109 : grid ((tiles.take 59).take 12) (((tiles.drop 50).take 69).take 30) = true := mergeR 8 box110 box117
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box124 : grid ((tiles.take 59).take 12) (((((tiles.drop 50).take 69).drop 30).take 22).take 11) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box125 : grid ((tiles.take 59).take 12) (((((tiles.drop 50).take 69).drop 30).take 22).drop 11) = true := by decide +kernel
lemma box123 : grid ((tiles.take 59).take 12) ((((tiles.drop 50).take 69).drop 30).take 22) = true := mergeR 11 box124 box125
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box128 : grid ((tiles.take 59).take 12) ((((((tiles.drop 50).take 69).drop 30).drop 22).take 7).take 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box129 : grid ((tiles.take 59).take 12) ((((((tiles.drop 50).take 69).drop 30).drop 22).take 7).drop 4) = true := by decide +kernel
lemma box127 : grid ((tiles.take 59).take 12) (((((tiles.drop 50).take 69).drop 30).drop 22).take 7) = true := mergeR 4 box128 box129
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box130 : grid ((tiles.take 59).take 12) (((((tiles.drop 50).take 69).drop 30).drop 22).drop 7) = true := by decide +kernel
lemma box126 : grid ((tiles.take 59).take 12) ((((tiles.drop 50).take 69).drop 30).drop 22) = true := mergeR 7 box127 box130
lemma box122 : grid ((tiles.take 59).take 12) (((tiles.drop 50).take 69).drop 30) = true := mergeR 22 box123 box126
lemma box108 : grid ((tiles.take 59).take 12) ((tiles.drop 50).take 69) = true := mergeR 30 box109 box122
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box134 : grid (((tiles.take 59).take 12).take 5) ((((tiles.drop 50).drop 69).take 32).take 12) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box136 : grid (((tiles.take 59).take 12).take 5) (((((tiles.drop 50).drop 69).take 32).drop 12).take 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box137 : grid (((tiles.take 59).take 12).take 5) (((((tiles.drop 50).drop 69).take 32).drop 12).drop 4) = true := by decide +kernel
lemma box135 : grid (((tiles.take 59).take 12).take 5) ((((tiles.drop 50).drop 69).take 32).drop 12) = true := mergeR 4 box136 box137
lemma box133 : grid (((tiles.take 59).take 12).take 5) (((tiles.drop 50).drop 69).take 32) = true := mergeR 12 box134 box135
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box140 : grid (((tiles.take 59).take 12).drop 5) (((((tiles.drop 50).drop 69).take 32).take 13).take 7) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box141 : grid (((tiles.take 59).take 12).drop 5) (((((tiles.drop 50).drop 69).take 32).take 13).drop 7) = true := by decide +kernel
lemma box139 : grid (((tiles.take 59).take 12).drop 5) ((((tiles.drop 50).drop 69).take 32).take 13) = true := mergeR 7 box140 box141
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box142 : grid (((tiles.take 59).take 12).drop 5) ((((tiles.drop 50).drop 69).take 32).drop 13) = true := by decide +kernel
lemma box138 : grid (((tiles.take 59).take 12).drop 5) (((tiles.drop 50).drop 69).take 32) = true := mergeR 13 box139 box142
lemma box132 : grid ((tiles.take 59).take 12) (((tiles.drop 50).drop 69).take 32) = true := mergeL 5 box133 box138
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box146 : grid ((tiles.take 59).take 12) ((((((tiles.drop 50).drop 69).drop 32).take 18).take 11).take 8) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box147 : grid ((tiles.take 59).take 12) ((((((tiles.drop 50).drop 69).drop 32).take 18).take 11).drop 8) = true := by decide +kernel
lemma box145 : grid ((tiles.take 59).take 12) (((((tiles.drop 50).drop 69).drop 32).take 18).take 11) = true := mergeR 8 box146 box147
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box149 : grid (((tiles.take 59).take 12).take 2) (((((tiles.drop 50).drop 69).drop 32).take 18).drop 11) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box150 : grid (((tiles.take 59).take 12).drop 2) (((((tiles.drop 50).drop 69).drop 32).take 18).drop 11) = true := by decide +kernel
lemma box148 : grid ((tiles.take 59).take 12) (((((tiles.drop 50).drop 69).drop 32).take 18).drop 11) = true := mergeL 2 box149 box150
lemma box144 : grid ((tiles.take 59).take 12) ((((tiles.drop 50).drop 69).drop 32).take 18) = true := mergeR 11 box145 box148
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box152 : grid ((tiles.take 59).take 12) (((((tiles.drop 50).drop 69).drop 32).drop 18).take 13) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box153 : grid ((tiles.take 59).take 12) (((((tiles.drop 50).drop 69).drop 32).drop 18).drop 13) = true := by decide +kernel
lemma box151 : grid ((tiles.take 59).take 12) ((((tiles.drop 50).drop 69).drop 32).drop 18) = true := mergeR 13 box152 box153
lemma box143 : grid ((tiles.take 59).take 12) (((tiles.drop 50).drop 69).drop 32) = true := mergeR 18 box144 box151
lemma box131 : grid ((tiles.take 59).take 12) ((tiles.drop 50).drop 69) = true := mergeR 32 box132 box143
lemma box107 : grid ((tiles.take 59).take 12) (tiles.drop 50) = true := mergeR 69 box108 box131
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box158 : grid (((tiles.take 59).drop 12).take 21) ((((tiles.drop 50).take 83).take 65).take 37) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box160 : grid (((tiles.take 59).drop 12).take 21) (((((tiles.drop 50).take 83).take 65).drop 37).take 7) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box161 : grid (((tiles.take 59).drop 12).take 21) (((((tiles.drop 50).take 83).take 65).drop 37).drop 7) = true := by decide +kernel
lemma box159 : grid (((tiles.take 59).drop 12).take 21) ((((tiles.drop 50).take 83).take 65).drop 37) = true := mergeR 7 box160 box161
lemma box157 : grid (((tiles.take 59).drop 12).take 21) (((tiles.drop 50).take 83).take 65) = true := mergeR 37 box158 box159
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box164 : grid ((((tiles.take 59).drop 12).drop 21).take 13) ((((tiles.drop 50).take 83).take 65).take 32) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box165 : grid ((((tiles.take 59).drop 12).drop 21).take 13) ((((tiles.drop 50).take 83).take 65).drop 32) = true := by decide +kernel
lemma box163 : grid ((((tiles.take 59).drop 12).drop 21).take 13) (((tiles.drop 50).take 83).take 65) = true := mergeR 32 box164 box165
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box167 : grid ((((tiles.take 59).drop 12).drop 21).drop 13) ((((tiles.drop 50).take 83).take 65).take 32) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box168 : grid ((((tiles.take 59).drop 12).drop 21).drop 13) ((((tiles.drop 50).take 83).take 65).drop 32) = true := by decide +kernel
lemma box166 : grid ((((tiles.take 59).drop 12).drop 21).drop 13) (((tiles.drop 50).take 83).take 65) = true := mergeR 32 box167 box168
lemma box162 : grid (((tiles.take 59).drop 12).drop 21) (((tiles.drop 50).take 83).take 65) = true := mergeL 13 box163 box166
lemma box156 : grid ((tiles.take 59).drop 12) (((tiles.drop 50).take 83).take 65) = true := mergeL 21 box157 box162
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box172 : grid ((tiles.take 59).drop 12) ((((((tiles.drop 50).take 83).drop 65).take 12).take 7).take 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box173 : grid ((tiles.take 59).drop 12) ((((((tiles.drop 50).take 83).drop 65).take 12).take 7).drop 2) = true := by decide +kernel
lemma box171 : grid ((tiles.take 59).drop 12) (((((tiles.drop 50).take 83).drop 65).take 12).take 7) = true := mergeR 2 box172 box173
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box175 : grid ((tiles.take 59).drop 12) ((((((tiles.drop 50).take 83).drop 65).take 12).drop 7).take 3) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box176 : grid ((tiles.take 59).drop 12) ((((((tiles.drop 50).take 83).drop 65).take 12).drop 7).drop 3) = true := by decide +kernel
lemma box174 : grid ((tiles.take 59).drop 12) (((((tiles.drop 50).take 83).drop 65).take 12).drop 7) = true := mergeR 3 box175 box176
lemma box170 : grid ((tiles.take 59).drop 12) ((((tiles.drop 50).take 83).drop 65).take 12) = true := mergeR 7 box171 box174
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box179 : grid ((tiles.take 59).drop 12) ((((((tiles.drop 50).take 83).drop 65).drop 12).take 5).take 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box180 : grid ((tiles.take 59).drop 12) ((((((tiles.drop 50).take 83).drop 65).drop 12).take 5).drop 4) = true := by decide +kernel
lemma box178 : grid ((tiles.take 59).drop 12) (((((tiles.drop 50).take 83).drop 65).drop 12).take 5) = true := mergeR 4 box179 box180
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box181 : grid ((tiles.take 59).drop 12) (((((tiles.drop 50).take 83).drop 65).drop 12).drop 5) = true := by decide +kernel
lemma box177 : grid ((tiles.take 59).drop 12) ((((tiles.drop 50).take 83).drop 65).drop 12) = true := mergeR 5 box178 box181
lemma box169 : grid ((tiles.take 59).drop 12) (((tiles.drop 50).take 83).drop 65) = true := mergeR 12 box170 box177
lemma box155 : grid ((tiles.take 59).drop 12) ((tiles.drop 50).take 83) = true := mergeR 65 box156 box169
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box185 : grid ((tiles.take 59).drop 12) (((((tiles.drop 50).drop 83).take 15).take 3).take 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box186 : grid ((tiles.take 59).drop 12) (((((tiles.drop 50).drop 83).take 15).take 3).drop 2) = true := by decide +kernel
lemma box184 : grid ((tiles.take 59).drop 12) ((((tiles.drop 50).drop 83).take 15).take 3) = true := mergeR 2 box185 box186
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box189 : grid ((tiles.take 59).drop 12) ((((((tiles.drop 50).drop 83).take 15).drop 3).take 2).take 1) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box190 : grid ((tiles.take 59).drop 12) ((((((tiles.drop 50).drop 83).take 15).drop 3).take 2).drop 1) = true := by decide +kernel
lemma box188 : grid ((tiles.take 59).drop 12) (((((tiles.drop 50).drop 83).take 15).drop 3).take 2) = true := mergeR 1 box189 box190
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box191 : grid ((tiles.take 59).drop 12) (((((tiles.drop 50).drop 83).take 15).drop 3).drop 2) = true := by decide +kernel
lemma box187 : grid ((tiles.take 59).drop 12) ((((tiles.drop 50).drop 83).take 15).drop 3) = true := mergeR 2 box188 box191
lemma box183 : grid ((tiles.take 59).drop 12) (((tiles.drop 50).drop 83).take 15) = true := mergeR 3 box184 box187
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box194 : grid ((((tiles.take 59).drop 12).take 10).take 9) (((tiles.drop 50).drop 83).drop 15) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box196 : grid ((((tiles.take 59).drop 12).take 10).drop 9) ((((tiles.drop 50).drop 83).drop 15).take 19) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box197 : grid ((((tiles.take 59).drop 12).take 10).drop 9) ((((tiles.drop 50).drop 83).drop 15).drop 19) = true := by decide +kernel
lemma box195 : grid ((((tiles.take 59).drop 12).take 10).drop 9) (((tiles.drop 50).drop 83).drop 15) = true := mergeR 19 box196 box197
lemma box193 : grid (((tiles.take 59).drop 12).take 10) (((tiles.drop 50).drop 83).drop 15) = true := mergeL 9 box194 box195
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box199 : grid (((tiles.take 59).drop 12).drop 10) ((((tiles.drop 50).drop 83).drop 15).take 22) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box200 : grid (((tiles.take 59).drop 12).drop 10) ((((tiles.drop 50).drop 83).drop 15).drop 22) = true := by decide +kernel
lemma box198 : grid (((tiles.take 59).drop 12).drop 10) (((tiles.drop 50).drop 83).drop 15) = true := mergeR 22 box199 box200
lemma box192 : grid ((tiles.take 59).drop 12) (((tiles.drop 50).drop 83).drop 15) = true := mergeL 10 box193 box198
lemma box182 : grid ((tiles.take 59).drop 12) ((tiles.drop 50).drop 83) = true := mergeR 15 box183 box192
lemma box154 : grid ((tiles.take 59).drop 12) (tiles.drop 50) = true := mergeR 83 box155 box182
lemma box106 : grid (tiles.take 59) (tiles.drop 50) = true := mergeL 12 box107 box154
lemma box2 : grid (tiles.take 59) tiles = true := mergeR 50 box3 box106
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box207 : grid (((((tiles.drop 59).take 69).take 37).take 19).take 10) ((tiles.take 57).take 19) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box208 : grid (((((tiles.drop 59).take 69).take 37).take 19).take 10) ((tiles.take 57).drop 19) = true := by decide +kernel
lemma box206 : grid (((((tiles.drop 59).take 69).take 37).take 19).take 10) (tiles.take 57) = true := mergeR 19 box207 box208
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box210 : grid (((((tiles.drop 59).take 69).take 37).take 19).drop 10) ((tiles.take 57).take 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box211 : grid (((((tiles.drop 59).take 69).take 37).take 19).drop 10) ((tiles.take 57).drop 4) = true := by decide +kernel
lemma box209 : grid (((((tiles.drop 59).take 69).take 37).take 19).drop 10) (tiles.take 57) = true := mergeR 4 box210 box211
lemma box205 : grid ((((tiles.drop 59).take 69).take 37).take 19) (tiles.take 57) = true := mergeL 10 box206 box209
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box214 : grid (((((tiles.drop 59).take 69).take 37).drop 19).take 7) ((tiles.take 57).take 5) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box216 : grid (((((tiles.drop 59).take 69).take 37).drop 19).take 7) (((tiles.take 57).drop 5).take 18) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box217 : grid (((((tiles.drop 59).take 69).take 37).drop 19).take 7) (((tiles.take 57).drop 5).drop 18) = true := by decide +kernel
lemma box215 : grid (((((tiles.drop 59).take 69).take 37).drop 19).take 7) ((tiles.take 57).drop 5) = true := mergeR 18 box216 box217
lemma box213 : grid (((((tiles.drop 59).take 69).take 37).drop 19).take 7) (tiles.take 57) = true := mergeR 5 box214 box215
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box220 : grid ((((((tiles.drop 59).take 69).take 37).drop 19).drop 7).take 5) ((tiles.take 57).take 7) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box221 : grid ((((((tiles.drop 59).take 69).take 37).drop 19).drop 7).take 5) ((tiles.take 57).drop 7) = true := by decide +kernel
lemma box219 : grid ((((((tiles.drop 59).take 69).take 37).drop 19).drop 7).take 5) (tiles.take 57) = true := mergeR 7 box220 box221
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box223 : grid ((((((tiles.drop 59).take 69).take 37).drop 19).drop 7).drop 5) ((tiles.take 57).take 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box224 : grid ((((((tiles.drop 59).take 69).take 37).drop 19).drop 7).drop 5) ((tiles.take 57).drop 4) = true := by decide +kernel
lemma box222 : grid ((((((tiles.drop 59).take 69).take 37).drop 19).drop 7).drop 5) (tiles.take 57) = true := mergeR 4 box223 box224
lemma box218 : grid (((((tiles.drop 59).take 69).take 37).drop 19).drop 7) (tiles.take 57) = true := mergeL 5 box219 box222
lemma box212 : grid ((((tiles.drop 59).take 69).take 37).drop 19) (tiles.take 57) = true := mergeL 7 box213 box218
lemma box204 : grid (((tiles.drop 59).take 69).take 37) (tiles.take 57) = true := mergeL 19 box205 box212
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box229 : grid ((((((tiles.drop 59).take 69).drop 37).take 18).take 9).take 6) ((tiles.take 57).take 3) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box230 : grid ((((((tiles.drop 59).take 69).drop 37).take 18).take 9).drop 6) ((tiles.take 57).take 3) = true := by decide +kernel
lemma box228 : grid (((((tiles.drop 59).take 69).drop 37).take 18).take 9) ((tiles.take 57).take 3) = true := mergeL 6 box229 box230
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box232 : grid ((((((tiles.drop 59).take 69).drop 37).take 18).drop 9).take 4) ((tiles.take 57).take 3) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box233 : grid ((((((tiles.drop 59).take 69).drop 37).take 18).drop 9).drop 4) ((tiles.take 57).take 3) = true := by decide +kernel
lemma box231 : grid (((((tiles.drop 59).take 69).drop 37).take 18).drop 9) ((tiles.take 57).take 3) = true := mergeL 4 box232 box233
lemma box227 : grid ((((tiles.drop 59).take 69).drop 37).take 18) ((tiles.take 57).take 3) = true := mergeL 9 box228 box231
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box236 : grid (((((tiles.drop 59).take 69).drop 37).take 18).take 9) (((tiles.take 57).drop 3).take 8) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box237 : grid (((((tiles.drop 59).take 69).drop 37).take 18).drop 9) (((tiles.take 57).drop 3).take 8) = true := by decide +kernel
lemma box235 : grid ((((tiles.drop 59).take 69).drop 37).take 18) (((tiles.take 57).drop 3).take 8) = true := mergeL 9 box236 box237
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box239 : grid (((((tiles.drop 59).take 69).drop 37).take 18).take 9) (((tiles.take 57).drop 3).drop 8) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box240 : grid (((((tiles.drop 59).take 69).drop 37).take 18).drop 9) (((tiles.take 57).drop 3).drop 8) = true := by decide +kernel
lemma box238 : grid ((((tiles.drop 59).take 69).drop 37).take 18) (((tiles.take 57).drop 3).drop 8) = true := mergeL 9 box239 box240
lemma box234 : grid ((((tiles.drop 59).take 69).drop 37).take 18) ((tiles.take 57).drop 3) = true := mergeR 8 box235 box238
lemma box226 : grid ((((tiles.drop 59).take 69).drop 37).take 18) (tiles.take 57) = true := mergeR 3 box227 box234
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box243 : grid (((((tiles.drop 59).take 69).drop 37).drop 18).take 9) ((tiles.take 57).take 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box244 : grid (((((tiles.drop 59).take 69).drop 37).drop 18).take 9) ((tiles.take 57).drop 4) = true := by decide +kernel
lemma box242 : grid (((((tiles.drop 59).take 69).drop 37).drop 18).take 9) (tiles.take 57) = true := mergeR 4 box243 box244
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box247 : grid ((((((tiles.drop 59).take 69).drop 37).drop 18).drop 9).take 2) ((tiles.take 57).take 6) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box248 : grid ((((((tiles.drop 59).take 69).drop 37).drop 18).drop 9).drop 2) ((tiles.take 57).take 6) = true := by decide +kernel
lemma box246 : grid (((((tiles.drop 59).take 69).drop 37).drop 18).drop 9) ((tiles.take 57).take 6) = true := mergeL 2 box247 box248
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box249 : grid (((((tiles.drop 59).take 69).drop 37).drop 18).drop 9) ((tiles.take 57).drop 6) = true := by decide +kernel
lemma box245 : grid (((((tiles.drop 59).take 69).drop 37).drop 18).drop 9) (tiles.take 57) = true := mergeR 6 box246 box249
lemma box241 : grid ((((tiles.drop 59).take 69).drop 37).drop 18) (tiles.take 57) = true := mergeL 9 box242 box245
lemma box225 : grid (((tiles.drop 59).take 69).drop 37) (tiles.take 57) = true := mergeL 18 box226 box241
lemma box203 : grid ((tiles.drop 59).take 69) (tiles.take 57) = true := mergeL 37 box204 box225
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box255 : grid ((((((tiles.drop 59).drop 69).take 29).take 13).take 8).take 5) ((tiles.take 57).take 14) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box256 : grid ((((((tiles.drop 59).drop 69).take 29).take 13).take 8).drop 5) ((tiles.take 57).take 14) = true := by decide +kernel
lemma box254 : grid (((((tiles.drop 59).drop 69).take 29).take 13).take 8) ((tiles.take 57).take 14) = true := mergeL 5 box255 box256
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box257 : grid (((((tiles.drop 59).drop 69).take 29).take 13).drop 8) ((tiles.take 57).take 14) = true := by decide +kernel
lemma box253 : grid ((((tiles.drop 59).drop 69).take 29).take 13) ((tiles.take 57).take 14) = true := mergeL 8 box254 box257
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box259 : grid (((((tiles.drop 59).drop 69).take 29).drop 13).take 5) ((tiles.take 57).take 14) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box260 : grid (((((tiles.drop 59).drop 69).take 29).drop 13).drop 5) ((tiles.take 57).take 14) = true := by decide +kernel
lemma box258 : grid ((((tiles.drop 59).drop 69).take 29).drop 13) ((tiles.take 57).take 14) = true := mergeL 5 box259 box260
lemma box252 : grid (((tiles.drop 59).drop 69).take 29) ((tiles.take 57).take 14) = true := mergeL 13 box253 box258
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box263 : grid (((tiles.drop 59).drop 69).take 29) ((((tiles.take 57).drop 14).take 31).take 15) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box264 : grid (((tiles.drop 59).drop 69).take 29) ((((tiles.take 57).drop 14).take 31).drop 15) = true := by decide +kernel
lemma box262 : grid (((tiles.drop 59).drop 69).take 29) (((tiles.take 57).drop 14).take 31) = true := mergeR 15 box263 box264
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box267 : grid ((((tiles.drop 59).drop 69).take 29).take 12) ((((tiles.take 57).drop 14).drop 31).take 3) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box268 : grid ((((tiles.drop 59).drop 69).take 29).drop 12) ((((tiles.take 57).drop 14).drop 31).take 3) = true := by decide +kernel
lemma box266 : grid (((tiles.drop 59).drop 69).take 29) ((((tiles.take 57).drop 14).drop 31).take 3) = true := mergeL 12 box267 box268
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box270 : grid (((tiles.drop 59).drop 69).take 29) (((((tiles.take 57).drop 14).drop 31).drop 3).take 5) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box271 : grid (((tiles.drop 59).drop 69).take 29) (((((tiles.take 57).drop 14).drop 31).drop 3).drop 5) = true := by decide +kernel
lemma box269 : grid (((tiles.drop 59).drop 69).take 29) ((((tiles.take 57).drop 14).drop 31).drop 3) = true := mergeR 5 box270 box271
lemma box265 : grid (((tiles.drop 59).drop 69).take 29) (((tiles.take 57).drop 14).drop 31) = true := mergeR 3 box266 box269
lemma box261 : grid (((tiles.drop 59).drop 69).take 29) ((tiles.take 57).drop 14) = true := mergeR 31 box262 box265
lemma box251 : grid (((tiles.drop 59).drop 69).take 29) (tiles.take 57) = true := mergeR 14 box252 box261
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box275 : grid (((((tiles.drop 59).drop 69).drop 29).take 15).take 6) ((tiles.take 57).take 5) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box276 : grid (((((tiles.drop 59).drop 69).drop 29).take 15).drop 6) ((tiles.take 57).take 5) = true := by decide +kernel
lemma box274 : grid ((((tiles.drop 59).drop 69).drop 29).take 15) ((tiles.take 57).take 5) = true := mergeL 6 box275 box276
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box278 : grid (((((tiles.drop 59).drop 69).drop 29).take 15).take 8) ((tiles.take 57).drop 5) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box280 : grid (((((tiles.drop 59).drop 69).drop 29).take 15).drop 8) (((tiles.take 57).drop 5).take 18) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box281 : grid (((((tiles.drop 59).drop 69).drop 29).take 15).drop 8) (((tiles.take 57).drop 5).drop 18) = true := by decide +kernel
lemma box279 : grid (((((tiles.drop 59).drop 69).drop 29).take 15).drop 8) ((tiles.take 57).drop 5) = true := mergeR 18 box280 box281
lemma box277 : grid ((((tiles.drop 59).drop 69).drop 29).take 15) ((tiles.take 57).drop 5) = true := mergeL 8 box278 box279
lemma box273 : grid ((((tiles.drop 59).drop 69).drop 29).take 15) (tiles.take 57) = true := mergeR 5 box274 box277
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box285 : grid ((((((tiles.drop 59).drop 69).drop 29).drop 15).take 10).take 7) ((tiles.take 57).take 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box286 : grid ((((((tiles.drop 59).drop 69).drop 29).drop 15).take 10).drop 7) ((tiles.take 57).take 4) = true := by decide +kernel
lemma box284 : grid (((((tiles.drop 59).drop 69).drop 29).drop 15).take 10) ((tiles.take 57).take 4) = true := mergeL 7 box285 box286
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box287 : grid (((((tiles.drop 59).drop 69).drop 29).drop 15).take 10) ((tiles.take 57).drop 4) = true := by decide +kernel
lemma box283 : grid (((((tiles.drop 59).drop 69).drop 29).drop 15).take 10) (tiles.take 57) = true := mergeR 4 box284 box287
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box290 : grid ((((((tiles.drop 59).drop 69).drop 29).drop 15).drop 10).take 3) ((tiles.take 57).take 8) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box291 : grid ((((((tiles.drop 59).drop 69).drop 29).drop 15).drop 10).take 3) ((tiles.take 57).drop 8) = true := by decide +kernel
lemma box289 : grid ((((((tiles.drop 59).drop 69).drop 29).drop 15).drop 10).take 3) (tiles.take 57) = true := mergeR 8 box290 box291
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box293 : grid ((((((tiles.drop 59).drop 69).drop 29).drop 15).drop 10).drop 3) ((tiles.take 57).take 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box294 : grid ((((((tiles.drop 59).drop 69).drop 29).drop 15).drop 10).drop 3) ((tiles.take 57).drop 4) = true := by decide +kernel
lemma box292 : grid ((((((tiles.drop 59).drop 69).drop 29).drop 15).drop 10).drop 3) (tiles.take 57) = true := mergeR 4 box293 box294
lemma box288 : grid (((((tiles.drop 59).drop 69).drop 29).drop 15).drop 10) (tiles.take 57) = true := mergeL 3 box289 box292
lemma box282 : grid ((((tiles.drop 59).drop 69).drop 29).drop 15) (tiles.take 57) = true := mergeL 10 box283 box288
lemma box272 : grid (((tiles.drop 59).drop 69).drop 29) (tiles.take 57) = true := mergeL 15 box273 box282
lemma box250 : grid ((tiles.drop 59).drop 69) (tiles.take 57) = true := mergeL 29 box251 box272
lemma box202 : grid (tiles.drop 59) (tiles.take 57) = true := mergeL 69 box203 box250
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box301 : grid (tiles.drop 59) (((((((tiles.drop 57).take 69).take 37).take 18).take 9).take 5).take 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box302 : grid (tiles.drop 59) (((((((tiles.drop 57).take 69).take 37).take 18).take 9).take 5).drop 2) = true := by decide +kernel
lemma box300 : grid (tiles.drop 59) ((((((tiles.drop 57).take 69).take 37).take 18).take 9).take 5) = true := mergeR 2 box301 box302
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box303 : grid (tiles.drop 59) ((((((tiles.drop 57).take 69).take 37).take 18).take 9).drop 5) = true := by decide +kernel
lemma box299 : grid (tiles.drop 59) (((((tiles.drop 57).take 69).take 37).take 18).take 9) = true := mergeR 5 box300 box303
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box306 : grid ((tiles.drop 59).take 81) ((((((tiles.drop 57).take 69).take 37).take 18).drop 9).take 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box307 : grid ((tiles.drop 59).drop 81) ((((((tiles.drop 57).take 69).take 37).take 18).drop 9).take 4) = true := by decide +kernel
lemma box305 : grid (tiles.drop 59) ((((((tiles.drop 57).take 69).take 37).take 18).drop 9).take 4) = true := mergeL 81 box306 box307
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box309 : grid ((tiles.drop 59).take 80) ((((((tiles.drop 57).take 69).take 37).take 18).drop 9).drop 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box310 : grid ((tiles.drop 59).drop 80) ((((((tiles.drop 57).take 69).take 37).take 18).drop 9).drop 4) = true := by decide +kernel
lemma box308 : grid (tiles.drop 59) ((((((tiles.drop 57).take 69).take 37).take 18).drop 9).drop 4) = true := mergeL 80 box309 box310
lemma box304 : grid (tiles.drop 59) (((((tiles.drop 57).take 69).take 37).take 18).drop 9) = true := mergeR 4 box305 box308
lemma box298 : grid (tiles.drop 59) ((((tiles.drop 57).take 69).take 37).take 18) = true := mergeR 9 box299 box304
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box313 : grid (((tiles.drop 59).take 79).take 37) ((((tiles.drop 57).take 69).take 37).drop 18) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box314 : grid (((tiles.drop 59).take 79).drop 37) ((((tiles.drop 57).take 69).take 37).drop 18) = true := by decide +kernel
lemma box312 : grid ((tiles.drop 59).take 79) ((((tiles.drop 57).take 69).take 37).drop 18) = true := mergeL 37 box313 box314
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box316 : grid ((tiles.drop 59).drop 79) (((((tiles.drop 57).take 69).take 37).drop 18).take 7) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box318 : grid (((tiles.drop 59).drop 79).take 19) (((((tiles.drop 57).take 69).take 37).drop 18).drop 7) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box319 : grid (((tiles.drop 59).drop 79).drop 19) (((((tiles.drop 57).take 69).take 37).drop 18).drop 7) = true := by decide +kernel
lemma box317 : grid ((tiles.drop 59).drop 79) (((((tiles.drop 57).take 69).take 37).drop 18).drop 7) = true := mergeL 19 box318 box319
lemma box315 : grid ((tiles.drop 59).drop 79) ((((tiles.drop 57).take 69).take 37).drop 18) = true := mergeR 7 box316 box317
lemma box311 : grid (tiles.drop 59) ((((tiles.drop 57).take 69).take 37).drop 18) = true := mergeL 79 box312 box315
lemma box297 : grid (tiles.drop 59) (((tiles.drop 57).take 69).take 37) = true := mergeR 18 box298 box311
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box324 : grid ((((tiles.drop 59).take 81).take 62).take 31) ((((tiles.drop 57).take 69).drop 37).take 14) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box325 : grid ((((tiles.drop 59).take 81).take 62).drop 31) ((((tiles.drop 57).take 69).drop 37).take 14) = true := by decide +kernel
lemma box323 : grid (((tiles.drop 59).take 81).take 62) ((((tiles.drop 57).take 69).drop 37).take 14) = true := mergeL 31 box324 box325
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box327 : grid (((tiles.drop 59).take 81).drop 62) (((((tiles.drop 57).take 69).drop 37).take 14).take 8) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box328 : grid (((tiles.drop 59).take 81).drop 62) (((((tiles.drop 57).take 69).drop 37).take 14).drop 8) = true := by decide +kernel
lemma box326 : grid (((tiles.drop 59).take 81).drop 62) ((((tiles.drop 57).take 69).drop 37).take 14) = true := mergeR 8 box327 box328
lemma box322 : grid ((tiles.drop 59).take 81) ((((tiles.drop 57).take 69).drop 37).take 14) = true := mergeL 62 box323 box326
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box330 : grid ((tiles.drop 59).drop 81) (((((tiles.drop 57).take 69).drop 37).take 14).take 8) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box331 : grid ((tiles.drop 59).drop 81) (((((tiles.drop 57).take 69).drop 37).take 14).drop 8) = true := by decide +kernel
lemma box329 : grid ((tiles.drop 59).drop 81) ((((tiles.drop 57).take 69).drop 37).take 14) = true := mergeR 8 box330 box331
lemma box321 : grid (tiles.drop 59) ((((tiles.drop 57).take 69).drop 37).take 14) = true := mergeL 81 box322 box329
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box335 : grid ((((tiles.drop 59).take 80).take 34).take 23) ((((tiles.drop 57).take 69).drop 37).drop 14) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box336 : grid ((((tiles.drop 59).take 80).take 34).drop 23) ((((tiles.drop 57).take 69).drop 37).drop 14) = true := by decide +kernel
lemma box334 : grid (((tiles.drop 59).take 80).take 34) ((((tiles.drop 57).take 69).drop 37).drop 14) = true := mergeL 23 box335 box336
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box338 : grid ((((tiles.drop 59).take 80).drop 34).take 23) ((((tiles.drop 57).take 69).drop 37).drop 14) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box339 : grid ((((tiles.drop 59).take 80).drop 34).drop 23) ((((tiles.drop 57).take 69).drop 37).drop 14) = true := by decide +kernel
lemma box337 : grid (((tiles.drop 59).take 80).drop 34) ((((tiles.drop 57).take 69).drop 37).drop 14) = true := mergeL 23 box338 box339
lemma box333 : grid ((tiles.drop 59).take 80) ((((tiles.drop 57).take 69).drop 37).drop 14) = true := mergeL 34 box334 box337
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box342 : grid ((tiles.drop 59).drop 80) ((((((tiles.drop 57).take 69).drop 37).drop 14).take 9).take 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box343 : grid ((tiles.drop 59).drop 80) ((((((tiles.drop 57).take 69).drop 37).drop 14).take 9).drop 2) = true := by decide +kernel
lemma box341 : grid ((tiles.drop 59).drop 80) (((((tiles.drop 57).take 69).drop 37).drop 14).take 9) = true := mergeR 2 box342 box343
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box345 : grid (((tiles.drop 59).drop 80).take 11) (((((tiles.drop 57).take 69).drop 37).drop 14).drop 9) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box346 : grid (((tiles.drop 59).drop 80).drop 11) (((((tiles.drop 57).take 69).drop 37).drop 14).drop 9) = true := by decide +kernel
lemma box344 : grid ((tiles.drop 59).drop 80) (((((tiles.drop 57).take 69).drop 37).drop 14).drop 9) = true := mergeL 11 box345 box346
lemma box340 : grid ((tiles.drop 59).drop 80) ((((tiles.drop 57).take 69).drop 37).drop 14) = true := mergeR 9 box341 box344
lemma box332 : grid (tiles.drop 59) ((((tiles.drop 57).take 69).drop 37).drop 14) = true := mergeL 80 box333 box340
lemma box320 : grid (tiles.drop 59) (((tiles.drop 57).take 69).drop 37) = true := mergeR 14 box321 box332
lemma box296 : grid (tiles.drop 59) ((tiles.drop 57).take 69) = true := mergeR 37 box297 box320
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box352 : grid ((tiles.drop 59).take 79) ((((((tiles.drop 57).drop 69).take 29).take 11).take 7).take 5) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box353 : grid ((tiles.drop 59).take 79) ((((((tiles.drop 57).drop 69).take 29).take 11).take 7).drop 5) = true := by decide +kernel
lemma box351 : grid ((tiles.drop 59).take 79) (((((tiles.drop 57).drop 69).take 29).take 11).take 7) = true := mergeR 5 box352 box353
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box354 : grid ((tiles.drop 59).take 79) (((((tiles.drop 57).drop 69).take 29).take 11).drop 7) = true := by decide +kernel
lemma box350 : grid ((tiles.drop 59).take 79) ((((tiles.drop 57).drop 69).take 29).take 11) = true := mergeR 7 box351 box354
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box357 : grid ((((tiles.drop 59).take 79).take 33).take 23) ((((tiles.drop 57).drop 69).take 29).drop 11) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box358 : grid ((((tiles.drop 59).take 79).take 33).drop 23) ((((tiles.drop 57).drop 69).take 29).drop 11) = true := by decide +kernel
lemma box356 : grid (((tiles.drop 59).take 79).take 33) ((((tiles.drop 57).drop 69).take 29).drop 11) = true := mergeL 23 box357 box358
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box360 : grid ((((tiles.drop 59).take 79).drop 33).take 23) ((((tiles.drop 57).drop 69).take 29).drop 11) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box361 : grid ((((tiles.drop 59).take 79).drop 33).drop 23) ((((tiles.drop 57).drop 69).take 29).drop 11) = true := by decide +kernel
lemma box359 : grid (((tiles.drop 59).take 79).drop 33) ((((tiles.drop 57).drop 69).take 29).drop 11) = true := mergeL 23 box360 box361
lemma box355 : grid ((tiles.drop 59).take 79) ((((tiles.drop 57).drop 69).take 29).drop 11) = true := mergeL 33 box356 box359
lemma box349 : grid ((tiles.drop 59).take 79) (((tiles.drop 57).drop 69).take 29) = true := mergeR 11 box350 box355
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box364 : grid (((tiles.drop 59).drop 79).take 12) ((((tiles.drop 57).drop 69).take 29).take 10) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box366 : grid ((((tiles.drop 59).drop 79).drop 12).take 1) ((((tiles.drop 57).drop 69).take 29).take 10) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box367 : grid ((((tiles.drop 59).drop 79).drop 12).drop 1) ((((tiles.drop 57).drop 69).take 29).take 10) = true := by decide +kernel
lemma box365 : grid (((tiles.drop 59).drop 79).drop 12) ((((tiles.drop 57).drop 69).take 29).take 10) = true := mergeL 1 box366 box367
lemma box363 : grid ((tiles.drop 59).drop 79) ((((tiles.drop 57).drop 69).take 29).take 10) = true := mergeL 12 box364 box365
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box370 : grid ((tiles.drop 59).drop 79) ((((((tiles.drop 57).drop 69).take 29).drop 10).take 9).take 2) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box371 : grid ((tiles.drop 59).drop 79) ((((((tiles.drop 57).drop 69).take 29).drop 10).take 9).drop 2) = true := by decide +kernel
lemma box369 : grid ((tiles.drop 59).drop 79) (((((tiles.drop 57).drop 69).take 29).drop 10).take 9) = true := mergeR 2 box370 box371
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box372 : grid ((tiles.drop 59).drop 79) (((((tiles.drop 57).drop 69).take 29).drop 10).drop 9) = true := by decide +kernel
lemma box368 : grid ((tiles.drop 59).drop 79) ((((tiles.drop 57).drop 69).take 29).drop 10) = true := mergeR 9 box369 box372
lemma box362 : grid ((tiles.drop 59).drop 79) (((tiles.drop 57).drop 69).take 29) = true := mergeR 10 box363 box368
lemma box348 : grid (tiles.drop 59) (((tiles.drop 57).drop 69).take 29) = true := mergeL 79 box349 box362
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box377 : grid (((tiles.drop 59).take 81).take 67) (((((tiles.drop 57).drop 69).drop 29).take 15).take 7) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box378 : grid (((tiles.drop 59).take 81).drop 67) (((((tiles.drop 57).drop 69).drop 29).take 15).take 7) = true := by decide +kernel
lemma box376 : grid ((tiles.drop 59).take 81) (((((tiles.drop 57).drop 69).drop 29).take 15).take 7) = true := mergeL 67 box377 box378
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box380 : grid ((tiles.drop 59).drop 81) ((((((tiles.drop 57).drop 69).drop 29).take 15).take 7).take 4) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box381 : grid ((tiles.drop 59).drop 81) ((((((tiles.drop 57).drop 69).drop 29).take 15).take 7).drop 4) = true := by decide +kernel
lemma box379 : grid ((tiles.drop 59).drop 81) (((((tiles.drop 57).drop 69).drop 29).take 15).take 7) = true := mergeR 4 box380 box381
lemma box375 : grid (tiles.drop 59) (((((tiles.drop 57).drop 69).drop 29).take 15).take 7) = true := mergeL 81 box376 box379
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box383 : grid ((tiles.drop 59).take 80) (((((tiles.drop 57).drop 69).drop 29).take 15).drop 7) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box385 : grid (((tiles.drop 59).drop 80).take 11) (((((tiles.drop 57).drop 69).drop 29).take 15).drop 7) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box386 : grid (((tiles.drop 59).drop 80).drop 11) (((((tiles.drop 57).drop 69).drop 29).take 15).drop 7) = true := by decide +kernel
lemma box384 : grid ((tiles.drop 59).drop 80) (((((tiles.drop 57).drop 69).drop 29).take 15).drop 7) = true := mergeL 11 box385 box386
lemma box382 : grid (tiles.drop 59) (((((tiles.drop 57).drop 69).drop 29).take 15).drop 7) = true := mergeL 80 box383 box384
lemma box374 : grid (tiles.drop 59) ((((tiles.drop 57).drop 69).drop 29).take 15) = true := mergeR 7 box375 box382
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box390 : grid ((tiles.drop 59).take 69) ((((((tiles.drop 57).drop 69).drop 29).drop 15).take 12).take 6) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box391 : grid ((tiles.drop 59).take 69) ((((((tiles.drop 57).drop 69).drop 29).drop 15).take 12).drop 6) = true := by decide +kernel
lemma box389 : grid ((tiles.drop 59).take 69) (((((tiles.drop 57).drop 69).drop 29).drop 15).take 12) = true := mergeR 6 box390 box391
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box393 : grid (((tiles.drop 59).drop 69).take 30) (((((tiles.drop 57).drop 69).drop 29).drop 15).take 12) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box394 : grid (((tiles.drop 59).drop 69).drop 30) (((((tiles.drop 57).drop 69).drop 29).drop 15).take 12) = true := by decide +kernel
lemma box392 : grid ((tiles.drop 59).drop 69) (((((tiles.drop 57).drop 69).drop 29).drop 15).take 12) = true := mergeL 30 box393 box394
lemma box388 : grid (tiles.drop 59) (((((tiles.drop 57).drop 69).drop 29).drop 15).take 12) = true := mergeL 69 box389 box392
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box397 : grid ((tiles.drop 59).take 70) ((((((tiles.drop 57).drop 69).drop 29).drop 15).drop 12).take 6) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box398 : grid ((tiles.drop 59).take 70) ((((((tiles.drop 57).drop 69).drop 29).drop 15).drop 12).drop 6) = true := by decide +kernel
lemma box396 : grid ((tiles.drop 59).take 70) (((((tiles.drop 57).drop 69).drop 29).drop 15).drop 12) = true := mergeR 6 box397 box398
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box400 : grid (((tiles.drop 59).drop 70).take 22) (((((tiles.drop 57).drop 69).drop 29).drop 15).drop 12) = true := by decide +kernel
set_option maxHeartbeats 1600000000 in
set_option maxRecDepth 8192 in
lemma box401 : grid (((tiles.drop 59).drop 70).drop 22) (((((tiles.drop 57).drop 69).drop 29).drop 15).drop 12) = true := by decide +kernel
lemma box399 : grid ((tiles.drop 59).drop 70) (((((tiles.drop 57).drop 69).drop 29).drop 15).drop 12) = true := mergeL 22 box400 box401
lemma box395 : grid (tiles.drop 59) (((((tiles.drop 57).drop 69).drop 29).drop 15).drop 12) = true := mergeL 70 box396 box399
lemma box387 : grid (tiles.drop 59) ((((tiles.drop 57).drop 69).drop 29).drop 15) = true := mergeR 12 box388 box395
lemma box373 : grid (tiles.drop 59) (((tiles.drop 57).drop 69).drop 29) = true := mergeR 15 box374 box387
lemma box347 : grid (tiles.drop 59) ((tiles.drop 57).drop 69) = true := mergeR 29 box348 box373
lemma box295 : grid (tiles.drop 59) (tiles.drop 57) = true := mergeR 69 box296 box347
lemma box201 : grid (tiles.drop 59) tiles = true := mergeR 57 box202 box295
lemma box1 : grid tiles tiles = true := mergeL 59 box2 box201

lemma inspect_ok (g : Lax f a b) (d : Describes w f a b) {t : ℕ}
    (pt : P f a b = t) (h : inspect w t (inList tiles) = true) :
    ∃ s ∈ tiles, Fits s f a b := by
  have m := (posA f g.link.1).trans g.start
  have n := (posB f g.link.1).trans g.stop
  let L := (f a).toNat
  let R := (f b).toNat
  obtain ⟨u,hu,lu,el,bl⟩ := seed (N:=nodes w) (q:=Node.u) (show 1 ≤ L by omega)
  obtain ⟨v,hv,rv,er,br⟩ := seed (N:=nodes w) (q:=Node.v) (show 1 ≤ R by omega)
  obtain ⟨hs,hp⟩ := can_ok g d (show f a=L by omega) (show f b=R by omega) pt lu rv el er bl br
  unfold inspect at h
  simp only [List.all_eq_true] at h
  have step := h u hu v hv
  simp only [hp,Bool.not_true,Bool.false_or,inList,List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at step
  obtain ⟨s,hs',-,rfl⟩ := step
  exact ⟨_,hs',hs⟩

lemma guard_ok {s t : Span} {h : ℕ} (g : Lax f a b)
    (ap : a < p) (pb : p < b) (ds : Fits s f a p) (dt : Fits t f p b)
    (he : f p = h) : guard s t h = true := by
  have L := g.start
  have R := g.stop
  rw [peelA f g.link.1,show mark f a b = 1 by simp [mark,g.link]] at L
  rw [peelB f g.link.1,show mark f a b = 1 by simp [mark,g.link]] at R
  have lp := leA f a (show p ≤ b-1 by omega)
  have rp := leB f b (show a+1 ≤ p by omega)
  have lx := ds.left
  have ry := dt.right
  have ll := ds.hi
  have rr := dt.hiR
  rw [guard,decide_eq_true_eq]
  refine ⟨by omega,by omega,?_⟩
  by_cases el : s.l' = 0
  · exact Or.inl el
  by_cases er : t.r' = 0
  · exact Or.inr (Or.inl er)
  right;right
  have len := ds.word.len
  have len' := dt.word.len
  have c := g.link.2 p (mem_Ioo.mpr ⟨ap,pb⟩)
  unfold below at c
  have bound := c.trans (add_le_add
    (mul_le_mul_of_nonneg_right (show f a ≤ ((s.l'-1:ℕ):ℤ) by omega) (by omega))
    (mul_le_mul_of_nonneg_right (show f b ≤ ((t.r'-1:ℕ):ℤ) by omega) (by omega)))
  rw [he,show b-a = ((s.w.length+1+(t.w.length+1):ℕ):ℤ) by omega,
    show b-p = ((t.w.length+1:ℕ):ℤ) by omega,show p-a=((s.w.length+1:ℕ):ℤ) by omega] at bound
  exact_mod_cast bound


lemma classify (sat : grid tiles tiles = true) {a b : ℤ}
    (g : Lax f a b) (hp : P f a b ≤ 1) : ∃ s ∈ tiles, Fits s f a b := by
  have ab := g.link.1
  by_cases u : b = a+1
  · have d : Describes [] f a b := ⟨by simp; omega,by simp⟩
    exact inspect_ok g d (t:=0) (by rw [P_base f u];rfl) (by decide +kernel)
  obtain ⟨p,pm,va,vb,c⟩ := upper_split g.link (by omega)
  obtain ⟨ap,pb⟩ := mem_Ioo.mp pm
  have left := g.part le_rfl pb.le va
  have right := g.part ap.le le_rfl vb
  have pe := P_split va vb ap pb c
  have pn := nnP left
  have qn := nnP right
  have up := g.good p (mem_Icc.mpr ⟨ap.le,pb.le⟩)
  obtain ⟨s,sl,ds⟩ := classify sat left (by omega)
  obtain ⟨t,tl,dt⟩ := classify sat right (by omega)
  let q := (f p - B f a p - A f p b).toNat
  let h := s.y + t.x + q
  have sy := ds.right
  have tx := dt.left
  have hs := ds.lev
  have ht := dt.lev
  have fp : f p = (h:ℤ) := by omega
  have qp : s.p + t.p + q ≤ 1 := by omega
  have pq : P f a b = ((s.p+t.p+q:ℕ):ℤ) := by omega
  have l : okAt s.r s.r' h = true := by
    rw [okAt,decide_eq_true_eq]
    have := ds.loR
    have := ds.hiR
    omega
  have r : okAt t.l t.l' h = true := by
    rw [okAt,decide_eq_true_eq]
    have := dt.lo
    have := dt.hi
    omega
  simp only [grid,List.all_eq_true,pairCheck,List.mem_range] at sat
  have pass := sat s sl t tl q (by omega)
  have hq : decide (s.p+t.p+q ≤ 1) = true := decide_eq_true qp
  have gu := guard_ok g ap pb ds dt fp
  unfold h at l r gu
  simp only [hq,l,r,gu,Bool.true_and,Bool.not_true,Bool.false_or] at pass
  exact inspect_ok g (joinDesc ds.word dt.word fp) pq pass
termination_by (b-a).toNat
decreasing_by all_goals omega

lemma weightDesc (d : Describes w f a b) :
    ∑ i ∈ Ioo a b, f i = (w.sum:ℤ) := by
  have eq : (ids w).map (ht w) = w := by
    apply List.ext_getElem
    · simp [ids]
    · intro i hi hj
      simp [ids,ht,hj]
  rw [map_sums (ht w) f a b d.len d.val,eq]

def clean (s : Span) := decide
  (s.w.sum + s.x + s.y = 4*s.w.length + 2 + 2*s.p)

lemma Fits.clean {s : Span} (g : Fits s f a b) (e : Block f a b) : clean s = true := by
  have h := totalBlock e
  rw [endpoints f e.link.1,weightDesc g.word,g.left,g.right,g.lev] at h
  rw [SkylineDensity.clean,decide_eq_true_eq]
  have := g.word.len
  omega

def admiss (s : Span) (l h : ℕ) := okAt s.l s.l' l && okAt s.r s.r' h
lemma Fits.admiss {s : Span} (g : Fits s f a b) {l h : ℕ}
    (ha : f a = l) (hb : f b = h) : admiss s l h = true := by
  simp only [SkylineDensity.admiss,okAt,Bool.and_eq_true,decide_eq_true_eq]
  have := g.lo
  have := g.loR
  have := g.hi
  have := g.hiR
  omega
/- Bounds on an ascending arm. Each state gives a height, free
degree, upper bounds on score and outgoing slope, length information
and a flag to recognize the exceptional prefix. -/

structure Level where
  c : ℕ
  h : ℕ
  x : ℕ
  k : ℤ
  u : ℕ
  v : ℕ
  l : ℕ
  r : ℤ
  flag : ℕ

def safe (s : Level) :=
  decide (s.h ≤ 7 ∧ s.k ≤ s.c ∧
    (s.k = s.c → s.h = 7 ∧ s.x = 3 ∧ 8*s.u ≤ s.v ∧
      s.l = s.c+9 ∧ s.r = (s.c:ℤ)+9) ∧
    (s.k+1 ≥ (s.c:ℤ) → s.h=7 → s.x=3 → 8 ≤ s.l ∧ s.r ≤ 14 ∧ 0 ≤ s.r))

def contains (t s : Level) : Bool :=
  t.c == s.c && t.h == s.h && t.x == s.x && t.flag == s.flag &&
  decide (s.k ≤ t.k ∧ (t.v = 0 ∨ (s.v ≠ 0 ∧ s.u*t.v ≤ t.u*s.v)) ∧ t.l ≤ s.l ∧
    (t.r < 0 ∨ (0 ≤ s.r ∧ s.r ≤ t.r)))

def elevate (s : Level) (b : Span) (h : ℕ) :=
  let m := b.w.length+1
  Level.mk s.c h (h-b.y) (s.k+1-b.p) (h-s.h) m (s.l+m)
    (if s.r < 0 then -1 else s.r+m) (if s.flag=1 ∧ m=2 ∧ h=4 then 2 else 0)

def hardRise (s : Level) (h y : ℕ) :=
  let d := h-s.h
  let prev := decide (s.v ≠ 0 ∧ 2*s.u ≤ d*s.v)
  Level.mk s.c h (h-y) (s.k-1) (if prev then s.u else d) (if prev then s.v else 2)
    0 (-1) 0

def first (c h : ℕ) :=
  Level.mk c h h 1 200 0 0 0 (if c=4 ∧ h=2 then 1 else 0)

def states : List Level := [
⟨4,2,2,1,200,0,0,0,1⟩,
⟨4,3,0,0,1,2,0,-1,0⟩,
⟨4,3,1,0,1,2,0,-1,0⟩,
⟨4,3,1,2,1,2,2,2,0⟩,
⟨4,3,3,1,200,0,0,0,0⟩,
⟨4,4,0,0,1,1,0,-1,0⟩,
⟨4,4,1,0,1,1,0,-1,0⟩,
⟨4,4,1,1,1,3,3,3,0⟩,
⟨4,4,2,0,1,1,0,-1,0⟩,
⟨4,4,2,2,1,1,2,2,2⟩,
⟨4,4,4,1,200,0,0,0,0⟩,
⟨4,5,0,0,3,2,0,-1,0⟩,
⟨4,5,0,1,1,2,0,-1,0⟩,
⟨4,5,1,0,3,2,0,-1,0⟩,
⟨4,5,1,1,1,2,0,-1,0⟩,
⟨4,5,1,2,1,4,6,6,0⟩,
⟨4,5,2,0,3,2,0,-1,0⟩,
⟨4,5,2,1,1,2,0,-1,0⟩,
⟨4,5,2,2,1,2,4,4,0⟩,
⟨4,5,2,2,1,1,3,3,0⟩,
⟨4,5,3,0,3,2,0,-1,0⟩,
⟨4,5,3,1,1,2,0,-1,0⟩,
⟨4,5,3,2,3,2,2,2,0⟩,
⟨4,5,5,1,200,0,0,0,0⟩,
⟨4,6,0,1,1,1,0,-1,0⟩,
⟨4,6,1,1,1,1,0,-1,0⟩,
⟨4,6,1,2,1,6,8,8,0⟩,
⟨4,6,1,2,1,6,9,9,0⟩,
⟨4,6,1,2,1,6,10,10,0⟩,
⟨4,6,2,1,1,1,0,-1,0⟩,
⟨4,6,2,2,1,6,6,-1,0⟩,
⟨4,6,2,2,1,5,7,7,0⟩,
⟨4,6,2,2,1,2,6,6,0⟩,
⟨4,6,2,2,1,1,4,4,0⟩,
⟨4,6,2,3,1,6,8,8,0⟩,
⟨4,6,3,1,1,1,0,-1,0⟩,
⟨4,6,3,2,1,4,4,-1,0⟩,
⟨4,6,3,2,1,3,5,5,0⟩,
⟨4,6,3,2,3,4,4,4,0⟩,
⟨4,6,3,2,4,3,3,3,0⟩,
⟨4,6,3,3,1,4,6,6,0⟩,
⟨4,6,4,1,1,1,0,-1,0⟩,
⟨4,6,4,2,2,1,2,2,0⟩,
⟨4,6,4,3,1,2,5,5,0⟩,
⟨4,6,5,1,1,1,1,-1,0⟩,
⟨4,6,6,1,200,0,0,0,0⟩,
⟨4,7,0,2,1,2,0,-1,0⟩,
⟨4,7,1,2,1,2,0,-1,0⟩,
⟨4,7,1,3,1,10,18,18,0⟩,
⟨4,7,2,2,1,2,0,-1,0⟩,
⟨4,7,2,3,1,8,14,14,0⟩,
⟨4,7,2,3,1,7,13,13,0⟩,
⟨4,7,3,2,1,2,0,-1,0⟩,
⟨4,7,3,2,3,4,6,6,0⟩,
⟨4,7,3,2,5,4,4,4,0⟩,
⟨4,7,3,3,1,6,12,12,0⟩,
⟨4,7,3,3,1,5,10,10,0⟩,
⟨4,7,3,3,1,5,11,11,0⟩,
⟨4,7,3,3,1,3,8,8,0⟩,
⟨4,7,3,4,1,8,13,13,0⟩,
⟨4,7,4,2,1,2,0,-1,0⟩,
⟨4,7,4,2,2,3,5,5,0⟩,
⟨4,7,4,2,1,1,4,4,0⟩,
⟨4,7,4,2,5,3,3,3,0⟩,
⟨4,7,4,3,1,6,11,11,0⟩,
⟨4,7,4,3,1,4,7,7,0⟩,
⟨4,7,4,3,1,4,8,8,0⟩,
⟨4,7,4,3,1,4,9,9,0⟩,
⟨4,7,4,3,1,2,6,6,0⟩,
⟨4,7,5,2,1,2,0,-1,0⟩,
⟨4,7,5,2,5,2,2,2,0⟩,
⟨4,7,5,3,1,2,6,6,0⟩,
⟨5,1,1,1,200,0,0,0,0⟩,
⟨5,2,1,2,1,1,1,1,0⟩,
⟨5,2,2,1,200,0,0,0,0⟩,
⟨5,3,0,0,1,2,0,-1,0⟩,
⟨5,3,1,0,1,2,0,-1,0⟩,
⟨5,3,1,2,1,2,2,2,0⟩,
⟨5,3,2,2,2,1,1,1,0⟩,
⟨5,3,3,1,200,0,0,0,0⟩,
⟨5,4,0,0,1,1,0,-1,0⟩,
⟨5,4,0,1,1,2,0,-1,0⟩,
⟨5,4,1,0,1,1,0,-1,0⟩,
⟨5,4,1,1,1,2,0,-1,0⟩,
⟨5,4,1,3,1,3,4,4,0⟩,
⟨5,4,2,0,1,1,0,-1,0⟩,
⟨5,4,2,1,1,2,0,-1,0⟩,
⟨5,4,2,2,1,1,2,2,0⟩,
⟨5,4,2,3,1,2,3,3,0⟩,
⟨5,4,3,2,3,1,1,1,0⟩,
⟨5,4,4,1,200,0,0,0,0⟩,
⟨5,5,0,1,1,1,0,-1,0⟩,
⟨5,5,0,2,1,2,0,-1,0⟩,
⟨5,5,1,1,1,1,0,-1,0⟩,
⟨5,5,1,2,1,2,0,-1,0⟩,
⟨5,5,1,3,1,4,7,7,0⟩,
⟨5,5,2,1,1,1,0,-1,0⟩,
⟨5,5,2,2,1,2,0,-1,0⟩,
⟨5,5,2,2,1,1,3,3,0⟩,
⟨5,5,2,3,1,4,5,5,0⟩,
⟨5,5,2,3,2,3,4,4,0⟩,
⟨5,5,3,1,1,1,0,-1,0⟩,
⟨5,5,3,2,1,2,0,-1,0⟩,
⟨5,5,3,2,3,2,2,2,0⟩,
⟨5,5,3,3,1,2,4,4,0⟩,
⟨5,5,3,3,1,1,3,3,0⟩,
⟨5,5,4,2,4,1,1,1,0⟩,
⟨5,5,5,1,200,0,0,0,0⟩,
⟨5,6,0,2,1,2,0,-1,0⟩,
⟨5,6,1,2,1,2,0,-1,0⟩,
⟨5,6,1,3,1,6,9,9,0⟩,
⟨5,6,1,3,1,6,10,10,0⟩,
⟨5,6,1,3,1,6,11,11,0⟩,
⟨5,6,2,2,1,2,0,-1,0⟩,
⟨5,6,2,2,1,1,4,4,0⟩,
⟨5,6,2,3,1,6,6,-1,0⟩,
⟨5,6,2,3,1,5,9,9,0⟩,
⟨5,6,2,3,1,4,7,7,0⟩,
⟨5,6,2,3,1,4,8,8,0⟩,
⟨5,6,2,4,1,6,9,9,0⟩,
⟨5,6,2,4,1,6,10,10,0⟩,
⟨5,6,3,2,1,2,0,-1,0⟩,
⟨5,6,3,2,4,3,3,3,0⟩,
⟨5,6,3,3,1,4,4,-1,0⟩,
⟨5,6,3,3,1,3,6,6,0⟩,
⟨5,6,3,3,1,3,7,7,0⟩,
⟨5,6,3,3,1,2,5,5,0⟩,
⟨5,6,3,3,1,1,4,4,0⟩,
⟨5,6,3,4,1,4,7,7,0⟩,
⟨5,6,3,4,1,4,8,8,0⟩,
⟨5,6,4,2,1,2,0,-1,0⟩,
⟨5,6,4,2,2,1,2,2,0⟩,
⟨5,6,4,3,1,2,5,5,0⟩,
⟨5,6,4,3,3,2,3,3,0⟩,
⟨5,6,4,4,1,2,6,6,0⟩,
⟨5,6,5,2,5,1,1,1,0⟩,
⟨5,7,0,3,1,2,0,-1,0⟩,
⟨5,7,1,3,1,2,0,-1,0⟩,
⟨5,7,1,4,1,10,19,19,0⟩,
⟨5,7,1,4,1,10,20,20,0⟩,
⟨5,7,2,3,1,2,0,-1,0⟩,
⟨5,7,2,4,1,8,16,16,0⟩,
⟨5,7,2,4,1,7,14,14,0⟩,
⟨5,7,2,4,1,7,15,15,0⟩,
⟨5,7,3,3,1,2,0,-1,0⟩,
⟨5,7,3,4,1,6,14,14,0⟩,
⟨5,7,3,4,1,5,11,11,0⟩,
⟨5,7,3,4,1,5,12,12,0⟩,
⟨5,7,3,4,1,5,13,13,0⟩,
⟨5,7,3,4,1,3,9,9,0⟩,
⟨5,7,3,4,1,3,10,10,0⟩,
⟨5,7,3,5,1,8,14,14,0⟩,
⟨5,7,4,3,1,2,0,-1,0⟩,
⟨5,7,4,3,2,3,6,6,0⟩,
⟨5,7,4,3,3,4,5,5,0⟩,
⟨5,7,4,3,4,3,4,4,0⟩,
⟨5,7,4,4,1,6,12,12,0⟩,
⟨5,7,4,4,1,4,8,8,0⟩,
⟨5,7,4,4,1,4,9,9,0⟩,
⟨5,7,4,4,1,4,10,10,0⟩,
⟨5,7,4,4,1,4,11,11,0⟩,
⟨5,7,4,4,1,2,7,7,0⟩,
⟨5,7,5,3,1,2,0,-1,0⟩]

def allowed (t : Level) :=
  if t.h ≤ 7 then
    decide (t.k+10 ≤ (t.c:ℤ)+t.h) || states.any (fun s => contains s t)
  else
    decide (t.k < t.c ∧ (t.k+1 < (t.c:ℤ) ∨ 2 < t.x ∨ 2*t.u ≤ t.v))

def chord (w : Word) (l h : ℕ) := (ids w).all fun i => decide (ht w i * (w.length+1) ≤ l * (w.length-i) + h * (i+1))

def permits (s : Level) (b : Span) :=
  (List.range 11).all fun h =>
    !(admiss b s.h h && (decide (8≤h) || chord b.w s.h h) && decide (s.h < h ∧ b.y ≤ h ∧
      (s.v = 0 ∨ (h-s.h)*s.v < s.u*(b.w.length+1)))) ||
      decide (s.flag=2 ∧ b.w.length+1=2 ∧ h=5) || allowed (elevate s b h)

def transitions (s : Level) :=
  safe s &&
  (tiles.all fun b => !(s.x==b.x && clean b) || permits s b) &&
  (decide (s.x < 2) || (List.range 8).all fun h => (List.range 8).all fun y =>
    !decide (s.h<h ∧ 2≤y ∧ y≤h) || allowed (hardRise s h y))

def tileFacts (b : Span) :=
  !clean b || (decide (b.r ≤ 8 ∧ b.y ≤ 7) &&
    decide ((b.l'=0 ∨ 8<b.l') → (b.r'=0 ∨ 8<b.r') →
      (b.p=0 ∧ b.x ≤ 2 ∧ b.w.length+1≤2 ∨ b.p=1 ∧ b.y≤4)) &&
    (!admiss b 7 7 || (decide (b.x=3 → b.p=0 → b.y=3 ∧ b.w.length+1=4) &&
      decide (b.y=3 → b.p=0 → b.x=3 ∧ b.w.length+1=4) &&
      decide (b.x=3 → b.y=3 → b.p=1 → b.w.length+1=3))))

lemma tiles_valid : tiles.all tileFacts = true := by decide +kernel

lemma first_valid : [4,5].all (fun c => (List.range 8).all fun h =>
    !decide (6-c ≤ h) || allowed (first c h)) = true := by decide +kernel

-- 遷移表を16行ずつ検証し、隣り合う区間の結果を結合する。
private lemma statesValidJoin (offset : ℕ)
    (chunk : ((states.drop offset).take 16).all transitions = true)
    (rest : (states.drop (offset + 16)).all transitions = true) :
    (states.drop offset).all transitions = true := by
  have rest' : ((states.drop offset).drop 16).all transitions = true := by
    simpa only [List.drop_drop, Nat.add_comm] using rest
  have combined : (((states.drop offset).take 16 ++
      (states.drop offset).drop 16).all transitions) = true := by
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨chunk, rest'⟩
  simpa only [List.take_append_drop] using combined

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 8192 in
private lemma statesValid0 : ((states.drop 0).take 16).all transitions = true :=
  by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 8192 in
private lemma statesValid16 : ((states.drop 16).take 16).all transitions = true :=
  by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 8192 in
private lemma statesValid32 : ((states.drop 32).take 16).all transitions = true :=
  by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 8192 in
private lemma statesValid48 : ((states.drop 48).take 16).all transitions = true :=
  by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 8192 in
private lemma statesValid64 : ((states.drop 64).take 16).all transitions = true :=
  by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 8192 in
private lemma statesValid80 : ((states.drop 80).take 16).all transitions = true :=
  by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 8192 in
private lemma statesValid96 : ((states.drop 96).take 16).all transitions = true :=
  by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 8192 in
private lemma statesValid112 : ((states.drop 112).take 16).all transitions = true :=
  by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 8192 in
private lemma statesValid128 : ((states.drop 128).take 16).all transitions = true :=
  by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 8192 in
private lemma statesValid144 : ((states.drop 144).take 16).all transitions = true :=
  by decide +kernel

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 8192 in
private lemma statesValidTail : (states.drop 160).all transitions = true := by decide +kernel

lemma states_valid : states.all transitions = true := by
  exact statesValidJoin 0 statesValid0 <|
    statesValidJoin 16 statesValid16 <|
    statesValidJoin 32 statesValid32 <|
    statesValidJoin 48 statesValid48 <|
    statesValidJoin 64 statesValid64 <|
    statesValidJoin 80 statesValid80 <|
    statesValidJoin 96 statesValid96 <|
    statesValidJoin 112 statesValid112 <|
    statesValidJoin 128 statesValid128 <|
    statesValidJoin 144 statesValid144 <|
    statesValidTail

def Early (f : Roof) (a : ℤ) : Prop :=
  f a = 2 ∧ f (a+1) = 2 ∧ f (a+2) = 4 ∧ f (a+3) = 2 ∧ f (a+4) = 5

def Label (f : Roof) (a r : ℤ) (i : ℕ) :=
  (i=1 → r=a ∧ f a=2) ∧ (i=2 → r=a+2 ∧ f a=2 ∧ f (a+1)=2 ∧ f (a+2)=4)

def Tracks (f : Roof) (a r : ℤ) (c : ℕ) (x k : ℤ) (t : ℚ) (s : Level) : Prop :=
  s.c=c ∧ f r=s.h ∧ x=s.x ∧ k ≤ s.k ∧ (s.v=0 ∨ t*s.v < s.u) ∧
    (s.l:ℤ) ≤ r-a ∧ (s.r < 0 ∨ r-a ≤ s.r) ∧ Label f a r s.flag

def Measure (f : Roof) (a r : ℤ) (c : ℕ) (x k : ℤ) (t : ℚ) : Prop :=
  if f r ≤ 7 then
    k + 10 ≤ (c:ℤ)+f r ∨ ∃ s ∈ states, Tracks f a r c x k t s
  else
    k < (c:ℤ) ∧ (k+1 < (c:ℤ) ∨ 2 < x ∨ 2*t < 1)

variable {r x : ℤ} {c : ℕ} {t : ℚ}

lemma stated {s : Level} (hs : s ∈ states) : transitions s = true :=
  List.all_eq_true.mp states_valid s hs

lemma facts {s : Level} (hs : s ∈ states) :
    s.h ≤ 7 ∧ s.k ≤ s.c ∧
    (s.k = s.c → s.h = 7 ∧ s.x = 3 ∧ 8*s.u ≤ s.v ∧ s.l = s.c+9 ∧ s.r=(s.c:ℤ)+9) ∧
    (s.k+1 ≥ (s.c:ℤ) → s.h=7 → s.x=3 → 8 ≤ s.l ∧ s.r ≤ 14 ∧ 0 ≤ s.r) := by
  have h := stated hs
  simp only [transitions,Bool.and_eq_true,safe,decide_eq_true_eq] at h
  exact h.1.1

lemma scaled_lt {s : Level} {v u : ℕ} (ts : s.v=0 ∨ t*s.v < s.u)
    (hv : v = 0 ∨ (s.v ≠ 0 ∧ s.u*v ≤ u*s.v)) : v=0 ∨ t*v < u := by
  rcases hv with hv|⟨nz,ne⟩
  · exact .inl hv
  rcases eq_or_ne v 0 with hv|hv
  · exact .inl hv
  have p : 0 < (s.v:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero nz
  have q : 0 < (v:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hv
  have m := mul_lt_mul_of_pos_right (ts.resolve_left nz) q
  have h : (s.u:ℚ)*v ≤ (u:ℚ)*s.v := by exact_mod_cast ne
  right
  apply (mul_lt_mul_iff_left₀ p).mp
  linarith

lemma measureOfAllowed {s : Level} (h : Tracks f a r c x k t s) (g : allowed s = true)
    (pos : 0 < s.u) : Measure f a r c x k t := by
  obtain ⟨sc,sh,sx,sk,st,lo,hi,fl⟩ := h
  unfold Measure
  unfold allowed at g
  split
  · rw [if_pos (show s.h ≤ 7 by omega)] at g
    simp only [Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at g
    rcases g with sm|⟨w,hw,good⟩
    · left;omega
    simp only [contains,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at good
    obtain ⟨⟨⟨⟨wc,wh⟩,wx⟩,wf⟩,wk,wt,wl,wr⟩ := good
    right
    exact ⟨w,hw,wc.trans sc,by omega,by omega,sk.trans wk,scaled_lt st wt,by omega,by omega,wf.symm ▸ fl⟩
  · rw [if_neg (show ¬s.h ≤ 7 by omega),decide_eq_true_eq] at g
    refine ⟨by omega,?_⟩
    rcases g.2 with small|big|sl
    · left;omega
    · right;left;omega
    right;right
    have hv : s.v ≠ 0 := by omega
    have vv : 0 < (s.v:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hv
    have uv : 2*(s.u:ℚ) ≤ s.v := by exact_mod_cast sl
    apply (mul_lt_mul_iff_left₀ vv).mp
    linarith [st.resolve_left hv]

lemma cap {a r : ℤ} (h : Measure f a r c x k t) :
    k ≤ c ∧ (k=c → f r=7 ∧ x=3 ∧ 2*t < 1 ∧ r-a=(c:ℤ)+9) ∧
    (k+1≥(c:ℤ) → f r=7 → x=3 → 8 ≤ r-a ∧ r-a ≤ 14) := by
  unfold Measure at h
  split at h
  · rcases h with h|⟨s,hs,sc,sh,sx,sk,st,lo,hi,-⟩
    · refine ⟨by omega,fun h => by omega,fun h => by omega⟩
    obtain ⟨-,m,eq,span⟩ := facts hs
    refine ⟨by omega,fun e => ?_,fun e r7 x3 => ?_⟩
    · obtain ⟨h7,h3,uv,ll,rr⟩ := eq (by omega)
      refine ⟨by omega,by omega,?_,by omega⟩
      have hv : s.v ≠ 0 := by
        intro v

        exact False.elim (by
          have z : states.all (fun q => decide (0 < q.u)) = true := by decide +kernel
          have q := of_decide_eq_true (List.all_eq_true.mp z s hs)
          omega)
      have vv : 0 < (s.v:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hv
      have uv' : 8*(s.u:ℚ) ≤ s.v := by exact_mod_cast uv
      apply (mul_lt_mul_iff_left₀ vv).mp
      linarith [st.resolve_left hv]
    · have z := span (by omega) (by omega) (by omega)
      omega
  · refine ⟨by omega,fun e => by omega,fun _ _ => by omega⟩

def RiseOK (f : Roof) (a b : ℤ) (t : ℚ) :=
  ∀ i ∈ Ico a b, t < slope f i b

lemma initMeasured (hc : c=4 ∨ c=5) (hh : 6-(c:ℤ) ≤ f a) (t : ℚ) :
    Measure f a a c (f a) 1 t := by
  by_cases h : f a ≤ 7
  · let z := (f a).toNat
    have hc' : c ∈ ([4,5] : List ℕ) := by simpa using hc
    have hv := List.all_eq_true.mp first_valid c hc'
    have av := List.all_eq_true.mp hv z (List.mem_range.mpr (by omega))
    simp only [decide_eq_true (show 6-c ≤ z by omega),Bool.not_true,Bool.false_or] at av
    refine measureOfAllowed (s:=first c z) ?_ av (by simp [first])
    simp only [Tracks,Label,first]
    split <;> simp [z] <;> omega
  · rw [Measure,if_neg h]
    exact ⟨by omega,Or.inl (by omega)⟩

lemma span_ge (g : Block f a b) (ng : 2 ≤ P f a b) :
    2 ≤ b-a ∧ 2 ≤ A f a b ∧ 2 ≤ B f a b := by
  have ab := g.link.1
  have ne : b ≠ a+1 := by intro eq;rw [P_base f eq] at ng;omega
  have la := posA f (show a < b-1 by omega)
  have rb := posB f (show a+1 < b by omega)
  rw [peelA f ab,peelB f ab,show mark f a b=1 by simp [mark,g.link]]
  omega

lemma span_two (g : Block f a b) (le : b-a=2) : f (a+1) = 2 := by
  have c := g.good (a+1) (by simp;omega)
  have v1 : V f a (a+1) := ⟨by omega,by simp⟩
  have v2 : V f (a+1) b := ⟨by omega,by intro i hi; simp at hi;omega⟩
  rw [peelB f (show a<a+1 by omega),peelA f (show a+1<b by omega),
    show b-1=a+1 by omega,selfB,selfA] at c
  simpa [mark,v1,v2] using c

lemma slope_eq (f : Roof) {a b : ℤ} (ab : a < b) :
    slope f a b * ((b:ℚ)-a) = ((f b:ℚ)-f a) := by
  exact div_mul_cancel₀ _ (sub_pos.mpr (show (a:ℚ)<b by exact_mod_cast ab)).ne'

lemma slope_nat {L H m : ℕ} (ab : a < b)
    (ha : f a=L) (hb : f b=H) (lt : f a<f b) (mm : b-a=m) :
    slope f a b * (m:ℚ) = ((H-L:ℕ):ℚ) := by
  have w := slope_eq f ab
  rw [ha,hb] at w
  rw [Nat.cast_sub (by omega)]
  have v : (m:ℚ) = b-(a:ℚ) := by exact_mod_cast mm.symm
  rw [v]
  simpa using w

lemma posSlope (ab : a < b) (fb : f a < f b) : 0 < slope f a b :=
  div_pos (sub_pos.mpr (by exact_mod_cast fb)) (sub_pos.mpr (by exact_mod_cast ab))

lemma putHard (ar : a < r) (gh : f a < f r) (g : Block f a r)
    (e : 2 ≤ P f a r) (tr : t < slope f a r)
    {s : Level} {z k : ℤ} (hs : s ∈ states)
    (pr : Tracks f z a c (A f a r) k (slope f a r) s)
    (endok : B f a r ≤ f r) (small : f r ≤ 7) :
    Measure f z r c (f r - B f a r) (k+1-P f a r) t := by
  obtain ⟨mm,ax,by'⟩ := span_ge g e
  obtain ⟨sc,ha,sx,sk,st,lo,hi,fl⟩ := pr
  let h := (f r).toNat
  let y := (B f a r).toNat
  have ok := stated hs
  simp only [transitions,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at ok
  have no : ¬s.x<2 := by omega
  have av := ok.2.resolve_left no h (by omega) y (by omega)
  have yes : decide (s.h<h ∧ 2≤y ∧ y≤h) = true := by
    rw [decide_eq_true_eq]
    omega
  simp only [yes,Bool.not_true,false_or,Bool.false_eq_true] at av
  have dd : 0 < h-s.h := by omega
  have uv : 0 < s.u := by
    have Z : states.all (fun q => decide (0 < q.u)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp Z _ hs)
  refine measureOfAllowed (s:=hardRise s h y) ?_ av (by simp [hardRise]; split <;> omega)
  simp only [Tracks,hardRise,Label]
  refine ⟨sc,by omega,by omega,by omega,?_,by omega,Or.inl (by decide),by simp⟩
  split
  · rename_i hp
    have p := of_decide_eq_true hp
    right
    exact (mul_lt_mul_of_pos_right tr (by exact_mod_cast Nat.pos_of_ne_zero p.1)).trans (st.resolve_left p.1)
  · right
    have eq := slope_nat (m:=(r-a).toNat) ar ha (show f r=h by omega) gh (by omega)
    have v : (2:ℚ) ≤ ((r-a).toNat:ℚ) := by exact_mod_cast (show 2 ≤ (r-a).toNat by omega)
    have lt := mul_le_mul_of_nonneg_left v (posSlope ar gh).le
    norm_num
    linarith

lemma chord_ok {L H : ℕ} (g : V f a r) (d : Describes w f a r)
    (ha : f a=L) (hr : f r=H) : chord w L H = true := by
  simp only [chord,ids,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  intro i hi
  have len := d.len
  have m := g.2 (a+i+1) (by simp;omega)
  unfold below at m
  rw [ha,hr,d.val i hi,show r-a=((w.length+1:ℕ):ℤ) by omega,
    show r-(a+i+1)=((w.length-i:ℕ):ℤ) by omega,
    show a+i+1-a=((i+1:ℕ):ℤ) by omega] at m
  exact_mod_cast m

lemma layout {s : Span} (hs : s ∈ tiles) (h : clean s = true) :
    (s.r ≤ 8 ∧ s.y ≤ 7) ∧
    ((s.l'=0 ∨ 8<s.l') → (s.r'=0 ∨ 8<s.r') →
      (s.p=0 ∧ s.x ≤ 2 ∧ s.w.length+1≤2 ∨ s.p=1 ∧ s.y≤4)) := by
  have q := List.all_eq_true.mp tiles_valid s hs
  simp only [tileFacts,h,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at q
  exact q.1

lemma transition {s : Level} {b : Span} (hs : s ∈ states) (hb : b ∈ tiles)
    (hb' : clean b = true) (sx : s.x = b.x) {h : ℕ} (maxh : h ≤ 10)
    (ha : admiss b s.h h = true) (ch : 8 ≤ h ∨ chord b.w s.h h = true)
    (gt : s.h<h) (hy : b.y≤h)
    (g : s.v=0 ∨ (h-s.h)*s.v < s.u*(b.w.length+1)) :
    (s.flag=2 ∧ b.w.length+1=2 ∧ h=5) ∨ allowed (elevate s b h) = true := by
  have ok := stated hs
  simp only [transitions,Bool.and_eq_true] at ok
  have p := List.all_eq_true.mp ok.1.2 b hb
  simp only [sx,hb',beq_self_eq_true,Bool.true_and,Bool.not_true,Bool.false_or] at p
  have q := List.all_eq_true.mp p h (List.mem_range.mpr <| show h<11 by omega)
  have y : decide (s.h < h ∧ b.y ≤ h ∧ (s.v = 0 ∨ (h-s.h)*s.v < s.u*(b.w.length+1))) = true :=
    decide_eq_true ⟨gt,hy,g⟩
  have w : (decide (8≤h) || chord b.w s.h h) = true := by simpa using ch
  simpa only [ha,w,y,Bool.true_and,Bool.not_true,Bool.false_or,Bool.or_eq_true,decide_eq_true_eq] using q

lemma putTile {b : Span} (ar : a < r) (gh : f a < f r) (g : Block f a r)
    (hb : b ∈ tiles) (fit : Fits b f a r)
    (tr : t < slope f a r) {s : Level} {z k : ℤ} (hs : s ∈ states)
    (pr : Tracks f z a c (A f a r) k (slope f a r) s)
    (endok : B f a r ≤ f r)
    (no : c=4 → z+4≤r → ¬ Early f z) :
    Measure f z r c (f r - B f a r) (k+1-P f a r) t := by
  obtain ⟨sc,ha,sx,sk,st,lo,hi,fl⟩ := pr
  have len := fit.word.len
  have mm : r-a=((b.w.length+1:ℕ):ℤ) := by omega
  have c' := fit.clean g
  obtain ⟨⟨rr,yy⟩,-⟩ := layout hb c'
  have ax := fit.left
  have by' := fit.right
  have pe := fit.lev
  let H := (f r).toNat
  have hr : f r=H := by omega
  let h := min 10 H
  have hu : s.h < h := by have := (facts hs).1; omega
  have yl : b.y ≤ h := by omega
  have le : admiss b s.h h = true := by
    have o := fit.admiss ha hr
    simp only [admiss,okAt,Bool.and_eq_true,decide_eq_true_eq] at o ⊢
    omega
  have ch : 8 ≤ h ∨ chord b.w s.h h = true := by
    by_cases ha' : 8 ≤ h
    · exact Or.inl ha'
    · exact Or.inr (chord_ok g.link fit.word ha (show f r=h by omega))
  have eq := slope_nat ar ha hr gh mm
  have pos : 0 < ((b.w.length+1:ℕ):ℚ) := by positivity
  have st' : s.v=0 ∨ (h-s.h)*s.v < s.u*(b.w.length+1) := by
    rcases st with e|st
    · exact Or.inl e
    right
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (show h-s.h ≤ H-s.h by omega))
    have m := mul_lt_mul_of_pos_right st pos
    have z' : ((H-s.h:ℕ):ℚ)*s.v < (s.u:ℚ)*((b.w.length+1:ℕ):ℚ) := by rw [← eq]; linarith
    exact_mod_cast z'
  have goal := transition hs hb c' (show s.x=b.x by omega) (show h≤10 by omega) le ch hu yl st'
  rcases goal with ⟨fa,mb,rh⟩|goal
  · obtain ⟨az,l2,l1,l4⟩ := fl.2 fa
    have check : states.all (fun t => decide (t.flag=2 → t.c=4)) = true := by decide +kernel
    have co := of_decide_eq_true (List.all_eq_true.mp check s hs) fa
    exfalso
    apply no (by omega) (by omega)
    have one := span_two g (by omega)
    refine ⟨l2,l1,l4,?_,?_⟩
    · rwa [show z+3=a+1 by omega]
    · rw [show z+4=r by omega];omega
  by_cases short : H ≤ 10
  · have eh : h=H := by omega
    refine measureOfAllowed (s:=elevate s b h) ?_ goal (by simp [elevate];omega)
    simp only [Tracks,elevate,Label]
    refine ⟨sc,by omega,by omega,by omega,Or.inr ?_,by omega,?_,?_⟩
    · rw [eh,← eq]
      exact mul_lt_mul_of_pos_right tr pos
    · split <;> omega
    · split
      · rename_i h₀
        obtain ⟨az,l2⟩ := fl.1 h₀.1
        have one := span_two g (by omega)
        refine ⟨by omega,fun _ => ⟨by omega,l2,?_,?_⟩⟩
        · rwa [← az]
        · rw [show z+2=r by omega];omega
      · simp
  · have eqh : h=10 := by omega
    unfold allowed at goal
    rw [if_neg (by simp [elevate,eqh]),decide_eq_true_eq] at goal
    simp only [elevate] at goal
    rw [Measure,if_neg (by omega)]
    exact ⟨by omega,Or.inr (Or.inl (by omega))⟩

lemma upHigh {z : ℤ} (sat : grid tiles tiles = true) (gh : f a < f r) (g : Block f a r)
    (lz : Lax f a r) (tr : t < slope f a r)
    (pr : Measure f z a c (A f a r) k (slope f a r))
    (gt : 7 < f r) (ge : 7 < f a ∨ 2 ≤ P f a r) :
    Measure f z r c (f r - B f a r) (k+1-P f a r) t := by
  have q := cap pr
  rw [Measure,if_neg gt.not_ge]
  by_cases h : 2 ≤ P f a r
  · refine ⟨by omega,?_⟩
    by_cases e : k = c
    · have hu := (q.2.1 e).2.2.1
      exact Or.inr (Or.inr (by linarith))
    · left;omega
  have ah := ge.resolve_right h
  obtain ⟨b,bm,u⟩ := classify sat lz (by omega)
  have xx := u.left
  have yy := u.right
  have pe := u.lev
  have up := u.hi
  have vr := u.hiR
  have ap := u.word.len
  have ar := g.link.1
  obtain ⟨⟨-,ymax⟩,lay⟩ := layout bm (u.clean g)
  specialize lay (by omega) (by omega)
  rw [Measure,if_neg ah.not_ge] at pr
  rcases lay with ⟨z0,hx,my⟩|⟨o,bd⟩
  · have unit : 1 ≤ 2*slope f a r := by
      have pos : 0 < (r:ℚ)-a := sub_pos.mpr (by exact_mod_cast ar)
      have len : (r:ℚ)-a ≤ 2 := by exact_mod_cast (show r-a≤2 by omega)
      have d : (1:ℚ) ≤ (f r:ℚ)-f a := by exact_mod_cast (show 1 ≤ f r-f a by omega)
      apply (mul_le_mul_iff_left₀ pos).mp
      linarith [slope_eq f ar]
    have m : B f a r ≤ r-a := by
      calc
        _ ≤ ∑ _i ∈ Ico a r, (1:ℤ) := sum_le_sum (fun i _ => by unfold mark;split <;> decide)
        _ = _ := by simp [Int.card_Ico];omega
    have y : k+1 < (c:ℤ) := pr.2.resolve_right (by push Not;exact ⟨by omega,unit⟩)
    exact ⟨by omega,Or.inr (Or.inl (by omega))⟩
  · exact ⟨by omega,Or.inr (Or.inl (by omega))⟩

lemma advance {z : ℤ} (sat : grid tiles tiles = true) (gh : f a < f r) (g : Block f a r)
    (lz : Lax f a r) (tr : t < slope f a r)
    (pr : Measure f z a c (A f a r) k (slope f a r))
    (no : c=4 → z+4≤r → ¬ Early f z) :
    Measure f z r c (f r - B f a r) (k+1-P f a r) t := by
  by_cases h : 7 < f a ∨ 2 ≤ P f a r
  · by_cases gr : 7 < f r
    · exact upHigh sat gh g lz tr pr gr h
    rw [Measure, if_pos (by omega)] at pr
    rcases pr with small|⟨s,hs,pr⟩
    · rw [Measure,if_pos (by omega)];left;omega
    exact putHard g.link.1 gh g (by omega) tr hs pr lz.stop (by omega)
  obtain ⟨b,bm,u⟩ := classify sat lz (by omega)
  rw [Measure,if_pos (by omega)] at pr
  rcases pr with small|⟨s,hs,pr⟩
  · have np := nnP lz
    unfold Measure
    split
    · left;omega
    · exact ⟨by omega,Or.inl (by omega)⟩
  exact putTile g.link.1 gh g bm u tr hs pr lz.stop no

structure Arm (f : Roof) (a b : ℤ) (c : ℕ) : Prop where
  ord : a ≤ b
  peak : ∀ i ∈ Ico a b, f i < f b
  valid : ∀ i ∈ Ico a b, f i = B f a i + A f i b
  endok : B f a b ≤ f b
  start : 6-(c:ℤ) ≤ f a
  no : c=4 → a+4≤b → ¬ Early f a

lemma findLast (f : Roof) (ab : a < b) :
    ∃ p ∈ Ico a b, V f p b ∧ RiseOK f a p (slope f p b) ∧ Cut f a p b := by
  let S := Ico a b
  have hn : S.Nonempty := ⟨a,mem_Ico.mpr ⟨le_rfl,ab⟩⟩
  obtain ⟨i,hi,mi⟩ := exists_min_image S (fun j => slope f j b) hn
  let U := S.filter (fun j => slope f j b = slope f i b)
  have un : U.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  let p := U.min' un
  have pu : p ∈ U := min'_mem _ _
  obtain ⟨pm,pe⟩ := mem_filter.mp pu
  obtain ⟨ap,pb⟩ := mem_Ico.mp pm
  have link : V f p b := by
    refine ⟨pb,fun k hk => ?_⟩
    obtain ⟨pk,kb⟩ := mem_Ioo.mp hk
    rw [belowR pk kb,pe]
    exact mi k (mem_Ico.mpr ⟨by omega,kb⟩)
  have rise : RiseOK f a p (slope f p b) := by
    intro j hj
    obtain ⟨aj,jp⟩ := mem_Ico.mp hj
    have jm : j ∈ S := mem_Ico.mpr ⟨aj,jp.trans pb⟩
    have strict : slope f p b < slope f j b := by
      rw [pe]
      refine lt_of_le_of_ne (mi j jm) ?_
      intro eq
      exact jp.not_ge (min'_le U j (mem_filter.mpr ⟨jm,eq.symm⟩))
    exact lt_of_not_ge (fun le => strict.not_ge ((belowR jp pb).mp ((belowJ jp pb).mpr le)))
  refine ⟨p,pm,link,rise,fun j hj k hk => ?_⟩
  obtain ⟨_,jp⟩ := mem_Ico.mp hj
  obtain ⟨pk,kb⟩ := mem_Ioc.mp hk
  have q : slope f p k ≤ slope f p b := by
    rcases kb.eq_or_lt with rfl|kb
    · exact le_rfl
    · exact (belowL pk kb).mp (link.2 k (mem_Ioo.mpr ⟨pk,kb⟩))
  exact blocked jp pk (q.trans_lt (rise j hj))

noncomputable def free (f : Roof) (a b : ℤ) := f b - B f a b
noncomputable def score (f : Roof) (a b : ℤ) := 4*(b-a)+2-wt f a b + free f a b

lemma armTitle (cc : c=4 ∨ c=5) (sat : grid tiles tiles = true) {b : ℤ} (h : Arm f a b c) {t : ℚ}
    (st : RiseOK f a b t) : ∃ k : ℤ, score f a b = 2*k ∧ Measure f a b c (free f a b) k t := by
  by_cases eq : a=b
  · subst b
    refine ⟨1,by simp [score,free,wt],?_⟩
    rw [free,selfB,sub_zero]
    exact initMeasured cc h.start t
  have ab := h.ord.lt_of_ne eq
  obtain ⟨p,hp,link,rise,cut⟩ := findLast f ab
  obtain ⟨ap,pb⟩ := mem_Ico.mp hp
  have grow := h.peak p hp
  have fp := h.valid p hp
  have past : Arm f a p c := by
    refine ⟨ap,?_,?_,by have := nnA f p b;omega,h.start,?_⟩
    · intro i hi
      have v := (posSlope pb grow).trans (rise i hi)
      have ip := (mem_Ico.mp hi).2
      have diff : 0 < (p:ℚ)-i := sub_pos.mpr (by exact_mod_cast ip)
      have pos := mul_pos v diff
      rw [slope_eq f ip] at pos
      exact_mod_cast sub_pos.mp pos
    · intro i hi
      rw [← cutA cut pb.le hi]
      exact h.valid i (Ico_subset_Ico_right pb.le hi)
    exact fun hc ha => h.no hc (by omega)
  obtain ⟨k,q,ind⟩ := armTitle cc sat past rise
  have block : Block f p b := by
    refine ⟨link, fun i hi => ?_⟩
    obtain ⟨pi,ib⟩ := mem_Ioo.mp hi
    rw [← cutB cut ap (show i ∈ Ioc p b by simp;omega)]
    exact h.valid i (mem_Ico.mpr ⟨by omega,ib⟩)
  have bEnd : B f a b = B f p b := cutB cut ap (mem_Ioc.mpr ⟨pb,le_rfl⟩)
  have lax : Lax f p b := by
    refine ⟨link,fun i hi => ?_⟩
    obtain ⟨pi,ib⟩ := mem_Icc.mp hi
    rcases pi.eq_or_lt with rfl|pi
    · have := nnB f a p
      rw [selfB];omega
    rcases ib.eq_or_lt with rfl|ib
    · simpa [bEnd] using h.endok
    exact (block.good i (mem_Ioo.mpr ⟨pi,ib⟩)).ge
  have cp : free f a p = A f p b := by unfold free;omega
  rw [cp] at ind
  refine ⟨k+1-P f p b,?_,?_⟩
  · unfold score at q ⊢
    rw [cp] at q
    rw [breakwt f ap pb.le,totalBlock block,free,bEnd]
    omega
  rw [free,bEnd]
  exact advance sat grow block lax (st p hp) ind h.no
termination_by (b-a).toNat
decreasing_by omega

/- Reflection and decomposition at the extreme tallest vertices. -/
def rev (f : Roof) : Roof := fun x => f (-x)

lemma flipV (f : Roof) (i j : ℤ) : V (rev f) (-j) (-i) ↔ V f i j := by
  constructor
  · intro h
    refine ⟨neg_lt_neg_iff.mp h.1,fun k hk => ?_⟩
    have q := h.2 (-k) (by simp at hk ⊢;omega)
    simp only [below,rev,neg_neg] at q
    unfold below
    linarith
  · intro h
    refine ⟨neg_lt_neg h.1,fun k hk => ?_⟩
    have q := h.2 (-k) (by simp at hk ⊢;omega)
    unfold below at q
    simp only [below,rev,neg_neg]
    linarith

lemma flipA (f : Roof) (i j : ℤ) : A (rev f) (-j) (-i) = B f i j := by
  symm
  refine sum_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ ?_ ?_ ?_
  · intro x hx;simp at hx ⊢ <;> omega
  · intro x hx;simp at hx ⊢ <;> omega
  · intro x _;simp
  · intro x _;simp
  intro x _
  simp only [mark, flipV]

lemma flipB (f : Roof) (i j : ℤ) : B (rev f) (-j) (-i) = A f i j := by
  symm
  refine sum_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ ?_ ?_ ?_
  · intro x hx;simp at hx ⊢ <;> omega
  · intro x hx;simp at hx ⊢ <;> omega
  · intro x _;simp
  · intro x _;simp
  intro x _
  simp only [mark, flipV]

lemma flipWt (f : Roof) (i j : ℤ) : wt (rev f) (-j) (-i) = wt f i j := by
  symm
  refine sum_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ ?_ ?_ ?_
  · intro x hx;simp at hx ⊢ <;> omega
  · intro x hx;simp at hx ⊢ <;> omega
  · intro x _;simp
  · intro x _;simp
  intro x _
  simp [rev]

lemma flipReg (g : Regular f a b) : Regular (rev f) (-b) (-a) := by
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j, i = -j := ⟨-i, by simp⟩
  rw [flipB,flipA,add_comm]
  simpa [rev] using g j (by simp at hi ⊢;omega)

lemma regPos (g : Regular f a b) (ab : a < b) (hm : i ∈ Icc a b) : 1 ≤ f i := by
  rw [g _ hm]
  rcases (mem_Icc.mp hm).1.eq_or_lt with rfl|ai
  · rw [selfB,zero_add]
    exact posA f ab
  exact (posB f ai).trans (le_add_of_nonneg_right (nnA ..))

structure Peak (f : Roof) (a p b : ℤ) : Prop where
  mem : p ∈ Icc a b
  high : ∀ i ∈ Icc a b, f i ≤ f p
  strict : ∀ i ∈ Ico a p, f i < f p

lemma Peak.divide (h : Peak f a p b) : Cut f a p b := by
  intro i hi j hj v
  obtain ⟨ai,ip⟩ := mem_Ico.mp hi
  obtain ⟨pj,jb⟩ := mem_Ioc.mp hj
  have m := mul_lt_mul_of_pos_right (h.strict _ hi) (sub_pos.mpr pj)
  have n := mul_le_mul_of_nonneg_right (h.high j (mem_Icc.mpr ⟨by omega,jb⟩)) (sub_nonneg.mpr ip.le)
  have q := v.2 p (mem_Ioo.mpr ⟨ip,pj⟩)
  unfold below at q
  linarith

lemma Peak.bound (sat : grid tiles tiles = true) (h : Peak f a p b)
    (g : Regular f a b) (cc : c=4 ∨ c=5) (start : 6-(c:ℤ) ≤ f a)
    (no : c=4 → a+4≤p → ¬ Early f a) :
    ∃ k : ℤ, score f a p = 2*k ∧ k ≤ c ∧
      (k=c → f p=7 ∧ free f a p=3 ∧ p-a=(c:ℤ)+9) ∧
      (k+1≥(c:ℤ) → f p=7 → free f a p=3 → 8 ≤ p-a ∧ p-a ≤ 14) := by
  obtain ⟨ap,pb⟩ := mem_Icc.mp h.mem
  have arm : Arm f a p c := by
    refine ⟨ap,h.strict,?_,by have := g p h.mem;have := nnA f p b;omega,start,no⟩
    intro i hi
    rw [← cutA h.divide pb hi]
    exact g i (by simp at hi ⊢;omega)
  obtain ⟨k,eq,pr⟩ := armTitle cc sat arm (t:=0)
    (fun i hi => posSlope (mem_Ico.mp hi).2 (h.strict i hi))
  obtain ⟨le,eq',span⟩ := cap pr
  exact ⟨k,eq,le,fun e => ⟨(eq' e).1,(eq' e).2.1,(eq' e).2.2.2⟩,span⟩

lemma extremes (f : Roof) (ab : a ≤ b) :
    ∃ u v, u ≤ v ∧ f u = f v ∧ Peak f a u b ∧ Peak (rev f) (-b) (-v) (-a) := by
  obtain ⟨i,hi,mi⟩ := exists_max_image (Icc a b) f ⟨a,mem_Icc.mpr ⟨le_rfl,ab⟩⟩
  let S := (Icc a b).filter (fun j => f j = f i)
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  let u := S.min' hn
  let v := S.max' hn
  have hu : u ∈ S := min'_mem _ _
  have hv : v ∈ S := max'_mem _ _
  obtain ⟨um,ue⟩ := mem_filter.mp hu
  obtain ⟨vm,ve⟩ := mem_filter.mp hv
  obtain ⟨au,ub⟩ := mem_Icc.mp um
  obtain ⟨av,vb⟩ := mem_Icc.mp vm
  refine ⟨u,v,le_max' S u hu,ue.trans ve.symm,⟨um,fun j hj => (mi j hj).trans_eq ue.symm,?_⟩,
    ⟨by simp;omega,?_,?_⟩⟩
  · intro j hj
    have jm : j ∈ Icc a b := by simp at hj ⊢;omega
    rw [ue]
    exact lt_of_le_of_ne (mi j jm) fun e =>
      (mem_Ico.mp hj).2.not_ge (min'_le S j (mem_filter.mpr ⟨jm,e⟩))
  · intro j hj
    simp only [rev,neg_neg,ve]
    exact mi _ (by simp at hj ⊢;omega)
  · intro j hj
    have jm : -j ∈ Icc a b := by simp at hj ⊢;omega
    simp only [rev,neg_neg,ve]
    refine lt_of_le_of_ne (mi _ jm) fun e => ?_
    have lm : -j ≤ v := le_max' S _ (mem_filter.mpr ⟨jm,e⟩)
    simp at hj;omega


variable {u v : ℤ}

lemma peakCut (h : Peak (rev f) (-b) (-v) (-a)) : Cut f a v b := by
  intro i hi j hj link
  exact h.divide (-j) (by simp at hj ⊢;omega) (-i) (by simp at hi ⊢;omega) ((flipV f i j).mpr link)

lemma central (g : Regular f a b) (uv : u < v) (eq : f u = f v)
    (l : Peak f a u b) (r : Peak (rev f) (-b) (-v) (-a)) :
    Block f u v ∧ Lax f u v ∧ free f a u = A f u v ∧ free (rev f) (-b) (-v) = B f u v := by
  obtain ⟨au,ub⟩ := mem_Icc.mp l.mem
  have vb : v ≤ b := neg_le_neg_iff.mp (mem_Icc.mp r.mem).1
  have link : V f u v := by
    refine ⟨uv,fun i hi => ?_⟩
    obtain ⟨ui,iv⟩ := mem_Ioo.mp hi
    have le := mul_le_mul_of_nonneg_right (l.high i (mem_Icc.mpr ⟨by omega,by omega⟩))
      (sub_nonneg.mpr uv.le)
    unfold below
    rw [← eq]
    linarith
  refine ⟨⟨link,?_⟩,⟨link,?_⟩,?_,?_⟩
  · intro i hi
    obtain ⟨ui,iv⟩ := mem_Ioo.mp hi
    rw [← cutB l.divide au (show i ∈ Ioc u b from mem_Ioc.mpr ⟨ui,by omega⟩),
      ← cutA (peakCut r) vb (show i ∈ Ico a v from mem_Ico.mpr ⟨by omega,iv⟩)]
    exact g i (by simp;omega)
  · intro i hi
    rw [g i (by simp at hi ⊢;omega)]
    exact add_le_add (leB f i au) (leA f i vb)
  · have gu := g u l.mem
    rw [cutA (peakCut r) vb (mem_Ico.mpr ⟨au,uv⟩)] at gu
    unfold free;omega
  have gv := g v (mem_Icc.mpr ⟨by omega,vb⟩)
  rw [cutB l.divide au (mem_Ioc.mpr ⟨uv,vb⟩)] at gv
  rw [free,flipB,rev,neg_neg]
  omega

lemma flatSeven (sat : grid tiles tiles = true) (h : Block f u v) (lz : Lax f u v)
    (hu : f u=7) (hv : f v=7) (pp : P f u v ≤ 1) :
    (P f u v=0 → A f u v=3 ∨ B f u v=3 → A f u v=3 ∧ B f u v=3 ∧ v-u=4) ∧
    (P f u v=1 → A f u v=3 → B f u v=3 → v-u=3) := by
  obtain ⟨s,hs,fit⟩ := classify sat lz pp
  have a7 : admiss s 7 7 = true := fit.admiss hu hv
  have q := List.all_eq_true.mp tiles_valid s hs
  simp only [tileFacts,fit.clean h,a7,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at q
  have m := fit.word.len
  have x := fit.left
  have y := fit.right
  have p := fit.lev
  obtain ⟨⟨ll,rr⟩,ee⟩ := q.2
  constructor
  · intro z o
    rcases o with o|o
    · obtain ⟨_,_⟩ := ll (by omega) (by omega)
      omega
    obtain ⟨_,_⟩ := rr (by omega) (by omega)
    omega
  intro e oa ob
  have := ee (by omega) (by omega) (by omega)
  omega


/- With the exceptional shortenable prefix excluded, the low-weight
    condition confines the entire skyline to a small band of lengths. -/
set_option maxRecDepth 1600 in
set_option maxHeartbeats 800000 in
lemma density (sat : grid tiles tiles = true) (ab : a < b) (g : Regular f a b)
    (endhi : 2 ≤ f b) (low : wt f a b ≤ 4*(b-a)-14)
    (no : -b+4 ≤ -a → ¬ Early (rev f) (-b)) :
    25 ≤ b-a ∧ b-a ≤ 32 ∧
    (wt f a b = 4*(b-a)-14 ∨ (b-a=31 ∧ wt f a b = 4*(b-a)-16)) := by
  obtain ⟨u,v,uv,eq,l,r⟩ := extremes f ab.le
  obtain ⟨au,ub⟩ := mem_Icc.mp l.mem
  have vb : v ≤ b := neg_le_neg_iff.mp (mem_Icc.mp r.mem).1
  have init := regPos g ab (mem_Icc.mpr ⟨le_rfl,ab.le⟩)
  obtain ⟨d,ds,dl,de,dp⟩ := Peak.bound sat l g (c:=5) (by decide) (by omega) (fun h => False.elim (absurd h (by decide)))
  obtain ⟨e,es,el,ee,ep⟩ := Peak.bound sat r (flipReg g) (c:=4) (by decide)
    (by simp [rev];omega) (fun _ h => no (by omega))
  unfold score at ds es
  rw [flipWt] at es
  have rf : rev f (-v) = f v := by simp [rev]
  rw [rf] at ee ep
  have part := breakwt f au ub
  rcases uv.eq_or_lt with rfl|uv
  · have share : free f a u + free (rev f) (-b) (-u) = f u := by
      rw [free,free,flipB,rev,neg_neg];have := g u l.mem;omega
    obtain ⟨_,_,_⟩ := de (by omega)
    obtain ⟨_,_,_⟩ := ee (by omega)
    omega
  obtain ⟨h,lz,L,R⟩ := central g uv eq l r
  have part' := breakwt f uv.le vb
  have total := totalBlock h
  have np := nnP lz
  have pp : P f u v ≤ 1 := by omega
  have ex : d=5 ∨ e=4 := by omega
  have one : f u=7 ∧ (A f u v=3 ∨ B f u v=3) := by
    rcases ex with ex|ex
    · obtain ⟨_,_,_⟩ := de ex
      omega
    obtain ⟨_,_,_⟩ := ee ex
    omega
  obtain ⟨zero,unit⟩ := flatSeven sat h lz one.1 (by omega) pp
  rcases (show P f u v=0 ∨ P f u v=1 by omega) with z|z
  · obtain ⟨_,_,_⟩ := zero z one.2
    obtain ⟨_,_⟩ := dp (by omega) one.1 (by omega)
    obtain ⟨_,_⟩ := ep (by omega) (by omega) (by omega)
    by_cases ed : d=5
    · obtain ⟨_,_,_⟩ := de ed
      by_cases eo : e=4
      · obtain ⟨_,_,_⟩ := ee eo
        omega
      omega
    obtain ⟨_,_,_⟩ := ee (by omega)
    omega
  obtain ⟨_,_,_⟩ := de (by omega)
  obtain ⟨_,_,_⟩ := ee (by omega)
  have := unit z (by omega) (by omega)
  omega


/- The exceptional prefix. The cut at its final vertex stays a cut
    after dropping the first vertex and lowering two heights. -/
lemma adjacent (f : Roof) (h : j=i+1) : mark f i j=1 := by
  have v : V f i j := ⟨by omega,fun k hk => by simp at hk;omega⟩
  simp [mark,v]

lemma bridge (d : j=i+2) (h : 2*f (i+1) ≤ f i+f j) : mark f i j=1 := by
  have v : V f i j := by
    refine ⟨by omega,fun k hk => ?_⟩
    rw [show k=i+1 by simp at hk;omega]
    unfold below
    rw [show j-i=2 by omega,show j-(i+1)=1 by omega,show i+1-i=1 by omega]
    omega
  simp [mark,v]

lemma obstruct (ik : i<k) (kj : k<j) (h : ¬below f i k j) : mark f i j=0 :=
  if_neg (fun e => h (e.2 k (mem_Ioo.mpr ⟨ik,kj⟩)))

def Full (f : Roof) (a p : ℤ) := ∀ i ∈ Ico a p, f i = B f a i + A f i p


lemma earlyFull (h0 : f a=2) (h1 : f (a+1)=2) (h2 : f (a+2)=4) (h3 : f (a+3)=2) (h4 : f (a+4)=5) :
    Full f a (a+4) ∧ B f a (a+4)=2 := by
  have m01 : mark f a (a+1) = 1 := adjacent f (by omega)
  have m02 : mark f a (a+2) = 1 := bridge (by omega) (by rw [show a+1=(a+1) by omega,h0,h1,h2];decide)
  have m03 : mark f a (a+3) = 0 := by
    apply obstruct (k:=a+2) (by omega) (by omega)
    unfold below;rw [h0,h2,h3];omega
  have m04 : mark f a (a+4) = 0 := by
    apply obstruct (k:=a+2) (by omega) (by omega)
    unfold below;rw [h0,h2,h4];omega
  have m12 : mark f (a+1) (a+2) = 1 := adjacent f (by omega)
  have m13 : mark f (a+1) (a+3) = 0 := by
    apply obstruct (k:=a+2) (by omega) (by omega)
    unfold below;rw [h1,h2,h3];omega
  have m14 : mark f (a+1) (a+4) = 0 := by
    apply obstruct (k:=a+2) (by omega) (by omega)
    unfold below;rw [h1,h2,h4];omega
  have m23 : mark f (a+2) (a+3) = 1 := adjacent f (by omega)
  have m24 : mark f (a+2) (a+4) = 1 := bridge (by omega) (by rw [show (a+2)+1=(a+3) by omega,h2,h3,h4];decide)
  have m34 : mark f (a+3) (a+4) = 1 := adjacent f (by omega)
  have a0 : Ioc a (a+4) = {(a+1),(a+2),(a+3),(a+4)} := by ext;simp;omega
  have a1 : Ioc (a+1) (a+4) = {(a+2),(a+3),(a+4)} := by ext;simp;omega
  have b1 : Ico a (a+1) = {a} := by ext;simp;omega
  have a2 : Ioc (a+2) (a+4) = {(a+3),(a+4)} := by ext;simp;omega
  have b2 : Ico a (a+2) = {a,(a+1)} := by ext;simp;omega
  have a3 : Ioc (a+3) (a+4) = {(a+4)} := by ext;simp;omega
  have b3 : Ico a (a+3) = {a,(a+1),(a+2)} := by ext;simp;omega
  have b4 : Ico a (a+4) = {a,(a+1),(a+2),(a+3)} := by ext;simp;omega
  constructor
  · intro i hi
    rcases (show i=a ∨ i=(a+1) ∨ i=(a+2) ∨ i=(a+3) by simp at hi;omega) with rfl|rfl|rfl|rfl
    · simp [A,B,h0,a0,m01,m02,m03,m04]
    · simp [A,B,h1,a1,b1,m01,m12,m13,m14]
    · simp [A,B,h2,a2,b2,m02,m12,m23,m24]
    · simp [A,B,h3,a3,b3,m03,m13,m23,m34]
  simp [B,b4,m04,m14,m24,m34]

lemma lighterFull (h1 : f (a+1)=1) (h2 : f (a+2)=3) (h3 : f (a+3)=2) (h4 : f (a+4)=5) :
    Full f (a+1) (a+4) ∧ B f (a+1) (a+4)=2 := by
  have m12 : mark f (a+1) (a+2) = 1 := adjacent f (by omega)
  have m13 : mark f (a+1) (a+3) = 0 := by
    apply obstruct (k:=a+2) (by omega) (by omega)
    unfold below;rw [h1,h2,h3];omega
  have m14 : mark f (a+1) (a+4) = 0 := by
    apply obstruct (k:=a+2) (by omega) (by omega)
    unfold below;rw [h1,h2,h4];omega
  have m23 : mark f (a+2) (a+3) = 1 := adjacent f (by omega)
  have m24 : mark f (a+2) (a+4) = 1 := bridge (by omega) (by rw [show (a+2)+1=(a+3) by omega,h2,h3,h4];decide)
  have m34 : mark f (a+3) (a+4) = 1 := adjacent f (by omega)
  have a1 : Ioc (a+1) (a+4) = {(a+2),(a+3),(a+4)} := by ext;simp;omega
  have a2 : Ioc (a+2) (a+4) = {(a+3),(a+4)} := by ext;simp;omega
  have b2 : Ico (a+1) (a+2) = {(a+1)} := by ext;simp;omega
  have a3 : Ioc (a+3) (a+4) = {(a+4)} := by ext;simp;omega
  have b3 : Ico (a+1) (a+3) = {(a+1),(a+2)} := by ext;simp;omega
  have b4 : Ico (a+1) (a+4) = {(a+1),(a+2),(a+3)} := by ext;simp;omega
  constructor
  · intro i hi
    rcases (show i=(a+1) ∨ i=(a+2) ∨ i=(a+3) by simp at hi;omega) with rfl|rfl|rfl
    · simp [A,B,h1,a1,m12,m13,m14]
    · simp [A,B,h2,a2,b2,m12,m23,m24]
    · simp [A,B,h3,a3,b3,m13,m23,m34]
  simp [B,b4,m14,m24,m34]

lemma Full.cut (g : Regular f a b) (h : Full f a p) (_pb : p ≤ b) : Cut f a p b := by
  intro i hi j hj v
  obtain ⟨ai,ip⟩ := mem_Ico.mp hi
  obtain ⟨pj,jb⟩ := mem_Ioc.mp hj
  have x := g i (mem_Icc.mpr ⟨ai,by omega⟩)
  have y := h i hi
  have z := leA f i jb
  have l := leA f i (show p ≤ j-1 by omega)
  rw [peelA f (ip.trans pj),show mark f i j=1 by simp [mark,v]] at z
  omega

lemma afterEarly (h : Early f a) (g : Regular f a b) (ab : a+4 ≤ b)
    (j : ℤ) (hj : j ∈ Ioc (a+4) b) : 2*(f j-5) ≤ j-(a+4) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have cut := Full.cut g (earlyFull h0 h1 h2 h3 h4).1 ab
  obtain ⟨aj,jb⟩ := mem_Ioc.mp hj
  have jm : j ∈ Ioc (a+2) b := mem_Ioc.mpr ⟨by omega,jb⟩
  obtain ⟨i,hi,mi⟩ := exists_max_image _ (slope f (a+2)) (show (Ioc (a+2) b).Nonempty from ⟨j,jm⟩)
  obtain ⟨ai,ib⟩ := mem_Ioc.mp hi
  have link : V f (a+2) i := by
    refine ⟨ai,fun k hk => ?_⟩
    obtain ⟨ak,ki⟩ := mem_Ioo.mp hk
    exact (belowL ak ki).mpr (mi k (mem_Ioc.mpr ⟨ak,by omega⟩))
  have ii : i ≤ a+4 := le_of_not_gt (fun e =>
    cut (a+2) (mem_Ico.mpr ⟨by omega,by omega⟩) i (mem_Ioc.mpr ⟨e,ib⟩) link)
  have cur : 2*slope f (a+2) i ≤ 1 := by
    rcases (show i=a+3 ∨ i=a+4 by omega) with rfl|rfl
    · unfold slope;rw [h2,h3];push_cast;ring_nf;norm_num
    unfold slope;rw [h2,h4];push_cast;ring_nf;norm_num
  have next : 2*slope f (a+2) j ≤ 1 := by linarith [mi j jm]
  have x := mul_le_mul_of_nonneg_right next
    (sub_nonneg.mpr (show ((a+2:ℤ):ℚ) ≤ j by exact_mod_cast (show a+2≤j by omega)))
  rw [mul_assoc,slope_eq f (show a+2<j by omega),one_mul,h2] at x
  have : 2*(f j-4) ≤ j-(a+2) := by exact_mod_cast x
  omega

def dropOne (f : Roof) (a : ℤ) : Roof :=
  fun k => if k=a+1 then 1 else if k=a+2 then 3 else f k

lemma stable (f : Roof) (h : a+3 ≤ i) : dropOne f a i = f i := by
  simp [dropOne,show i≠a+1 by omega,show i≠a+2 by omega]

lemma shortCut (h : Early f a) (g : Regular f a b) (ab : a+4 ≤ b) :
    Cut (dropOne f a) (a+1) (a+4) b := by
  intro i hi j hj v
  obtain ⟨aj,jb⟩ := mem_Ioc.mp hj
  obtain ⟨ai,ia⟩ := mem_Ico.mp hi
  have bound := afterEarly h g ab j hj
  obtain ⟨_,_,_,h3,h4⟩ := h
  have right : slope (dropOne f a) (a+4) j < 1 := by
    rw [slope,stable f (show a+3≤j by omega),stable f (show a+3≤a+4 by omega),h4,
      div_lt_iff₀ (sub_pos.mpr (by exact_mod_cast aj)),one_mul]
    exact_mod_cast (show f j - 5 < j-(a+4) by omega)
  have left : 1 ≤ slope (dropOne f a) i (a+4) := by
    rw [slope,stable f (show a+3≤a+4 by omega),h4,
      le_div_iff₀ (sub_pos.mpr (by exact_mod_cast ia)),one_mul]
    have e : a+4-i ≤ 5 - dropOne f a i := by
      unfold dropOne
      split
      · omega
      split
      · omega
      rw [show i=a+3 by omega,h3];omega
    exact_mod_cast e
  exact blocked ia aj (right.trans_le left) v


lemma sameV {g : Roof} (e : ∀ i, p ≤ i → f i = g i)
    (pi : p ≤ i) (pj : p ≤ j) : mark f i j = mark g i j := by
  have u : V f i j ↔ V g i j := by
    unfold V
    refine and_congr_right (fun _ => forall_congr' (fun k => forall_congr' (fun hk => ?_)))
    unfold below
    rw [e i pi,e j pj,e k (pi.trans (mem_Ioo.mp hk).1.le)]
  simp only [mark,u]

lemma sameA {g : Roof} (e : ∀ i, p ≤ i → f i = g i) (pi : p ≤ i) (b : ℤ) : A f i b = A g i b :=
  sum_congr rfl (fun _ hj => sameV e pi (pi.trans (mem_Ioc.mp hj).1.le))

lemma sameB {g : Roof} (e : ∀ i, p ≤ i → f i = g i) (pi : p ≤ i) : B f p i = B g p i :=
  sum_congr rfl (fun _ hj => sameV e (mem_Ico.mp hj).1 pi)

lemma sew {g : Roof} (h : Regular f a b) (ap : a≤p) (pb : p≤b) (up : u≤p)
    (old : Cut f a p b) (new : Cut g u p b) (front : Full g u p)
    (same : B g u p = B f a p) (e : ∀ i, p ≤ i → g i = f i) : Regular g u b := by
  intro i hi
  obtain ⟨ui,ib⟩ := mem_Icc.mp hi
  rcases lt_trichotomy i p with ip|rfl|ip
  · rw [cutA new pb (mem_Ico.mpr ⟨ui,ip⟩)]
    exact front i (mem_Ico.mpr ⟨ui,ip⟩)
  · rw [same,e i le_rfl,sameA e le_rfl]
    exact h i (mem_Icc.mpr ⟨ap,pb⟩)
  rw [cutB new up (mem_Ioc.mpr ⟨ip,ib⟩),sameB e ip.le,← cutB old ap (mem_Ioc.mpr ⟨ip,ib⟩),
    sameA e ip.le,e i ip.le]
  exact h i (mem_Icc.mpr ⟨by omega,ib⟩)

lemma wtHead (f : Roof) (ab : a<b) : wt f a b = f a + wt f (a+1) b := by
  have e : Icc a b = insert a (Icc (a+1) b) := by ext;simp;omega
  rw [wt,e,sum_insert (by simp)]
  rfl

lemma shorten (h : Early f a) (g : Regular f a b) (ab : a+4 ≤ b) :
    Regular (dropOne f a) (a+1) b ∧ wt (dropOne f a) (a+1) b < wt f a b := by
  have c := shortCut h g ab
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have e1 : dropOne f a (a+1)=1 := by simp [dropOne]
  have e2 : dropOne f a (a+2)=3 := by simp [dropOne]
  have e3 : dropOne f a (a+3)=2 := (stable f (le_refl _)).trans h3
  have e4 : dropOne f a (a+4)=5 := (stable f (by omega)).trans h4
  obtain ⟨old,y⟩ := earlyFull h0 h1 h2 h3 h4
  obtain ⟨front,x⟩ := lighterFull e1 e2 e3 e4
  refine ⟨sew g (by omega) ab (by omega) (old.cut g ab) c front (x.trans y.symm)
    (fun i hi => stable f (by omega)),?_⟩
  have w : wt (dropOne f a) (a+3) b = wt f (a+3) b :=
    sum_congr rfl (fun _ hi => stable f (mem_Icc.mp hi).1)
  rw [wtHead f (show a < b by omega),wtHead f (show a+1 < b by omega),
    wtHead (dropOne f a) (show a+1 < b by omega),show a+1+1=a+2 by omega,
    wtHead f (show a+2 < b by omega),wtHead (dropOne f a) (show a+2 < b by omega),
    show a+2+1=a+3 by omega,w]
  omega


/- Passage between the original finite indexing and the integer interval. -/
open OMA.S_oeis_a401614
variable {n : ℕ}

def loc (a : ℤ) (i : Fin n) : ℤ := a + i.val

structure Represents (s : Fin n → ℕ) (f : Roof) (a b : ℤ) : Prop where
  len : b-a+1 = n
  val : ∀ i, f (loc a i) = s i

lemma Represents.mem {s : Fin n → ℕ} (d : Represents s f a b) (i : Fin n) :
    loc a i ∈ Icc a b := by
  have := d.len
  simp [loc];omega

lemma Represents.cover {s : Fin n → ℕ} (d : Represents s f a b) (hi : i ∈ Icc a b) :
    ∃ j : Fin n, loc a j = i := by
  have := d.len
  simp at hi
  exact ⟨⟨(i-a).toNat,by omega⟩,by simp [loc];omega⟩

lemma Represents.sum {s : Fin n → ℕ} (d : Represents s f a b) (F : ℤ → ℤ) :
    ∑ i : Fin n, F (loc a i) = ∑ j ∈ Icc a b, F j := by
  refine sum_bij (fun i _ => loc a i) (fun i _ => d.mem i) ?_ ?_ (fun _ _ => rfl)
  · intro i _ j _ h
    apply Fin.ext
    unfold loc at h;omega
  intro i hi
  obtain ⟨j,rfl⟩ := d.cover hi
  exact ⟨j,mem_univ j,rfl⟩

lemma Represents.weight {s : Fin n → ℕ} (d : Represents s f a b) :
    wt f a b = (∑ i, s i : ℕ) := by
  rw [wt,← d.sum]
  simp only [d.val,Nat.cast_sum]

lemma sees_reverse {s : Fin n → ℕ} {i j : Fin n} (h : Sees s i j) : Sees s j i := by
  refine ⟨h.1.symm,fun k hk => ?_⟩
  rw [abs_sub_comm (i:ℤ) j,add_comm,abs_sub_comm (i:ℤ) k,abs_sub_comm (k:ℤ) j]
  exact h.2 k hk.symm

lemma Represents.link {s : Fin n → ℕ} (d : Represents s f a b) {i j : Fin n} (ij : i<j) :
    Sees s i j ↔ V f (loc a i) (loc a j) := by
  have eq : ∀ k : Fin n, i < k → k < j →
      ((s k : ℤ) * |(j : ℤ) - i| ≤ (s i : ℤ) * |(j : ℤ) - k| + (s j : ℤ) * |(k : ℤ) - i| ↔
      below f (loc a i) (loc a k) (loc a j)) := by
    intro k ik kj
    rw [below,d.val,d.val,d.val,abs_of_nonneg (show 0 ≤ (j:ℤ)-i by omega),
      abs_of_nonneg (show 0 ≤ (j:ℤ)-k by omega),abs_of_nonneg (show 0 ≤ (k:ℤ)-i by omega)]
    simp only [loc,add_sub_add_left_eq_sub]
  constructor
  · intro h
    refine ⟨by unfold loc;omega,fun k hk => ?_⟩
    obtain ⟨ai,_⟩ := mem_Icc.mp (d.mem i)
    obtain ⟨_,jb⟩ := mem_Icc.mp (d.mem j)
    obtain ⟨ik,kj⟩ := mem_Ioo.mp hk
    obtain ⟨l,rfl⟩ := d.cover (mem_Icc.mpr ⟨ai.trans ik.le,kj.le.trans jb⟩)
    unfold loc at ik kj
    exact (eq l (by omega) (by omega)).mp (h.2 l (by omega))
  intro h
  refine ⟨ij.ne,fun k hk => ?_⟩
  exact (eq k (by omega) (by omega)).mpr (h.2 _ (by simp [loc];omega))

lemma incidence (f : Roof) (h : i ∈ Icc a b) :
    (∑ j ∈ Icc a b, (mark f j i + mark f i j)) = B f a i + A f i b := by
  rw [sum_add_distrib]
  congr 1
  · symm
    refine sum_subset (fun j hj => by simp at h hj ⊢;omega) ?_
    intro j hj hj';exact mark_zero f (by simp at hj hj';omega)
  symm
  refine sum_subset (fun j hj => by simp at h hj ⊢;omega) ?_
  intro j hj hj';exact mark_zero f (by simp at hj hj';omega)

lemma Represents.count {s : Fin n → ℕ} (d : Represents s f a b) (i : Fin n) :
    (Nat.card {j // Sees s i j} : ℤ) = B f a (loc a i) + A f (loc a i) b := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← incidence f (d.mem i),
    ← d.sum (fun j => mark f j (loc a i) + mark f (loc a i) j)]
  rw [← sum_boole]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with ij|rfl|ji
  · rw [mark_zero f (by unfold loc;omega),zero_add]
    simp only [mark,d.link ij]
  · simp [Sees,mark_zero]
  rw [mark_zero (i:=loc a i) (j:=loc a j) f (by unfold loc;omega),add_zero]
  have eq : Sees s i j ↔ Sees s j i := ⟨sees_reverse,sees_reverse⟩
  simp only [eq,mark,d.link ji]

lemma Represents.iff {s : Fin n → ℕ} (d : Represents s f a b) : Valid s ↔ Regular f a b := by
  constructor
  · intro h i hi
    obtain ⟨j,rfl⟩ := d.cover hi
    rw [← d.count,d.val,h j]
  intro h i
  have e := h _ (d.mem i)
  rw [d.val,← d.count] at e
  omega


/- Explicit witnesses. For each length we use the Boolean validity
   equivalence from @MBimrose's reduction and check the whole vector. -/
def vector (n : ℕ) (w : List ℕ) : Fin n → ℕ := fun i => w[i.val]?.getD 0


def vec25 := vector 25 [1,3,2,5,2,4,2,7,2,4,2,6,2,4,2,7,2,4,2,6,2,4,2,4,1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma ready25 : Valid vec25 ∧ (∑ i, vec25 i) = 82 := by
  rw [← OMA.R_oeis_a401614_R1_H2_R1.validBool_eq_true]
  decide +kernel

def vec26 := vector 26 [1,3,2,5,2,4,2,6,2,5,3,3,7,2,4,2,7,2,4,2,5,2,5,2,3,1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma ready26 : Valid vec26 ∧ (∑ i, vec26 i) = 86 := by
  rw [← OMA.R_oeis_a401614_R1_H2_R1.validBool_eq_true]
  decide +kernel

def vec27 := vector 27 [1,3,2,5,2,4,2,6,2,5,3,3,7,2,4,2,7,2,4,2,5,2,5,2,4,2,2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma ready27 : Valid vec27 ∧ (∑ i, vec27 i) = 90 := by
  rw [← OMA.R_oeis_a401614_R1_H2_R1.validBool_eq_true]
  decide +kernel

def vec28 := vector 28 [1,3,2,5,2,5,2,4,2,7,2,4,2,7,2,4,2,6,2,4,2,6,2,5,2,3,3,1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma ready28 : Valid vec28 ∧ (∑ i, vec28 i) = 92 := by
  rw [← OMA.R_oeis_a401614_R1_H2_R1.validBool_eq_true]
  decide +kernel

def vec29 := vector 29 [1,3,3,2,5,2,6,2,4,2,6,2,4,2,7,2,4,2,7,2,4,2,5,2,5,2,4,2,2]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma ready29 : Valid vec29 ∧ (∑ i, vec29 i) = 96 := by
  rw [← OMA.R_oeis_a401614_R1_H2_R1.validBool_eq_true]
  decide +kernel

def vec30 := vector 30 [1,3,2,6,2,4,2,6,2,4,2,7,2,4,2,7,2,4,2,6,2,4,2,6,2,5,2,3,3,1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma ready30 : Valid vec30 ∧ (∑ i, vec30 i) = 100 := by
  rw [← OMA.R_oeis_a401614_R1_H2_R1.validBool_eq_true]
  decide +kernel

def vec31 := vector 31 [1,3,2,5,2,4,2,6,2,5,3,3,7,2,4,2,7,2,4,2,6,2,4,2,6,2,5,2,3,3,1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma ready31 : Valid vec31 ∧ (∑ i, vec31 i) = 104 := by
  rw [← OMA.R_oeis_a401614_R1_H2_R1.validBool_eq_true]
  decide +kernel

def vec32 := vector 32 [1,3,2,5,2,4,2,6,2,6,2,4,3,7,2,4,2,7,2,4,2,6,2,4,2,6,2,5,2,3,3,1]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma ready32 : Valid vec32 ∧ (∑ i, vec32 i) = 108 := by
  rw [← OMA.R_oeis_a401614_R1_H2_R1.validBool_eq_true]
  decide +kernel

lemma band (n : ℕ) (tot : ℕ) (lo : 25 ≤ n) (hi : n ≤ 32) (bound : (tot:ℤ) ≥ 4*(n:ℤ)-16) :
    ∃ h : Fin n → ℕ, Valid h ∧ (∑ i, h i) < tot := by
  interval_cases n
  · exact ⟨vec25,ready25.1,by have := ready25.2;omega⟩
  · exact ⟨vec26,ready26.1,by have := ready26.2;omega⟩
  · exact ⟨vec27,ready27.1,by have := ready27.2;omega⟩
  · exact ⟨vec28,ready28.1,by have := ready28.2;omega⟩
  · exact ⟨vec29,ready29.1,by have := ready29.2;omega⟩
  · exact ⟨vec30,ready30.1,by have := ready30.2;omega⟩
  · exact ⟨vec31,ready31.1,by have := ready31.2;omega⟩
  · exact ⟨vec32,ready32.1,by have := ready32.2;omega⟩

def liftSky (s : Fin n → ℕ) : Roof :=
  fun j => if h : j.toNat < n then s ⟨j.toNat,h⟩ else 0

lemma representsLift (s : Fin n → ℕ) : Represents s (liftSky s) 0 ((n:ℤ)-1) := by
  refine ⟨by omega,fun i => ?_⟩
  simp [liftSky,loc,i.isLt]

lemma extract (n : ℕ) (g : Regular f a b) (ab : a < b) (len : b-a+1=n) :
    ∃ s : Fin n → ℕ, Valid s ∧ wt f a b = (∑ i, s i : ℕ) := by
  let s : Fin n → ℕ := fun i => (f (loc a i)).toNat
  have d : Represents s f a b := by
    refine ⟨len,fun i => ?_⟩
    have pos := regPos g ab (show loc a i ∈ Icc a b by simp [loc];omega)
    dsimp [s];omega
  exact ⟨s,d.iff.mpr g,d.weight⟩

lemma compress (sat : grid tiles tiles = true)
    (n : ℕ) (s : Fin (n+2) → ℕ) (good : Valid s) (hi : 2 ≤ s (Fin.last (n+1)))
    (low : (∑ i, s i) ≤ 4*(n+2)-18) :
    ∃ h : Fin (n+1) → ℕ, Valid h ∧ (∑ i, h i) < ∑ i, s i := by
  let f := liftSky s
  let b : ℤ := (n:ℤ)+1
  have ab : 0 < b := by unfold b;omega
  have d : Represents s f 0 b := by
    have len : b = ((↑(n+2:ℕ)):ℤ)-1 := by unfold b;omega
    rw [len];exact representsLift s
  have g := d.iff.mp good
  have endhi : 2 ≤ f b := by
    have e := d.val (Fin.last (n+1))
    rw [show loc 0 (Fin.last (n+1)) = b by simp [loc,b]] at e
    omega
  have pos : 0 < (∑ i, s i) := by
    have q := single_le_sum (f:=s) (fun _ _ => Nat.zero_le _) (mem_univ (Fin.last (n+1)))
    omega
  have w := d.weight
  by_cases early : -b+4 ≤ -0 ∧ Early (rev f) (-b)
  · obtain ⟨ok,lt⟩ := shorten early.2 (flipReg g) early.1
    obtain ⟨u,hu,hw⟩ := extract (n+1) ok (by omega) (by unfold b;omega)
    rw [flipWt,w] at lt
    exact ⟨u,hu,by omega⟩
  have lim : wt f 0 b ≤ 4*(b-0)-14 := by unfold b at *;omega
  obtain ⟨lo,hi',q⟩ := density sat ab g endhi lim (fun h e => early ⟨h,e⟩)
  have b' : b = (n:ℤ)+1 := rfl
  exact band _ _ (by omega) (by omega) (by omega)

end SkylineDensity


theorem OMA.solution : OMA.R_oeis_a401614_R1_H2_R1.H2 := by
  intro n s good hi _ low
  exact SkylineDensity.compress SkylineDensity.box1 n s good hi low
