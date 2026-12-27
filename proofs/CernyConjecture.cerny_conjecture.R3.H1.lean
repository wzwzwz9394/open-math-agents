-- Credit: @longvvy
import OMAReductions.R_CernyConjecture_cerny_conjecture_R3

/-!
# The Černý bound on at most six states

A pair has level j if its label is j. The graph of pairs of level at least
j has clique number one more than the weight at j. Contracting a cheapest
pair in a set charges each of its levels once. The clique bound on the set
before contraction makes these charges add up to at most the sum of weights.

At every positive level up to the largest pair label, some maximum clique
contains an edge of exactly that level. This gives a recurrence on graphs
for the maximum total charge still available after the first few levels.
The recurrence and the requirement that each pair have a decreasing map
cut down the possible successive layers of the graph. We also take the
least sequence of layers under relabeling of states.

At a leaf, a certificate bounds the label of the full set by mapping
subsets to previously bounded subsets. A rule specifies a pair that must
decrease and checks every remaining map that could witness the decrease.
The bit-parallel representation and the use of such rules build on the
repository's five-state proof for CernyConjecture.cerny_conjecture.R1.H1.R1.H1.R1.H1.
All tables and certificates below are checked by reduction in the kernel.
-/

/- Executable definitions -/

namespace SmallReset

def bit (i : Nat) := Nat.shiftLeft 1 i
def low (i : Nat) := Nat.sub (bit i) 1
def marked (x i : Nat) := Nat.beq (Nat.land 1 (Nat.shiftRight x i)) 1

def lookup : Nat → List Nat → Nat
  | 0, x :: _ => x
  | k+1, _ :: xs => lookup k xs
  | _, [] => 0

def collect {α : Type} (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun x y => Nat.lor x (f y)) 0

def restrict {α : Type} (m : Nat) (l : List α) (f : α → Nat) : Nat :=
  l.foldl (fun x y => Nat.land x (f y)) m

def flags (d : Nat) (p : Nat → Bool) :=
  collect (List.range d) (fun i => if p i then bit i else 0)

def points (n s : Nat) := (List.range n).filter (marked s)

/-- Unordered pairs in lexicographic order, with the smaller endpoint first. -/
def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun x =>
    ((List.range n).filter fun y => x < y).map fun y => (x,y)

def dim (n : Nat) := (pairs n).length
def src (n i : Nat) := ((pairs n)[i]?.getD (0,0)).1
def dst (n i : Nat) := ((pairs n)[i]?.getD (0,0)).2
def inside (n s i : Nat) := marked s (src n i) && marked s (dst n i)

/-- Bit j in this table reports membership of edge i in graph j. -/
def plane (i : Nat) : Nat → Nat
  | 0 => 0
  | d+1 =>
    let z := plane i d
    if Nat.beq i d then Nat.shiftLeft (low (bit d)) (bit d)
    else Nat.lor z (Nat.shiftLeft z (bit d))

def cliques (n : Nat) (s : Nat) :=
  restrict (low (bit (dim n))) ((List.range (dim n)).filter (inside n s))
    (fun i => plane i (dim n))

def setsOf (n k : Nat) :=
  (List.range (bit n)).filter fun s => Nat.beq (points n s).length (k+1)

def covered (n k i : Nat) :=
  collect (setsOf n k) fun s => if inside n s i then cliques n s else 0

def high (n k : Nat) := collect (setsOf n k) (cliques n)

def large (n : Nat) := (List.range n).reverse.map (high n)

def quota (m : Nat) : List Nat → Nat
  | [] => 0
  | b :: l => if marked b m then l.length else quota m l

/-- Add a level. A clique of size k+1 in the current graph pays k and
one of its edges is removed before the next level. -/
def grow (n : Nat) (old : List Nat) :=
  collect (List.range (n-1)) fun t =>
    collect (List.range (dim n)) fun i =>
      Nat.land (covered n (t+1) i) (Nat.shiftLeft (lookup t old) (bit i))

/-- Entry i bounds demand t - i, with zero demand in the final n entries.
Bit m means the graph with edge mask m can meet this demand. In grow, a
left shift by 2^i restores the edge i absent from the smaller graph. -/
def costs (n : Nat) : Nat → List Nat
  | 0 => List.replicate n (low (bit (dim n)))
  | t+1 => let l := costs n t; grow n l :: l

/-- A violation of the bound must pay this much after level one. -/
def price (n : Nat) := (n-1)^2 + 1 - (n-1)
def bounds (n : Nat) := ((costs n (price n)).take (price n+1)).reverse

/-- A bit position represents a possible letter. The column for x,y
lists all the letters sending x to y. -/
structure Codes where
  width : Nat
  col : Nat → Nat → Nat

/-- Keep the old maps and add copies with the value at x taken from y. -/
def clone (c : Codes) (x y : Nat) : Codes :=
  ⟨c.width+c.width, fun i j => Nat.lor (Nat.land (low c.width) (c.col i j))
    (Nat.shiftLeft (c.col (if Nat.beq i x then y else i) j) c.width)⟩

def extend (n : Nat) (c : Codes) : List Nat → Codes
  | [] => c
  | i::is => clone (extend n c is) (src n i) (dst n i)

def alphabet (n : Nat) (c : Codes) (r : Nat) :=
  extend n c ((List.range (dim n)).filter (marked r))

def hit (n : Nat) (c : Codes) (i j : Nat) :=
  Nat.lor
    (Nat.land (c.col (src n i) (src n j)) (c.col (dst n i) (dst n j)))
    (Nat.land (c.col (src n i) (dst n j)) (c.col (dst n i) (src n j)))

def diag (n : Nat) (c : Codes) (i : Nat) :=
  collect (List.range n) fun j => Nat.land (c.col (src n i) j) (c.col (dst n i) j)

/-- In the column of target edge j, the block starting at i * c.width
lists the maps carrying i to j. -/
def block (n : Nat) (c : Codes) (j : Nat) :=
  collect (List.range (dim n)) fun i =>
    Nat.shiftLeft (Nat.land (low c.width) (hit n c i j)) (i*c.width)

structure Edge where
  flag : Nat
  off : Nat
  row : Nat

def edge (n : Nat) (c : Codes) (i : Nat) : Edge :=
  ⟨bit i, i*c.width, block n c i⟩

def rows (n : Nat) (c : Codes) (l : List Nat) := l.map (edge n c)

def cell (unit tab : Nat) (e : Edge) := Nat.land unit (Nat.shiftRight tab e.off)

def stabilise (unit tab mask : Nat) : List Edge → Nat → Nat
  | [], g => Nat.add g 1
  | e :: es, g =>
    let h := Nat.land g (cell unit tab e)
    if Nat.beq (Nat.land e.flag mask) 0 then stabilise unit tab mask es (Nat.xor g h)
    else if Nat.beq g h then stabilise unit tab mask es g else 0

/-- When at most one symmetry remains, omit all future symmetry tests.
The positive return value is one plus the new symmetry mask. -/
def groupStep (unit tab mask : Nat) (es : List Edge) (g : Nat) :=
  if Nat.beq (Nat.land g (Nat.sub g 1)) 0 then 1
  else stabilise unit tab mask es g

def listFront (n : Nat) (c : Codes) (r : Nat) :=
  collect (points (dim n) r) (block n c)

def downRows (n : Nat) (c : Codes) := rows n c (List.range (dim n)).reverse

def goodSeed (n : Nat) (c : Codes) (r : Nat) :=
  stabilise (low c.width) (listFront n c r) r (downRows n c) (low c.width)

/-- All first layers with sufficient capacity, up to relabeling. -/
def seedsAux (n : Nat) (c : Codes) (fits : Nat) (st : List Nat) :
    List Nat → Nat → Bool
  | [], m =>
    let r := Nat.xor (low (dim n)) m
    Nat.beq r 0 || Nat.beq (goodSeed n c r) 0 || st.contains r
  | i::is, m =>
    let t := Nat.xor m (bit i)
    (if marked fits t then seedsAux n c fits st is t else true) &&
      seedsAux n c fits st is m

def seeds (n : Nat) (c : Codes) (st : List Nat) :=
  seedsAux n c (lookup (price n) (bounds n)) st (List.range (dim n)) (low (dim n))

structure World where
  unit : Nat
  desc : List Edge
  big : List Nat
  can : List Nat

def makeWorld (n : Nat) (c : Codes) : World :=
  ⟨low c.width, downRows n c, large n, bounds n⟩

def support (a : Nat) : List Nat → Bool
  | [] => true
  | v :: l => if Nat.beq (Nat.land v a) 0 then false else support a l

structure Pos where
  todo : List Edge
  need : Nat
  goal : Nat
  live : Nat
  prior : List Nat
  last : Nat
  sym : Nat
  path : Nat

def initial (n : Nat) (base : Codes) (r : Nat) : Pos :=
  let c := alphabet n base r
  let m := Nat.xor (low (dim n)) r
  let free := points (dim n) m
  let bad := collect free (diag n c)
  let a := Nat.xor (low c.width) (Nat.land (low c.width) bad)
  ⟨rows n c free, m, price n, a, (points (dim n) r).map (diag n c),
    listFront n c r, Nat.sub (goodSeed n base r) 1, r⟩

/-- Assign the next layer one edge at a time. Keeping the edge removes
the letters that would send it down to the previous layer. -/
def fork (w : World) (go : Pos → Bool) (q : Pos) (limit fits : Nat) :
    List Edge → List Edge → Nat → Nat → List Nat → Nat → Bool
  | [], keep, m, a, ds, z =>
    let l := Nat.xor q.need m
    if Nat.beq l 0 then true else
    let g := groupStep w.unit z l w.desc q.sym
    if Nat.beq g 0 then true else
    go ⟨keep, m, limit, a, ds, z, Nat.sub g 1, Nat.lor l (Nat.shiftLeft q.path 15)⟩
  | e :: es, keep, m, a, ds, z =>
    let h := cell w.unit q.last e
    let take := Nat.land a h
    if Nat.beq take 0 then fork w go q limit fits es (e::keep) m a ds z else
    let r := Nat.xor m e.flag
    let b := Nat.xor a take
    (if marked fits r then fork w go q limit fits es keep r a (h::ds) (Nat.lor z e.row)
      else true) &&
    (if support b ds then fork w go q limit fits es (e::keep) m b ds z else true)

/-- Rectangles of second and third layers allow the kernel calculation
to be checked in independent parts. -/
structure Box where
  x : Nat
  y : Nat
  u : Nat
  v : Nat

def whole : Box := ⟨0,32768,0,32768⟩

def gate (b : Box) (k m : Nat) :=
  if Nat.beq k 14 then Nat.ble b.x m && Nat.ble (m+1) b.y
  else if Nat.beq k 13 then Nat.ble b.u m && Nat.ble (m+1) b.v
  else true

def check (w : World) (finish : Pos → Bool) (b : Box) : Nat → Pos → Bool
  | 0, q => finish q
  | n+1, q =>
    if Nat.beq q.need 0 then finish q else
    let limit := Nat.sub q.goal (quota q.need w.big)
    fork w (fun t => if gate b n (Nat.xor q.need t.need) then check w finish b n t else true)
      q limit (lookup limit w.can) q.todo [] q.need q.live q.prior 0

/-- Letters carrying the indicated subset into a specified target. -/
def sends (n : Nat) (c : Codes) (s t : Nat) :=
  restrict (low c.width) (points n s) fun i => collect (points n t) (c.col i)

def responses (n : Nat) (c : Codes) (y s : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, z =>
    let t := Nat.land 63 z
    Nat.lor (if marked y t then sends n c s t else 0)
      (responses n c y s k (Nat.shiftRight z 6))

def startMask (n : Nat) := collect (List.range n) (fun i => bit (bit i))

/-- Read a rule from the least significant end of code. Bits 0 to 3 index
a demand, bits 4 to 9 encode the source subset, bits 10 to 12 give the
number of targets minus one, and bit 13 closes the current level. Each
target occupies six more bits. The completed levels are in y and the
current level is accumulated in more. -/
def replay (n : Nat) (c : Codes) (q : Pos) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, left, y, more, code =>
    if marked y (low n) then true else
    if Nat.beq left 0 then false else
    let s := Nat.land 63 (Nat.shiftRight code 4)
    let k := Nat.add (Nat.land 7 (Nat.shiftRight code 10)) 1
    let wholeLevel := marked code 13
    let z := Nat.shiftRight code 14
    let answers := responses n c y s k z
    let choices := Nat.land q.live (lookup (Nat.land code 15) q.prior)
    let rest := Nat.shiftRight z (Nat.mul k 6)
    let add := Nat.lor more (bit s)
    if Nat.beq choices 0 then false else
    if Nat.beq (Nat.land answers choices) choices then
      if wholeLevel then replay n c q fuel (Nat.sub left 1) (Nat.lor y add) 0 rest
      else replay n c q fuel left y add rest
    else false

/-- Keys are sequences of nonempty layer masks, each occupying 15 bits.
Only the replay of the returned program can certify a leaf. -/
def book : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (k,v)::t, s => if Nat.beq k s then v else book t s

def terminal (n : Nat) (c : Codes) (plans : List (Nat × Nat)) (q : Pos) :=
  replay n c q 96 ((n-1)^2) (startMask n) 0 (book plans q.path)

def job (n : Nat) (p : Codes) (plans : List (Nat × Nat)) (r : Nat) (b : Box) :=
  let c := alphabet n p r
  check (makeWorld n c) (terminal n c plans) b 15 (initial n p r)

end SmallReset

/- Bit masks and pair indices -/

namespace SmallReset

open Finset

theorem marked_iff (x i : Nat) : marked x i = true ↔ x.testBit i = true := by
  unfold marked
  rw [Nat.beq_eq]
  change (1 &&& (x >>> i)) = 1 ↔ _
  rw [Nat.one_and_eq_mod_two, Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_shiftRight,
    Nat.add_zero]

theorem bit_eq (i : Nat) : bit i = 2^i := Nat.one_shiftLeft i

theorem bit_at (i j : Nat) : (bit i).testBit j = true ↔ i = j := by
  simp only [bit_eq, Nat.testBit_two_pow, decide_eq_true_eq]

theorem low_at (d j : Nat) : (low d).testBit j = true ↔ j < d := by
  change (bit d - 1).testBit j = true ↔ _
  simp only [bit_eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

theorem low_lt (d : Nat) : low d < 2^d := by
  change bit d - 1 < _
  rw [bit_eq]
  have : 0 < 2^d := Nat.pow_pos (by decide)
  omega

theorem land_bit (x i : Nat) : Nat.land (bit i) x = 0 ↔ x.testBit i = false := by
  change bit i &&& x = 0 ↔ _
  constructor
  · intro eq
    have h := congrArg (fun z => z.testBit i) eq
    simpa only [Nat.testBit_and, (bit_at _ _).mpr rfl, Bool.true_and, Nat.zero_testBit] using h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases e : i = j
    · subst j
      simp [h]
    · simp [bit_eq, e]

theorem cut_at {m i : Nat} (h : m.testBit i = true) (j : Nat) :
    (m - 2^i).testBit j = true ↔ j ≠ i ∧ m.testBit j = true := by
  induction i generalizing j m with
  | zero =>
    have ho := Nat.mod_two_eq_one_iff_testBit_zero.mpr h
    cases j with
    | zero =>
      simp only [pow_zero, Nat.testBit_zero, decide_eq_true_eq]
      omega
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, pow_zero, show (m-1)/2 = m/2 by omega]
      simp
  | succ i ih =>
    rw [Nat.testBit_succ] at h
    have le := Nat.ge_two_pow_of_testBit h
    rw [pow_succ]
    cases j with
    | zero =>
      simp only [Nat.testBit_zero, decide_eq_true_eq]
      omega
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ, show (m - 2 ^ i * 2) / 2 = m / 2 - 2^i by omega]
      simpa using ih h j

theorem collect_at {α : Type} (l : List α) (f : α → Nat) (j : Nat) :
    (collect l f).testBit j = true ↔ ∃ a ∈ l, (f a).testBit j = true := by
  have aux (xs : List α) (v : Nat) :
      (xs.foldl (fun x y => Nat.lor x (f y)) v).testBit j = true ↔
        v.testBit j = true ∨ ∃ a ∈ xs, (f a).testBit j = true := by
    induction xs generalizing v with
    | nil => simp
    | cons a xs ih =>
      rw [List.foldl_cons, ih]
      simp only [Nat.lor_eq, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      grind
  simpa only [collect, Nat.zero_testBit, Bool.false_eq_true, false_or] using aux l 0

theorem restrict_at {α : Type} (m : Nat) (l : List α) (f : α → Nat) (j : Nat) :
    (restrict m l f).testBit j = true ↔ m.testBit j = true ∧ ∀ a ∈ l, (f a).testBit j = true := by
  induction l generalizing m with
  | nil => simp [restrict]
  | cons a l ih =>
    change (restrict (m &&& f a) l f).testBit j = true ↔ _
    rw [ih]
    simp [and_assoc]

theorem flags_at (d : Nat) (p : Nat → Bool) (j : Nat) :
    (flags d p).testBit j = true ↔ j < d ∧ p j = true := by
  rw [flags, collect_at]
  constructor
  · rintro ⟨i,hi,h⟩
    split at h
    · obtain rfl := (bit_at _ _).mp h
      exact ⟨List.mem_range.mp hi,by assumption⟩
    · simp at h
  · rintro ⟨hj,h⟩
    exact ⟨j,List.mem_range.mpr hj,by rw [if_pos h]; exact (bit_at _ _).mpr rfl⟩

theorem flags_lt (d : Nat) (p : Nat → Bool) : flags d p < 2^d := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  exact Bool.eq_false_iff.mpr fun e => hi.not_gt ((flags_at _ _ _).mp e).1

theorem mem_points (n m i : Nat) :
    i ∈ points n m ↔ i < n ∧ m.testBit i = true := by
  simp only [points, List.mem_filter, List.mem_range, marked_iff]

theorem look (l : List Nat) (i : Nat) :
    lookup i l = (l[i]?).getD 0 := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem look_mem {l : List Nat} {i : Nat} (h : lookup i l ≠ 0) : lookup i l ∈ l := by
  rw [look] at h ⊢
  by_cases hi : i < l.length
  · rw [List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  · simp [List.getElem?_eq_none (by omega : l.length ≤ i)] at h

theorem mem_pairs {n x y : Nat} : (x,y) ∈ pairs n ↔ x < y ∧ y < n := by
  simp [pairs]
  omega

theorem endpoints {n i : Nat} (hi : i < dim n) : src n i < dst n i ∧ dst n i < n := by
  have h : i < (pairs n).length := hi
  apply mem_pairs.mp
  simp only [src,dst,List.getElem?_eq_getElem h,Option.getD_some,Prod.mk.eta]
  exact List.getElem_mem _

theorem index_of_lt {n x y : Nat} (h : x < y) (k : y < n) :
    ∃ i < dim n, src n i = x ∧ dst n i = y := by
  obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp (mem_pairs.mpr ⟨h,k⟩)
  exact ⟨i,hi,by simp [src,dst,List.getElem?_eq_getElem hi,hi']⟩

theorem plane_at {i d : Nat} (hi : i < d) (j : Nat) :
    (plane i d).testBit j = true ↔ j < 2^d ∧ j.testBit i = true := by
  induction d generalizing j with
  | zero => omega
  | succ d ih =>
    simp only [plane, pow_succ, Nat.beq_eq]
    by_cases eq : i = d
    · subst i
      rw [if_pos rfl]
      change (low (bit d) <<< bit d).testBit j = true ↔ _
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, low_at, bit_eq]
      constructor
      · rintro ⟨a,b⟩
        refine ⟨by omega, ?_⟩
        exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt a (by rw [pow_succ]; omega)
      · rintro ⟨a,b⟩
        have := Nat.ge_two_pow_of_testBit b
        omega
    rw [if_neg eq]
    have id : i < d := by omega
    change (plane i d ||| (plane i d <<< bit d)).testBit j = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, bit_eq, ih id, ih id]
    by_cases hj : j < 2^d
    · simp [hj,show j < 2^d*2 by omega,show ¬j ≥ 2^d by omega]
    · have e : (j-2^d).testBit i = j.testBit i := by
        simpa only [Nat.add_sub_of_le (show 2^d ≤ j by omega)] using
          (Nat.testBit_two_pow_add_gt id (j-2^d)).symm
      rw [e]
      have eq' : j-2^d < 2^d ↔ j < 2^d*2 := by omega
      simp only [hj, false_and, false_or, eq', show j ≥ 2^d by omega, true_and]

end SmallReset

/- Subsets and the endpoints of an edge -/

namespace SmallReset

open Finset

variable {n : ℕ}

def readSet (n x : Nat) := (univ : Finset (Fin n)).filter fun i => Nat.testBit x i.val

noncomputable def packSet (S : Finset (Fin n)) := collect S.toList fun i => bit i.val

theorem mem_read {s : Nat} {x : Fin n} :
    x ∈ readSet n s ↔ s.testBit x.val = true := by simp [readSet]

theorem read_full (n : ℕ) : readSet n (low n) = univ := by
  ext x
  simp only [mem_read,low_at,mem_univ,iff_true]
  exact x.isLt

theorem pack_at (S : Finset (Fin n)) (x : Fin n) :
    (packSet S).testBit x.val = true ↔ x ∈ S := by
  simp only [packSet,collect_at,mem_toList,bit_at,Fin.val_inj]
  simp

theorem pack_lt (S : Finset (Fin n)) : packSet S < bit n := by
  rw [bit_eq]
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro bad
  rw [packSet,collect_at] at bad
  obtain ⟨x,_,hx⟩ := bad
  have := (bit_at _ _).mp hx
  omega

theorem points_card (S : Finset (Fin n)) :
    (points n (packSet S)).length = S.card := by
  have nd : (points n (packSet S)).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup nd]
  symm
  apply card_bij (fun x _ => x.val)
  · intro x hx
    rw [List.mem_toFinset,mem_points,pack_at]
    exact ⟨x.isLt,hx⟩
  · exact fun _ _ _ _ e => Fin.ext e
  · intro i hi
    rw [List.mem_toFinset,mem_points] at hi
    exact ⟨⟨i,hi.1⟩,(pack_at S _).mp hi.2,rfl⟩

variable [NeZero n]

def point (n : ℕ) [NeZero n] (x : Nat) : Fin n := Fin.ofNat n x

theorem point_eq (x : Fin n) : point n x.val = x := by
  ext
  exact Nat.mod_eq_of_lt x.isLt

theorem point_val {x : Nat} (hx : x < n) : (point n x).val = x :=
  Nat.mod_eq_of_lt hx

def left (n : ℕ) [NeZero n] (i : Nat) := point n (src n i)
def right (n : ℕ) [NeZero n] (i : Nat) := point n (dst n i)
def edgeSet (n : ℕ) [NeZero n] (i : Nat) : Finset (Fin n) := {left n i,right n i}

theorem left_val {i} (hi : i < dim n) : (left n i).val = src n i :=
  point_val ((endpoints hi).1.trans (endpoints hi).2)

theorem right_val {i} (hi : i < dim n) : (right n i).val = dst n i :=
  point_val (endpoints hi).2

theorem left_ne {i} (hi : i < dim n) : left n i ≠ right n i := by
  intro e
  have := congrArg Fin.val e
  rw [left_val hi,right_val hi] at this
  exact (endpoints hi).1.ne this

theorem edge_card {i} (hi : i < dim n) : (edgeSet n i).card = 2 := card_pair (left_ne hi)

theorem pair_index {x y : Fin n} (ne : x ≠ y) :
    ∃ i < dim n, edgeSet n i = {x,y} := by
  rcases lt_or_gt_of_ne (show x.val ≠ y.val from fun e => ne (Fin.ext e)) with lt | lt
  · obtain ⟨i,hi,h1,h2⟩ := index_of_lt lt y.isLt
    exact ⟨i,hi,by simp [edgeSet,left,right,h1,h2,point_eq]⟩
  · obtain ⟨i,hi,h1,h2⟩ := index_of_lt lt x.isLt
    exact ⟨i,hi,by simp [edgeSet,left,right,h1,h2,point_eq,pair_comm]⟩

theorem inside_pack {i} (hi : i < dim n) (S : Finset (Fin n)) :
    inside n (packSet S) i = true ↔ edgeSet n i ⊆ S := by
  simp only [inside,Bool.and_eq_true,marked_iff,← left_val hi,← right_val hi,pack_at]
  simp [edgeSet,insert_subset_iff]

omit [NeZero n] in
theorem match_pair {a b x y : Fin n} (ne : x ≠ y) :
    ({a,b} : Finset (Fin n)) = {x,y} ↔ a = x ∧ b = y ∨ a = y ∧ b = x := by
  constructor
  · intro e
    have hx : x ∈ ({a,b} : Finset (Fin n)) := e ▸ mem_insert_self _ _
    have hy : y ∈ ({a,b} : Finset (Fin n)) := e ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert,mem_singleton] at hx hy
    grind
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact pair_comm _ _

end SmallReset

/- A bound by sums of clique numbers -/

namespace SmallReset

open Finset

variable {n : ℕ}

def Admissible (h : Finset (Fin n) → ℕ) (f : Fin n → Fin n) :=
  ∀ S, h S ≤ h (S.image f) + 1

structure Labels (h : Finset (Fin n) → ℕ) : Prop where
  zero : ∀ S, h S = 0 ↔ S.card ≤ 1
  mono : Monotone h
  down : ∀ S, 1 < S.card → ∃ f, Admissible h f ∧ h (S.image f) < h S

variable {h : Finset (Fin n) → ℕ}

theorem Labels.positive (H : Labels h) (x y : Fin n) (ne : x ≠ y) :
    0 < h {x,y} := by
  apply Nat.pos_of_ne_zero
  intro e
  have := (H.zero _).mp e
  rw [card_pair ne] at this
  omega

/-- Follow a descent for P, applying all the same maps to S. -/
theorem merge_inside (H : Labels h) (P S : Finset (Fin n)) (sub : P ⊆ S) :
    ∃ T, T.card ≤ S.card - P.card + 1 ∧ h S ≤ h T + h P := by
  have aux (U V : Finset (Fin n)) :
      ∃ T, T.card ≤ V.card + 1 ∧ h (U ∪ V) ≤ h T + h U := by
    induction hd : h U using Nat.strong_induction_on generalizing U V with
    | h d ih =>
      by_cases sm : U.card ≤ 1
      · refine ⟨U ∪ V, ?_, by omega⟩
        have := card_union_le U V
        omega
      obtain ⟨f,hf,lt⟩ := H.down U (by omega)
      obtain ⟨T,ht,hw⟩ := ih _ (hd ▸ lt) _ (V.image f) rfl
      have hstep := hf (U ∪ V)
      rw [image_union] at hstep
      have c : (V.image f).card ≤ V.card := card_image_le
      exact ⟨T, by omega, by omega⟩
  obtain ⟨T,ht,hw⟩ := aux P (S \ P)
  rw [card_sdiff_of_subset sub] at ht
  rw [union_sdiff_of_subset sub] at hw
  exact ⟨T,ht,hw⟩

def Hard (h : Finset (Fin n) → ℕ) (j : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → j ≤ h {x,y}

noncomputable def weight (h : Finset (Fin n) → ℕ) (j : ℕ) : ℕ := by
  classical
  exact (univ.filter (Hard h j)).sup fun S => S.card - 1

def diam (h : Finset (Fin n) → ℕ) := (univ.powersetCard 2).sup h

theorem weight_ge {j : ℕ} {S : Finset (Fin n)} (e : Hard h j S) :
    S.card - 1 ≤ weight h j := by
  classical
  exact le_sup (f := fun T : Finset (Fin n) => T.card-1)
    (mem_filter.mpr ⟨mem_univ _,e⟩ : S ∈ univ.filter (Hard h j))

theorem weight_witness (h : Finset (Fin n) → ℕ) (j : ℕ) :
    ∃ S, Hard h j S ∧ weight h j = S.card - 1 := by
  classical
  have ne : (univ.filter (Hard h j)).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [Hard]⟩⟩
  obtain ⟨S,hs,eq⟩ := exists_mem_eq_sup _ ne fun T => T.card-1
  exact ⟨S,(mem_filter.mp hs).2,eq⟩

theorem pair_le {P : Finset (Fin n)} (hp : P.card = 2) (h : Finset (Fin n) → ℕ) :
    h P ≤ diam h :=
  le_sup (s := univ.powersetCard 2) (f := h) (mem_powersetCard.mpr ⟨subset_univ _,hp⟩)

theorem diam_pair (h : Finset (Fin n) → ℕ) (hn : 2 ≤ n) :
    ∃ x y : Fin n, x ≠ y ∧ diam h = h {x,y} := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have ne : a ≠ b := by intro e; have := congrArg Fin.val e; simp [a,b] at this
  have ex : (univ.powersetCard 2 : Finset (Finset (Fin n))).Nonempty :=
    ⟨{a,b},mem_powersetCard.mpr ⟨subset_univ _,card_pair ne⟩⟩
  obtain ⟨P,hp,he⟩ := exists_mem_eq_sup _ ex h
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
  exact ⟨x,y,hxy,he⟩

theorem diam_pos (H : Labels h) (hn : 2 ≤ n) : 0 < diam h := by
  obtain ⟨x,y,hxy,hd⟩ := diam_pair h hn
  rw [hd]
  exact H.positive _ _ hxy

theorem weight_one (H : Labels h) : weight h 1 = n-1 := by
  obtain ⟨S,_,hw⟩ := weight_witness h 1
  have le : S.card ≤ n := by simpa using card_le_univ S
  have e : Hard h 1 univ := fun x _ y _ ne => H.positive x y ne
  have := weight_ge e
  rw [card_univ,Fintype.card_fin] at this
  omega

theorem weight_pos (hn : 2 ≤ n) (j : ℕ) (le : j ≤ diam h) : 0 < weight h j := by
  obtain ⟨x,y,hxy,hd⟩ := diam_pair h hn
  have e : Hard h j {x,y} := by
    intro a ha b hb ne
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact (ne rfl).elim
    · exact hd ▸ le
    · rw [pair_comm]
      exact hd ▸ le
    · exact (ne rfl).elim
  have a := weight_ge e
  rw [card_pair hxy] at a
  omega

/-- The largest clique at a positive distance contains a pair at precisely
that distance, possibly after applying letters that preserve its size. -/
theorem exact_clique (H : Labels h) (hn : 2 ≤ n) (j : ℕ) (pos : 1 ≤ j)
    (le : j ≤ diam h) :
    ∃ S, Hard h j S ∧ S.card = weight h j + 1 ∧
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ h {x,y} = j := by
  classical
  let P (d : ℕ) := ∃ S, Hard h j S ∧ S.card = weight h j + 1 ∧
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ h {x,y} = d
  have ex : ∃ d, P d := by
    obtain ⟨S,hs,he⟩ := weight_witness h j
    have := weight_pos hn j le
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < S.card by omega)
    exact ⟨_,S,hs,by omega,x,hx,y,hy,ne,rfl⟩
  obtain ⟨S,hs,sc,x,hx,y,hy,ne,he⟩ := Nat.find_spec ex
  have lo := hs x hx y hy ne
  by_cases eq : h {x,y} = j
  · exact ⟨S,hs,sc,x,hx,y,hy,ne,eq⟩
  have larger (u) (hu : u ∈ S) (v) (hv : v ∈ S) (huv : u ≠ v) :
      j < h {u,v} := by
    have lb := Nat.find_min' ex (show P (h {u,v}) from ⟨S,hs,sc,u,hu,v,hv,huv,rfl⟩)
    omega
  obtain ⟨f,hf,lt⟩ := H.down {x,y} (by rw [card_pair ne]; decide)
  have inj : Set.InjOn f S := by
    intro a ha b hb e
    by_contra neq
    have z := (H.zero (({a,b} : Finset (Fin n)).image f)).mpr (by simp [e])
    have := hf {a,b}
    have := larger a ha b hb neq
    omega
  have hard : Hard h j (S.image f) := by
    intro a ha b hb hab
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    have := larger u hu v hv (fun e => hab (congrArg f e))
    have hu' := hf {u,v}
    rw [image_insert,image_singleton] at hu'
    omega
  have candidate : P (h (({x,y} : Finset (Fin n)).image f)) := by
    rw [image_insert,image_singleton]
    exact ⟨S.image f,hard,(card_image_of_injOn inj).trans sc,
      f x,mem_image_of_mem _ hx,f y,mem_image_of_mem _ hy,fun e => ne (inj hx hy e),rfl⟩
  exact (Nat.find_min ex (lt.trans_eq he) candidate).elim

/-- Charge the contraction of a set to its cheapest pair. Each level
used by this contraction contributes a unit of the available clique size. -/
theorem charge (H : Labels h) (S : Finset (Fin n)) :
    h S ≤ ∑ j ∈ Ioc 0 (diam h), min (S.card-1) (weight h j) := by
  induction hd : S.card using Nat.strong_induction_on generalizing S with
  | h d ih =>
    by_cases sm : S.card ≤ 1
    · rw [(H.zero S).mpr sm]
      exact Nat.zero_le _
    obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < S.card by omega)
    have ne : (S.powersetCard 2).Nonempty :=
      ⟨{x,y},mem_powersetCard.mpr ⟨insert_subset hx (singleton_subset_iff.mpr hy),card_pair hxy⟩⟩
    obtain ⟨P,hP,minimal⟩ := exists_min_image _ h ne
    obtain ⟨sub,cP⟩ := mem_powersetCard.mp hP
    have le := pair_le cP h
    obtain ⟨T,ht,ct⟩ := merge_inside H P S sub
    have it := ih T.card (by omega) T rfl
    have level (j : ℕ) :
        min (T.card-1) (weight h j) + (if j ≤ h P then 1 else 0) ≤
          min (d-1) (weight h j) := by
      split
      · have hard : Hard h j S := by
          intro u hu v hv huv
          have := minimal {u,v} (mem_powersetCard.mpr
            ⟨insert_subset hu (singleton_subset_iff.mpr hv),card_pair huv⟩)
          omega
        have := weight_ge hard
        omega
      · omega
    have sum : (∑ j ∈ Ioc 0 (diam h), if j ≤ h P then (1 : ℕ) else 0) = h P := by
      rw [← sum_filter]
      have same : (Ioc 0 (diam h)).filter (fun j => j ≤ h P) = Ioc 0 (h P) := by
        ext
        simp only [mem_filter, mem_Ioc]
        omega
      rw [same, sum_const, Nat.card_Ioc]
      simp
    have b := sum_le_sum (s := Ioc 0 (diam h)) (fun j _ => level j)
    rw [sum_add_distrib,sum] at b
    omega

noncomputable def budget (h : Finset (Fin n) → ℕ) (i : ℕ) :=
  ∑ j ∈ Ioc i (diam h), weight h j

theorem charged (H : Labels h) : h univ ≤ budget h 0 :=
  (charge H univ).trans (sum_le_sum (fun _ _ => min_le_right _ _))

theorem budget_step {i : ℕ} (hi : i < diam h) :
    budget h i = weight h (i+1) + budget h (i+1) := by
  have e : Ioc i (diam h) = insert (i+1) (Ioc (i+1) (diam h)) := by
    ext
    simp only [mem_insert,mem_Ioc]
    omega
  rw [budget,e,sum_insert (by simp)]
  rfl

theorem initial_budget (H : Labels h) (hn : 2 ≤ n) (bad : (n-1)^2 < h univ) :
    price n ≤ budget h 1 := by
  have b := charged H
  rw [budget_step (diam_pos H hn),weight_one H] at b
  change h univ ≤ n-1 + budget h 1 at b
  change (n-1)^2 + 1 - (n-1) ≤ _
  omega

end SmallReset

/- Bounding the remaining charge by a recurrence on graphs -/

namespace SmallReset

open Finset

theorem costs_length (n k : Nat) : (costs n k).length = k+n := by
  induction k with
  | zero => simp [costs]
  | succ k ih => simp only [costs,List.length_cons,ih]; omega

theorem costs_lookup {n : Nat} (k i : Nat) (hi : i < n) :
    lookup i (costs n k) = lookup 0 (costs n (k-i)) := by
  induction k generalizing i with
  | zero =>
    simp only [costs,look,Nat.zero_sub]
    rw [List.getElem?_eq_getElem (by simpa using hi),
      List.getElem?_eq_getElem (by simp; omega)]
    simp
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih i (by omega)

theorem bounds_lookup {n k : Nat} (hn : 2 ≤ n) (hk : k ≤ price n) :
    lookup k (bounds n) = lookup 0 (costs n k) := by
  have len : ((costs n (price n)).take (price n + 1)).length = price n + 1 := by
    rw [List.length_take,costs_length]
    omega
  rw [bounds,look,List.getElem?_reverse (by omega),len,
    show price n + 1 - 1 - k = price n - k by omega,List.getElem?_take,if_pos (by omega)]
  rw [← look]
  by_cases small : price n - k < n
  · rw [costs_lookup _ _ small,show price n-(price n-k) = k by omega]
  have get (j a b : Nat) (he : j = a + b) :
      lookup a (costs n j) = lookup 0 (costs n b) := by
    subst j
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_add]
      exact ih
  exact get _ _ _ (by omega)

theorem quota_ge (n m : Nat) {k : Nat} (hk : k < n)
    (h : (high n k).testBit m = true) :
    k ≤ quota m (large n) := by
  suffices ∀ d, k < d → k ≤ quota m ((List.range d).reverse.map (high n)) from this n hk
  intro d hd
  induction d with
  | zero => omega
  | succ d ih =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.map_cons,quota]
    split
    · simp only [List.length_map,List.length_reverse,List.length_range]
      omega
    · have ne : k ≠ d := by
        intro eq
        subst d
        exact (by assumption : ¬ marked (high n k) m = true) ((marked_iff _ _).mpr h)
      exact ih (by omega)

variable {n : ℕ} [NeZero n] {h : Finset (Fin n) → ℕ}

def level (h : Finset (Fin n) → ℕ) (i : Nat) := h (edgeSet n i)
def layer (h : Finset (Fin n) → ℕ) (j : Nat) :=
  flags (dim n) fun i => decide (level h i = j)
def remaining (h : Finset (Fin n) → ℕ) (j : Nat) :=
  flags (dim n) fun i => decide (j < level h i)

theorem layer_at (h : Finset (Fin n) → ℕ) (j i : Nat) :
    (layer h j).testBit i = true ↔ i < dim n ∧ level h i = j := by
  simp only [layer,flags_at,decide_eq_true_eq]

theorem remaining_at (h : Finset (Fin n) → ℕ) (j i : Nat) :
    (remaining h j).testBit i = true ↔ i < dim n ∧ j < level h i := by
  simp only [remaining,flags_at,decide_eq_true_eq]

theorem layer_lt (h : Finset (Fin n) → ℕ) (j : Nat) :
    layer h j < 2^(dim n) := flags_lt _ _

theorem layer_succ (h : Finset (Fin n) → ℕ) (j : Nat) :
    Nat.xor (remaining h j) (remaining h (j+1)) = layer h (j+1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  change ((remaining h j ^^^ remaining h (j+1)).testBit i = true) ↔ _
  rw [Nat.testBit_xor,layer_at]
  have a := remaining_at h j i
  have b := remaining_at h (j+1) i
  cases ha : (remaining h j).testBit i <;> cases hb : (remaining h (j+1)).testBit i <;>
    simp [ha,hb] at a b ⊢ <;> grind

theorem all_remaining (H : Labels h) : remaining h 0 = low (dim n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [remaining_at,low_at]
  exact ⟨And.left,fun hi => ⟨hi,H.positive _ _ (left_ne hi)⟩⟩

theorem last_empty (h : Finset (Fin n) → ℕ) : remaining h (diam h) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨hi,hgt⟩ := (remaining_at _ _ _).mp he
  exact hgt.not_ge (pair_le (edge_card hi) h)

theorem exact_edge (H : Labels h) (hn : 2 ≤ n) (j : Nat) (hj : j < diam h) :
    ∃ S, Hard h (j+1) S ∧ S.card = weight h (j+1)+1 ∧
      ∃ i < dim n, edgeSet n i ⊆ S ∧ level h i = j+1 := by
  obtain ⟨S,hs,cs,x,hx,y,hy,ne,eq⟩ := exact_clique H hn (j+1) (by omega) hj
  obtain ⟨i,hi,e⟩ := pair_index ne
  exact ⟨S,hs,cs,i,hi,e ▸ insert_subset hx (singleton_subset_iff.mpr hy),by rwa [level,e]⟩

theorem layer_nonempty (H : Labels h) (hn : 2 ≤ n) (j : Nat) (hj : j < diam h) :
    layer h (j+1) ≠ 0 := by
  obtain ⟨_,_,_,i,hi,_,eq⟩ := exact_edge H hn j hj
  have a := (layer_at h (j+1) i).mpr ⟨hi,eq⟩
  intro e
  simp [e] at a

theorem diam_le_dim (H : Labels h) (hn : 2 ≤ n) : diam h ≤ dim n := by
  have sub : Ioc 0 (diam h) ⊆ (range (dim n)).image (level h) := by
    intro k hk
    obtain ⟨pos,le⟩ := mem_Ioc.mp hk
    obtain ⟨_,_,_,i,hi,_,e⟩ := exact_edge H hn (k-1) (by omega)
    exact mem_image.mpr ⟨i,mem_range.mpr hi,by omega⟩
  have := (card_le_card sub).trans card_image_le
  simpa using this

def Includes (h : Finset (Fin n) → ℕ) (j m : Nat) : Prop :=
  m < 2^(dim n) ∧ ∀ i < dim n, j < level h i → m.testBit i = true

theorem inc_self (h : Finset (Fin n) → ℕ) (j : Nat) :
    Includes h j (remaining h j) :=
  ⟨flags_lt _ _,fun i hi hj => (remaining_at _ _ i).mpr ⟨hi,hj⟩⟩

theorem clique_cost {j m : Nat} (c : Includes h j m) {S : Finset (Fin n)}
    (e : Hard h (j+1) S) : (cliques n (packSet S)).testBit m = true := by
  rw [cliques,restrict_at,low_at,bit_eq]
  refine ⟨c.1,?_⟩
  intro i hi
  obtain ⟨hi,ins⟩ := List.mem_filter.mp hi
  have lt := List.mem_range.mp hi
  have sub := (inside_pack lt S).mp ins
  rw [plane_at lt]
  exact ⟨c.1,c.2 i lt (e _ (sub (mem_insert_self _ _)) _
    (sub (mem_insert_of_mem (mem_singleton_self _))) (left_ne lt))⟩

theorem quota_bound (H : Labels h) (hn : 2 ≤ n) {j : Nat} (hj : j < diam h) :
    weight h (j+1) ≤ quota (remaining h j) (large n) := by
  obtain ⟨S,hs,cs,_⟩ := exact_edge H hn j hj
  have sn : S.card ≤ n := by simpa using card_le_univ S
  apply quota_ge n _ (by omega)
  rw [high,collect_at]
  refine ⟨packSet S,?_,clique_cost (inc_self h j) hs⟩
  rw [setsOf,List.mem_filter,List.mem_range,Nat.beq_eq,points_card]
  exact ⟨pack_lt S,cs⟩

theorem costs_sound (H : Labels h) (hn : 2 ≤ n) (t : Nat) {j m : Nat}
    (c : Includes h j m) (b : t ≤ budget h j) :
    (lookup 0 (costs n t)).testBit m = true := by
  induction t using Nat.strong_induction_on generalizing j m with
  | h t ih =>
    cases t with
    | zero =>
      rw [costs,look,List.getElem?_eq_getElem (by simp;omega)]
      simp only [List.getElem_replicate,Option.getD_some,low_at,bit_eq]
      exact c.1
    | succ t =>
      have hj : j < diam h := by
        by_contra! e
        have em : Ioc j (diam h) = ∅ := by ext; simp; omega
        simp [budget,em] at b
      obtain ⟨S,hs,cs,i,hi,sub,eq⟩ := exact_edge H hn j hj
      let u := weight h (j+1)-1
      have pos := weight_pos hn (j+1) hj
      have sn : S.card ≤ n := by simpa using card_le_univ S
      have uu : u+1 = weight h (j+1) := by unfold u; omega
      have ul : u < n-1 := by omega
      have mem : m.testBit i = true := c.2 i hi (by omega)
      have sub' : Includes h (j+1) (m - 2^i) := by
        refine ⟨(Nat.sub_le _ _).trans_lt c.1,?_⟩
        intro r hr hr'
        rw [cut_at mem]
        exact ⟨by intro er; subst r; omega,c.2 r hr (by omega)⟩
      rw [budget_step hj] at b
      have recu := ih (t-u) (by omega) sub' (by omega)
      rw [costs,lookup,grow,collect_at]
      refine ⟨u,List.mem_range.mpr ul,(collect_at _ _ _).mpr ⟨i,List.mem_range.mpr hi,?_⟩⟩
      change (covered n (u+1) i &&& (lookup u (costs n t) <<< bit i)).testBit m = true
      rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
        decide_eq_true_eq,bit_eq,costs_lookup _ _ (show u < n by omega)]
      refine ⟨?_,Nat.ge_two_pow_of_testBit mem,recu⟩
      rw [covered,collect_at]
      refine ⟨packSet S,?_,?_⟩
      · rw [setsOf,List.mem_filter,List.mem_range,Nat.beq_eq,points_card,uu]
        exact ⟨pack_lt S,cs⟩
      · rw [if_pos ((inside_pack hi S).mpr sub)]
        exact clique_cost c hs

theorem affordable (H : Labels h) (hn : 2 ≤ n) {j m t : Nat}
    (c : Includes h j m) (p : t ≤ price n) (b : t ≤ budget h j) :
    marked (lookup t (bounds n)) m = true := by
  rw [marked_iff,bounds_lookup hn p]
  exact costs_sound H hn t c b

end SmallReset

/- Columns for the permutations of the state set -/

namespace SmallReset

open Finset

/-- The bit with index k records a complete function table. -/
def Encodes {n : Nat} (c : Codes) (f : Fin n → Fin n) (k : Nat) :=
  k < c.width ∧ ∀ x y : Fin n, (c.col x.val y.val).testBit k = true ↔ f x = y

structure Base (n : Nat) (c : Codes) : Prop where
  represents : ∀ p : Equiv.Perm (Fin n), ∃ k, Encodes c p k
  valid : ∀ k < c.width, ∃ p : Equiv.Perm (Fin n), Encodes c p k

def stripe {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | a :: t => Nat.lor (if p a then 1 else 0) (Nat.shiftLeft (stripe p t) 1)

theorem stripe_at {α : Type} (p : α → Bool) (xs : List α) {i : Nat} (h : i < xs.length) :
    (stripe p xs).testBit i = p xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    change ((if p a then 1 else 0) ||| (stripe p xs <<< 1)).testBit i = _
    cases i with
    | zero => cases ha : p a <;> simp [ha]
    | succ i =>
      have hh : i < xs.length := by simpa using h
      have one : (1 : Nat).testBit (i+1) = false := by
        exact Nat.testBit_lt_two_pow (by rw [pow_succ]; have : 0 < 2^i := Nat.pow_pos (by decide); omega)
      cases ha : p a <;> simp [one,ih hh]

def permRows (n : Nat) := (List.finRange n).permutations'

def naturalBase (n : Nat) : Codes :=
  ⟨(permRows n).length,fun x y =>
    stripe (fun p : List (Fin n) => p[x]?.map Fin.val == some y) (permRows n)⟩

theorem natural_at (n : Nat) (x y : Fin n) {i : Nat} (hi : i < (permRows n).length) :
    ((naturalBase n).col x.val y.val).testBit i = true ↔
      (permRows n)[i][x.val]? = some y := by
  simp only [naturalBase,stripe_at _ _ hi,beq_iff_eq]
  cases (permRows n)[i][x.val]? <;> simp [Fin.val_inj]

theorem natural_is_base (n : Nat) : Base n (naturalBase n) := by
  constructor
  · intro p
    have hp : (List.finRange n).map p ∈ permRows n := by
      rw [permRows,List.mem_permutations']
      apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map p.injective)
        (List.nodup_finRange n)).mpr
      intro x
      simp only [List.mem_map,List.mem_finRange,true_and,iff_true]
      exact p.surjective x
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp hp
    refine ⟨k,hk,?_⟩
    intro x y
    rw [natural_at n x y hk,e,List.getElem?_map,
      List.getElem?_eq_getElem (by simp)]
    simp
  · intro k hk
    change k < (permRows n).length at hk
    let xs := (permRows n)[k]
    have p : xs.Perm (List.finRange n) :=
      List.mem_permutations'.mp (List.getElem_mem hk)
    have len : xs.length = n := by simpa using p.length_eq
    let f (x : Fin n) := xs[x.val]'(by rw [len]; exact x.isLt)
    have onto : Function.Surjective f := by
      intro y
      have ym : y ∈ xs := p.mem_iff.mpr (List.mem_finRange y)
      obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp ym
      exact ⟨⟨i,by omega⟩,ei⟩
    let e : Equiv.Perm (Fin n) := Equiv.ofBijective f ((Finite.surjective_iff_bijective).mp onto)
    refine ⟨e,hk,?_⟩
    intro x y
    rw [natural_at n x y hk]
    change xs[x.val]? = some y ↔ f x = y
    rw [List.getElem?_eq_getElem (by omega)]
    exact Option.some.injEq _ _ |>.to_iff

/-- A table of literal columns is used for the repeated kernel calculations. -/
def agrees (n : Nat) (c : Codes) : Bool :=
  Nat.beq c.width (naturalBase n).width &&
    (List.range n).all fun x => (List.range n).all fun y =>
      Nat.beq (c.col x y) ((naturalBase n).col x y)

theorem base_of_agrees (n : Nat) (c : Codes) (ok : agrees n c = true) : Base n c := by
  obtain ⟨w,tab⟩ := Bool.and_eq_true_iff.mp ok
  rw [Nat.beq_eq] at w
  have eq (f : Fin n → Fin n) (k : Nat) :
      Encodes c f k ↔ Encodes (naturalBase n) f k := by
    unfold Encodes
    rw [w]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro x
    apply forall_congr'
    intro y
    have co := List.all_eq_true.mp (List.all_eq_true.mp tab x.val
      (List.mem_range.mpr x.isLt)) y.val (List.mem_range.mpr y.isLt)
    rw [Nat.beq_eq] at co
    rw [co]
  constructor
  · intro p
    obtain ⟨k,hk⟩ := (natural_is_base n).represents p
    exact ⟨k,(eq _ _).mpr hk⟩
  · intro k hk
    obtain ⟨p,hp⟩ := (natural_is_base n).valid k (w ▸ hk)
    exact ⟨p,(eq _ _).mpr hp⟩

end SmallReset

/- All admissible maps occur in the extended alphabet -/

namespace SmallReset

open Finset

variable {n : Nat} {c : Codes} {f : Fin n → Fin n} {k : Nat}

theorem raw_shift (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl

theorem Encodes.old (e : Encodes c f k) (a b : Nat) : Encodes (clone c a b) f k := by
  have lt := e.1
  refine ⟨by change k < c.width+c.width; omega,?_⟩
  intro x y
  simp only [clone,Nat.lor_eq,Nat.land_eq,raw_shift,Nat.testBit_or,Nat.testBit_and,
    Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,low_at,e.2,
    lt,not_le.mpr lt,true_and,false_and,or_false]

theorem Encodes.duplicate (e : Encodes c f k) (a b : Fin n) :
    Encodes (clone c a.val b.val) (fun x => f (if x = a then b else x)) (c.width + k) := by
  have lt := e.1
  refine ⟨by change _ < c.width+c.width; omega,?_⟩
  intro x y
  have h : (if Nat.beq x.val a.val then b.val else x.val) =
      (if x = a then b else x).val := by
    simp only [Nat.beq_eq,Fin.val_inj]
    split <;> rfl
  simp only [clone,Nat.lor_eq,Nat.land_eq,raw_shift,Nat.testBit_or,Nat.testBit_and,
    Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,low_at,h,
    show ¬ c.width+k < c.width by omega,show c.width+k ≥ c.width by omega,
    Nat.add_sub_cancel_left,e.2,false_and,false_or,true_and]

theorem Encodes.extended (e : Encodes c f k) (l : List Nat) :
    Encodes (extend n c l) f k := by
  induction l with
  | nil => exact e
  | cons i is ih => exact ih.old _ _

variable [NeZero n] {h : Finset (Fin n) → ℕ}

/-- A collision can be undone by moving one endpoint to an unused point.
Repeating this gives a permutation from which the original map can be rebuilt. -/
theorem represent (B : Base n c) (l : List Nat) (hl : ∀ i ∈ l, i < dim n)
    (sub : ∀ i < dim n, f (left n i) = f (right n i) → i ∈ l) :
    ∃ k, Encodes (extend n c l) f k := by
  induction l generalizing f with
  | nil =>
    have inj : Function.Injective f := by
      intro x y he
      by_contra ne
      obtain ⟨i,hi,ei⟩ := pair_index ne
      have either := (match_pair ne).mp ei
      have co : f (left n i) = f (right n i) := by
        change left n i = x ∧ right n i = y ∨ left n i = y ∧ right n i = x at either
        grind
      exact List.not_mem_nil (sub i hi co)
    let p := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
    exact B.represents p
  | cons i is ih =>
    have bound : i < dim n := hl i (List.mem_cons_self)
    have tail : ∀ j ∈ is, j < dim n := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    by_cases eq : f (left n i) = f (right n i)
    · have ns : ¬ Function.Surjective f := fun hs =>
        left_ne bound ((Finite.surjective_iff_bijective.mp hs).1 eq)
      unfold Function.Surjective at ns
      push Not at ns
      obtain ⟨z,hz⟩ := ns
      let g (x : Fin n) := if x = left n i then z else f x
      have sub' : ∀ j < dim n, g (left n j) = g (right n j) → j ∈ is := by
        intro j hj he
        have ne := left_ne hj
        have a := hz (left n j)
        have b := hz (right n j)
        unfold g at he
        split at he <;> split at he
        · grind
        · grind
        · grind
        · have hx := sub j hj he
          rw [List.mem_cons] at hx
          grind
      obtain ⟨k,hk⟩ := ih tail sub'
      have recov : (fun x => g (if x = left n i then right n i else x)) = f := by
        funext x
        by_cases he : x = left n i
        · subst x
          simp [g,(left_ne bound).symm,eq]
        · simp [g,he]
      have dup := hk.duplicate (left n i) (right n i)
      rw [recov,left_val bound,right_val bound] at dup
      exact ⟨_,dup⟩
    · obtain ⟨k,hk⟩ := ih tail (fun j hj he =>
        (List.mem_cons.mp (sub j hj he)).resolve_left (by rintro rfl; contradiction))
      exact ⟨k,hk.old _ _⟩

theorem collapse_iff (H : Labels h) {i : Nat} (_hi : i < dim n) :
    h ((edgeSet n i).image f) = 0 ↔ f (left n i) = f (right n i) := by
  rw [H.zero,edgeSet,image_insert,image_singleton]
  by_cases e : f (left n i) = f (right n i)
  · simp [e]
  · simp [card_pair e,e]

theorem full_alphabet (H : Labels h) (B : Base n c) (hf : Admissible h f) :
    ∃ k, Encodes (alphabet n c (layer h 1)) f k := by
  apply represent B
  · exact fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
  intro i hi he
  rw [List.mem_filter,List.mem_range,marked_iff,layer_at]
  have le := hf (edgeSet n i)
  rw [(collapse_iff H hi).mpr he] at le
  have pos : 0 < level h i := H.positive _ _ (left_ne hi)
  change level h i ≤ 0+1 at le
  exact ⟨hi,hi,by omega⟩

end SmallReset

/- Images of edges and the table of possible moves -/

namespace SmallReset

open Finset

variable {n : Nat} [NeZero n] {c : Codes} {f : Fin n → Fin n} {k : Nat}
    {h : Finset (Fin n) → Nat}

theorem diag_at (e : Encodes c f k) {i : Nat} (hi : i < dim n) :
    (diag n c i).testBit k = true ↔ f (left n i) = f (right n i) := by
  rw [diag,collect_at]
  constructor
  · rintro ⟨j,hj,ok⟩
    let y : Fin n := ⟨j,List.mem_range.mp hj⟩
    have hy : j = y.val := rfl
    rw [← left_val hi,← right_val hi,hy,Nat.land_eq,Nat.testBit_and,
      Bool.and_eq_true,e.2,e.2] at ok
    exact ok.1.trans ok.2.symm
  · intro he
    refine ⟨(f (right n i)).val,List.mem_range.mpr (Fin.isLt _),?_⟩
    rw [← left_val hi,← right_val hi,Nat.land_eq,Nat.testBit_and,Bool.and_eq_true,e.2,e.2]
    exact ⟨he,rfl⟩

theorem hit_at (e : Encodes c f k) {i j : Nat} (hi : i < dim n) (hj : j < dim n) :
    (hit n c i j).testBit k = true ↔ (edgeSet n i).image f = edgeSet n j := by
  simp only [hit,← left_val hi,← right_val hi,← left_val hj,← right_val hj,Nat.land_eq,
    Nat.lor_eq,Nat.testBit_or,Nat.testBit_and,Bool.and_eq_true,Bool.or_eq_true,e.2,
    edgeSet,image_insert,image_singleton,match_pair (left_ne hj)]

omit [NeZero n] in
theorem block_at {i j : Nat} (hi : i < dim n) (hk : k < c.width) :
    (block n c j).testBit (i*c.width+k) = true ↔ (hit n c i j).testBit k = true := by
  simp only [block,collect_at,List.mem_range,raw_shift,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,Nat.land_eq,Nat.testBit_and,low_at]
  constructor
  · rintro ⟨v,_,vlo,vhi,he⟩
    have eq : i = v := by
      rcases lt_trichotomy i v with lt|eq|lt
      · have := Nat.mul_le_mul_right c.width (show i+1 ≤ v from lt)
        rw [Nat.add_mul,one_mul] at this
        omega
      · exact eq
      · have := Nat.mul_le_mul_right c.width (show v+1 ≤ i from lt)
        rw [Nat.add_mul,one_mul] at this
        omega
    subst v
    simpa using he
  · intro ok
    exact ⟨i,hi,by omega,by simpa,by simpa⟩

theorem front_at (h : Finset (Fin n) → Nat) (c : Codes) (j r : Nat) :
    (listFront n c (layer h j)).testBit r = true ↔
      ∃ t, t < dim n ∧ level h t = j ∧ (block n c t).testBit r = true := by
  simp only [listFront,collect_at,mem_points,layer_at]
  grind

def toward (n : Nat) (c : Codes) (s i : Nat) :=
  cell (low c.width) (listFront n c s) (edge n c i)

theorem toward_at (H : Labels h) (e : Encodes c f k)
    {i j : Nat} (hi : i < dim n) (hj : 0 < j) :
    (toward n c (layer h j) i).testBit k = true ↔ h ((edgeSet n i).image f) = j := by
  change ((low c.width &&& (listFront n c (layer h j) >>> (i*c.width))).testBit k = true) ↔ _
  rw [Nat.testBit_and,Bool.and_eq_true,low_at,Nat.testBit_shiftRight,front_at]
  refine ⟨?_,fun he => ⟨e.1,?_⟩⟩
  · rintro ⟨_,t,ht,et,ok⟩
    rw [block_at hi e.1,hit_at e hi ht] at ok
    rw [ok]
    exact et
  · have ne : f (left n i) ≠ f (right n i) := by
      intro eq
      have := (collapse_iff H hi).mpr eq
      omega
    obtain ⟨t,ht,et⟩ := pair_index ne
    have eq : (edgeSet n i).image f = edgeSet n t := by
      rw [et,edgeSet,image_insert,image_singleton]
    refine ⟨t,ht,?_,(block_at hi e.1).mpr ((hit_at e hi ht).mpr eq)⟩
    rwa [level,← eq]

end SmallReset

/- Choosing a numbering of the states -/

namespace SmallReset

open Finset

variable {n : Nat} {h : Finset (Fin n) → Nat}

def relabel (h : Finset (Fin n) → Nat) (p : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :=
  h (S.image p)

theorem Labels.relabel (H : Labels h) (p : Equiv.Perm (Fin n)) : Labels (SmallReset.relabel h p) := by
  have size (S : Finset (Fin n)) : (S.image p).card = S.card :=
    card_image_of_injective S p.injective
  constructor
  · intro S
    rw [SmallReset.relabel,H.zero,size]
  · exact fun _ _ sub => H.mono (image_subset_image sub)
  · intro S hS
    obtain ⟨f,hf,lt⟩ := H.down (S.image p) (by rwa [size])
    let g (x : Fin n) := p.symm (f (p x))
    have eq (T : Finset (Fin n)) : (T.image g).image p = (T.image p).image f := by
      simp [image_image,g,Function.comp_def]
    refine ⟨g,fun T => ?_,?_⟩
    · unfold SmallReset.relabel
      rw [eq]
      exact hf _
    · unfold SmallReset.relabel
      rwa [eq]

theorem relabel_full (h : Finset (Fin n) → Nat) (p : Equiv.Perm (Fin n)) :
    relabel h p univ = h univ := by
  unfold relabel
  have eq : univ.image p = univ := by
    ext x
    simp only [mem_image,mem_univ,true_and,iff_true]
    exact p.surjective x
  rw [eq]

theorem relabel_twice (h : Finset (Fin n) → Nat) (p q : Equiv.Perm (Fin n)) :
    relabel (relabel h p) q = relabel h (q.trans p) := by
  funext S
  rw [relabel,relabel,relabel,image_image]
  rfl

variable [NeZero n]

def Fixes (h : Finset (Fin n) → Nat) (p : Equiv.Perm (Fin n)) (j : Nat) :=
  ∀ i, 0 < i → i ≤ j → layer h i = layer (relabel h p) i

def Normal (h : Finset (Fin n) → Nat) :=
  ∀ (p : Equiv.Perm (Fin n)) (j : Nat), j < 15 → Fixes h p j →
    layer h (j+1) ≤ layer (relabel h p) (j+1)

/-- Take the lexicographically first list of pair layers over all numberings. -/
theorem normal_exists (h : Finset (Fin n) → Nat) :
    ∃ p : Equiv.Perm (Fin n), Normal (relabel h p) := by
  classical
  let key (p : Equiv.Perm (Fin n)) : Lex (Fin 15 → Nat) :=
    toLex fun i => layer (relabel h p) (i.val+1)
  obtain ⟨p,_,minim⟩ := exists_min_image univ key univ_nonempty
  refine ⟨p,fun q j hj prev => ?_⟩
  rw [relabel_twice]
  have le := minim (q.trans p) (mem_univ _)
  apply Pi.apply_le_of_toLex (i := (⟨j,hj⟩ : Fin 15)) le
  intro i hi
  have e := prev (i.val+1) (by omega) (by change i.val < j at hi; exact hi)
  rwa [relabel_twice] at e

omit [NeZero n] in
theorem top_bit {x y d : Nat} (le : x ≤ y)
    (agree : ∀ i, d+1 ≤ i → x.testBit i = y.testBit i) (bx : x.testBit d = true) :
    y.testBit d = true := by
  have e : (x >>> (d+1)) = (y >>> (d+1)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact agree _ (by omega)
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,pow_succ,
    ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at e
  have le' : x / 2 ^ d ≤ y / 2 ^ d := Nat.div_le_div_right le
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at bx ⊢
  omega

end SmallReset

/- Correctness of the symmetry test -/

namespace SmallReset

open Finset

theorem and_at (x y i : Nat) :
    (Nat.land x y).testBit i = true ↔ x.testBit i = true ∧ y.testBit i = true := by
  rw [Nat.land_eq,Nat.testBit_and,Bool.and_eq_true]

theorem or_at (x y i : Nat) :
    (Nat.lor x y).testBit i = true ↔ x.testBit i = true ∨ y.testBit i = true := by
  rw [Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true]

theorem subtract_at (x y i : Nat) :
    (Nat.xor x (Nat.land x y)).testBit i = true ↔ x.testBit i = true ∧ y.testBit i = false := by
  change (x ^^^ (x &&& y)).testBit i = true ↔ _
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide

theorem clear_at {m i : Nat} (h : m.testBit i = true) (j : Nat) :
    (Nat.xor m (bit i)).testBit j = true ↔ j ≠ i ∧ m.testBit j = true := by
  change (m ^^^ bit i).testBit j = true ↔ _
  rw [Nat.testBit_xor]
  by_cases hj : j = i
  · subst j
    simp [h,(bit_at i i).mpr rfl]
  · have no : (bit i).testBit j = false := Bool.eq_false_iff.mpr fun e => hj ((bit_at _ _).mp e).symm
    simp [no,hj]

theorem xor_cancel (m x : Nat) : Nat.xor m (Nat.xor m x) = x := by
  change m ^^^ (m ^^^ x) = x
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem nz_bit {x i : Nat} (h : x.testBit i = true) : x ≠ 0 := by
  intro e
  simp [e] at h

variable {n : Nat} [NeZero n] {h : Finset (Fin n) → Nat} {c : Codes} {g j : Nat}

def Group (h : Finset (Fin n) → Nat) (c : Codes) (j g : Nat) :=
  ∀ k, g.testBit k = true → ∃ p : Equiv.Perm (Fin n), Encodes c p k ∧ Fixes h p j

def PartialGroup (h : Finset (Fin n) → Nat) (c : Codes) (j d g : Nat) :=
  ∀ k, g.testBit k = true → ∃ p : Equiv.Perm (Fin n), Encodes c p k ∧ Fixes h p j ∧
    ∀ i, d ≤ i → (layer h (j+1)).testBit i = (layer (relabel h p) (j+1)).testBit i

def Result (h : Finset (Fin n) → Nat) (c : Codes) (j r : Nat) :=
  r ≠ 0 ∧ Group h c j (Nat.sub r 1)

theorem step_at (H : Labels h) {i k : Nat} (hi : i < dim n)
    {p : Equiv.Perm (Fin n)} (e : Encodes c p k) (j : Nat) :
    (toward n c (layer h (j+1)) i).testBit k = (layer (relabel h p) (j+1)).testBit i := by
  apply Bool.eq_iff_iff.mpr
  rw [toward_at H e hi (by omega), layer_at, and_iff_right hi]
  rfl

/-- Scan an edge mask from most to least significant bit. If its current bit
is set, minimality excludes any smaller image with the same higher bits. -/
theorem stabilise_sound (H : Labels h) (N : Normal h) (hj : j < 15)
    (d : Nat) (hd : d ≤ dim n) (good : PartialGroup h c j d g) :
    Result h c (j+1)
      (stabilise (low c.width) (listFront n c (layer h (j+1))) (layer h (j+1))
        (rows n c (List.range d).reverse) g) := by
  induction d generalizing g with
  | zero =>
    change Result h c (j+1) (g+1)
    refine ⟨by omega,?_⟩
    change Group h c (j+1) g
    intro k hk
    obtain ⟨p,e,prev,bits⟩ := good k hk
    refine ⟨p,e,fun i hi le => ?_⟩
    by_cases eq : i = j+1
    · subst i
      exact Nat.eq_of_testBit_eq (fun t => bits t (Nat.zero_le _))
    exact prev i hi (by omega)
  | succ d ih =>
    have lt : d < dim n := hd
    let l := layer h (j+1)
    let a := toward n c l d
    have er : rows n c (List.range (d+1)).reverse =
        edge n c d :: rows n c (List.range d).reverse := by
      simp [rows,List.range_succ]
    rw [er,stabilise]
    change Result h c (j+1)
      (if Nat.beq (Nat.land (bit d) l) 0 then
        stabilise (low c.width) (listFront n c l) l (rows n c (List.range d).reverse)
          (Nat.xor g (Nat.land g a))
       else if Nat.beq g (Nat.land g a) then
        stabilise (low c.width) (listFront n c l) l (rows n c (List.range d).reverse) g
       else 0)
    have cond : Nat.beq (Nat.land (bit d) l) 0 = true ↔ l.testBit d = false :=
      by rw [Nat.beq_eq,land_bit]
    cases b : l.testBit d with
    | false =>
      rw [if_pos (cond.mpr b)]
      apply ih (by omega)
      intro k hk
      obtain ⟨mem,skip⟩ := (subtract_at _ _ _).mp hk
      obtain ⟨p,e,prev,bits⟩ := good k mem
      refine ⟨p,e,prev,fun i hi => ?_⟩
      rcases hi.eq_or_lt with rfl|more
      · exact b.trans (skip.symm.trans (step_at H lt e j))
      exact bits _ more
    | true =>
      rw [if_neg (fun e => Bool.noConfusion (b.symm.trans (cond.mp e)))]
      have same : g = Nat.land g a := by
        apply Nat.eq_of_testBit_eq
        intro k
        apply Bool.eq_iff_iff.mpr
        rw [and_at]
        refine ⟨fun hk => ⟨hk,?_⟩,And.left⟩
        obtain ⟨p,e,prev,bits⟩ := good k hk
        exact (step_at H lt e j).trans (top_bit (N p j hj prev) bits b)
      rw [if_pos (Nat.beq_eq.mpr same)]
      apply ih (by omega)
      intro k hk
      obtain ⟨p,e,prev,bits⟩ := good k hk
      refine ⟨p,e,prev,fun i hi => ?_⟩
      rcases hi.eq_or_lt with rfl|more
      · exact b.trans (top_bit (N p j hj prev) bits b).symm
      exact bits _ more

theorem group_start (good : Group h c j g) : PartialGroup h c j (dim n) g := by
  intro k hk
  obtain ⟨p,e,prev⟩ := good k hk
  refine ⟨p,e,prev,fun i hi => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [layer_at,not_lt.mpr hi,false_and]

theorem group_sound (H : Labels h) (N : Normal h) (hj : j < 15) (good : Group h c j g) :
    Result h c (j+1)
      (groupStep (low c.width) (listFront n c (layer h (j+1))) (layer h (j+1))
        (downRows n c) g) := by
  unfold groupStep
  split
  · refine ⟨by decide,?_⟩
    change Group h c (j+1) 0
    intro k hk
    simp at hk
  · exact stabilise_sound H N hj _ (le_refl _) (group_start good)

theorem seed_group (H : Labels h) (N : Normal h) (B : Base n c) :
    Result h c 1 (goodSeed n c (layer h 1)) := by
  apply stabilise_sound (j := 0) H N (by decide) (dim n) le_rfl
  apply group_start
  intro k hk
  obtain ⟨p,e⟩ := B.valid k ((low_at _ _).mp hk)
  exact ⟨p,e,fun _ _ _ => by omega⟩

end SmallReset

/- Completeness of the first-layer enumeration -/

namespace SmallReset

open Finset

variable {n : Nat} [NeZero n] {h : Finset (Fin n) → Nat} {c : Codes}

theorem Includes.clear {j m i : Nat} (e : Includes h j m) (yes : m.testBit i = true)
    (no : (remaining h j).testBit i = false) : Includes h j (Nat.xor m (bit i)) := by
  constructor
  · apply Nat.lt_pow_two_of_testBit
    intro s hs
    apply Bool.eq_false_iff.mpr
    intro bad
    have yy := ((clear_at yes s).mp bad).2
    exact (e.1.trans_le (Nat.pow_le_pow_right (by decide) hs)).not_ge
      (Nat.ge_two_pow_of_testBit yy)
  · intro s hs more
    apply (clear_at yes s).mpr
    refine ⟨?_,e.2 _ hs more⟩
    rintro rfl
    have := (remaining_at h j s).mpr ⟨hs,more⟩
    simp [no] at this

theorem first_layer (H : Labels h) : Nat.xor (low (dim n)) (remaining h 1) = layer h 1 := by
  rw [← all_remaining H]
  exact layer_succ h 0

theorem first_remaining (H : Labels h) : Nat.xor (low (dim n)) (layer h 1) = remaining h 1 := by
  rw [← first_layer H,xor_cancel]

theorem seeds_sound (hn : 2 ≤ n) (H : Labels h) (N : Normal h) (B : Base n c)
    (pay : price n ≤ budget h 1) {st : List Nat} (ok : seeds n c st = true) :
    layer h 1 ∈ st := by
  let fits := lookup (price n) (bounds n)
  suffices aux : ∀ (xs : List Nat) (m : Nat), Includes h 1 m →
      (∀ i, i ∉ xs → m.testBit i = (remaining h 1).testBit i) →
      seedsAux n c fits st xs m = true → layer h 1 ∈ st by
    apply aux _ _ _ _ ok
    · exact ⟨low_lt _,fun i hi _ => (low_at _ _).mpr hi⟩
    · intro i hi
      rw [List.mem_range] at hi
      apply Bool.eq_iff_iff.mpr
      simp only [low_at,remaining_at,hi,false_and]
  intro xs
  induction xs with
  | nil =>
    intro m _ same pass
    have eq : m = remaining h 1 := Nat.eq_of_testBit_eq (fun i => same _ (by simp))
    have ne := layer_nonempty H hn 0 (diam_pos H hn)
    have good := (seed_group H N B).1
    change layer h 1 ≠ 0 at ne
    simpa only [seedsAux,eq,first_layer H,Bool.or_eq_true,Nat.beq_eq,ne,good,
      false_or,List.contains_iff_mem] using pass
  | cons i is ih =>
    intro m inc same pass
    rw [seedsAux,Bool.and_eq_true] at pass
    by_cases eq : m.testBit i = (remaining h 1).testBit i
    · apply ih m inc _ pass.2
      intro v hv
      by_cases eqv : v = i
      · exact eqv ▸ eq
      exact same _ (by simp [eqv,hv])
    have yes : m.testBit i = true ∧ (remaining h 1).testBit i = false := by
      have imp : (remaining h 1).testBit i = true → m.testBit i = true := by
        intro e
        obtain ⟨hi,more⟩ := (remaining_at _ _ _).mp e
        exact inc.2 i hi more
      grind
    have inc' := inc.clear yes.1 yes.2
    have marked' : marked fits (Nat.xor m (bit i)) = true := affordable H hn inc' le_rfl pay
    have pass' := pass.1
    rw [if_pos marked'] at pass'
    apply ih _ inc' _ pass'
    intro v hv
    apply Bool.eq_iff_iff.mpr
    rw [clear_at yes.1]
    by_cases eqv : v = i
    · subst v
      simp [yes.2]
    simp only [eqv,ne_eq,not_false_eq_true,true_and,same v (by simp [eqv,hv])]

end SmallReset

/- Correctness of subset certificates -/

namespace SmallReset

open Finset

variable {n : Nat} {h : Finset (Fin n) → Nat} {c : Codes} {a k : Nat}
    {f : Fin n → Fin n} {ds : List Nat}

def Complete (h : Finset (Fin n) → Nat) (c : Codes) :=
  ∀ f, Admissible h f → ∃ k, Encodes c f k

def Live (h : Finset (Fin n) → Nat) (c : Codes) (a : Nat) :=
  ∀ f k, Admissible h f → Encodes c f k → a.testBit k = true

/-- Each requested decrease has at least one admissible witness. -/
def Demands (h : Finset (Fin n) → Nat) (c : Codes) (ds : List Nat) :=
  ∀ d ∈ ds, ∃ f k, Admissible h f ∧ Encodes c f k ∧ Nat.testBit d k = true

theorem support_yes (live : Live h c a) (prior : Demands h c ds) :
    support a ds = true := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨f,k,adm,e,ok⟩ := prior d List.mem_cons_self
    have ne := nz_bit ((and_at _ _ _).mpr ⟨ok,live f k adm e⟩)
    have no : ¬ Nat.beq (Nat.land d a) 0 = true := by rwa [Nat.beq_eq]
    rw [support,if_neg no]
    exact ih (fun x hx => prior _ (List.mem_cons_of_mem _ hx))

theorem sends_subset (e : Encodes c f k) {s t : Nat} (ok : (sends n c s t).testBit k = true) :
    (readSet n s).image f ⊆ readSet n t := by
  rw [sends,restrict_at] at ok
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have co := ok.2 x.val ((mem_points _ _ _).mpr ⟨x.isLt,mem_read.mp hx⟩)
  obtain ⟨j,hj,he⟩ := (collect_at _ _ _).mp co
  obtain ⟨lt,b⟩ := (mem_points _ _ _).mp hj
  have eq := (e.2 x ⟨j,lt⟩).mp he
  rw [eq,mem_read]
  exact b

def Safe (h : Finset (Fin n) → Nat) (y r : Nat) : Prop :=
  ∀ s, y.testBit s = true → h (readSet n s) ≤ r

theorem safe_start (H : Labels h) : Safe h (startMask n) 0 := by
  intro s hs
  obtain ⟨i,_,hi⟩ := (collect_at _ _ _).mp hs
  obtain rfl := (bit_at _ _).mp hi
  apply le_of_eq
  rw [H.zero,card_le_one]
  intro x hx y hy
  rw [mem_read,bit_at] at hx hy
  exact Fin.ext (hx.symm.trans hy)

theorem safe_empty (h : Finset (Fin n) → Nat) (r : Nat) : Safe h 0 r := by
  intro _ hs
  simp at hs

theorem Safe.add {y r s : Nat} (sy : Safe h y r) (le : h (readSet n s) ≤ r) :
    Safe h (Nat.lor y (bit s)) r := by
  intro t ht
  rw [or_at,bit_at] at ht
  rcases ht with ok | rfl
  · exact sy t ok
  exact le

theorem Safe.advance {y z r : Nat} (sy : Safe h y r) (sz : Safe h z (r+1)) :
    Safe h (Nat.lor y z) (r+1) := by
  intro t ht
  rcases (or_at _ _ _).mp ht with yes|yes
  · exact (sy t yes).trans (Nat.le_succ _)
  · exact sz t yes

theorem response_le (H : Labels h) (e : Encodes c f k) {s y r len data : Nat}
    (sy : Safe h y r) (ok : (responses n c y s len data).testBit k = true) :
    h ((readSet n s).image f) ≤ r := by
  induction len generalizing data with
  | zero => simp [responses] at ok
  | succ len ih =>
    rw [responses,or_at] at ok
    rcases ok with ok|ok
    · split at ok
      · next yes => exact (H.mono (sends_subset e ok)).trans (sy _ ((marked_iff _ _).mp yes))
      · simp at ok
    exact ih ok

theorem play_step (H : Labels h) {s y r len data i : Nat}
    (sy : Safe h y r) (live : Live h c a) (prior : Demands h c ds)
    (ne : Nat.land a (lookup i ds) ≠ 0)
    (ok : Nat.land (responses n c y s len data) (Nat.land a (lookup i ds)) =
      Nat.land a (lookup i ds)) : h (readSet n s) ≤ r+1 := by
  have mem : lookup i ds ∈ ds := by
    apply look_mem
    intro eq
    simp [eq,Nat.land_eq] at ne
  obtain ⟨f,k,adm,e,take⟩ := prior _ mem
  have b := (and_at _ _ _).mpr ⟨live f k adm e,take⟩
  have acc : (responses n c y s len data).testBit k = true :=
    ((and_at _ _ _).mp (show (Nat.land (responses n c y s len data)
      (Nat.land a (lookup i ds))).testBit k = true by rwa [ok])).1
  exact (adm _).trans (Nat.add_le_add_right (response_le H e sy acc) _)

/-- A certificate is read from low bits to high bits. Each entry certifies
one upper bound from a completed earlier level, uniformly in the witness
for the chosen demand. -/
theorem replay_sound (H : Labels h) {q : Pos} (live : Live h c q.live)
    (prior : Demands h c q.prior) {fuel left y more code r : Nat}
    (sy : Safe h y r) (sm : Safe h more (r+1))
    (ok : replay n c q fuel left y more code = true) :
    h univ ≤ r + left := by
  induction fuel generalizing left y more code r with
  | zero => simp [replay] at ok
  | succ fuel ih =>
    rw [replay] at ok
    split at ok
    · next full =>
      have b := sy _ ((marked_iff _ _).mp full)
      rw [read_full] at b
      omega
    split at ok
    · contradiction
    next ne =>
      rw [Nat.beq_eq] at ne
      dsimp only at ok
      split at ok
      · contradiction
      next nonzero =>
        rw [Nat.beq_eq] at nonzero
        split at ok
        · next yes =>
          rw [Nat.beq_eq] at yes
          have step := play_step H sy live prior nonzero yes
          have sa := sm.add step
          split at ok
          · have b := ih (sy.advance sa) (safe_empty _ _) ok
            change h univ ≤ r+1+(left-1) at b
            omega
          · exact ih sy sa ok
        · contradiction

theorem terminal_sound (H : Labels h) {q : Pos} (live : Live h c q.live)
    (prior : Demands h c q.prior) {plans : List (Nat × Nat)}
    (ok : terminal n c plans q = true) : h univ ≤ (n-1)^2 := by
  unfold terminal at ok
  simpa only [Nat.zero_add] using replay_sound H live prior (safe_start H) (safe_empty _ _) ok

end SmallReset

/- Invariants at layer boundaries -/

namespace SmallReset

open Finset

variable {n : Nat} [NeZero n] {h : Finset (Fin n) → Nat} {c : Codes}
    {j a i : Nat} {ds : List Nat}

/-- The assertions needed at a boundary between two layers. -/
structure Position (h : Finset (Fin n) → Nat) (c : Codes) (j : Nat) (q : Pos) : Prop where
  todo : ∃ xs : List Nat, q.todo = rows n c xs ∧ xs.Nodup ∧
    ∀ i, i ∈ xs ↔ i < dim n ∧ j < level h i
  need : q.need = remaining h j
  price : q.goal ≤ SmallReset.price n
  bound : q.goal ≤ budget h j
  letters : Live h c q.live
  demands : Demands h c q.prior
  last : q.last = listFront n c (layer h j)
  perms : Group h c j q.sym

theorem descent (H : Labels h) (C : Complete h c) (hi : i < dim n)
    (lev : level h i = j+1) :
    ∃ f k, Admissible h f ∧ Encodes c f k ∧ h ((edgeSet n i).image f) = j := by
  obtain ⟨f,hf,lt⟩ := H.down (edgeSet n i) (by rw [edge_card hi]; decide)
  obtain ⟨k,e⟩ := C f hf
  have step := hf (edgeSet n i)
  unfold level at lev
  exact ⟨f,k,hf,e,by omega⟩

theorem start_letters (H : Labels h) (c : Codes) :
    Live h c (Nat.xor (low c.width) (Nat.land (low c.width)
      (collect (points (dim n) (remaining h 1)) (diag n c)))) := by
  intro f k adm e
  rw [subtract_at,low_at]
  refine ⟨e.1,Bool.eq_false_iff.mpr ?_⟩
  intro bad
  obtain ⟨i,hi,hc⟩ := (collect_at _ _ _).mp bad
  obtain ⟨lt,more⟩ := (remaining_at _ _ _).mp ((mem_points _ _ _).mp hi).2
  have z := (collapse_iff H lt).mpr ((diag_at e lt).mp hc)
  have := adm (edgeSet n i)
  unfold level at more
  omega

theorem start_prior (H : Labels h) (C : Complete h c) :
    Demands h c ((points (dim n) (layer h 1)).map (diag n c)) := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
  obtain ⟨lt,lev⟩ := (layer_at _ _ _).mp ((mem_points _ _ _).mp hi).2
  obtain ⟨f,k,adm,e,eq⟩ := descent (j := 0) H C lt lev
  exact ⟨f,k,adm,e,(diag_at e lt).mpr ((collapse_iff H lt).mp eq)⟩

theorem start_pos (H : Labels h) (N : Normal h) (B : Base n c) (b : price n ≤ budget h 1) :
    Position h (alphabet n c (layer h 1)) 1 (initial n c (layer h 1)) := by
  have C : Complete h (alphabet n c (layer h 1)) := fun _ adm => full_alphabet H B adm
  unfold initial
  rw [first_remaining H]
  refine ⟨⟨points (dim n) (remaining h 1),rfl,List.nodup_range.filter _,?_⟩,rfl,
    le_rfl,b,start_letters H _,start_prior H C,rfl,?_⟩
  · intro i
    rw [mem_points,remaining_at]
    tauto
  · intro k hk
    obtain ⟨p,e,fixes⟩ := (seed_group H N B).2 k hk
    exact ⟨p,e.extended _,fixes⟩

theorem new_demand (H : Labels h) (C : Complete h c) (hi : i < dim n)
    (hj : 0 < j) (lev : level h i = j+1) (live : Live h c a) (prior : Demands h c ds) :
    Nat.land a (toward n c (layer h j) i) ≠ 0 ∧
      Demands h c (toward n c (layer h j) i :: ds) := by
  obtain ⟨f,k,adm,e,eq⟩ := descent H C hi lev
  have b := (toward_at H e hi hj).mpr eq
  refine ⟨nz_bit ((and_at _ _ _).mpr ⟨live _ _ adm e,b⟩),fun d hd => ?_⟩
  rcases List.mem_cons.mp hd with rfl|inlist
  · exact ⟨f,k,adm,e,b⟩
  exact prior _ inlist

theorem stay_live (H : Labels h) (hi : i < dim n) (hj : 0 < j)
    (lev : j+1 < level h i) (live : Live h c a) :
    Live h c (Nat.xor a (Nat.land a (toward n c (layer h j) i))) := by
  intro f k adm e
  rw [subtract_at]
  refine ⟨live f k adm e,Bool.eq_false_iff.mpr ?_⟩
  intro eq
  have := (toward_at H e hi hj).mp eq
  have := adm (edgeSet n i)
  unfold level at lev
  omega

end SmallReset

/- Invariants during a scan of the edges -/

namespace SmallReset

open Finset

variable {n : Nat} [NeZero n] {h : Finset (Fin n) → Nat} {c : Codes}
    {j m z i : Nat} {xs keep : List Nat}

/-- During a scan, xs is unprocessed. The list keep consists of the
processed edges above the new layer. The table z collects the rows of
processed edges in the new layer. -/
structure Pending (h : Finset (Fin n) → Nat) (c : Codes) (j : Nat)
    (xs keep : List Nat) (m z : Nat) : Prop where
  fresh : xs.Nodup
  stored : keep.Nodup
  valid : ∀ v ∈ xs, v < dim n ∧ j < level h v
  kept : ∀ v, v ∈ keep ↔ v < dim n ∧ j+1 < level h v ∧ v ∉ xs
  bits : ∀ v, m.testBit v = true ↔ v < dim n ∧
    (j+1 < level h v ∨ level h v = j+1 ∧ v ∈ xs)
  tab : ∀ k, z.testBit k = true ↔
    ∃ v, v < dim n ∧ level h v = j+1 ∧ v ∉ xs ∧ (block n c v).testBit k = true

theorem pending_start (fresh : xs.Nodup)
    (valid : ∀ i, i ∈ xs ↔ i < dim n ∧ j < level h i) (c : Codes) :
    Pending h c j xs [] (remaining h j) 0 := by
  refine ⟨fresh,List.nodup_nil,fun v hv => (valid v).mp hv,?_,?_,?_⟩
  · intro v
    refine ⟨fun hv => (List.not_mem_nil hv).elim,?_⟩
    rintro ⟨hv,gt,no⟩
    exact (no ((valid _).mpr ⟨hv,by omega⟩)).elim
  · intro v
    rw [remaining_at,valid]
    omega
  · intro k
    rw [Nat.zero_testBit]
    refine ⟨by simp,?_⟩
    rintro ⟨v,hv,eq,no,_⟩
    exact (no ((valid _).mpr ⟨hv,by omega⟩)).elim

theorem Pending.covers (P : Pending h c j xs keep m z) : Includes h (j+1) m := by
  refine ⟨?_,fun v hv gt => (P.bits _).mpr ⟨hv,Or.inl gt⟩⟩
  apply Nat.lt_pow_two_of_testBit
  intro v hv
  exact Bool.eq_false_iff.mpr (fun e => hv.not_gt ((P.bits _).mp e).1)

theorem Pending.take (P : Pending h c j (i::xs) keep m z) (eq : level h i = j+1) :
    Pending h c j xs keep (Nat.xor m (bit i)) (Nat.lor z (block n c i)) := by
  obtain ⟨ni,nd⟩ := List.nodup_cons.mp P.fresh
  have hi := (P.valid i List.mem_cons_self).1
  have yes := (P.bits i).mpr ⟨hi,Or.inr ⟨eq,List.mem_cons_self⟩⟩
  refine ⟨nd,P.stored,fun v hv => P.valid v (List.mem_cons_of_mem _ hv),?_,?_,?_⟩
  · intro v
    rw [P.kept,List.mem_cons]
    by_cases hv : v = i
    · subst v
      simp [eq]
    · simp [hv]
  · intro v
    rw [clear_at yes,P.bits,List.mem_cons]
    by_cases hv : v = i
    · subst v
      simp [eq,ni]
    · simp [hv]
  · intro k
    rw [or_at,P.tab]
    constructor
    · rintro (⟨v,hv,ev,no,b⟩|b)
      · exact ⟨v,hv,ev,fun a => no (List.mem_cons_of_mem _ a),b⟩
      · exact ⟨i,hi,eq,ni,b⟩
    · rintro ⟨v,hv,ev,no,b⟩
      by_cases e : v = i
      · subst v
        exact Or.inr b
      exact Or.inl ⟨v,hv,ev,by simp [no,e],b⟩

theorem Pending.skip (P : Pending h c j (i::xs) keep m z) (gt : j+1 < level h i) :
    Pending h c j xs (i::keep) m z := by
  obtain ⟨ni,nd⟩ := List.nodup_cons.mp P.fresh
  have hi := (P.valid i List.mem_cons_self).1
  have notin : i ∉ keep := fun a => ((P.kept _).mp a).2.2 List.mem_cons_self
  refine ⟨nd,List.nodup_cons.mpr ⟨notin,P.stored⟩,
    fun v hv => P.valid v (List.mem_cons_of_mem _ hv),?_,?_,?_⟩
  · intro v
    rw [List.mem_cons,P.kept,List.mem_cons]
    by_cases hv : v = i
    · subst v
      simp [hi,gt,ni]
    · simp [hv]
  · intro v
    rw [P.bits,List.mem_cons]
    by_cases hv : v = i
    · subst v
      simp [gt]
    · simp [hv]
  · intro k
    rw [P.tab]
    apply exists_congr
    intro v
    rw [List.mem_cons]
    by_cases hv : v = i
    · subst v
      simp [gt.ne']
    · simp [hv]

theorem Pending.finish (P : Pending h c j [] keep m z) :
    m = remaining h (j+1) ∧ z = listFront n c (layer h (j+1)) ∧
      (∀ v, v ∈ keep ↔ v < dim n ∧ j+1 < level h v) := by
  refine ⟨?_,?_,fun v => ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [P.bits,remaining_at]
    simp
  · apply Nat.eq_of_testBit_eq
    intro k
    apply Bool.eq_iff_iff.mpr
    rw [P.tab,front_at]
    simp
  · rw [P.kept]
    simp

end SmallReset

/- Following the branch of the given labels -/

namespace SmallReset

open Finset

variable {n : Nat} [NeZero n] {h : Finset (Fin n) → Nat} {c : Codes}
    {j limit : Nat} {q : Pos}

theorem raw_ne {x y : Nat} (ne : x ≠ y) : ¬ Nat.beq x y = true := by rwa [Nat.beq_eq]

theorem row_cons (n : Nat) (c : Codes) (i : Nat) (xs : List Nat) :
    rows n c (i::xs) = edge n c i :: rows n c xs := rfl

/-- Every edge has one branch consistent with its actual level. On the
branch taking it, the new demand is witnessed. On the other branch all
admissible maps survive. -/
theorem fork_sound (H : Labels h) (N : Normal h) (C : Complete h c)
    (hn : 2 ≤ n) (pos : 0 < j) (last : j < diam h) (small : j < 15)
    (Q : Position h c j q) (lp : limit ≤ price n) (lb : limit ≤ budget h (j+1))
    {go : Pos → Bool} {xs keep : List Nat} {m a z : Nat} {ds : List Nat}
    (P : Pending h c j xs keep m z) (live : Live h c a) (prior : Demands h c ds)
    (ok : fork (makeWorld n c) go q limit (lookup limit (bounds n))
      (rows n c xs) (rows n c keep) m a ds z = true) :
    ∃ t, Position h c (j+1) t ∧ go t = true := by
  induction xs generalizing keep m a ds z with
  | nil =>
    obtain ⟨rfl,rfl,next⟩ := P.finish
    have lne := layer_nonempty H hn j last
    have result := group_sound H N small Q.perms
    have nilrow : rows n c [] = [] := rfl
    rw [nilrow,fork] at ok
    simp only [makeWorld,Q.need,layer_succ,if_neg (raw_ne lne),if_neg (raw_ne result.1)] at ok
    exact ⟨_,⟨⟨keep,rfl,P.stored,next⟩,rfl,lp,lb,live,prior,rfl,result.2⟩,ok⟩
  | cons i xs ih =>
    rw [row_cons,fork] at ok
    have cell_eq : cell (makeWorld n c).unit q.last (edge n c i) =
        toward n c (layer h j) i := by rw [Q.last]; rfl
    have flag : (edge n c i).flag = bit i := rfl
    have row : (edge n c i).row = block n c i := rfl
    simp only [cell_eq,flag,row] at ok
    obtain ⟨hi,lev⟩ := P.valid i List.mem_cons_self
    rcases (show j+1 ≤ level h i from lev).eq_or_lt with eq|gt
    · have a' := new_demand H C hi pos eq.symm live prior
      have P' := P.take eq.symm
      have fits := affordable H hn P'.covers lp lb
      rw [if_neg (raw_ne a'.1),Bool.and_eq_true] at ok
      have chosen := ok.1
      rw [if_pos fits] at chosen
      exact ih P' live a'.2 chosen
    · have P' := P.skip gt
      split at ok
      · exact ih P' live prior ok
      · have live' := stay_live H hi pos gt live
        have chosen := (Bool.and_eq_true_iff.mp ok).2
        rw [if_pos (support_yes live' prior)] at chosen
        exact ih P' live' prior chosen

theorem fork_level (H : Labels h) (N : Normal h) (C : Complete h c)
    (hn : 2 ≤ n) (pos : 0 < j) (last : j < diam h) (small : j < 15)
    (Q : Position h c j q) {go : Pos → Bool}
    (eq : limit = Nat.sub q.goal (quota q.need (large n)))
    (ok : fork (makeWorld n c) go q limit (lookup limit (bounds n))
      q.todo [] q.need q.live q.prior 0 = true) :
    ∃ t, Position h c (j+1) t ∧ go t = true := by
  have lp : limit ≤ price n := eq ▸ (Nat.sub_le _ _).trans Q.price
  have lb : limit ≤ budget h (j+1) := by
    have b := Q.bound
    rw [budget_step last] at b
    rw [eq,Q.need]
    change q.goal - quota (remaining h j) (large n) ≤ _
    have := quota_bound H hn last
    omega
  obtain ⟨xs,eq',nd,valid⟩ := Q.todo
  rw [eq',Q.need] at ok
  exact fork_sound H N C hn pos last small Q lp lb (pending_start nd valid c) Q.letters Q.demands ok

end SmallReset

/- From the finite checks to the bound -/

namespace SmallReset

open Finset

def InBox (b : Box) (x y : Nat) : Prop :=
  b.x ≤ x ∧ x < b.y ∧ b.u ≤ y ∧ y < b.v

variable {n : Nat} [NeZero n] {h : Finset (Fin n) → Nat} {c : Codes}
    {j k : Nat} {q : Pos} {plans : List (Nat × Nat)} {b : Box}

theorem gate_open (wherein : InBox b (layer h 2) (layer h 3)) (sum : j+(k+1) = 16) :
    gate b k (layer h (j+1)) = true := by
  unfold InBox at wherein
  unfold gate
  split
  · next eq =>
    rw [Nat.beq_eq] at eq
    rw [show j+1 = 2 by omega]
    simp only [Bool.and_eq_true,Nat.ble_eq]
    omega
  split
  · next eq =>
    rw [Nat.beq_eq] at eq
    rw [show j+1 = 3 by omega]
    simp only [Bool.and_eq_true,Nat.ble_eq]
    omega
  rfl

theorem check_sound (H : Labels h) (N : Normal h) (C : Complete h c)
    (hn : 2 ≤ n) (cap : diam h ≤ 15) (wherein : InBox b (layer h 2) (layer h 3))
    (pos : 0 < j) (le : j ≤ diam h) (sum : j+k = 16) (Q : Position h c j q)
    (ok : check (makeWorld n c) (terminal n c plans) b k q = true) :
    h univ ≤ (n-1)^2 := by
  induction k generalizing j q with
  | zero => exact terminal_sound H Q.letters Q.demands ok
  | succ k ih =>
    rw [check] at ok
    split at ok
    · exact terminal_sound H Q.letters Q.demands ok
    next ne =>
      have last : j < diam h := by
        apply le.lt_of_ne
        intro eq
        apply ne
        rw [Nat.beq_eq,Q.need,eq,last_empty]
      dsimp only at ok
      obtain ⟨t,T,pass⟩ := fork_level H N C hn pos last (by omega) Q rfl ok
      rw [Q.need,T.need,layer_succ,if_pos (gate_open wherein sum)] at pass
      exact ih (by omega) last (by omega) T pass

/-- A rectangular region is covered when every point has a checked box
containing it. The boxes may be refined independently for each first layer. -/
def Checked (n : Nat) (p : Codes) (plans : List (Nat × Nat)) (r : Nat) (b : Box) :=
  ∀ x y, InBox b x y → ∃ w, InBox w x y ∧ job n p plans r w = true

variable {p : Codes} {r : Nat}

omit [NeZero n] in
theorem Checked.direct (ok : job n p plans r b = true) : Checked n p plans r b :=
  fun _ _ loc => ⟨b,loc,ok⟩

omit [NeZero n] in
theorem Checked.splitX {x y u v : Nat} (t : Nat)
    (a : Checked n p plans r ⟨x,t,u,v⟩) (d : Checked n p plans r ⟨t,y,u,v⟩) :
    Checked n p plans r ⟨x,y,u,v⟩ := by
  rintro i j ⟨h1,h2,h3,h4⟩
  rcases lt_or_ge i t with lt | ge
  · exact a i j ⟨h1,lt,h3,h4⟩
  · exact d i j ⟨ge,h2,h3,h4⟩

omit [NeZero n] in
theorem Checked.splitY {x y u v : Nat} (t : Nat)
    (a : Checked n p plans r ⟨x,y,u,t⟩) (d : Checked n p plans r ⟨x,y,t,v⟩) :
    Checked n p plans r ⟨x,y,u,v⟩ := by
  rintro i j ⟨h1,h2,h3,h4⟩
  rcases lt_or_ge j t with lt | ge
  · exact a i j ⟨h1,h2,h3,lt⟩
  · exact d i j ⟨h1,h2,ge,h4⟩

theorem bound_normal (hn : 2 ≤ n) (small : dim n ≤ 15)
    (H : Labels h) (N : Normal h) (B : Base n p)
    {st : List Nat} (roots : seeds n p st = true)
    (jobs : ∀ r ∈ st, Checked n p plans r whole) : h univ ≤ (n-1)^2 := by
  by_contra! bad
  have pay := initial_budget H hn bad
  have root := seeds_sound hn H N B pay roots
  have lt (i : Nat) : layer h i < 32768 :=
    (layer_lt h i).trans_le (show 2^(dim n) ≤ 2^15 from Nat.pow_le_pow_right (by decide) small)
  obtain ⟨w,loc,ok⟩ := jobs _ root _ _ ⟨Nat.zero_le _,lt 2,Nat.zero_le _,lt 3⟩
  have Q := start_pos H N B pay
  have C : Complete h (alphabet n p (layer h 1)) := fun _ adm => full_alphabet H B adm
  have bound := check_sound (k := 15) H N C hn ((diam_le_dim H hn).trans small) loc (by decide) (diam_pos H hn) rfl Q ok
  exact bad.not_ge bound

theorem bound_all (hn : 2 ≤ n) (small : dim n ≤ 15)
    (H : Labels h) (perms : agrees n p = true) {st : List Nat} (roots : seeds n p st = true)
    (jobs : ∀ r ∈ st, Checked n p plans r whole) : h univ ≤ (n-1)^2 := by
  obtain ⟨q,N⟩ := normal_exists h
  have b := bound_normal hn small (H.relabel q) N (base_of_agrees _ _ perms) roots jobs
  rwa [relabel_full] at b

end SmallReset

/- Permutation columns, first layers and subset certificates -/

namespace SmallReset

/- Tables on 2 states. -/

def mat2 : List (List Nat) := [
  [1,2],
  [2,1]]
def p2 : Codes := ⟨2, fun i j => lookup j (mat2[i]?.getD [])⟩
def seeds2 : List Nat := []
def book2 : List (Nat × Nat) := []

/- Tables on 3 states. -/

def mat3 : List (List Nat) := [
  [9,6,48],
  [18,33,12],
  [36,24,3]]
def p3 : Codes := ⟨6, fun i j => lookup j (mat3[i]?.getD [])⟩
def seeds3 : List Nat := []
def book3 : List (Nat × Nat) := []

/- Tables on 4 states. -/

def mat4 : List (List Nat) := [
  [0x111111,0xe00e,0xee0,0xee0000],
  [0x222222,0xc10c1,0xc0011c,0x11cc00],
  [0x444444,0x830830,0x388003,0x3388],
  [0x888888,0x700700,0x77000,0x77]]
def p4 : Codes := ⟨24, fun i j => lookup j (mat4[i]?.getD [])⟩
def seeds4 : List Nat := [1]
def book4 : List (Nat × Nat) := [
  (0x8002004000400040004,
    0x3a0f1360e31e0d32a071320a2160c30e0520a031),
  (0x8002004000400020008,
    0x3a0f1360e01e0d02e0702a0b1320a0160c00e0500a031),
  (0x8002002000800040004,
    0x3a0f1360e32e0d41a0b1320612a0c1160a30e05412031),
  (0x8002002000800020008,
    0x3a0f1360e02e0d4320b12a0c1160a00e05412031),
  (0x8002001000800080004,
    0x3a0f2360e32e0d12a0b2320a11a0c2160630e05122032)]

/- Tables on 5 states. -/

def mat5 : List (List Nat) := [
  [
    0x84210842108421084210842108421,
    0x1e0001e0001e0001e0001e0001e,
    0xf7bc00000000000f7bc0,
    0xf7bc0f7bc000000,
    0xf7bc0f7bc000000000000000000000],
  [
    0x108421084210842108421084210842,
    0x3810038100381003810038100381,
    0xe70000843c00000e70000843c,
    0xe700000000000000843c0843ce7000,
    0x843c0843ce7000e70000000000000],
  [
    0x210842108421084210842108421084,
    0x60600606006060060600606006060,
    0xc000018f1800003c000018f1800003,
    0x18f18c0000c0000000030000318f18,
    0x30000318f1818f18c0000c0000],
  [
    0x421084210842108421084210842108,
    0x81c0081c0081c0081c0081c0081c00,
    0x3c210000e7000003c210000e700000,
    0xe73c2103c2100000000000000e7,
    0xe7000e73c2103c210],
  [
    0x842108421084210842108421084210,
    0x780007800078000780007800078000,
    0x3def000000000003def0000000000,
    0x3def03def000000000000000,
    0x3def03def]]
def p5 : Codes := ⟨120, fun i j => lookup j (mat5[i]?.getD [])⟩
def seeds5 : List Nat := [1,3]
def book5 : List (Nat × Nat) := [
  (0x200080480040041000100100100,
    0x761f76e1d06a1b4721a0561c72e150260b7460904a11332120160c70e05022034),
  (0x1000402400200200001000100100100,
    0x761f16e1d06a1b4721a05a1c43a160360e14e0d0621334a18432120160c70e05022033),
  (0x200080480040001008100100100,
    0x761f26e1d0661b26a194721a0561c22e150260b2460904a11432120160c20e05022032),
  (0x200080480040000804800040200,
    0x761f06e1d1661b06a191721a1561c02e151260b04a09132121160c00e05122030),
  (0x200080400050041000100100100,
    0x1d87c5b8749a5a5b3721a2561c13a1622c152360e1240b14e0d24409248694cd2185133212230061160c10e05222031),
  (0x1000402000280200001000100100100,
    0x761f16e1d06a1b4721a0561c12e150260b146090621114a18432120160c10e05022031),
  (0x200080400050001008100100100,
    0x761f16e1d06a1b4721a0561c12e150260b1460904a11432120160c10e05022031),
  (0x40010080004008100280108,
    0x7a1f4761e25e1d26e1726a1b4721a2561c24e1524a134621222a185320a2160c20e0520a034),
  (0x40010080004008000220118,
    0x7a1f4761e16e1d26a1b4721a1561c14e1514a134621212a184320a1160c10e05142034),
  (0x2000804000200400011000c0100,
    0x7a1f4761e25e1d26e1726a1b4721a2561c24e1524a134621222a184320a2160c20e05242034),
  (0x200080400020022808000200008,
    0x7a1f3761e15e1d16a174721a13a1c5360e11e0d12a074320a1160c10e0510a033),
  (0x40010080004004401220008,
    0x7a1f4761e75e1d76a174721a23a1c5360e71e0d72a074320a2160c70e0520a034),
  (0x200080400020022008100200008,
    0x7a1f4761e15e1d16a174721a13a1c5360e11e0d12a074320a1160c10e0510a034),
  (0x200080400020020808400200008,
    0x7a1f4761e15e1d16a175721a13a1c5360e11e0d12e0712a0b4320a1160c10e0510a034),
  (0x40010080004004001220018,
    0x7a1f4761e25e1d26a174721a2561c24e1524a134521232a144320a2160c20e05242034),
  (0x200080400020020008100280008,
    0x7a1f4761e25e1d26a174721a2561c24e1524a13462122521822a144320a2160c20e05242034),
  (0x200080400200028000a00080004,
    0x7a1f3761e23e1d23a0f3560e22e1521a0b3460624a1136212232182160c20e0520a033),
  (0x20008040020000b000100800020,
    0x7a1f4761e13e1d2720f4361c11e0d26207432181160c10e05242033),
  (0x20008040020000a000300800020,
    0x7a1f2761e13e1d1720f4361c11e0d16207432181160c10e05142034),
  (0x1000402001000048002000100800020,
    0x1e765f4761e13e1d25e0f26e172721b4361c11e0d24e0726213432180160c10e05242034),
  (0x1000402001000040003000100800020,
    0x7a1f3761e03e1d06a0f3721a0361c01e0d04a0736212032180160c00e0500a033),
  (0x8002010008000200008002000100800020,
    0x7a1f4761e03e1d05e0f06e1706a1b4721a0361c01e0d04e0704a1346212032180160c00e0500a034),
  (0x1000402001000040002000300800020,
    0x7a1f3761e03e1d06a0f3721a0361c01e0d04a0736212032180160c00e0500a033),
  (0x200080100110040800200200080,
    0x1e87d9d8785b8749786c5a3a576360e14e0d248c94d9283015868510484b854890448782c460244a81d8a0198582843814880a436),
  (0x40010020010008100880048,
    0x7a1f0761e26e1d8721b03a1c5360e22e0d8320b42a0c0160a20e05812034),
  (0x40010020010008000820058,
    0x7a1f0761e16e1d8721b03a1c0360e12e0d8620b0321802a0c0160a10e05842030),
  (0x40010020010004001240014,
    0x7a1f0761e26e1d85a1b0721606a1c8561a24e15852130321402a0c0160a20e05842030),
  (0x1000400801800010000800200200080,
    0x7a1f4761e16e1d25e1b1721746a1c0561a12e1521e0b1520742a142160a10e05212034),
  (0x200080100100040800600200080,
    0x1e87d1d8785b874d786c5a3a574360e14e0d348c94d1283015868510484b854c9044d482d140250a8500582843814d012434),
  (0x200080080080049000100800020,
    0x7a1f5761e16e1d2721b33a1c55a0e5361614e0d2321331a0c5160610e05212033),
  (0x200080080080049000100100100,
    0x7a1f3761e16e1d2721b33a1c5360e14e0d2321331a0c5160610e05212033),
  (0x200080080080048000300800020,
    0x7a1f2761e16e1d1721b53a1c55a0e5361614e0d162135321851a0c5160610e05142035),
  (0x1000400400400240001000100100100,
    0x7a1f5761e16e1d2721b53a1c5360e14e0d262135321851a0c5160610e05242035),
  (0x40010010010005801020008,
    0x761f76e1d36a1b1721a358e970553656754d139cb8550b034d22a4b132124300a31a0c1160670e05306037),
  (0x40010010010005000160200,
    0x1e87c1d879db8751a86c1c8690e87015364e74e0d4621302a1802c1544a0b0480a0321241a0c0160670e05442030),
  (0x40010010010005001120008,
    0x1e87c5d879db8751a86c5c8691687055365672e1544c0d462131280b14a181500a432145301241a0c1160670e05422031),
  (0x40010010010005000120208,
    0x1e87c5d879db8751a86c5c8690e87055364e74e0d4621312a1812c1544a0b1480a1321241a0c1160670e05442031),
  (0x40010010010005001140004,
    0x1e87c5d879db8751a86c5c8691687055365672e1544c0d462131280b14a181500a432145301241a0c1160670e05422031),
  (0x4001001001000500110000c,
    0x1d87ddb8751a86c1c8691687015365672e1544c0d462130280b04a180500a432145301241a0c0160670e05422030),
  (0x40010010010004800260200,
    0x7a1f0761e76e1d46a1b0721a45a1c054d959d38550b2a5322c0d42a0b0320a41a0c0160670e05422030),
  (0x40010010010004801220008,
    0x1e87c5d879db8751a86c5c8690e87055364e74e1542c0d462131480b12a1815012432141300a41a0c1160670e05442031),
  (0x40010010010004800220208,
    0x7a1f1761e76e1d46a1b1721a45a1c154d959d38550b265352c0d42a0b128091320a41a0c1160670e05422031),
  (0x40010010010004801240004,
    0x1e87c5d879db8751a86c5c8690e87055364e74e1542c0d462131480b12a1815012432140300a41a0c1160670e05442031),
  (0x4001001001000480120000c,
    0x1d87ddb8751a86c1c8690e87015364e74e1542c0d462130480b02a1805012432140300a41a0c0160670e05442030),
  (0x40010010010001801060100,
    0x7a1f1761e06e1d06a1b1721a05a1c1561642e1552a0b1320a41a0c1160600e05022031),
  (0x40010010010001801820008,
    0x761f76e1d26a1b1721a25a1c1561672e1552a0b1320a41a0c1160670e05222031),
  (0x200080080080009008100800020,
    0x7a1f2761e16e1d3721b45a1c2361614e0d3321341a0c2160610e05322032),
  (0x200080080080009008100100100,
    0x7a1f2761e16e1d3721b45a1c23a160360e14e0d3321341a0c2160610e05322032),
  (0x40010010010001001060120,
    0x7a1f2761e06e1d16a1b2721a15a1c2361614e0d1621324a182321211a0c2160600e05122032),
  (0x200080080080008008300800020,
    0x7a1f2761e16e1d06a1b2721a05a1c2361614e0d04a133321201a0c2160610e05022032),
  (0x40010010010001001020128,
    0x761f16e1d26a1b3721a25a1c3561612e152260b14a092321221a0c3160610e05206031),
  (0x200080080080008008100840020,
    0x7a1f3761e26e1d06a1b3721a05a1c3361624e0d0621334a183321201a0c3160620e05022033),
  (0x1000400400400040041000100100100,
    0x7a1f3761e16e1d06a1b3721a05a1c33a160360e14e0d0621334a183321201a0c3160610e05022033),
  (0x8002002002000200200001000100100100,
    0x761f16e1d06a1b3721a05a1c33a160360e14e0d0621334a183321201a0c3160610e05006031),
  (0x1010004000040200008000900080002,
    0x7a1f26e1e1761b55e1d13a1722e0e14a0b2621214618552111321420e0c10a032),
  (0x1010004000040020008008100080002,
    0x7a1f4761e55e1d13a1742e0e14a0b42a124460a552111321400e0c10a034),
  (0x1010000200080202020001000100004,
    0x7a1f45e1e1761713e1d13a0f44e0e1721311e1c11a07446061321110e0c10a034),
  (0x3002000800020100040000200400040,
    0x761f0721d2661c06a1955a1a236160560d06215252182261402a0951a0a21606022052),
  (0x3002000800800200001000100200080,
    0x6e1f1661b1721936a1c05a1a32e161460b162113521832a1401a0a30e06106031),
  (0x3004000100080200020000200200080,
    0x1e87c1d8785c5a5d25a1c06616168e9659a83815868548549885046860098184a825858285012452)]

/- Tables on 6 states. -/

def mat6 : List (List Nat) := [
  [
    0x41041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041,
    0xf8000003e000000f8000003e000000f8000003e000000f8000003e000000f8000003e000000f8000003e000000f8000003e000000f8000003e000000f8000003e000000f8000003e000000f8000003e000000f8000003e,
    0x3efbef8000000000000000000000003efbef8000000000000000000000003efbef8000000000000000000000003efbef8000000000000000000000003efbef8000000000000000000000003efbef80,
    0xfbefbe03efbef80fbefbe000000000000000000000000000000000000000000000000000000000000000000000fbefbe03efbef80fbefbe000000000,
    0xfbefbe03efbef80fbefbe000000000fbefbe03efbef80fbefbe000000000000000000000000000000000000000,
    0xfbefbe03efbef80fbefbe000000000fbefbe03efbef80fbefbe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000],
  [
    0x82082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082,
    0x3c040000f0100003c040000f0100003c040000f0100003c040000f0100003c040000f0100003c040000f0100003c040000f0100003c040000f0100003c040000f0100003c040000f0100003c040000f0100003c040000f01,
    0xf3cf0000104107c000000000000000f3cf0000104107c000000000000000f3cf0000104107c000000000000000f3cf0000104107c000000000000000f3cf0000104107c000000000000000f3cf0000104107c,
    0xf3cf0003cf3c000000000000000000041041f0104107c041041f3cf3c000000000000000000000000000000000f3cf0003cf3c000000000000000000041041f0104107c041041f3cf3c000,
    0xf3cf0003cf3c000000000000000000000000000000000000000000000000000000000000000000000000000000041041f0104107c041041f3cf3c000041041f0104107c041041f3cf3c000f3cf0003cf3c000000000000000000,
    0x41041f0104107c041041f3cf3c000041041f0104107c041041f3cf3c000f3cf0003cf3c000000000000000000f3cf0003cf3c000000000000000000000000000000000000000000000000000000000000000000000000000000],
  [
    0x104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104,
    0xe030000380c0000e030000380c0000e030000380c0000e030000380c0000e030000380c0000e030000380c0000e030000380c0000e030000380c0000e030000380c0000e030000380c0000e030000380c0000e030000380c0,
    0x38e000000c30f8e00000003000000038e000000c30f8e00000003000000038e000000c30f8e00000003000000038e000000c30f8e00000003000000038e000000c30f8e00000003000000038e000000c30f8e00000003,
    0xe380000000000000000000000000000c30f8e030c3e38e38000038e000000000000c00000030000000c30c3e38e380000000000000000000000000000c30f8e030c3e38e38000038e000000000000c00000030000000c30c3e38,
    0xc30f8e030c3e38e38000038e00000e38000000000000000000000000000e380000000000000000000000000000000000c00000030000000c30c3e380000000c00000030000000c30c3e380c30f8e030c3e38e38000038e00000,
    0xc00000030000000c30c3e380000000c00000030000000c30c3e380c30f8e030c3e38e38000038e000000c30f8e030c3e38e38000038e00000e38000000000000000000000000000e38000000000000000000000000000],
  [
    0x208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208,
    0x301c0000c070000301c0000c070000301c0000c070000301c0000c070000301c0000c070000301c0000c070000301c0000c070000301c0000c070000301c0000c070000301c0000c070000301c0000c070000301c0000c07000,
    0xc000000071f0c300000071c0000000c000000071f0c300000071c0000000c000000071f0c300000071c0000000c000000071f0c300000071c0000000c000000071f0c300000071c0000000c000000071f0c300000071c0000000,
    0x1c7c30c30000000c000000300000000000071c00001c71c7c30c071f0c300000000000000000000000000001c71c7c30c30000000c000000300000000000071c00001c71c7c30c071f0c300000000000000000000000000001c7,
    0x71c00001c71c7c30c071f0c301c7c30c30000000c000000300000001c7c30c30000000c000000300000000000000000000000000000000001c70000000000000000000000000001c70000071c00001c71c7c30c071f0c30,
    0x1c70000000000000000000000000001c70000071c00001c71c7c30c071f0c300000071c00001c71c7c30c071f0c301c7c30c30000000c000000300000001c7c30c30000000c00000030000000],
  [
    0x410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410,
    0x80f0000203c000080f0000203c000080f0000203c000080f0000203c000080f0000203c000080f0000203c000080f0000203c000080f0000203c000080f0000203c000080f0000203c000080f0000203c000080f0000203c0000,
    0x3e082080000f3cf0000000000000003e082080000f3cf0000000000000003e082080000f3cf0000000000000003e082080000f3cf0000000000000003e082080000f3cf0000000000000003e082080000f3cf000000000000000,
    0x3cf3cf8208203e082080f8208200000000000000000003cf3c000f3cf0000000000000000000000000000000003cf3cf8208203e082080f8208200000000000000000003cf3c000f3cf000000000000000000000000000000,
    0x3cf3c000f3cf0003cf3cf8208203e082080f8208200003cf3cf8208203e082080f8208200000000000000000000000000000000000000000000000000000000000000000000000000000003cf3c000f3cf,
    0x3cf3c000f3cf0000000000000000003cf3c000f3cf0003cf3cf8208203e082080f8208200003cf3cf8208203e082080f820820],
  [
    0x820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820,
    0x7c000001f0000007c000001f0000007c000001f0000007c000001f0000007c000001f0000007c000001f0000007c000001f0000007c000001f0000007c000001f0000007c000001f0000007c000001f0000007c000001f000000,
    0x1f7df7c000000000000000000000001f7df7c000000000000000000000001f7df7c000000000000000000000001f7df7c000000000000000000000001f7df7c000000000000000000000001f7df7c0000000000000000000000,
    0x7df7df01f7df7c07df7df0000000000000000000000000000000000000000000000000000000000000000000007df7df01f7df7c07df7df000000000000000000000000000000000000000000000000000000000000,
    0x7df7df01f7df7c07df7df0000000007df7df01f7df7c07df7df000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    0x7df7df01f7df7c07df7df0000000007df7df01f7df7c07df7df]]
def p6 : Codes := ⟨720, fun i j => lookup j (mat6[i]?.getD [])⟩
def seeds6 : List Nat := [1,3,7,15,35,36,37,44]
def book6 : List (Nat × Nat) := [
  (0x200881000008400102000220400100000408000100,
    0xee3f5e63b1f2392d63c1b6352ce2d5e2330c6381b2312562c1361524e0d5a21304628132112160c10e05522030),
  (0x8022040000202200804012044010004000,
    0xee3f9ea3b1e63a0f2390da3c2ae3606a2b6661a0721905a1c22e1602a0b1460a0321101a0c20e06022032),
  (0x40110200001002010224400100000400801000,
    0xee3f8ea3b0e63a1f2392da3c0ae362ca2b8c6321b23125a2c02e1624a0b846121321121a0c00e06222030),
  (0x41010040200100000880824080002010000008,
    0xee3f0ea3b0f23a26e3c0aa1b0ca2a0e23206a380721a22e1c08a0b0c2220623002a180320a20e0c082030),
  (0x200088102000100002000040010820010000220200,
    0xf63f5ee3d0d63b5ce350c6335ca317d2320a634566290561958e150c223186305462104a11792120a224162280161850e05042031),
  (0x200088002020100002200084000020010000220200,
    0xf63f5ee3d6f23b8b63c56e2d6561b58e156c2231863054621692118a224162280161850e05642031),
  (0x1000440010100800010000200084000020010000220200,
    0xf63f5ee3d0d63b5ce350ca337d2320a634566290561958e150c223186305462104a11792120a224162280161850e05042031),
  (0x40010220010080220020040080020000801010,
    0xf63fcee3d2ea3b1f23a2da3c1ba362b62ebce2d2e2331ca381b2322562cc2e152260bc460924a11032122160cc0e05222031),
  (0x1000408800402000801000100200400100004008000010,
    0xf63f5ee3d2ea3b1f23a2da3c1ba362b62ebce2d2e2330ca381b23225a2c13a162360e54e0d2a21304a28132122160cc0e05222030),
  (0x1000408800400010201084124200400,
    0xf63f7ee3d1e63b7ea399f23a1d63c7ae351662b7a61976a299721a1961c78e25162237861874a21932121160c70e05122037),
  (0x1000408800400010420040122240800,
    0xf63f3ee3d0e63b3ea390f23a0d63c46e350661b3aa190a62a3ca29072320561c42e150260b38a090862284a21032120160c40e05022034),
  (0x8002044002000081000820080102240800,
    0xf63f1ee3d3e63b1ea393f23a3d63c16e353a61b1ca29372323961c14e253a2131c228362303861814a21332123160c10e05322031),
  (0x8002044002000081000420120202020040,
    0xf63f6ee3d1e63b6ea397f23a1d63c6ae351662b6a61966a297721a1961c68e25162236861864a21732121160c60e05122036),
  (0x8002044002000082000a20020202020040,
    0xf63f5ee3d1e63b5ea392f23a1d63c5ae351a62b5c6291ca312b2321962c58e251a2235862854a21232121160c50e05122035),
  (0x1000408800400010400044020060c40,
    0xf63f6ee3d1e63b6ea391f23a1d63c66e351661b6aa191a62a6ca29172321561c62e151260b68a091a2226862864a21132121160c60e05122036),
  (0x200081100080001080120200400100004000081000,
    0xf63f0ee3d2e63b0ea391f23a2d63c0ae352662b0a6190c6292ca311b2322562c02e152260b0460924a11132122160c00e05222030),
  (0x8002044002000020448500104000081000,
    0xf63f0ee3d1e63b0ea391f23a1d63c0ae351662b0a6190ca291b2321562c02e151260b04a09132121160c00e05122030),
  (0x1000408800400004088020218884000,
    0xf63f1ee3d0e63b1ea390f23a0d63c1ae350662b16a190721a0561c22e150260b14a09032120160c10e05022031),
  (0x8002044002000020440101044410004000,
    0xf63f1ee3d0e63b1ea390f23a0d63c2ae350662b46a190721a0561c22e150260b14a09032120160c20e05022032),
  (0x1000408800400004088020210885000,
    0xf63f0ee3d1e63b0ea391f23a1d63c2ae351662b0a6190ca291b2321562c22e151260b04a09132121160c20e05122032),
  (0x1000408800400004088020218804010,
    0xf63f2ee3d1e63b2ea391f23a1d63c2ae351662b26a191721a1561c32e151260b24a09132121160c20e05122032),
  (0x8002044002000020440101084020081000,
    0xf63f0ee3d1e63b0ea391f23a1d63c0ae351662b0a6190ca291b2321562c02e151260b04a09132121160c00e05122030),
  (0x40010200014180000040004008030008800010,
    0xf63f5ee3d2da3b1ba362762e5b61d5ce2d2ca331b23223a2c1360e54e0d2c21314a30132122160c50e05282031),
  (0x40010200014080220020040080020000801010,
    0xf63f5ee3d2ea3b0f23a2da3c1ba3627a2e1b61e5ce2d2ca330b23225a2c13a162360e54e0d24a13032122160c50e0520a030),
  (0x1000408000502000801000100200400100004008000010,
    0xf63f5ee3d2ea3b1f23a2da3c1ba3627a2e1b61e5ce2d2e2330ca381b23225a2c13a162360e54e0d2a21304a28132122160c50e05222030),
  (0x2000810000a0001080120200400100004000081000,
    0xf63f0ee3d2ea3b1f23a2d63c0ae352662b0a6190c6292ca311b2322562c02e152260b0460924a11132122160c00e05222030),
  (0x8002040011010404014005020008000100,
    0xfa3f7f63e0de3d0ee370ea3b7f23a0d63c0ce350ca337aa328722a0961c04e250c21374a3072a128320a0160c00e05082037),
  (0x40010200208100000880820000810010400008,
    0xf63f0ee3d2f23b0763c0b61d0d62d0ce352e233072380361c0960d08e252c22306230032180160c00e05282030),
  (0x1000408000201004024110614000080,
    0xfa3f4f63e0de3d0ee370ea3b4f23a0d63c0ce350ca334e2320aa385722a03a1c5360e01e0d02e0702a0b4320a0160c00e0500a034),
  (0x1000408000201000030900e06002000,
    0xfa3f6f63e0de3d0ee370ea3b6f23a0d63c0ce350ca336e2320aa386722a7961c74e2574a136621282a186320a0160c00e05042036),
  (0x1000408000201000410904a02080800,
    0xfa3f6f63e4de3d4ee374ea3b6f23a4d63c4ce354ca336e23246a386721a4561c44e1544a139621242a186320a4160c40e05482036),
  (0x1000408000201000410804a22080800,
    0xfa3f1f63e5de3d5ee375ea3b1f23a5ba3c1b62e59e2d5ae2756e2b76a1b1721a5561c54e1554a131621252a181320a5160c50e05542031),
  (0x1000408000201000020920a02082080,
    0xfa3f2f63e1ee3d0ea3b2f23a0ba3c2762e16e1d06a1b2721a03a1c2360e12e0d0620b22a182320a0160c10e05042032),
  (0x8002040001008000104805030410000080,
    0xfa3f3f63e0de3d0ee370ea3b3f23a0d63c0ce350ca333e2320aa383722a03a1c3360e01e0d02e070620b32a183320a0160c00e05042033),
  (0x1000408000201000410104302180800,
    0xfa3f4f63e1de3d1ee371ea3b4f23a1d63c1ce351ca334e23216a384721a1561c14e1518a134a2221622842a184320a1160c10e05182034),
  (0x1000408000201000420002324180400,
    0xfa3f1f63e2de3d2ee372ea3b1f23a27a3c1ba1e1762e29e1d26e272aa1b1722a2961c24e2528a131622222a181320a2160c20e05282031),
  (0x2000810000401840c0100c04018,
    0x3e8fc3d8f8f78f4fa8dc3c8e8ee7a7c0b5d9b8ed745e39d79b4e75c5d3a9a99e2a68578b1c9a8ec705a33a2ca381c9360e31e0d32a078320a3160c30e0530a038),
  (0x2000810000401800c0100d04018,
    0x3e8fc3d8f9378f53a8dc3c8e92e7a7c0b5d9b92d745e49d79b5275c5d4a9a99eaa68579b1c9a92c705a43a2ca381c9360e41e0d42e07491492c0a8928a0524c82905831038152042430),
  (0x10004080002004243000820008c4000,
    0xfa3f0f63e4de3d4ea370f23a4ba3c07a2e2761e45e1d46a170721a43a1c0360e41e0d42a079320a4160c40e05442030),
  (0x1000408000200424300082000844010,
    0xfa3f1f63e4de3d4ea371f23a4ba3c1b62e49e2d45e2776a171721a43a1c1360e41e0d42a079320a4160c40e05442031),
  (0x2000810000400840e0100c04018,
    0x3e8fc3d8f8f78f4fa8dc3c8e8ee7a7c0b5d9b8ed745e39d79b4e75c5d3a9a99e6a68570b1c9a8ec705a3722c73a1c0360e31e0d32a079320a3160c30e0530a039),
  (0x1000408000200420300882000844010,
    0xfa3f1f63e4de3d4ea371f23a4ba3c1b62e49e2d45e2776a171721a43a1c1360e41e0d42a079320a4160c40e05442031),
  (0x2000810000400840c0104c04018,
    0xfa3f0f63e3de3d3ea370f23a3b9e9f02d766e3b5d178e75e6d39d7174ea6a679a9a15c2c726a3b1c168e5566c38d3994e34c55389298e4e0702248530a18988e860523340e352286181801c0d32a1402807928069320a3160c30e0530a039),
  (0x10004080002004043040820008c4000,
    0xfa3f0f63e4de3d4ea370f23a4ba3c07a2e2761e45e1d46a170721a43a1c0360e41e0d42e0742a0b2320a4160c40e05442030),
  (0x1000408000200404304082000844010,
    0xfa3f1f63e4de3d4ea371f23a4ba3c1b62e49e2d45e2776a171721a43a1c1360e41e0d42e0742a0b9320a4160c40e05442031),
  (0x10004080002004045040420008c4000,
    0xfa3f0f63e4de3d4ea370f23a4ba3c0762e49e1d4e2270d2384aa340722a43a1c0360e41e0d42e0742a0b9320a4160c40e05442030),
  (0x1000408000200404504042020880008,
    0xfa3f1f63e4de3d4ea371f23a47a3c1b61e45e2d4aa171722a43a1c1360e41e0d42e0742a0b9320a4160c40e05482031),
  (0x10004080002004044040620008c4000,
    0xfa3f0f63e1de3d1ea370f23a1ba3c0762e19e1d1e2270d2381aa340722a13a1c0360e11e0d12e0712a0b9320a1160c10e05142030),
  (0x1000408000200400410820e08804000,
    0xfa3f0f63e4de3d4ea370f23a2ba3c0762e46e1d25a1b06a160721a23a1c0360e42e0d2520b02a140320a2160c40e05242030),
  (0x2000810000400800e0100d04018,
    0xfa3f0f63e1de3d1ea370f23a1ba3c9b62e79e2d75e2786a179721a73a1c0360e11e0d12e071520b92a140320a1160c10e05142039),
  (0x1000408000200400300882800844010,
    0xfa3f1f63e5de3d5ea371f23a5ba3c1b62e59e2d55e2786a171721a53a1c1360e51e0d562071521852a141320a5160c50e05542031),
  (0x2000810000400800a0108504118,
    0xfa3f0f63e2de3d2ea370f23a27a3c0b61e25e2d2aa170722a23a1c0360e21e0d2a2070522802a140320a2160c20e05282030),
  (0x10004080002004005008428008c4000,
    0xfa3f0f63e2de3d2ea370f23a2ba3c0762e29e1d2e2270d2382aa340722a23a1c0360e21e0d22e072520b02a140320a2160c20e05242030),
  (0x2000810000400800c0104d04018,
    0xfa3f0f63e1de3d1ea370f23a1d63c1ce351ca330e2321d2381aa349b22a8962c88e258c22308a309a2228522872a140320a1160c10e05142039),
  (0x10004080002004004008228280c0100,
    0xfa3f1f63e3de3d3ea371f23a37a3c1b61e35e2d3aa171722a33a1c1360e31e0d3a2071522812a141320a3160c30e05382031),
  (0x8002040001002002004114040600804000,
    0xfa3f0f63e1de3d1ea370f23a1ba3c0762e19e1d1e2270d2381aa340722a13a1c0360e11e0d12e071520b02a140320a1160c10e05142030),
  (0x1000408000200400410100c08820808,
    0xfa3f2f63e4de3d4ea372f23a47a3c2b61e45e2d4aa172722a43a1c2360e41e0d4a2072522802a142320a4160c40e05482032),
  (0x2000810000400800e0000d24018,
    0xfa3f0f63e1de3d1ea370f23a17a3c0761e85e1d8aa170b22a8722c03a1c0360e11e0d1a2070522802a140320a1160c10e05182030),
  (0x1000408000200400500042920880008,
    0xfa3f1f63e3de3d3ea371f23a37a3c1b61e35e2d3aa171722a33a1c1360e31e0d3a2071522812a141320a3160c30e05382031),
  (0x2000810000400800c0004d0401c,
    0xfa3f0f63e1de3d1ea370f23a17a3c0761e95e1d9aa170b22a9722c03a1c0360e11e0d1a2070522802a140320a1160c10e05182030),
  (0x8002040001002002000014140504800008,
    0xfa3f2f63e5de3d5ea372f23a57a3c2b61e55e2d5aa172722a53a1c2360e51e0d5a2072522802a142320a5160c50e05582032),
  (0x200081001100800000400120400410000204000040,
    0xf63f2ee3d3f23b2763c1ce1d3e233272381361c18e0d3c22326230032181160c10e05382032),
  (0x200081005000020000c00020400400002000240800,
    0xfa3f1f63e07e3d0ea1f2f23a0763c03e1d0ca0f2e232072380361c01e0d08a072c222032302160c00e0500a031),
  (0x1000408028000100004000502002000010001000040800,
    0xfa3f2f63e07e3d0ea1f2f23a0763c03e1d0ca0f2e232072380361c01e0d08a072c222032302160c00e0500a032),
  (0x8002040040024000140015000502002000,
    0xfa3f5f63e17e3d1be1f1de2f1ea375f23a1763c13e1d13a0f9960e14e2518a139c22216230132181160c10e0510a035),
  (0x8002040040020000188102001810020400,
    0xfa3f2f63e07e3d0f21f2763c03e1d0b20f23a2c2960e04e250c21326230032180160c00e05082032),
  (0x40010200200100000980004080080000640800,
    0xfa3f2f63e57e3d6f21f2763c53e1d6e20f272381361c51e0d6c20726230132180160c50e05682032),
  (0x1000408008004000022000800020400400002204000040,
    0x3ef67f2f63e57e3d6be1f6de2f6ee376f23b2763c53e1d69e0f6ce276e233272380361c51e0d68e076c22326230032180160c50e05682032),
  (0x40010200200100000900014080080000600808,
    0xfa3f1f63e27e3d2f21f1763c23e1d2e20f172382361c21e0d2c20716230232181160c20e05282031),
  (0x800204004002000090000e002302002000,
    0xfa3f2f63e17e3d1ba1f6d62e16e3513a1b2960e14e2512a136920a1c22426230032180160c10e0510a032),
  (0x800204004002000090000c002302082000,
    0xfa3f3f63e27e3d2ba1f3d62e26e3523a1b3960e24e2522a133920a2c22436230032180160c20e0520a033),
  (0x800204004002000090000a000b02402000,
    0xfa3f1f63e07e3d0be1f0ea2f1f23a0763c03e1d06a0f1b21a0562c02e1502a0b1920a0c22416230032180160c00e0500a031),
  (0x40010200200100000800010004000102002000010000204000040,
    0xfa3f2f63e07e3d0be1f0de2f0ee370ea3b2f23a0763c03e1d09e0f0ce270ca332e232072380361c01e0d08e0708a232c22206230032180160c00e0500a032),
  (0x8002040040002400848404900000800010,
    0xfa3f3f63e1be3d1ea2f6f23a17a3c6761e13e1d13a0f3560e12e1512a0b3520a16214a32181160c10e0510a033),
  (0x8002040040002400848404100100800010,
    0xfa3f6f63e1be3d1ea2f6f23a17a3c6761e13e1d13a0f8560e12e151a20b6922814a2466212132181160c10e05182036),
  (0x8002040040000400808404101102800010,
    0xfa3f4f63e1be3d1ea2f4f23a17a3c4761e13e1d13a0f9560e12e151a20b4922814a2446212132181160c10e05182034),
  (0x8002040040000404008024020512000040,
    0xfa3f3f63e1be3d1de2f1ee371ea3b3f23a17a3c3761e13e1d1b20f3962c18e2518a233c22214a3036212132181160c10e05182033),
  (0x8002040040000400800401101902800010,
    0xfa3f4f63e1be3d1ea2f4f23a1b63c19e2d1ca274e23213a384560e12e151a20b4922814a2446212132180160c10e05182034),
  (0x40010200200002020000108006020112000040,
    0xfa3f7f63e1be3d1de2f1ee371ea3b7f23a17a3c7761e13e1d1b20f7962c18e2518a237c22214a3076212132181160c10e05182037),
  (0x10004010010010001009048020c2080,
    0xfa3f2f63e1ee3d6f23b2ba3c2762e16e1d6721b23a1c2360e12e0d6620b2321822a0c2160a10e05642032),
  (0x20008020020008018200098180c,
    0xfa3f0f63e2ee3d1da3b0f23607a3c0b61e2ae2d15e2b2b21706a2c0961a28e251c223052300321402a0c0160a20e05182030),
  (0x40010040080080120140100100040400400200,
    0xfa3f2f63e1ee3d8f23b2ea3c0d63a1ae358d22b2aa340562a12e158520b22a140160a10e05812032),
  (0x40010040080080020100004001004004401210,
    0xfa3f4f63e5ee3d1da3b4ba361f22e4ea3c1d63a5ae351d22b4aa341562a52e151c20b4a2301522802a141160a50e05182034),
  (0x8002004001102042200810004404001000,
    0xfa3f0f63e7ee3d8da3b0b63677a2d0ba1e0d62e7ae3585a2b0361673a0d0560e72e1581a0b0160670e0580a030),
  (0x400100200400440200a0800008010010400008,
    0xfa3f1f63e5ee3d2f23b17a3c1ba1e1da2e176365ce1d2e2331723813a1c19a0e1362658e0d28a237322221a0c1160650e05282031),
  (0x40010020040044020020810008010010400008,
    0xfa3f1f63e6ee3d2f23b17a3c1ba1e1da2e176366ce1d2e2331723813a1c19a0e1362668e0d2c223162300321811a0c1160660e05282031),
  (0x40010020040044020080004008030010400008,
    0xfa3f1f63e5ee3d2f23b17a3c1761e5ce1d2e2331723813a1c1360e58e0d2c223162301321811a0c1160650e05282031),
  (0x200080100200220100000080004008030010400008,
    0xf63f5ee3d1f23b07a3c0761e5ce1d1e2330723803a1c0360e58e0d1c223062300321801a0c0160650e05182030),
  (0x8002004008002802058a00002000020800,
    0xfa3f2f63e0ee3d0ea3b2f23a0ba3c2d62e7ae350ca2b2b23209a2c2362604e0d0621322a182520a0321421a0c2160600e05042032),
  (0x8002004008002802048a02002000020800,
    0xfa3f2f63e0ee3d0ea3b2f23a0ba3c2762e0ce1d0e2332aa382722a03a1c2560e08e150c2232a23008a282322201a0c2160600e05042032),
  (0x1000400801000500412140300200800,
    0xfa3f4f63e1ee3d0ea3b4f23a0da3c47a360761e1ce1d0e2334ca384723205a1c4361658e0d0a22348a284322201a0c4160610e05022034),
  (0x1000400801000500412140100240800,
    0xf63f1ee3d0ea3b4f23a0da3c4b6365ae2d0a62b1ca298723205a1c4361658e0d0862318a218322201a0c4160610e05006031),
  (0x8002004008002802090a00800200200800,
    0xfa3f4f63e1ee3d0ea3b4f23a0da3c47a360761e1ce1d0e2334ca384723205a1c4361618e0d0a22348a284322201a0c4160610e05022034),
  (0x10004008010005004081600004c0004,
    0x3d8ff3b8f53a8ecbc8e92e8f09e8b91d87b33875388ccaa8e09c8a90e87095364ec8e1544c0d4c223260132a2300281828a282500a432224301421a0c21606c0e05442032),
  (0x8002004008002802080a02000300200800,
    0xf63f1ee3d0ea3b2f23a0da3c27a360761e1ce1d0e2332ca382723205a1c2361668e0d0a22328a282322201a0c2160610e05006031),
  (0x100040080100050041010110c080008,
    0xf63fcee3d2ea3b0f23a2ba3c0b62ecae2d2ca2b0723223a1c09a0e29626c2e2524a0b052122321401a0c01606c0e05242030),
  (0x10004008010004c0500904208000010,
    0xf63fcee3d3ea3b0f23a3da3c0d6d9db338d62b0b6388cc1a0ac328e02a0682c8ca6c0aa168b0153656c2e1592c0d82a0b0320a81a0c01606c0e05322030),
  (0x100040080100048010b844010004000,
    0xfa3f3f63e4ee3d9ea3b3f23a9ba3c3da2e3d6364ae359ca2b3b23299a2c3562642e1594a0b3321291a0c3160640e05942033),
  (0x1000400801000480109844410004000,
    0xf63f2ee3d9ea3b4f23a9ba3c4762e26e1d9a61b2ca294b23299a2c4562622e1594a0b4321291a0c4160620e05906032),
  (0x100040080100048010a844210004000,
    0xfa3f4f63e5ee3d9ea3b4f23a9ba3c4da2e4d6365ae359ca2b4b23299a2c4562652e1594a0b4321291a0c4160650e05942034),
  (0x1000400801000480108844210084000,
    0xf63f6ee3d4ea3b5f23a4ba3c5da2e5d6366ae354ca2b5b23249a2c5562662e1544a0b5321241a0c5160660e05442035),
  (0x1000400801000480508104308000010,
    0xf63fcee3d4ea3b0f23a4da3c0d6d9db2b8d5338b51a0ac388cc2a068328e0340a92c8d2ac0c9168b0153656c2e1544c0d4a2130280b04a280500a43214a301241a0c01606c0e05422030),
  (0x1000400801000440111884408004000,
    0x3e8fd3d8fb3b8f67a8ed3c8ea768f11e76760b5d97b2b8b65b0765a8ad2a06d2c8aa5c06a568b126071255666c9553496c8e2594d298dd30564b2a5372c0d952129280b432140300a91a0c41606c0e05922034),
  (0x1000400801000440111844410004000,
    0xfa3f4f63ecee3d9ea3b4f23a9da3c4d6d9db338d66baa737ac2d9aa2b4b22a99a2c495599b2389653491a8c930564b2a5375212928117280b432140300a91a0c41606c0e05922034),
  (0x1000400801000440121882408004000,
    0xfa3f4f63e0ee3d6ea3b4f23a6da3c476360ae1d6aa2b4722a65a1c4361602e0d62a0b4320a61a0c4160600e05622034),
  (0x1000400801000440121882008084000,
    0xfa3f4f63e0ee3d6ea3b4f23a6da3c476360ae1d6aa2b4722a65a1c4361602e0d62a0b4320a61a0c4160600e05622034),
  (0x1000400801000440121842410004000,
    0xfa3f4f63e0ee3d6ea3b4f23a6da3c4b63606e2d6aa1b46a2a4b21a65a2c4361602e0d62a0b4320a61a0c4160600e05622034),
  (0x1000400801000440110884608004000,
    0x3e8fd7d8fb3b8f67a8ed7c8ea768f15e76760b5d97b2b8b65b0765a8ad6a06d6c8aa5c06a568b166071655666c9553496c56250361502e0d92a0b5320a91a0c51606c0e05922035),
  (0x1000400801000440110884208084000,
    0x3e8fd7d8fb3b8f67a8ed7c8ea768f15e76760b5d97b2b8b65b0765a8ad6a06d6c8aa5c06a568b166071655666c9553496c56250361502e0d92a0b5320a91a0c51606c0e05922035),
  (0x1000400801000440110884228000010,
    0xf63fcee3d4ea3b0f23a4da3c0bad9d85e8b82b8b51d07b1a8ac1b0752a86c2a0682c8a9168b0153656c361512e0d42a0b0320a41a0c01606c0e05422030),
  (0x1000400801000440110844610004000,
    0xfa3f5f63ecee3d9ea3b5f23a9da3c5d6d9db2d8d42b8b66a8ad6c8aa668b1655666c8e2594d298ccd0540b265302c0d952129280b52809332140300a91a0c51606c0e05922035),
  (0x1000400801000440110844210084000,
    0xfa3f5f63ecee3d9ea3b5f23a9da3c5d6d9db2d8d42b8b66a8ad6c8aa668b1655666c56256361502e0d92a0b5320a91a0c51606c0e05922035),
  (0x1000400801000440120882608004000,
    0xf63f0ee3d7ea3b5f23a7da3c576360ae1d7aa2b5722a75a1c5361602e0d72a0b5320a71a0c5160600e05706030),
  (0x1000400801000440120882208084000,
    0xf63f0ee3d7ea3b5f23a7da3c576360ae1d7aa2b5722a75a1c5361602e0d72a0b5320a71a0c5160600e05706030),
  (0x1000400801000440120842610004000,
    0xf63f0ee3d7ea3b5f23a7da3c5b63606e2d7661b06a193b21a75a2c5361602e0d72a0b5320a71a0c5160600e05706030),
  (0x1000400801000440120842210084000,
    0xf63f0ee3d7ea3b5f23a7da3c5b63606e2d7aa1b56a2a5b21a75a2c5361602e0d72a0b5320a71a0c5160600e05706030),
  (0x800200400800060200c880020000801010,
    0xfa3f0f63e2ee3d2ea3b0f23a2da3c0b6365ce2d5e2330ca380b23255a2c0361652e0d92a0b0320a91a0c0160620e05222030),
  (0x8002004008000602404901004008000010,
    0xf63fcee3d2ea3b0f23a2da3c0d636cae3556a2b0aa1a0b22a95a2c05616c2e1552a0b0320a91a0c01606c0e05222030),
  (0x8002004008000442004888020000881000,
    0xfa3f0f63e4ee3d8f23b1da3c0b6365ce2d8b23315a2c0361654e0d8321311a0c0160640e05822030),
  (0x8002004008000442004880021000881000,
    0xfa3f0f63e5ee3d8f23b1da3c0b6365ce2d8b23315a2c0361654e0d8321311a0c0160650e05822030),
  (0x40010020040002210024040080020000881000,
    0xfa3f0f63e5ee3d8f23b2da3c0ba361b62e5ce2d8b23325a2c03a161360e54e0d8321321a0c0160650e05822030),
  (0x200080100200010040726002140,
    0xfa3f6f63e3ee3d0ea3b6f23a0da3c6763656e1d96a1b6b21a59a2c6962694e2554a138321201a0c6160630e05022036),
  (0x800200400800040200c888020000801010,
    0xfa3f0f63e4ee3d2ea3b0f23a2da3c0b6365ce2d2e2330ca380b23225a2c0361654e0d2a21304a280321221a0c0160640e05222030),
  (0x800200400800040200c880021000801010,
    0xfa3f0f63e5ee3d2ea3b0f23a2da3c0b6365ce2d2ca338b23225a2c0361654e0d24a138321221a0c0160650e05222030),
  (0x200080100200010040526042140,
    0xfa3f7f63e4ee3d0ea3b7f23a0da3c7763666e1d56a1b7721a55a1c7361644e0d5621374a187321201a0c7160640e05022037),
  (0x8002004008000402004889020000801010,
    0xf63f5ee3d1ea3b0f23a1da3c0b6361ce2d1e2330ca380b23215a2c0361614e0d1a21304a280321211a0c0160610e05122030),
  (0x8002004008000402004881021000801010,
    0xfa3f0f63e1ee3d1ea3b0f23a1da3c0b6361ce2d1e2330ca380b23215a2c0361614e0d1a21304a280321211a0c0160610e05122030),
  (0x1000400801000080303101112000100,
    0xfa3f6f63e8ee3d1ea3b6f23a1da3c67a363b61e8ce2d1ca339723215a1c63a163960e84e2514a139321211a0c6160680e05122036),
  (0x1000400801000080603104104200400,
    0xfa3f6f63e2ee3d1ea3b6f23a1da3c6d6362ae3516a2b6721a15a1c7961688e251622364a187321211a0c6160620e05122036),
  (0x1000400801000080203124010220400,
    0xfa3f7f63e0ee3d0ea3b7f23a0da3c7d63646e3506a1b7b21a09a2c7962644e250621374a187321201a0c7160600e05022037),
  (0x200080100200010040624022540,
    0xfa3f7f63e1ee3d0ea3b7f23a0da3c7763616e1d26a1b7721a25a1c7361614e0d24a139321201a0c7160610e05022037),
  (0x8002004008000401018900081000820400,
    0xfa3f1f63e0ee3d0ea3b1f23a0da3c2763607a1d1b61e0ce2d0ca339723205a1c2361603a0d1960e04e2504a139321201a0c2160600e05022032),
  (0x1000400801000080203084124200400,
    0xfa3f7f63e3ee3d1ea3b7f23a1da3c7ba361762e66e1d16a1b7721a15a1c73a161360e34e0d1621374a187321211a0c7160630e05122037),
  (0x1000400801000080403144104200400,
    0xfa3f7f63e2ee3d1ea3b7f23a1da3c7d6362ae3516a2b7721a1b21c55a2c73a161360e24e0d1a21374a287321211a0c7160620e05122037),
  (0x1000400801000080403060022a00004,
    0xfa3f2f63e1ee3d1ea3b2f23a1da3c276361ae1d16a2b2b21a15a2c2361618e0d162232a21814a282321211a0c2160610e05122032),
  (0x1000400801000080601104504200400,
    0xfa3f7f63e2ee3d1ea3b7f23a1da3c7d6362ae3516a2b7721a15a1c83a161360e24e0d1a21374a287321211a0c7160620e05122037),
  (0x1000400801000080201084524200400,
    0xf63f5ee3d1ea3b8f23a1da3c8ba361762e56e1d16a1b8721a15a1c8961658e251462354a119321211a0c8160630e05106035),
  (0x1000400801000080401144504200400,
    0xf63f4ee3d1ea3b8f23a1da3c8d6362ae3516a2b8721a1b21c45a2c8961648e251462344a119321211a0c8160620e05106034),
  (0x200080100200010080220020040080020000801010,
    0xfa3f0f63e5ee3d2ea3b0f23a2da3c0ba362b62e5ce2d2e2330ca380b23225a2c03a162360e54e0d2a21304a280321221a0c0160650e05222030),
  (0x1000400801000080622120202020040,
    0xfa3f6f63ecee3d2ea3b6f23a2da3c6d636cae3526a2b6721a25a1c73a162360ec4e0d2a21364a286321221a0c61606c0e05222036),
  (0x1000400801000080622100306000040,
    0xfa3f6f63e0ee3d0ea3b6f23a0da3c676360ae1d06a2b6b21a05a2c6361608e0d0622364a187321201a0c6160600e05022036),
  (0x1000400801000080222180306000040,
    0xfa3f7f63e0ee3d0ea3b7f23a0da3c776360ae1d0aa2b76a2a8b21a09a2c75a268361608e0d0a22378a2874a228321201a0c7160600e05022037),
  (0x10004008010000802220a0222020040,
    0xfa3f7f63ecee3d1ea3b7f23a1da3c7d636cae351aa2b76a2a8721a15a1c73a161360ec4e0d1621374a187321211a0c71606c0e05122037),
  (0x1000400801000080422160202020040,
    0xfa3f7f63ecee3d2ea3b7f23a2da3c7d636cae3526a2b7721a29a1c75a2683a162360ec4e0d2a21374a287321221a0c71606c0e05222037),
  (0x200080100200010084408064c40,
    0xfa3f7f63e0ee3d0ea3b7f23a0da3c776360ae1d06a2b7b21a05a2c7361608e0d062237a21804a287321201a0c7160600e05022037),
  (0x1000400801000080422040326000040,
    0xfa3f7f63e0ee3d0ea3b7f23a0da3c776360ae1d06a2b7b21a05a2c7361608e0d062237a21804a287321201a0c7160600e05022037),
  (0x1000400801000080302101312000100,
    0xfa3f4f63e9ee3d1ea3b4f23a1da3c47a363ba1e3d62e96e3516a1b4b21a19a2c4562692e1512a0b4920a14a243321211a0c4160690e05122034),
  (0x1000400801000080602104204020440,
    0x3e8fdfd8f83b8f4ba8edfc8e8b68f1f576760adb9d4ab6c5d26a2b7681b8b1c968968b1d607225365698d3994a34c4d262237a01374a28748188321221a0c7160600e05222037),
  (0x1000400801000080202184204020440,
    0xf63f5ee3d2ea3b8f23a2da3c8d63656e3576a1b8b21a79a2c8962654e257621384a188321221a0c8160600e05206035),
  (0x1000400801000080202180204820440,
    0xfa3f8f63e0ee3d2ea3b8f23a2da3c8763626e1d46a1b8721a45a1c8361624e0d4621384a188321221a0c8160600e05222038),
  (0x1000400801000080202180204800444,
    0xfa3f8f63e0ee3d0ea3b8f23a0da3c8d63626e3506a1b8b21a0722c25a1c8961624e250621384a188321201a0c8160600e05022038),
  (0x1000400801000080202104214020440,
    0xf63f6ee3d1ea3b5f23a1da3c5d63666e3516a1b5b21a19a2c5962664e251621354a185321211a0c5160600e05122035),
  (0x1000400801000080202100214020540,
    0xfa3f6f63e0ee3d0ea3b6f23a0da3c6763606e1d56a1b6721a55a1c6361604e0d5621364a186321201a0c6160600e05022036),
  (0x40010020040002008084008500005000020400,
    0xfa3f3f63e0ee3d0ea3b3f23a0da3c3763607a1d3b61e0ce2d0e2333ca383723205a1c3361608e0d0a2233c2280623004a183321201a0c3160600e05022033),
  (0x1000400801000080202084224020440,
    0xf63f6ee3d2ea3b8f23a2da3c8d6360ae352a62b66a299721a25a1c8961618e252862364a219321221a0c8160600e05206036),
  (0x8002004008000401010401104104200400,
    0xfa3f8f63e1ee3d2ea3b8f23a2da3c8d6361ae3526e2b96a1b8721a25a1c8961618e252a2238622814a188321221a0c8160610e05222038),
  (0x1000400801000080402144204020440,
    0xf63f5ee3d2ea3b8f23a2da3c8d6365ae3576a2b8721a79a1c8962658e257862354a219321221a0c8160600e05206035),
  (0x1000400801000080402140204820440,
    0xfa3f8f63e0ee3d2ea3b8f23a2da3c876362ae1d26a2b8b21a25a2c8361624e0d4a21384a288321221a0c8160600e05222038),
  (0x8002004008000402010a01004104200400,
    0xfa3f8f63e1ee3d2ea3b8f23a2da3c8d6361ae3526a2b8721a2b21c15a2c8961618e25262238a21814a288321221a0c8160610e05222038),
  (0x1000400801000080402044224020440,
    0xf63f6ee3d2ea3b8f23a2da3c876362ae1d26a2b8b21a25a2c8361628e0d2862364a212321221a0c8160600e05206036),
  (0x1000400801000080402040224800444,
    0xfa3f8f63e0ee3d0ea3b8f23a0da3c876360ae1d06a2b8b21a05a2c8361608e0d062238a21804a288321201a0c8160600e05022038),
  (0x1000400801000080620120602020040,
    0x3d8ff3b8f4ba8ecfc8e8b68f0f58db2b8d49a8addc868a6871e55666c961598e252622374a188321221a0c31606c0e05222033),
  (0x10004008010000802200a02220a0040,
    0xf63fcee3d1ea3b5f23a1da3c5d636cae351aa2b56a2a9721a15a1c53a161360ec4e0d1621354a185321211a0c51606c0e05122035),
  (0x10004008010000804201602020a0040,
    0xf63fcee3d3ea3b4f23a3da3c4d636cae3536a2b4721a39a1c45a2693a163360ec4e0d3a21344a284321231a0c41606c0e05322034),
  (0x200080100200010060020a42414,
    0xf63fcee3d1ea3b4f23a1da3c4d636c6e3526a1b4b21a29a2c49626c4e252621344a184321211a0c41606c0e05122034),
  (0x10004008010000803001012120a0100,
    0xf63fcee3d1ea3b4f23a1da3c4d636c6e3516a1b4b21a19a2c49626c4e251621344a184321211a0c41606c0e05122034),
  (0x1000400801000080600104604020440,
    0xf63f0ee3d2ea3b4f23a2da3c4d6360ae3526a2b8721a25a1c93a162360e04e0d2a21384a288321221a0c4160600e05206030),
  (0x8002004008000401000401104504200400,
    0xf63f1ee3d2ea3b7f23a2da3c7d6361ae352662b86a197721a25a1c73a162360e14e0d2621374a187321221a0c7160610e05206031),
  (0x8002004008000402000a01004504200400,
    0xf63f1ee3d2ea3b6f23a2da3c6d6361ae3526a2b6721a29a1c6562672e152260b146092a21164a286321221a0c6160610e05206031),
  (0x8002004008000402000801000100200400100004008000010,
    0xf63f5ee3d2ea3b0f23a2da3c0ba362b62e5ce2d2e2330ca380b23225a2c03a162360e54e0d2a21304a280321221a0c0160650e05222030),
  (0x40010020200080000880c08810008000200004,
    0xfa3f2f63ecee3d1ba3b2b5d9bb2b8b5eb0756a8ac9c8a956870a55656c8e2578c155a2232622851a1821606c0e05122032),
  (0x40010020200080000880408110108000200004,
    0xfa3f2f63e4ee3d1ba3b2762e4ae1d1aa2b2722a15a1c2561658e151a2232622811a182160640e05122032),
  (0x40010020200080000880408010028020200004,
    0xfa3f1f63e5ee3d2ba3b17a2e2761e5ae1d2aa2b1722a25a1c1561658e152a2231622821a181160650e05222031),
  (0x40010020200080000880408100102001000044,
    0xfa3f2f63e5ee3d6ba3b2762e5ae1d6722b05a1c296165e22529a382562658e156a2232622801a182160650e05612030),
  (0x200080101000400004402040800810008000200004,
    0xfa3f2f63e5ee3d1ba3b2762e5ae1d1aa2b2722a15a1c2961654e2519a135562658e151a2232622811a182160650e05122032),
  (0x8002004040010000800030110600220200,
    0xfa3f1f63ecee3d0da3b1ea361f23a0ba3c1b5d9bb1b8b5db0761686c655656c4e2574c1584a13192127a2241622871a1811606c0e05042031),
  (0x40010020200080004000180803010000220200,
    0xfa3f1f63e0ee3d0da3b1ea361f23a0ba3c1762e76e1d85a1b1961674e2574a13192127a2241622871a181160600e05042031),
  (0x80020040400100008000301102002a0200,
    0xf63fcee3d0da3b1ea361f23a0ba3c1b62ec6e2d75a1b15616c4e1584a13192127a2241622871a1811606c0e05042031),
  (0x40010020200080004000088002014020220200,
    0xfa3f1f63e4ee3d6f23b7ba3c1b62e46e2d65a1b1961654e25692137a2241622801a181160640e05642031),
  (0x40010020200080004000088002010000a24200,
    0xfa3f1f63e5ee3d6f23b7ba3c1762e57a1d1b61e56e2d65a1b1961654e25692137a2241622801a181160650e05642031),
  (0x200080101000400020000440010020110000220200,
    0xfa3f1f63e5ee3d6f23b7ba3c1b62e56e2d65a1b19a160962654e25692137a2241622801a181160650e05642031),
  (0x40010020200080004000080003014020220200,
    0xfa3f1f63e4ee3d0da3b1ea361f23a0ba3c1b62e46e2d05a1b1961654e2504a13192120a2241622801a181160640e05042031),
  (0x40010020200080004000080003010000a24200,
    0xfa3f1f63e5ee3d0da3b1ea361f23a0ba3c1762e57a1d1b61e56e2d05a1b1961654e2504a13192120a2241622801a181160650e05042031),
  (0x1000400808002000100002000040010020110000220200,
    0xfa3f1f63e5ee3d0da3b1ea361f23a0ba3c1b62e56e2d05a1b19a160962654e2504a13192120a2241622801a181160650e05042031),
  (0x41000400801080000800044004402008080800,
    0xfa3f2ee3e1da3b27a362ba1e2ae2e1ca2b25a3223a1622e0e18a0b2a2221c228252302321420e0c10a032),
  (0x41000400001082008800010100000880024040,
    0xf63f1de3d2b63719e2d2962719a256a6262c6291d2312363411e0d292071862428a216a22224628152112321410e0c282031),
  (0x41000400001080000c01810004400100204000,
    0xee3f1e63b1da392ba360ae2e2662b15a192b21604e2c1a21304628152112321400e0c182030),
  (0x208002000008400006008080800004400120000040,
    0xf63f1de3d2b63719e2d29a276a6262c6291d2312363411e0d292070862428a216a22224628152112321400e0c282030),
  (0x208002000008210080000880800004400100204000,
    0x3e8fc3d8fa778f4ae8dc2b8b8b28ac388c89a8e0198685656592b2160b01508e2c2a22364a2804612952112321400e0c282030),
  (0x208002000008210080000800810004400100204000,
    0xfa3f0f63e9de3d2ba370ae2e2ca2b0e23226a380661a156195b21508e2c28a230a22224a2804612952112321400e0c282030),
  (0x1040010000041000010181100900812,
    0xfa3f1ee3e3f63bade3d3ba375ae2e3ca2b5e2323c638ad23133a3472e0e34a0b5621234618a52113321450e0c30a035),
  (0x8200080000208000080c00005104180002,
    0xfa3f1ee3e2f63b3de3d2ba377ae2e2ca2b7e2322c6383d23123a3472e0e2c20b74a308621224618352112321470e0c282035),
  (0x8200080000208000080808880804810010,
    0xfa3f3ee3e2f63bade3d2ba376ae2e2ca2b6e23226a383661aa5619a3a1562e0e24a0b6621224618a52112321460e0c282033),
  (0x1040010000041000010081120900812,
    0xfa3f1ee3e4f63bade3d4ba373ae2e4ca2b3e2324c638ad23143a3482e0e44a0b6621244618a52114321430e0c40a036),
  (0x1040010000041000010080000880800004400100204000,
    0x3b8fdfde67b1de3d2db51e4ae8dc2e0d82e0d42b8b8728ac388c85a8e0198685656592b2160b01508e2c1a22374a280621214618152112321400e0c182030),
  (0x1040010000041000010080000800810004400100204000,
    0xfa3f0ee3e1f63b1de3d1ba370ae2e1ca2b0e23216a380661a156191b21508e2c18a230a22214a280621214618152111321400e0c182030),
  (0x8200080000200407000028800c04000002,
    0xf63fade3d2ba378ae2e2ca2b8c632ad23123a3482e0e2a20b74a2884612a52112321480e0c282030),
  (0x2080020000080100c0000880800004400100204000,
    0xfa3f0f63e1de3d2ba370ae2e2ca2b0e23226a380661a15a192b21608e2c2a22364a2804612152112321400e0c282030),
  (0x1040010000040080600004000080800004400100204000,
    0xfa3f0f63e1de3d2ba370ae2e2ca2b0e23226a380661a15a192b21608e2c28a230a22224a2804612152112321400e0c282030),
  (0x10400100000400408100c0100900812,
    0xfa3f2f63eade3d3ba372ae2e3ca2b2aa322c62aad23133a3422e0e3c20b22a302460aa52113321400e0c382032),
  (0x1040010000040040800080100d01812,
    0xfa3f2f63e0de3d3ba372ae2e3ce2b0aa332c62a0d23133a3422e0e3c20b22a302460a052113321400e0c382032),
  (0x8200001020008004000020003410130400,
    0xfa3f1ee3e4da3b1e63647a394ba1e1ce2e4ca331e2324d2381663443a1948e0e48a232c2224623049218146244321140e0c40a031),
  (0x8200001020008004000020003010190404,
    0xfa3f0ee3e5da3b0e63657a395ba1e0ce2e5ca330e2325d2380663453a1958e0e54a2308a120c2225623059218046245321150e0c50a030),
  (0x601100100280200020020000010001004010000400,
    0xf63f0de3d1e6370d6390d2354e2340ca3819a3246626096190c225492304622404a1811a124260601609042054),
  (0xc0100040000810211004080020000404001000,
    0xf63f1e63d8ea392da3a0b6361c62d8a6318aa2925a2a036161460d8261182a0921a0a01606122050),
  (0xc0100040000810010044280020000404001000,
    0xf63f1f23d0e63c1ea392da3a0d6364d2358a6341aa2925a2a05616452158261412a0921a0a01606122050),
  (0x600800200004080080221000080020000404001000,
    0xf63f1f23d0e63c1ea392da3a0b6361d62d1d2358a6341aa2925a2a036161560d152158261412a0921a0a01606122050),
  (0x600800200004080080020040280020000404001000,
    0xf63f1f23d0e63c1ea392da3a0d6365e2350d2380a6341aa2925a2a056165a215052280261412a0921a0a01606122050),
  (0x3004001000020400400100201000080020000404001000,
    0xf63f1f23d0e63c1ea392da3a0b6361d62d1e2350d2380a6341aa2925a2a036161560d1a215052280261412a0921a0a01606122050),
  (0x18020008000201400104082060010004000,
    0xf63f8f23d1e63c0ea394da3a2b6360722d6661c06a1945a1a236160320d1460c02a1141a0a21606022052),
  (0x180200080002010000840a0060410004000,
    0xf63fdf23d1e63c0ea39ada3a2b6360722d3661c06a19a5a1a236160320d1460c02a11a1a0a21606022052),
  (0x180200080002010000840a0080424001000,
    0xf63fdf23d0e63c1ea394da3a0b6361722d0b21c0c62c1aa3145a2a036161320d0460c12a1141a0a01606122050),
  (0x600800200400400100201020080020020008000010,
    0xf63f6f23d0ea3c2da3a0b6366c62d6e2310d2380aa3425a2a036166460d6a2110522802a1421a0a01606622050),
  (0x600800200400400100200020280020020008000010,
    0xee3f4e63b5f2390ea3c2da3a0ae365c62b5e2310d2380aa3425a2a02e165460b5a2110522802a1421a0a00e06406035),
  (0x600800200400400100200020080060020008000010,
    0xee3f5e63b5f2390ea3c2da3a0ae365c62b5e2310d2380aa3425a2a02e165460b5a2110522802a1421a0a00e06506035),
  (0x601000100004200120401000080020000210000400,
    0xf63f1e63d1da392ea362763a1a61d1c6291e2311663819a1926a262361a1860d162218261811a0922a062160a182051),
  (0x601000100004200120000080280020000210000400,
    0xf63f1e63d1da392ea363d63a5e2351663819a1926a263961a5c225162301261811a0922a063160a182051),
  (0x3008000800021000900000401000080020000210000400,
    0xf63f1e63d1da392ea362763a1a61d1c6291e2311663819a1926a262361a1860d1c221162301261811a0922a062160a182051),
  (0x601000100400c00000300800200010020008000010,
    0xf63f5f23d5da3c27a362ba1e2ea2e2d63a5e2355d23805a3423a162aa0e2562a5a2155522851a1422a062160a522055),
  (0x601000100400800080000060200010024008000010,
    0xee3f3f23b1da3c17a361ae1e3e22b1d23815a3413a1612e0e3a20b1c2281523011a1412a0600e0a322031),
  (0xc0200004004040004084080041004010000400,
    0xf63f8f23d8da3c1e6360ea394d63a0e23589a381662606a194961a0622581a181260602a094160a022058),
  (0x601000020020200020420400200001004010000400,
    0xf63f8f23d8da3c1e6360ba393ea2e1d63a0e23589a381662603a1936a0e1961a0622581a181260602a093160a022058),
  (0x601000020020200020020080080041004010000400,
    0xfa3f1f63e0f23d6da3c1e6360ea393d63a0d2356e23409a381662606a193961a092256622401a181260602a093160a012056),
  (0x3008000100101000100100400400200001004010000400,
    0xfa3f1f63e0f23d6da3c1e6360ba393ea2e1d63a0d2356e23409a381662603a1936a0e1961a092256622401a181260602a093160a012056),
  (0x3008000100101000100100000080080041004010000400,
    0xfa3f1f63e0da3d6e6360ea394d63a0d2356e23409a381662606a194961a0c225692301622401a181260602a094160a042056),
  (0x18040000800808000800800000400400200001004010000400,
    0xfa3f1f63e0da3d6e6360ba393ea2e1d63a0d2356e23409a381662603a1936a0e1961a0c225692301622401a181260602a093160a042056),
  (0x601000021000800020401100080001080002000100,
    0xf63f0e63d0ea393763a0a61d0c6290e2310663806a193361a0860d0c221062300261802a093160a082050),
  (0x4800200401000080080004000110000601001004000,
    0x3d8fc3eea7d1ee3e1df39ec730e86d8dc2d0cc2eaa6d1d22e0d02a0e2341723806a1c14e1a1a61309a29a4648982408828890548a018850528605184849844040a49d),
  (0x24001002008000400400020000800010000601001004000,
    0xee3f1ce3b1b6330aa2d1d22a0e2341723806a1c14e1a1a61308a29192220a224152280621414a18146121261100a091)]
end SmallReset

namespace SmallReset

/-- Each box is a separate closed kernel calculation. -/
def Calculations : Prop :=
  agrees 2 p2 = true ∧
  seeds 2 p2 seeds2 = true ∧
  agrees 3 p3 = true ∧
  seeds 3 p3 seeds3 = true ∧
  agrees 4 p4 = true ∧
  seeds 4 p4 seeds4 = true ∧
  job 4 p4 book4 1 whole = true ∧
  agrees 5 p5 = true ∧
  seeds 5 p5 seeds5 = true ∧
  job 5 p5 book5 1 whole = true ∧
  job 5 p5 book5 3 whole = true ∧
  agrees 6 p6 = true ∧
  seeds 6 p6 seeds6 = true ∧
  job 6 p6 book6 1 ⟨0,3,0,33⟩ = true ∧
  job 6 p6 book6 1 ⟨0,3,33,65⟩ = true ∧
  job 6 p6 book6 1 ⟨0,3,65,512⟩ = true ∧
  job 6 p6 book6 1 ⟨0,3,512,513⟩ = true ∧
  job 6 p6 book6 1 ⟨0,3,513,576⟩ = true ∧
  job 6 p6 book6 1 ⟨0,3,576,32768⟩ = true ∧
  job 6 p6 book6 1 ⟨3,512,0,32768⟩ = true ∧
  job 6 p6 book6 1 ⟨512,513,0,1024⟩ = true ∧
  job 6 p6 book6 1 ⟨512,513,1024,32768⟩ = true ∧
  job 6 p6 book6 1 ⟨513,520,0,32768⟩ = true ∧
  job 6 p6 book6 1 ⟨520,32768,0,32768⟩ = true ∧
  job 6 p6 book6 3 ⟨0,64,0,32768⟩ = true ∧
  job 6 p6 book6 3 ⟨64,65,0,32768⟩ = true ∧
  job 6 p6 book6 3 ⟨65,32768,0,32768⟩ = true ∧
  job 6 p6 book6 7 whole = true ∧
  job 6 p6 book6 15 whole = true ∧
  job 6 p6 book6 35 whole = true ∧
  job 6 p6 book6 36 whole = true ∧
  job 6 p6 book6 37 whole = true ∧
  job 6 p6 book6 44 whole = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem from_calculations (verified : Calculations) :
    OMA.R_CernyConjecture_cerny_conjecture_R3.H1 := by
  obtain ⟨perms2, roots2, perms3, roots3, perms4,
    roots4, case4_1_0_0, perms5, roots5, case5_1_0_0,
    case5_3_0_0, perms6, roots6, case6_1_0_0, case6_1_0_33,
    case6_1_0_65, case6_1_0_512, case6_1_0_513, case6_1_0_576, case6_1_3_0,
    case6_1_512_0, case6_1_512_1024, case6_1_513_0, case6_1_520_0, case6_3_0_0,
    case6_3_64_0, case6_3_65_0, case6_7_0_0, case6_15_0_0, case6_35_0_0,
    case6_36_0_0, case6_37_0_0, case6_44_0_0⟩ := verified
  intro n hn h zero mono _ down
  have H : Labels h := ⟨zero,mono,down⟩
  by_cases few : n ≤ 1
  · rw [(zero Finset.univ).mpr (by simpa using few)]
    exact Nat.zero_le _
  have cases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · apply bound_all (plans := book2) (by decide) (by decide +kernel) H perms2 roots2
    simp [seeds2]
  · apply bound_all (plans := book3) (by decide) (by decide +kernel) H perms3 roots3
    simp [seeds3]
  · apply bound_all (plans := book4) (by decide) (by decide +kernel) H perms4 roots4
    intro r hr
    simp only [seeds4,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl
    · exact (Checked.direct case4_1_0_0)
  · apply bound_all (plans := book5) (by decide) (by decide +kernel) H perms5 roots5
    intro r hr
    simp only [seeds5,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact (Checked.direct case5_1_0_0)
    · exact (Checked.direct case5_3_0_0)
  · apply bound_all (plans := book6) (by decide) (by decide +kernel) H perms6 roots6
    intro r hr
    simp only [seeds6,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Checked.splitX 512
        (Checked.splitX 3
          (Checked.splitY 512
            (Checked.splitY 33
              (Checked.direct case6_1_0_0)
              (Checked.splitY 65
                (Checked.direct case6_1_0_33)
                (Checked.direct case6_1_0_65)))
            (Checked.splitY 513
              (Checked.direct case6_1_0_512)
              (Checked.splitY 576
                (Checked.direct case6_1_0_513)
                (Checked.direct case6_1_0_576))))
          (Checked.direct case6_1_3_0))
        (Checked.splitX 513
          (Checked.splitY 1024
            (Checked.direct case6_1_512_0)
            (Checked.direct case6_1_512_1024))
          (Checked.splitX 520
            (Checked.direct case6_1_513_0)
            (Checked.direct case6_1_520_0))))
    · exact (Checked.splitX 64
        (Checked.direct case6_3_0_0)
        (Checked.splitX 65
          (Checked.direct case6_3_64_0)
          (Checked.direct case6_3_65_0)))
    · exact (Checked.direct case6_7_0_0)
    · exact (Checked.direct case6_15_0_0)
    · exact (Checked.direct case6_35_0_0)
    · exact (Checked.direct case6_36_0_0)
    · exact (Checked.direct case6_37_0_0)
    · exact (Checked.direct case6_44_0_0)

end SmallReset

namespace SmallReset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
theorem verified : Calculations := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end SmallReset

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R3.H1 :=
  SmallReset.from_calculations SmallReset.verified
