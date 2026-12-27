import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @Brian-Otten

-- Source: https://www.erdosproblems.com/1182
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374706
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376867
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377434
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377949
-- Source: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf

-- The bit tables and query method are adapted from the nearby case in #377949.
-- With one or two singletons and no pairs, an intersection of size one forces an edge in a counterexample.
-- An intersection of size two forbids the edge. Pruning by these constraints gives 34 terminal lists.
-- Thirty are excluded by explicit embeddings and four by edge counts. The proof shares normalization
-- and repeated-row handling with our work on the neighboring case H1.


section
namespace Seven

open Finset SimpleGraph
open scoped Classical

abbrev V := Fin 7 ⊕ Fin 11
abbrev L : Fin 7 → V := Sum.inl
abbrev Z : Fin 11 → V := Sum.inr

def cols (u : ℕ) : Finset (Fin 7) := univ.filter fun a => u.testBit a.val

def code (S : Fin 11 → Finset (Fin 7)) (p : Equiv.Perm (Fin 7)) (j : Fin 11) : ℕ :=
  Nat.ofBits (fun a : Fin 7 => decide (p a ∈ S j))

def seeds : List (List ℕ) := [[1],[1,1],[1,2]]

lemma code_mem (S : Fin 11 → Finset (Fin 7)) (p : Equiv.Perm (Fin 7))
    (j : Fin 11) (i : Fin 7) : i ∈ cols (code S p j) ↔ p i ∈ S j := by
  simp only [cols, mem_filter, mem_univ, true_and, code, Nat.testBit_ofBits,
    dif_pos i.isLt, decide_eq_true_eq]

lemma code_map (S : Fin 11 → Finset (Fin 7)) (p : Equiv.Perm (Fin 7))
    (j : Fin 11) : S j = (cols (code S p j)).map p.toEmbedding := by
  ext k
  obtain ⟨i,rfl⟩ := p.surjective k
  change p i ∈ S j ↔ p.toEmbedding i ∈ (cols (code S p j)).map p.toEmbedding
  rw [mem_map', code_mem]

lemma code_card (S : Fin 11 → Finset (Fin 7)) (p : Equiv.Perm (Fin 7))
    (j : Fin 11) : (cols (code S p j)).card = (S j).card := by
  rw [code_map S p j, card_map]

lemma code_lt (S : Fin 11 → Finset (Fin 7)) (p : Equiv.Perm (Fin 7))
    (j : Fin 11) : code S p j < 128 := Nat.ofBits_lt_two_pow _

def row (xs : List ℕ) (i : Fin 11) : Finset (Fin 7) := cols (xs.getD i.val 0)

def incidence (xs : List ℕ) (X : SimpleGraph (Fin 11)) : V → V → Prop
  | .inl _, .inl _ => False
  | .inl a, .inr j => a ∈ row xs j
  | .inr j, .inl a => a ∈ row xs j
  | .inr i, .inr j => X.Adj i j

def Profile (x y z : Finset (Fin 7)) (p : Prop) : Prop :=
  y.card = 3 ∧ z.card = 3 ∧ x.card = 1 ∧ x ⊆ y ∧ Disjoint z x ∧
    ((p ∧ (z ∩ y).card = 2) ∨ (¬p ∧ (z ∩ y).card = 1))

/-- Constraints on the graph after reordering both sides. -/
structure Realized (xs : List ℕ) (X : SimpleGraph (Fin 11)) : Prop where
  tri : X.CliqueFree 3
  disj : ∀ i j, X.Adj i j → Disjoint (row xs i) (row xs j)
  common : ∀ i j, i ≠ j → Disjoint (row xs i) (row xs j) →
    X.Adj i j ∨ ∃ k, X.Adj i k ∧ X.Adj j k
  cover : ∀ i a, a ∉ row xs i → ∃ j, X.Adj i j ∧ a ∈ row xs j
  low : 14 ≤ Nat.card X.edgeSet
  high : Nat.card X.edgeSet ≤ 15
  total : Nat.card X.edgeSet + (∑ i, (row xs i).card) ≤ 46
  avoid : ∀ a b, ∀ f : Fin 10 ↪ V,
    (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧
      incidence xs X (f i) (f j)
  cap : ∀ i, X.degree i + (row xs i).card ≤ 7
  single : ∀ i, (row xs i).card = 1 → 3 ≤ X.degree i
  miss : ∀ i j k, ¬Profile (row xs i) (row xs j) (row xs k) (X.Adj k i)

end Seven
end

section
namespace Seven

open Finset

/-- In a counterexample, a singleton x constrains z through every triple
y containing x. Intersection of size one forces an edge, two forbids it. -/
def Token (x y z d : ℕ) : Prop :=
  (cols y).card = 3 ∧ (cols z).card = 3 ∧ (cols x).card = 1 ∧ cols x ⊆ cols y ∧
    Disjoint (cols z) (cols x) ∧ (cols z ∩ cols y).card = d

def Safe (l : List ℕ) (u v : ℕ) : Prop :=
  (∀ y ∈ l, ¬ Token u y v 2) ∧ (∀ y ∈ l, ¬ Token v y u 2) ∧
    (∀ x ∈ l, ∀ y ∈ l, ∀ w ∈ l, Token x y u 1 → Token x w v 1 → False) ∧
    (∀ z ∈ l, ∀ y ∈ l, ∀ w ∈ l, Token u y z 1 → Token v w z 1 → False)

structure Cover (l : List ℕ) : Prop where
  bound : ∀ t ∈ l, t < 128
  pair : ∀ i j : Fin 7, i ≠ j → ∃ t ∈ l, i ∈ cols t ∧ j ∈ cols t
  other : ∀ t ∈ l, ∀ i : Fin 7, i ∉ cols t →
    ∃ r ∈ l, i ∈ cols r ∧ Disjoint (cols t) (cols r) ∧ Safe l t r
  miss : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, ∀ w ∈ l, Token x y z 1 → Token x w z 2 → False

end Seven
end

section
namespace Seven.Search

open Finset

-- The column and disjointness tables and their verification follow
-- https://github.com/lefttosolve2/open-math-agents/pull/377949.
-- Each block of 128 bits specifies which supports can meet a request.
def column (i : ℕ) := ((0xffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa : ℕ) >>> (128*i)) % (2^128)
def away (i : ℕ) := ((0x100000000000000000000000000000003000000000000000000000000000000050000000000000000000000000000000f000000000000000000000000000000110000000000000000000000000000003300000000000000000000000000000055000000000000000000000000000000ff00000000000000000000000000000101000000000000000000000000000003030000000000000000000000000000050500000000000000000000000000000f0f0000000000000000000000000000111100000000000000000000000000003333000000000000000000000000000055550000000000000000000000000000ffff000000000000000000000000000100010000000000000000000000000003000300000000000000000000000000050005000000000000000000000000000f000f00000000000000000000000000110011000000000000000000000000003300330000000000000000000000000055005500000000000000000000000000ff00ff0000000000000000000000000101010100000000000000000000000003030303000000000000000000000000050505050000000000000000000000000f0f0f0f000000000000000000000000111111110000000000000000000000003333333300000000000000000000000055555555000000000000000000000000ffffffff00000000000000000000000100000001000000000000000000000003000000030000000000000000000000050000000500000000000000000000000f0000000f0000000000000000000000110000001100000000000000000000003300000033000000000000000000000055000000550000000000000000000000ff000000ff000000000000000000000101000001010000000000000000000003030000030300000000000000000000050500000505000000000000000000000f0f00000f0f00000000000000000000111100001111000000000000000000003333000033330000000000000000000055550000555500000000000000000000ffff0000ffff0000000000000000000100010001000100000000000000000003000300030003000000000000000000050005000500050000000000000000000f000f000f000f000000000000000000110011001100110000000000000000003300330033003300000000000000000055005500550055000000000000000000ff00ff00ff00ff00000000000000000101010101010101000000000000000003030303030303030000000000000000050505050505050500000000000000000f0f0f0f0f0f0f0f0000000000000000111111111111111100000000000000003333333333333333000000000000000055555555555555550000000000000000ffffffffffffffff000000000000000100000000000000010000000000000003000000000000000300000000000000050000000000000005000000000000000f000000000000000f00000000000000110000000000000011000000000000003300000000000000330000000000000055000000000000005500000000000000ff00000000000000ff0000000000000101000000000000010100000000000003030000000000000303000000000000050500000000000005050000000000000f0f0000000000000f0f000000000000111100000000000011110000000000003333000000000000333300000000000055550000000000005555000000000000ffff000000000000ffff00000000000100010000000000010001000000000003000300000000000300030000000000050005000000000005000500000000000f000f00000000000f000f0000000000110011000000000011001100000000003300330000000000330033000000000055005500000000005500550000000000ff00ff0000000000ff00ff000000000101010100000000010101010000000003030303000000000303030300000000050505050000000005050505000000000f0f0f0f000000000f0f0f0f00000000111111110000000011111111000000003333333300000000333333330000000055555555000000005555555500000000ffffffff00000000ffffffff0000000100000001000000010000000100000003000000030000000300000003000000050000000500000005000000050000000f0000000f0000000f0000000f000000110000001100000011000000110000003300000033000000330000003300000055000000550000005500000055000000ff000000ff000000ff000000ff00000101000001010000010100000101000003030000030300000303000003030000050500000505000005050000050500000f0f00000f0f00000f0f00000f0f0000111100001111000011110000111100003333000033330000333300003333000055550000555500005555000055550000ffff0000ffff0000ffff0000ffff000100010001000100010001000100010003000300030003000300030003000300050005000500050005000500050005000f000f000f000f000f000f000f000f00110011001100110011001100110011003300330033003300330033003300330055005500550055005500550055005500ff00ff00ff00ff00ff00ff00ff00ff0101010101010101010101010101010103030303030303030303030303030303050505050505050505050505050505050f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f111111111111111111111111111111113333333333333333333333333333333355555555555555555555555555555555ffffffffffffffffffffffffffffffff : ℕ) >>> (128*i)) % (2^128)
def weight (u : ℕ) := ((0xfb5d6cd6cb23d6cb23b238dad6cb23b238dab238da8da691d6cb23b238dab238da8da691b238da8da6918da691691448 : ℕ) >>> (3*u)) % 8
def triples : ℕ := 0x10116011616680116166816686880

lemma column_bit (i : Fin 7) (v : ℕ) (hv : v < 128) :
    (column i.val).testBit v = true ↔ i ∈ cols v := by
  have tab : ∀ (a : Fin 7) (b : Fin 128),
      (column a.val).testBit b.val = b.val.testBit a.val := by decide +kernel
  rw [tab i ⟨v,hv⟩]
  simp [cols]

lemma away_bit (u v : ℕ) (hu : u < 128) (hv : v < 128) :
    (away u).testBit v = true ↔ Disjoint (cols u) (cols v) := by
  have tab : ∀ a : Fin 128, away a.val =
      (List.finRange 7).foldr (fun i t =>
        if a.val.testBit i.val then (column i.val ^^^ (2^128 - 1)) &&& t else t)
          (2^128 - 1 : ℕ) := by decide +kernel
  have fold (xs : List (Fin 7)) :
      (xs.foldr (fun i t => if u.testBit i.val then (column i.val ^^^ (2^128 - 1)) &&& t
        else t) (2^128 - 1 : ℕ)).testBit v = true ↔
      ∀ i ∈ xs, i ∈ cols u → i ∈ cols v → False := by
    induction xs with
    | nil =>
      simp only [List.foldr_nil, Nat.testBit_two_pow_sub_one, decide_eq_true hv]
      simp
    | cons i xs ih =>
      have mem : i ∈ cols u ↔ u.testBit i.val = true := by simp [cols]
      cases h : u.testBit i.val <;>
        simp only [List.foldr_cons, h, Bool.false_eq_true, if_false, if_true,
          Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
          decide_eq_true hv, ih] <;>
        simp [h, mem, ← column_bit i v hv]
  rw [tab ⟨u,hu⟩, fold]
  simp [Finset.disjoint_left]

lemma tri_bit (v : ℕ) (hv : v < 128) :
    triples.testBit v = true ↔ (cols v).card = 3 := by
  have tab : ∀ b : Fin 128, triples.testBit b.val = true ↔
      (cols b.val).card = 3 := by decide +kernel
  exact tab ⟨v,hv⟩

lemma weight_eq (u : ℕ) (hu : u < 128) : weight u = (cols u).card := by
  have tab : ∀ b : Fin 128, weight b.val = (cols b.val).card := by decide +kernel
  exact tab ⟨u,hu⟩

def mark (x y z d : ℕ) : Bool :=
  weight y == 3 && weight z == 3 && weight x == 1 && (x &&& y) == x &&
    (z &&& x) == 0 && weight (z &&& y) == d

lemma mark_ok {x y z d : ℕ} (hx : x < 128) (hy : y < 128) (hz : z < 128)
    (h : mark x y z d = true) : Token x y z d := by
  have inter (u v : ℕ) : cols (u &&& v) = cols u ∩ cols v := by
    ext
    simp [cols]
  simp only [mark, Bool.and_eq_true, beq_iff_eq, weight_eq y hy, weight_eq z hz,
    weight_eq x hx, weight_eq (z &&& y) (lt_of_le_of_lt Nat.and_le_left hz), inter] at h
  obtain ⟨⟨⟨⟨⟨hy',hz'⟩,hx'⟩,sub⟩,dis⟩,card⟩ := h
  refine ⟨hy',hz',hx',?_,?_,card⟩
  · intro i hi
    have e := congrArg (fun u : ℕ => u.testBit i.val) sub
    simp only [cols, mem_filter, mem_univ, true_and] at hi
    simp only [Nat.testBit_and, hi, Bool.true_and] at e
    simpa only [cols, mem_filter, mem_univ, true_and] using e
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have e := congrArg (fun u : ℕ => u.testBit i.val) dis
    simp only [cols, mem_filter, mem_univ, true_and] at hi hj
    simp [hi,hj] at e

/-- A certificate that the proposed neighbor v cannot be used. The four
rules are the four obstructions in Safe. The fields are v (seven bits),
rule (two bits), and three row masks (seven bits each). -/
def ban (u A s : ℕ) : Bool :=
  let v := s % 128
  let op := (s >>> 7) % 4
  let x := (s >>> 9) % 128
  let y := (s >>> 16) % 128
  let w := (s >>> 23) % 128
  if op = 0 then A.testBit y && mark u y v 2
  else if op = 1 then A.testBit y && mark v y u 2
  else if op = 2 then
    A.testBit x && A.testBit y && A.testBit w && mark x y u 1 && mark x w v 1
  else A.testBit x && A.testBit y && A.testBit w && mark u y x 1 && mark v w x 1

def trim (u A : ℕ) : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, t => some (0,t)
  | k+1, t =>
    if ban u A t then
      match trim u A k (t >>> 30) with
      | none => none
      | some (b,a) => some (b ||| 2^(t % 128),a)
    else none

end Seven.Search

end

section
namespace Seven

def leaves : List (List ℕ) :=
  [[14,26,100,28,104,112,1,1,15,23,99],
   [22,26,100,28,104,112,1,1,15,23,99],
   [26,26,100,28,104,112,1,1,15,23,99],
   [28,26,100,28,104,112,1,1,15,23,99],
   [98,26,100,28,104,112,1,1,15,23,99],
   [100,26,100,28,104,112,1,1,15,23,99],
   [104,26,100,28,104,112,1,1,15,23,99],
   [112,26,100,28,104,112,1,1,15,23,99],
   [7,7,7,7,25,97,1,1,30,102,120],
   [25,7,7,7,25,97,1,1,30,102,120],
   [97,7,7,7,25,97,1,1,30,102,120],
   [25,25,7,7,25,97,1,1,30,102,120],
   [97,25,7,7,25,97,1,1,30,102,120],
   [97,97,7,7,25,97,1,1,30,102,120],
   [25,25,25,7,25,97,1,1,30,102,120],
   [97,25,25,7,25,97,1,1,30,102,120],
   [97,97,25,7,25,97,1,1,30,102,120],
   [97,97,97,7,25,97,1,1,30,102,120],
   [74,37,26,69,42,21,112,1,2,15,124],
   [70,41,22,73,38,25,112,1,2,15,124],
   [13,25,100,28,104,112,1,2,15,23,99],
   [21,25,100,28,104,112,1,2,15,23,99],
   [25,25,100,28,104,112,1,2,15,23,99],
   [28,25,100,28,104,112,1,2,15,23,99],
   [100,25,100,28,104,112,1,2,15,23,99],
   [104,25,100,28,104,112,1,2,15,23,99],
   [112,25,100,28,104,112,1,2,15,23,99],
   [14,26,100,28,104,112,1,2,15,23,99],
   [22,26,100,28,104,112,1,2,15,23,99],
   [26,26,100,28,104,112,1,2,15,23,99],
   [28,26,100,28,104,112,1,2,15,23,99],
   [100,26,100,28,104,112,1,2,15,23,99],
   [104,26,100,28,104,112,1,2,15,23,99],
   [112,26,100,28,104,112,1,2,15,23,99]]

end Seven
end

section
namespace Seven.Search

/- The branching scheme is adapted from
https://github.com/lefttosolve2/open-math-agents/pull/377949.
Here the state records lists, including repeated supports. The adjacency
test is two-sided. Singletons can force edges, and we use the absence
of triangles to test possible neighbors of arbitrary rows. -/

def ask (n : ℕ) (P : List ℕ) (A R z : ℕ) : Option (ℕ × ℕ) :=
  let op := z % 2048
  let i := op % 8
  let j := op / 8
  let t := z >>> 11
  if op = 7 then
    if 0 < n then some (R,t) else none
  else if op = 15 then
    let x := t % 128
    let y := (t >>> 7) % 128
    let v := (t >>> 14) % 128
    let w := (t >>> 21) % 128
    if A.testBit x && A.testBit y && A.testBit v && A.testBit w &&
        mark x y v 1 && mark x w v 2 then some (0,t >>> 28) else none
  else if op = 23 then
    if n == 0 && leaves[t % 64]? == some P then some (0,t >>> 6) else none
  else if i < 7 then
    if j < 8 then
      let q := column i &&& column j
      if j < 7 && i != j && (A &&& q) == 0 then some (R &&& q,t) else none
    else
      let u := j - 8
      if A.testBit u && !u.testBit i then
        let q := column i &&& away u
        match trim u A (t % 32) (t >>> 5) with
        | none => none
        | some (b,a) =>
          let s := q ^^^ (q &&& b)
          if (A &&& s) == 0 then some (R &&& s,a) else none
      else none
  else none

def least (Q : ℕ) := (Q ^^^ (Q-1)).log2

/-- In the branch containing v, a second copy of v is still allowed.
In all later branches we know v is absent from the remaining rows. -/
def branches (run : ℕ → ℕ → ℕ → Option ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | k+1, R, Q, z =>
    if Q = 0 then some z else
    let v := least Q
    let B := 2^v
    match run v R z with
    | none => none
    | some t => branches run k (R ^^^ B) (Q ^^^ B) t

def walk : ℕ → List ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, P, A, _, z => (ask 0 P A 0 z).map Prod.snd
  | n+1, P, A, R, z =>
    match ask (n+1) P A R z with
    | none => none
    | some (Q,t) => branches (fun v B => walk n (v :: P) (A ||| 2^v) B) 36 R Q t

structure Live (l P T : List ℕ) (n A R : ℕ) : Prop where
  cover : Cover l
  stop : ∀ xs ∈ leaves, ¬ l.Perm xs
  perm : l.Perm (P ++ T)
  len : T.length = n
  bits : ∀ v, A.testBit v = true ↔ v ∈ P
  pool : ∀ v ∈ T, R.testBit v = true

def Need (T : List ℕ) (Q : ℕ) := ∃ v ∈ T, Q.testBit v = true

variable {l P T : List ℕ} {n A R Q z t v : ℕ}

private lemma from_bit (h : Live l P T n A R) (hv : A.testBit v = true) : v ∈ l :=
  h.perm.mem_iff.mpr (List.mem_append.mpr (.inl ((h.bits v).mp hv)))

private lemma demand (h : Live l P T n A R) (q : ℕ) (hz : A &&& q = 0)
    (hh : ∃ v ∈ l, q.testBit v = true) : Need T (R &&& q) := by
  obtain ⟨w,hw,hq⟩ := hh
  have hwT : w ∈ T := by
    rcases List.mem_append.mp (h.perm.mem_iff.mp hw) with hwP | hwT
    · have b := congrArg (fun x : ℕ => x.testBit w) hz
      change (A &&& q).testBit w = (0 : ℕ).testBit w at b
      simp [hq, (h.bits w).mpr hwP] at b
    exact hwT
  exact ⟨w,hwT,by simp [hq,h.pool w hwT]⟩

private lemma profile_bad (h : Live l P T n A R) (x y v w : ℕ)
    (e : (A.testBit x && A.testBit y && A.testBit v && A.testBit w &&
      mark x y v 1 && mark x w v 2) = true) : False := by
  simp only [Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨b₁,b₂⟩,b₃⟩,b₄⟩,a⟩,b⟩ := e
  have hx := from_bit h b₁
  have hy := from_bit h b₂
  have hv := from_bit h b₃
  have hw := from_bit h b₄
  exact h.cover.miss x hx y hy v hv w hw
    (mark_ok (h.cover.bound _ hx) (h.cover.bound _ hy) (h.cover.bound _ hv) a)
    (mark_ok (h.cover.bound _ hx) (h.cover.bound _ hw) (h.cover.bound _ hv) b)

private lemma ban_bad (h : Live l P T n A R) {u s : ℕ} (hu : u ∈ l)
    (hv : s % 128 ∈ l) (safe : Safe l u (s % 128)) (e : ban u A s = true) : False := by
  have u' := h.cover.bound _ hu
  have v' := h.cover.bound _ hv
  unfold ban at e
  dsimp only at e
  split at e
  · rw [Bool.and_eq_true] at e
    have hy := from_bit h e.1
    exact safe.1 _ hy (mark_ok u' (h.cover.bound _ hy) v' e.2)
  split at e
  · rw [Bool.and_eq_true] at e
    have hy := from_bit h e.1
    exact safe.2.1 _ hy (mark_ok v' (h.cover.bound _ hy) u' e.2)
  split at e
  · simp only [Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨bx,by'⟩,bw⟩,a⟩,b⟩ := e
    have hx := from_bit h bx
    have hy := from_bit h by'
    have hw := from_bit h bw
    exact safe.2.2.1 _ hx _ hy _ hw
      (mark_ok (h.cover.bound _ hx) (h.cover.bound _ hy) u' a)
      (mark_ok (h.cover.bound _ hx) (h.cover.bound _ hw) v' b)
  · simp only [Bool.and_eq_true] at e
    obtain ⟨⟨⟨⟨bx,by'⟩,bw⟩,a⟩,b⟩ := e
    have hx := from_bit h bx
    have hy := from_bit h by'
    have hw := from_bit h bw
    exact safe.2.2.2 _ hx _ hy _ hw
      (mark_ok u' (h.cover.bound _ hy) (h.cover.bound _ hx) a)
      (mark_ok v' (h.cover.bound _ hw) (h.cover.bound _ hx) b)

private lemma trim_ok (h : Live l P T n A R) {u k b a : ℕ} (hu : u ∈ l)
    (hv : v ∈ l) (safe : Safe l u v) (pass : trim u A k z = some (b,a)) :
    b.testBit v = false := by
  induction k generalizing z b a with
  | zero =>
    rw [trim] at pass
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pass)
    simp
  | succ k ih =>
    rw [trim] at pass
    split at pass
    case isFalse => contradiction
    next hit =>
      have ne : z % 128 ≠ v := by
        intro he
        subst v
        exact ban_bad h hu hv safe hit
      split at pass
      · contradiction
      · next b' a' he =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pass)
        simp [ih he,ne]

lemma ask_ok (h : Live l P T n A R) (e : ask n P A R z = some (Q,t)) : Need T Q := by
  unfold ask at e
  dsimp only at e
  split at e
  · split at e
    · next pos =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      have hlen : 0 < T.length := h.len.symm ▸ pos
      obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos hlen
      exact ⟨w,hw,h.pool w hw⟩
    · contradiction
  split at e
  · split at e
    · next yes => exact (profile_bad h _ _ _ _ yes).elim
    · contradiction
  split at e
  · split at e
    · next yes =>
      simp only [Bool.and_eq_true, beq_iff_eq] at yes
      have empty := List.length_eq_zero_iff.mp (h.len.trans yes.1)
      apply False.elim
      apply h.stop P (List.mem_of_getElem? yes.2)
      simpa only [empty, List.append_nil] using h.perm
    · contradiction
  split at e
  case isFalse => contradiction
  next hi =>
    let i : Fin 7 := ⟨_,hi⟩
    split at e
    · split at e
      · next test =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at test
        obtain ⟨⟨hj,ne⟩,none⟩ := test
        let j : Fin 7 := ⟨_,hj⟩
        obtain ⟨w,hw,hwi,hwj⟩ := h.cover.pair i j (fun hij => ne (congrArg Fin.val hij))
        have wb := h.cover.bound w hw
        refine demand h _ none ⟨w,hw,?_⟩
        rw [Nat.testBit_and, Bool.and_eq_true, column_bit i w wb, column_bit j w wb]
        exact ⟨hwi,hwj⟩
      · contradiction
    · split at e
      · next test =>
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at test
        let x := z % 2048 / 8 - 8
        have hx : x ∈ l := from_bit h test.1
        have hi' : x.testBit i.val = false := test.2
        have ix : i ∉ cols x := by simp [cols,hi']
        obtain ⟨w,hw,hwi,dis,safe⟩ := h.cover.other x hx i ix
        have wb := h.cover.bound w hw
        have q : (column i.val &&& away x).testBit w = true := by
          rw [Nat.testBit_and, Bool.and_eq_true, column_bit i w wb,
            away_bit x w (h.cover.bound x hx) wb]
          exact ⟨hwi,dis⟩
        split at e
        · contradiction
        · next b a trimEq =>
          have keep := trim_ok h hx hw safe trimEq
          split at e
          · next ok =>
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
            rw [beq_iff_eq] at ok
            refine demand h _ ok ⟨w,hw,?_⟩
            have kept (r : ℕ) (hr : r.testBit w = true) :
                (r ^^^ (r &&& b)).testBit w = true := by simp [hr,keep]
            exact kept _ q
          · contradiction
      · contradiction

lemma select_ok (h : Live l P T n A R) (hv : v ∈ T) :
    Live l (v :: P) (T.erase v) (n-1) (A ||| 2^v) R := by
  refine ⟨h.cover,h.stop,?_,?_,?_,fun w hw => h.pool w (List.mem_of_mem_erase hw)⟩
  · exact h.perm.trans (((List.perm_cons_erase hv).append_left P).trans List.perm_middle)
  · rw [List.length_erase_of_mem hv, h.len]
  · intro y
    by_cases e : y = v
    · subst y
      simp
    simp [h.bits,e,Ne.symm e]

private lemma toggle {a b : ℕ} (h : a.testBit b = true) (ne : b ≠ v) :
    (a ^^^ 2^v).testBit b = true := by
  simp [h, Ne.symm ne]

lemma omit_ok (h : Live l P T n A R) (b : Need T Q) (miss : v ∉ T) :
    Live l P T n A (R ^^^ 2^v) ∧ Need T (Q ^^^ 2^v) := by
  have ne (w) (hw : w ∈ T) : w ≠ v := fun he => miss (he ▸ hw)
  obtain ⟨w,hw,bit⟩ := b
  exact ⟨⟨h.cover,h.stop,h.perm,h.len,h.bits,fun _ a => toggle (h.pool _ a) (ne _ a)⟩,
    w,hw,toggle bit (ne w hw)⟩

lemma branches_ok (run : ℕ → ℕ → ℕ → Option ℕ)
    (complete : ∀ v U a b (T' : List ℕ), Live l (v :: P) T' n (A ||| 2^v) U →
      run v U a = some b → False)
    (k : ℕ) (h : Live l P T (n+1) A R) (b : Need T Q)
    (pass : branches run k R Q z = some t) : False := by
  induction k generalizing R Q z with
  | zero => contradiction
  | succ k ih =>
    rw [branches] at pass
    split at pass
    · next eq =>
      obtain ⟨w,_,bit⟩ := b
      simp [eq] at bit
    · dsimp only at pass
      split at pass
      · contradiction
      · next a yes =>
        by_cases hv : least Q ∈ T
        · exact complete _ _ _ _ _ (select_ok h hv) yes
        · obtain ⟨g,c⟩ := omit_ok h b hv
          exact ih g c pass

lemma walk_ok (n : ℕ) (h : Live l P T n A R) (pass : walk n P A R z = some t) : False := by
  induction n generalizing A R P T z t with
  | zero =>
    have ht := List.length_eq_zero_iff.mp h.len
    have empty : Live l P T 0 A 0 :=
      ⟨h.cover,h.stop,h.perm,h.len,h.bits,by simp [ht]⟩
    rw [walk] at pass
    cases test : ask 0 P A 0 z with
    | none => simp [test] at pass
    | some value =>
      obtain ⟨w,hw,_⟩ := ask_ok empty test
      simp [ht] at hw
  | succ n ih =>
    rw [walk] at pass
    split at pass
    · contradiction
    · next q s e =>
      exact branches_ok _ (fun _ _ _ _ _ a b => ih a b) 36 h (ask_ok h e) pass

end Seven.Search
end

section
namespace Seven.Search

/- Split the longer searches at an explicit request. Each short trace
below is checked separately, keeping kernel reductions small. -/

structure State where
  fuel : ℕ
  chosen : List ℕ
  seen : ℕ
  pool : ℕ

def bits : List ℕ → ℕ
  | [] => 0
  | v :: vs => bits vs ||| 2^v

lemma bits_spec (P : List ℕ) (u : ℕ) : (bits P).testBit u = true ↔ u ∈ P := by
  induction P with
  | nil => simp [bits]
  | cons v vs ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    exact or_comm.trans (or_congr eq_comm Iff.rfl)

def initial (D : List ℕ) : State := ⟨11 - D.length, D, bits D, triples⟩

def Closed (c : State) : Prop :=
  ∀ l T, Live l c.chosen T c.fuel c.seen c.pool → False

lemma part (c : State) (trace : ℕ)
    (pass : walk c.fuel c.chosen c.seen c.pool trace = some 0) : Closed c :=
  fun _ _ h => walk_ok _ h pass

structure Fork where
  c : State
  opts : ℕ

def req (c : State) (z : ℕ) := ask c.fuel c.chosen c.seen c.pool z
def fork (c : State) (z : ℕ) : Fork := ⟨c, ((req c z).getD (0,0)).1⟩
def pick (f : Fork) : State :=
  let v := (least f.opts)
  ⟨f.c.fuel - 1, v :: f.c.chosen, f.c.seen ||| 2^v, f.c.pool⟩
def drop (f : Fork) : Fork :=
  let b := 2^(least f.opts)
  ⟨{f.c with pool := f.c.pool ^^^ b}, f.opts ^^^ b⟩
def Clear (f : Fork) : Prop :=
  ∀ l T, Live l f.c.chosen T f.c.fuel f.c.seen f.c.pool → Need T f.opts → False

lemma divide (c : State) (z : ℕ) (test : (req c z).isSome = true)
    (next : Clear (fork c z)) : Closed c := by
  intro l T h
  cases e : req c z with
  | none => simp [e] at test
  | some w =>
    apply next l T h
    unfold fork
    rw [e]
    exact ask_ok h e

lemma endFork (f : Fork) (eq : f.opts = 0) : Clear f := by
  rintro l T _ ⟨v,_,hv⟩
  simp [eq] at hv

lemma step (f : Fork) (left : Closed (pick f)) (right : Clear (drop f)) : Clear f := by
  intro l T h b
  by_cases yes : (least f.opts) ∈ T
  · exact left _ _ (select_ok h yes)
  · obtain ⟨h',b'⟩ := omit_ok h b yes
    exact right l T h' b'

def ClosedList (ls : List (List ℕ)) : Prop := ∀ xs ∈ ls, Closed (initial xs)

lemma insert_start {xs : List ℕ} {ls : List (List ℕ)} (a : Closed (initial xs))
    (b : ClosedList ls) : ClosedList (xs :: ls) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact a
  · exact b c h

lemma no_starts : ClosedList [] := by
  intro _ h
  simp at h

end Seven.Search
end

section
namespace Seven

def starts : List (List ℕ) :=
  [[1],
   [1,15],
   [1,30],
   [1,1],
   [1,1,15],
   [1,1,30],
   [1,1,31],
   [1,1,62],
   [1,1,63],
   [1,1,126],
   [1,1,15,15],
   [1,1,15,23],
   [1,1,15,30],
   [1,1,15,51],
   [1,1,15,54],
   [1,1,15,113],
   [1,1,15,114],
   [1,1,15,31],
   [1,1,15,55],
   [1,1,15,62],
   [1,1,15,115],
   [1,1,15,118],
   [1,1,30,30],
   [1,1,30,46],
   [1,1,30,102],
   [1,1,30,31],
   [1,1,30,47],
   [1,1,30,62],
   [1,1,30,103],
   [1,1,30,110],
   [1,1,15,15,15],
   [1,1,15,15,23],
   [1,1,15,15,30],
   [1,1,15,15,51],
   [1,1,15,15,54],
   [1,1,15,15,113],
   [1,1,15,15,114],
   [1,1,15,23,27],
   [1,1,15,23,30],
   [1,1,15,23,39],
   [1,1,15,23,43],
   [1,1,15,23,46],
   [1,1,15,23,57],
   [1,1,15,23,58],
   [1,1,15,23,99],
   [1,1,15,23,102],
   [1,1,15,23,105],
   [1,1,15,23,106],
   [1,1,15,23,120],
   [1,1,15,30,30],
   [1,1,15,30,46],
   [1,1,15,30,51],
   [1,1,15,30,54],
   [1,1,15,30,99],
   [1,1,15,30,102],
   [1,1,15,30,113],
   [1,1,15,30,114],
   [1,1,15,51,60],
   [1,1,15,51,85],
   [1,1,15,51,86],
   [1,1,15,51,92],
   [1,1,15,54,54],
   [1,1,15,54,58],
   [1,1,15,54,86],
   [1,1,15,54,90],
   [1,1,15,54,113],
   [1,1,15,54,114],
   [1,1,15,54,120],
   [1,1,15,114,114],
   [1,1,15,114,116],
   [1,1,30,30,30],
   [1,1,30,30,46],
   [1,1,30,30,102],
   [1,1,30,46,54],
   [1,1,30,46,78],
   [1,1,30,46,86],
   [1,1,30,46,114],
   [1,1,30,102,120],
   [1,2],
   [1,2,15],
   [1,2,29],
   [1,2,60],
   [1,2,31],
   [1,2,61],
   [1,2,124],
   [1,2,63],
   [1,2,125],
   [1,2,15,15],
   [1,2,15,23],
   [1,2,15,29],
   [1,2,15,51],
   [1,2,15,53],
   [1,2,15,60],
   [1,2,15,113],
   [1,2,15,116],
   [1,2,15,31],
   [1,2,15,55],
   [1,2,15,61],
   [1,2,15,115],
   [1,2,15,117],
   [1,2,15,124],
   [1,2,29,29],
   [1,2,29,30],
   [1,2,29,45],
   [1,2,29,46],
   [1,2,29,60],
   [1,2,29,101],
   [1,2,29,102],
   [1,2,29,108],
   [1,2,29,31],
   [1,2,29,47],
   [1,2,29,61],
   [1,2,29,62],
   [1,2,29,103],
   [1,2,29,109],
   [1,2,29,110],
   [1,2,29,124],
   [1,2,60,60],
   [1,2,60,92],
   [1,2,31,60],
   [1,2,60,61],
   [1,2,60,93],
   [1,2,60,124],
   [1,2,31,108],
   [1,2,15,15,15],
   [1,2,15,15,23],
   [1,2,15,15,29],
   [1,2,15,15,51],
   [1,2,15,15,53],
   [1,2,15,15,60],
   [1,2,15,15,113],
   [1,2,15,15,116],
   [1,2,15,23,27],
   [1,2,15,23,29],
   [1,2,15,23,39],
   [1,2,15,23,43],
   [1,2,15,23,45],
   [1,2,15,23,57],
   [1,2,15,23,60],
   [1,2,15,23,99],
   [1,2,15,23,101],
   [1,2,15,23,105],
   [1,2,15,23,108],
   [1,2,15,23,120],
   [1,2,15,29,29],
   [1,2,15,29,30],
   [1,2,15,29,45],
   [1,2,15,29,46],
   [1,2,15,29,51],
   [1,2,15,29,53],
   [1,2,15,29,54],
   [1,2,15,29,60],
   [1,2,15,29,99],
   [1,2,15,29,101],
   [1,2,15,29,102],
   [1,2,15,29,108],
   [1,2,15,29,113],
   [1,2,15,29,114],
   [1,2,15,29,116],
   [1,2,15,51,60],
   [1,2,15,51,85],
   [1,2,15,51,92],
   [1,2,15,53,53],
   [1,2,15,53,54],
   [1,2,15,53,57],
   [1,2,15,53,58],
   [1,2,15,53,60],
   [1,2,15,53,85],
   [1,2,15,53,86],
   [1,2,15,53,89],
   [1,2,15,53,90],
   [1,2,15,53,92],
   [1,2,15,53,113],
   [1,2,15,53,114],
   [1,2,15,53,116],
   [1,2,15,53,120],
   [1,2,15,60,60],
   [1,2,15,60,92],
   [1,2,15,60,113],
   [1,2,15,60,116],
   [1,2,15,113,113],
   [1,2,15,113,114],
   [1,2,15,113,116],
   [1,2,15,116,116],
   [1,2,15,116,120],
   [1,2,29,29,29],
   [1,2,29,29,30],
   [1,2,29,29,45],
   [1,2,29,29,46],
   [1,2,29,29,60],
   [1,2,29,29,101],
   [1,2,29,29,102],
   [1,2,29,29,108],
   [1,2,29,30,45],
   [1,2,29,30,60],
   [1,2,29,30,101],
   [1,2,29,30,108],
   [1,2,29,45,53],
   [1,2,29,45,54],
   [1,2,29,45,60],
   [1,2,29,45,77],
   [1,2,29,45,78],
   [1,2,29,45,85],
   [1,2,29,45,86],
   [1,2,29,45,92],
   [1,2,29,45,113],
   [1,2,29,45,114],
   [1,2,29,45,116],
   [1,2,29,46,60],
   [1,2,29,46,86],
   [1,2,29,46,92],
   [1,2,29,46,113],
   [1,2,29,46,116],
   [1,2,29,60,60],
   [1,2,29,60,92],
   [1,2,29,60,101],
   [1,2,29,60,102],
   [1,2,29,60,108],
   [1,2,29,101,120],
   [1,2,29,102,120],
   [1,2,29,108,108],
   [1,2,29,108,116],
   [1,2,60,60,60],
   [1,2,60,60,92],
   [1,2,60,92,108]]

end Seven
end

section
namespace Seven.Search

private def start0 := initial [1]
private def split2 := fork start0 8
private def state3 := pick split2
private def split5 := fork state3 123
private def state6 := pick split5
private def split8 := fork state6 518
private def state9 := pick split8
private def split11 := fork state9 602
private def state12 := pick split11
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch13 : Closed state12 :=
  part state12 0x10e18193058280c200e0030803400c200c80218031008a00a80218029008a00980218025000e008c909d0f1070203c074c69c0e0407870e069813a4032854e070203c387035409920e9a18101e0a61d20e0407c3941c080f016e0e1c0d902448396860407871d0c080f03498b9038101e03c603481d3430203c1500c200e00308034008a00c80218031008a00a80218029008a00980218025000e008c909c1c381b2048aa5c81c080f02e302a40f1918101e0ca1d20e0407c3941c080f016e936218101ea5c230203ccd88604078d381c080f166838101e0621d20e0407c3941c080f016e0e1c0d90245838703640912010c01880430052010c01280070046008c00c8023002a001c00980070016001c0039212438703620925 (by decide +kernel)

private def split14 := drop split11
private def state15 := pick split14
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch16 : Closed state15 :=
  part state15 0x10e1818b05c200a200e00228032008600c4028802c00a200a80218029008a00980218025000e008c909d0e9070203c074c6ac0e0407870e069813a4022a956070203c387036409120e5a18101e0861e20e0407c3941c080f00ee0e1c0d5026483a6860407871d0c080f02c98b5038101e03c61cb430203c1100a200e00228032008600c4028802c008a00a80218029008a00980218025000e008c909c1c381aa04ca01b195a81c080f02a50f1898101e0ca1e20e0407c3941c080f00ee93a218101ea74430203ccb82604078d581c080f16a838101e0621e20e0407c3941c080f00ee0e1c0d50265838703540992010c01880430052010c01280070046004c00c80070026004c00680070016001c00392124387035209a4 (by decide +kernel)

private def split17 := drop split14
private def state18 := pick split17
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch19 : Closed state18 :=
  part state18 0x10e1818705e1809200d00228032008600c4024802c008a00a80218029009200980218025000e008c909d0e5070203c0650ab40e0407870e06a81324022a95a070203c387036409120e3a18101e0661e20e0407c3a41c080f00ae0e1c0d3027483a6860407872d0c080f02898b3038101e1c7430203c0d009200d00228032008600c4024802c008a00a80218029008a00980218025000e008c909c1c381a604e981b201728d981c080f0f1858101e0ca1e20e0407c3a41c080f00aea3c218101ec78430203ccb816040795681c080f26c838101e0821e20e0407c3a41c080f00ae0e1c0d302758387034c09d2010c01880430052010c01280070046002c00a80070026002c00680070016001c00392124387034a09e3 (by decide +kernel)

private def split20 := drop split17
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch10 : Closed state9 :=
  divide state9 602 (by decide +kernel)
    (step split11 branch13
    (step split14 branch16
    (step split17 branch19
    (endFork split20 (by decide +kernel)))))

private def split21 := drop split8
private def state22 := pick split21
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch23 : Closed state22 :=
  part state22 0x2ad038101e1c3818e05a925681c080f0e1c0cb02b4a4ca0e0407878d24080f063172070203e2d40e0407804f070e069413c21d3450203c3968a0407814501aa016a8b941c080f0f1868101e0c62e40e0407c5a81c080f009e0e1c0d282798387034a09e1011401900450054011401300070046003400b00070026003400700070016001c00392128387034c09d31ab038101e1c3818e05a951a41c080f4ab038101e1c3819a0549078d44080f063172070203e2cc0e0407806f070e06a413421d3450203c38e8a0407816501a993a41c080f02950f18a8101e0c62e40e0407c5981c080f00de0e1c0d482698387035209a1011401900450054011401300070046005400d00070026005400700070016001c0039212838703540994c38838101e34e070203c387032c0ad22a7038101e1c3819a0549078d84080f06316a070203e2cc0e040780af070e06c412421cb450203c38e8a040781a523c41c080f02d302940f1928101e0c62d40e0407c5981c080f015e0e1c0d88249838703620921011401900450054011401300070046009400d0025002c001c00980070016001c00392128387036409150269 (by decide +kernel)

private def split24 := drop split21
private def state25 := pick split24
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch26 : Closed state25 :=
  part state25 0x3c6460407878c4c080f0e1c0cc82a843c64a0407878c54080f0e1c0cd02a498f09204078300f1b08101e1e3510203c02d8072c3c6460407878c2c080f0e1c0ca82b843c64a0407878c34080f0e1c0cb02b494e8a204078300f1b08101e1e3490203c03d806303c6260407878c2c080f0e1c0c682d843c62a0407878c34080f0e1c0c702d48cd8c204078300f1a88101e1e3490203c05d8043400700810a70 (by decide +kernel)

private def split27 := drop split24
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch7 : Closed state6 :=
  divide state6 518 (by decide +kernel)
    (step split8 branch10
    (step split21 branch23
    (step split24 branch26
    (endFork split27 (by decide +kernel)))))

private def split28 := drop split5
private def state29 := pick split28
private def split31 := fork state29 125
private def state32 := pick split31
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch33 : Closed state32 :=
  part state32 0x1cb250203c396460407e1c2064c160a1cb430203c396160407870e069413c21cb450203c3961a0407870e069813a41cb510203c3a6620407872c64080f040051a1cb250203c396460407a952064c160a00380408478070e066415420128032002a00a80038023002a00680128016000e004c00a800e000e002c0038007242515a81c080f02d31b3038101e1c38196056923641c080f8b3038101e022c1c381b20489072c8c080f0421e3150203c38e2a040780e4870e0664154854e070203c0568a9503260b05274838101e366070203c387031c0b5226c838101f166070203c387035409920e9898101e0a43c6260407871c4c080f01ca035326c838101e032c1d3130203c14870e0664154a0128032002a00a80038023004a00680128016000e004c00a800e000e002c00380072425070e066815284cd070203c05a40b8d2b40e04078093072c8c080f0441e3130203c38e26040780e5070e0668152806c655a070203c06983a626040782a0f1898101e1c7130203c07280f0cab40e040793641c080f0300b00250064005401500070046005400d0025002c001c0098015001c001c0058007000e484a0e1c0cd02a5438703340a92008c01880130052001c01180130032008c00a80070026004c00680070016001c0039212499303260b050384 (by decide +kernel)

private def split34 := drop split31
private def state35 := pick split34
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch36 : Closed state35 :=
  part state35 0x1c7250203c38e460407e1c2064c160a1c7430203c38e260407870e06a413421c7450203c38e2a0407870e06a813241c7490203c3a6520407871c64080f030059a1c7250203c38e460407b162064c160a00380408458070e065415c20128032001a00980038023004a00680068016000e004c006800e000e002c00380072425014a15a81c080f0e1c0cd02a491aa0e0407c5a81c080f01160e1c0d90244838e4604078190f1868101e1cb0d0203c0624387032a0ae31b3038101e34e070203c056868d03260b052b5038101e1c3818e05a945a81c080f0e1c0d3027485aa0e0407874c2c080f0521e30b0203c39616040780c501aa00eb0b541c080f0e9858101e0a4387032a0ae50094019000d004c001c01180250034009400b00070026003400700070016001c00392128387032c0ad3172838101e2cd070203c05a40a912ac0e04078093071c8c080f0341e30b0203c39616040780c5070e065815a606c803cc356070203c3a616040782a0f1858101e1cb0b0203c06286ac0e04078b541c080f0400ac0250064003401300070046009400d000d002c001c009800d001c001c0058007000e484a0e1c0cb02b54387032c0ad2008c018800b004a001c01180230032002c00a80070026002c00680070016001c0039212458b03260b0503c3 (by decide +kernel)

private def split37 := drop split34
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch30 : Closed state29 :=
  divide state29 125 (by decide +kernel)
    (step split31 branch33
    (step split34 branch36
    (endFork split37 (by decide +kernel))))

private def split38 := drop split28
private def state39 := pick split38
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch40 : Closed state39 :=
  part state39 0x1c7430203c38e460407870e06c412421c7450203c38e4a0407870e06c812241c7490203c38e520407872c64080f03006981c7150203c38e260407d1a2062c17081c7150203c38e260407b162062c170800380408458070e063416c200a802a001a00980038023002a00680068016000e004c006800e000e002c0038007242525c81c080f02950e1c0cd02a4a2e40e040780cb070e06a813244cd070203c38e2604078190f1868101e1d30d0203c0424387031a0b631b3038101e356070203c036868d03160b844b9038101e1c38196056945c81c080f0e1c0d30274859a0e0407872c2c080f0421e30b0203c3a61604078085016a80eb0b341c080f0e5858101e084387031a0b640054015000d004c001c01180150034003400b00070026005400700070016001c00392128387031c0b53172838101e2d5070203c03a40a940698a9c0e0407871c4c080f0341e30b0203c3a61604078085070e063816a605ca03cc34e070203c3961604078220f1858101e1d30b0203c042869c0e04078b341c080f05008c0150054003401300070046005400d000d002c001c009800d001c001c0058007000e484a0e1c0c702d50387031c0b52004c014800b004a001c01180130032002c00a80070026002c00680070016001c0039212458b03160b8403c3007c (by decide +kernel)

private def split41 := drop split38
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch4 : Closed state3 :=
  divide state3 123 (by decide +kernel)
    (step split5 branch7
    (step split28 branch30
    (step split38 branch40
    (endFork split41 (by decide +kernel)))))

private def split42 := drop split2
private def state43 := pick split42
private def split45 := fork state43 154
private def state46 := pick split45
private def split48 := fork state46 486
private def state49 := pick split48
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch50 : Closed state49 :=
  part state49 0x10e1818705e1009200d00228032008600c4024802c008a00a80218029008a009800580250086008c909d0e30b0203c05d0cb81604078b1606b012e601eaa5c0b0203c58b036808f3163a18101e0461e2160407c3a42c080f00ae162c0d30274c5aa8604078b350c080f0269162c0d1828085aa860407c386063416c80288038009200d0021803100a200b0028802a008600a40248026001600940218023242745c90c080f4b9218101e55a510203c6ac160407810878858101f0e30b0203c043858b03580973163a18101e059326c0b0203c080859a860407823014401c00490068010c018804900580144015004300520124013000b004a010c0119213858b035809748b9218101e972430203cab42604078d582c080f0210f10b0203e1c6160407808745c90c080f4b9218101e55a130203c6ac160407810878858101f0e30b0203c043858b03580976162c0d6025cc0430062010c014800b004a010c01180130032002c00a800b001a004c005800b000e4849162c0d48269059a860407c386065415ca030803800c200d00308032008600c4024802c008600a40248026001600940218023242745a90c080f4ad308101e56a430203c69c160407810874858101f0e30b0203c063858b036808f3163a18101e069316a430203d2b446040795a90c080f1a7058101e0400610070012401a00610064010c01880490058010c0148049004c002c01280430046484e162c0da023d62d4860407a5688c080f2b5218101e34e0b0203c0843a42c080f871858101e031d16a430203d2b446040795a90c080f1a7058101e0421d2160407c38c2c080f018e162c0da023d858b036808f3010c01880430052002c01280430046008c00c800b002a008c009800b001a002c0039212458b03620925025b (by decide +kernel)

private def split51 := drop split48
private def state52 := pick split51
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch53 : Closed state52 :=
  part state52 0x458c2c080f163a48101e04458b03460a01012401a004900580124013000b004a003400b000b002a0034007000b001a002c0039212c58b034c09d293a058101f172490203d2e4920407956944080f1ab058101e0424cc160407806f0b1606a413422d5490203c58e9204078165c9d02c080f8b9248101e972490203cab43204078d582c080f0212660b0203c037858b035209a6162c0d482684049006801240160049004c002c01280190038002c00a8019001c002c006800b000e484b162c0d6025d24d8160407c5a924080f4ad308101e56a490203c69c160407810933058101e02bc2c581b104908b3524080f163a48101e069726c0b0203e2d4920407a568a4080f2b5248101e34e0b0203c0849982c080f015e162c0d88249858b03620921012401a004900580124013000b004a00a400e0029002c002c00a800b001a002c0039212c58b036808f50289 (by decide +kernel)

private def split54 := drop split51
private def state55 := pick split54
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch56 : Closed state55 :=
  part state55 0x2e5450203c5ca1a0407810172918101e2c5819305808b94a4080f172868101e2c581960569a5c944080f0602e5610203c5ca8a0407808b00b60b944c080f162c0c582e045ca3204078b9434080f162c0c702d4cad4c20407830172a88101e2e5450203c065803b400b00810a90 (by decide +kernel)

private def split57 := drop split54
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch47 : Closed state46 :=
  divide state46 486 (by decide +kernel)
    (step split48 branch50
    (step split51 branch53
    (step split54 branch56
    (endFork split57 (by decide +kernel)))))

private def split58 := drop split45
private def state59 := pick split58
private def split61 := fork state59 157
private def state62 := pick split61
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch63 : Closed state62 :=
  part state62 0xb34a4080f166918101f870819505728b350c080f162c0d18280459a9204078b3434080f162c0d30274c59aa204078b54c4080f1668a8101e08009b459a5204078b348c080f4a940ca82b9400b00810910162c0cc82a8402900680064016000b004a006400e0029002c002c00a8019001c002c006800b000e484b336058101e2e5190203e2c6160407a5c88c080f2b50c8101e3660b0203c080b1c64080f01c9162c0cc82a90c9c16040780ad9932065415ca4e90b0203e2cc160407a5c8a4080f2b5098101e3660b0203c080b944c080f163898101e03971660b0203d2e452040795a84c080f1b3058101e04058b03320aa500a401a00190058002c0128029003800a400b000b002a0064007000b001a002c0039212c58b03380a74265858101e03131660b0203d2e446040795a84c080f1b3058101e0405ca2604078b1c4c080f01cb162c0ce029d22cc160407a5c88c080f2b5098101e3660b0203c080b944c080f163898101e03971660b0203d2e446040795a84c080f1b3058101e04002900680064016000b004a006400e0029002c002c00a8019001c002c006800b000e484b162c0ce029d458b03380a73008c01880130052002c01280130032002c00a80230026002c00680130016002c00392124993032a0ae50364 (by decide +kernel)

private def split64 := drop split61
private def state65 := pick split64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch66 : Closed state65 :=
  part state65 0xb1ca4080f163918101f870819505728b1d0c080f163898101e2c581a904d08b550c080f16a898101e2c581a904d08b5494080f0542c7490203c58e3204078b1606b012e6059a2c7290203c58e460407b162065415ca005804084580b16064c16020148034001a0098005802500520070006801600160054006800e0016003400580072425813a19b02c080f162c0ce029cd1a6160407c9b02c080f00f6162c0da023cc58e460407811172868101e2cd0d0203c05a458b03260b021b3058101e34e0b0203c056c68d032a0ae503c2 (by decide +kernel)

private def split67 := drop split64
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch60 : Closed state59 :=
  divide state59 157 (by decide +kernel)
    (step split61 branch63
    (step split64 branch66
    (endFork split67 (by decide +kernel))))

private def split68 := drop split58
private def state69 := pick split68
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch70 : Closed state69 :=
  part state69 0xb1d0c080f163918101e2c581b104908b350c080f166918101e2c581b104908b3454080f0442c7490203c58e5204078b1606d011e606982c7190203c58e260407d1a2063416c82c7190203c58e260407b162063416c8005804084580b16062c170200c802c001a0098005802500320070006801600160054006800e0016003400580072425a9d02c080f0275162c0ce029ce4e816040780bb0b1606b012e64cb0b0203c58e260407811172868101e2d50d0203c03a458b03160b821b3058101e3560b0203c036c68d031a0b6403c2009c (by decide +kernel)

private def split71 := drop split68
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch44 : Closed state43 :=
  divide state43 154 (by decide +kernel)
    (step split45 branch47
    (step split58 branch60
    (step split68 branch70
    (endFork split71 (by decide +kernel)))))

private def split72 := drop split42
private def state73 := pick split72
private def split75 := fork state73 218
private def state76 := pick split75
private def split78 := fork state76 422
private def state79 := pick split78
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch80 : Closed state79 :=
  part state79 0x26ca18101f0e1818b05c100a200e00228032008600c4028802c008a00a80098029008a009802180250086008c909d274430203d4e886040799704c080f1ab228101e0621e2260407c3944c080f00ee264c0d50265099a86040781349326068c14044d9430203e1c3031a0b63014401c00490068010c0188049005801440150013005201240130043004a010c0119213a2e4860407a5c90c080f2ad098101e356490203c0843c44c080f871898101e021c4c981ac04ba132d0c080f0289264c0d28278c99a860407932d0c080f870c0cc82a940610070018401a00610064010c01880510058014401500130052010c01280430046484e8b3218101e956610203ca9c2604078d990c080f0210e5130203e1c626040780e7132606e011680693166430203d2ac46040795384c080f1b3218101e0400510070018401a00610064010c01880510058014401500130052010c01280430046484e264c0dc022d62cc860407a5588c080f2a7098101e366430203c0843944c080f871898101e039d166430203d2ac46040795384c080f1b3218101e0421ca260407c38c4c080f01ce264c0dc022d8993037008b4010c01880130052010c01280430046004c00c8023002a008c0098013001a004c0059212499303620925025c (by decide +kernel)

private def split81 := drop split78
private def state82 := pick split81
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch83 : Closed state82 :=
  part state82 0x458c4c080f265a88101e04499303460a01014401c00510058014401500130052005400d0013003200540070013001a004c0059213099303540992264c0d2827849b2a20407932d44080f028c264c0d2827840510070014401600510054004c01480190038004c00c8019001c004c00680130016484c264c0d6025ce8d8260407d1a84c080f8b3288101e956610203ca9c2604078d9944080f02002bc4c981b10490933544080f265a88101e069946c130203e8d4260407c59944080f4ab188101e54e130203c6cca20407810015e264c0d88249899303620921014401c0051005801440150013005200c400e00310034004c00c8013001a004c00592130993037008b502c9 (by decide +kernel)

private def split84 := drop split81
private def state85 := pick split84
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch86 : Closed state85 :=
  part state85 0x9d28a040793a454080f0204e9230203c99303260b01274988101e4e9150203c99303340a944b9248101e0c09d2c2040793a514080f0116016b264c0c382f049d232040793a454080f264c0c702d506ccc20407830274a48101e4e9450203c075802b401300810ad0 (by decide +kernel)

private def split87 := drop split84
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch77 : Closed state76 :=
  divide state76 422 (by decide +kernel)
    (step split78 branch80
    (step split81 branch83
    (step split84 branch86
    (endFork split87 (by decide +kernel)))))

private def split88 := drop split75
private def state89 := pick split88
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch90 : Closed state89 :=
  part state89 0x132cc4080f265918101f87081990552932d0c080f264c0d2827849b28604079326069413c24d9250203c15132d44080f2658c8101e4c981ac04ba0146932cc4080f265918101ea54819905528026010211e04c981930580806200e000a802a002600a4018801c002a00680098019002a0038009800d0026002c90984e9150203e4ca260407a9d08c080f336098101e366150203c0c133454080f0169264c0c982c08ad426040795384c080f015c2a540cc82a940e0899a62040793348c080fc3840cc82a9499a8604079326068c14024cd490203c9b2520407933434080f0304cd510203c99a2a0407932606a8132804da4cd310203c99a460407a54a0664154a009804084881326065415c20188038003200b0009802900320070018801a0026006400c800e00260034009800b242619b04c080f2748c8101f163130203d2e446040795a84c080f1b30c8101e04099632040780c49326065415c664e130203c0570c9903320aa5036300dd (by decide +kernel)

private def split91 := drop split88
private def state92 := pick split91
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch93 : Closed state92 :=
  part state92 0x133434080f0204cb450203c9964a04078026010212204cb190203c0d8c993030e0bc1006401600150054004c01480190038005400d0013003200540070013001a004c00592130a95031a0b63038200db (by decide +kernel)

private def split94 := drop split91
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch74 : Closed state73 :=
  divide state73 218 (by decide +kernel)
    (step split75 branch77
    (step split88 branch90
    (step split91 branch93
    (endFork split94 (by decide +kernel)))))

private def split95 := drop split72
private def state96 := pick split95
private def split98 := fork state96 346
private def state99 := pick split98
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch100 : Closed state99 :=
  part state99 0x23c514080f478928101e0411a303160b81478988101e8f1250203d1a303340a952b5248101e0c11e2a20407a3c514080f019600eb468c0c382f051e2520407a3c494080f468c0cb02b546cca20407830478a48101e8f1450203c075802b002300810b508b1918101e8d3610203c08a346068c1402030803800c200d00308032004600c4012801a0046006401280160046005401180132426a34606c812248d181a504f0a36584080f469b08101e051a8d181a504f080c200e0030803400c200c801180310052007001180190052005801180150046004c909a8d181b40479a34606a413428d5610203d1a6c204078166a34606a41342030803800c200d00308032004600c4018801c0062006801180190046005401180132426a34606e0116806928d9430203d1aa860407c386064c1604030803800c200d00228032004600c4022802a008600a40228026008600940218023242749b10c080f52e118101e66c430203c69c8a0407818874918101f0e5230203c05b91a3036409150269468c0d1828091b2860407a34d0c080f870c0ca82b8c0610070012401a00610064008c01880490058010c0148049004c010c01280430046484e8b5218101e95a230203cad48604078d3924080f0210e9230203e1c646040780c7234606d011ea05128d181a504f1a3550c080f469a18101f0e18199055200a200e0030803400c200c8011803100a200b0028802a008600a402180250086008c909d166430203d2ac460407953944080f1b3218101e0421ca460407c38c8c080f01ce468c0dc022d40b251a3035209a4025d0126 (by decide +kernel)

private def split101 := drop split98
private def state102 := pick split101
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch103 : Closed state102 :=
  part state102 0x46ca88101e8d9510203d1a62a040782046c8c8101e011804084b8236494080f030246ca88101e8d9510203d1aa32040782046c8a8101e011804084c82364a4080f02e3015c468c0c582e04031007000940190023006200c400e00310034008c00c8025002c008c00a80230026484d62c40c982c091a3031a0b6100c401c00290068008c0188031003800c400d0023003200a400b0023002a008c009921358b1032a0ae3015c02a4 (by decide +kernel)

private def split104 := drop split101
private def state105 := pick split104
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch106 : Closed state105 :=
  part state105 0x235434080f0208d3450203d1a62a04078046010213208d3290203c0b8d1a3030e0bc100a401a00250064008c01880290038009400d00230032009400b0023002a008c009921352a5032a0ae30302015b (by decide +kernel)

private def split107 := drop split104
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch97 : Closed state96 :=
  divide state96 346 (by decide +kernel)
    (step split98 branch100
    (step split101 branch103
    (step split104 branch106
    (endFork split107 (by decide +kernel)))))

private def split108 := drop split95
private def state109 := pick split108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch110 : Closed state109 :=
  part state109 0x10e50d0203c08438c94080f8718a8101e02180408548438d24080f01e3870c0c382f040490068011401900430062012401600450054010c0148045004c010c01280430046484e8b140d28278c0808096e1d2620407c3a4c4080f8718a8101e0821d23204078086010214e10e9450203c080a1d2620407c3a4c4080f8728c8101e0821d22a04078086010215210e9490203c078c09721c303160b81014401c00450064010c0188051005801440150043005201140130043004a010c0119213a8d103460a02870c0c682d840510070012401a00430062014401600510054010c0148049004c010c01280430046484ea3440d28278c097006921e28a0407c3c494080f0210e1818b05c09568a4080f0510f1310203e1e24a0407814ac3c544080f878a28101f0e181aa04cb0075c386061c1782356310203c1443c4a4080f878928101e05ab0f1490203e1e28a0407c386069813ac0158021804085a84386064c1602030803800c200d00308032008600c4022802a008600a402280260086009402180232427438d84080f4a9a18101e0461c303640912870c0ca82b840610070018401a00610064010c01880490058010c0148049004c010c01280430046484e870c0ca82b861d2c20407c38d84080f018e870c0da023ce1c303320aa1018401c00610068018401900430062014401600510054010c0148043004a010c0119213a1c303320aa1872b08101f0e3610203c073a1c3037008b403490125025a (by decide +kernel)

private def split111 := drop split108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1 : Closed start0 :=
  divide start0 8 (by decide +kernel)
    (step split2 branch4
    (step split42 branch44
    (step split72 branch74
    (step split95 branch97
    (step split108 branch110
    (endFork split111 (by decide +kernel)))))))

private def start1 := initial [1,15]
private def split113 := fork start1 188
private def state114 := pick split113
private def split116 := fork state114 32
private def state117 := pick split116
private def split119 := fork state117 218
private def state120 := pick split119
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch121 : Closed state120 :=
  part state120 0x9d246040793a42c080f264c0ca82b849d262040793a464080f264c0ce029d14e88a0407830274b08101e4e9490203c03d806289d246040793a41c080f264c0c982c049d262040793a454080f264c0cd02a512e4920407830274b08101e4e9450203c045805ac9d22a040793a41c080f1a340c582e089d232040793a42c080f1a340c682d8c9b2c204079364a4080f26c928101e0a09d262040793a48c080f02a500de004c02042b428f026040793650c080fa3c098101e0a21e2260407c3944c080f00ee264c0d50265099a8604078134d1e04c080f264c0d5026528f02604078077132606a8132c4c981aa04c9008600c4009802900860094021802300260064003801300260034009800b000e001c90924c981a3050113650c080fa3c098101e0a21e2260407c38c4c080f010e264c0d6025d09968604078144d1e04c080f264c0d6025d28f02604078087132606b012ec4c981ac04b9808600c4009802900860094021802300260064005801500260034009800b0016001c90924c981a504f1e1e04c080fa3c098101ec78130203c993037008b4010c01880130052010c01280430046004c00c8023002a008c0098013001a004c0059212499303620925025c01a6 (by decide +kernel)

private def split122 := drop split119
private def state123 := pick split122
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch124 : Closed state123 :=
  part state123 0xc3c098101e4cb430203c9961604079326069413c24d9430203c9b21604079326069413c24d9250203c15132d44080f2658c8101e4c981ac04ba0146932cc4080f265918101ea54819905528026010211e0c78130203c9d22a04078302668a8101e02d24c98193058115a84c080f2a7098101e02b854a81990552b1e04c080f63c098101e4c9819a054a31e04c080f016c264c0cd02a5499303340a92008c01880130052001c01180130032008c00a80070026004c00680130016001c0039212438703320aa50382c3c098101e4cd430203c99a0e04079326068c14024d9150203c9b20e0407c58a062c17044d9430203c9b20e04079326068c14024d9290203c15933544080f2668a8101e4c981aa04ca01369334c4080f266918101e95281990552802601021220c78130203ccd826040793a464080f0604cb190203c0624993032a0ae3327098101e02b864c81990552b1e04c080f63c098101e4c9819c053a31e04c080f018c264c0ce029d499303380a73008c01880130052002c01280130032002c00a80230026004c00680130016002c0039212458b03320aa5036300dd (by decide +kernel)

private def split125 := drop split122
private def state126 := pick split125
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch127 : Closed state126 :=
  part state126 0xc3c098101e4cb190203c996160407c992063416c64cb190203c996160407a952063416c60098040847861c44c080f63c098101ea74190203d2e42a0407a3c44c080f050c78130203d4e83204079326067014eb478130203e4e8320407932606b012ec0213871130203d8f0260407a9d02c080f4b90a8101e8f1130203c1461c44c080f63c098101ea740b0203d2e42a0407a3c44c080f0504c9818e05a98b944c080f16a898101e01d254a818d05b1e1c44c080f63c098101ea74190203d2e40e0407a3c44c080f051871130203d8f0260407a9d064080f4b9038101e8f1130203c141326063816a41e3130203c3a62604078084828264c0c702d4c11028264c0c702d50993031c0b52004c014800b004a001c01180130032002c00a80070026004c00680130016001c00392124387031a0b63038200db (by decide +kernel)

private def split128 := drop split125
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch118 : Closed state117 :=
  divide state117 218 (by decide +kernel)
    (step split119 branch121
    (step split122 branch124
    (step split125 branch127
    (endFork split128 (by decide +kernel)))))

private def split129 := drop split116
private def state130 := pick split129
private def split132 := fork state130 233
private def state133 := pick split132
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch134 : Closed state133 :=
  part state133 0x2b5128101e56a0d0203ca95032c0ad22b5188101e56a190203ca9503380a7453a218101e0c0ad4c2040795a924080f00f601892b5128101e56a070203ca9503260b022b5188101e54a8199055223c524080f06056a610203cad4860407809300ad95a81c080f162c0c582e04ad432040795a834080f162c0c702d4cab4c204079568a4080f2ad118101e0a0ad462040795a894080f029500ee005402042b828f02a0407c3a454080f2a5a28101e0868f02a0407952a06a4134854a81a904d0808a00c800a802a008a00980228023002a00680038013002a003800a800b000e001c909454a81a30500956914080fa3c0a8101f172150203c14458c54080f010e2a540d6025d0a968a0407814551e054080f2a540d6025d28f02a04078087152a06b012ec54a81ac04b9808a00c800a802a008a00980228023002a00680068016002a003800a800b001a001c909454a81a604e9e1e054080fa3c0a8101ec78150203ca95037008b4011401900150054011401300450046005400d0025002c00940098015001c005400592128a9503640915026c0196 (by decide +kernel)

private def split135 := drop split132
private def state136 := pick split135
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch137 : Closed state136 :=
  part state136 0x61e054080f2ad118101e0a4a968a0407952c34080f2a540d302748a96a20407952c64080f2a540d6025d00a34a96620407952c94080f52a40cd02a54015008108f063c0a8101ec78150203ca9503320aa42a540cc82a840250064005401500070046005400d0025002c001c0098015001c00540058007000e484a0e1c0cd02a540e070f02a0407953914080f2a7038101e54a81a3050115681c080f870c0c582e04ab48a040795681c080f2a540d182808ab452040782b2a7288101e54a81a904d2012e9538c4080f2a7128101e8d1819a054a802a01021240c78150203ccd82a040795a864080f06054b190203c0628a95032c0ad33268a8101e02d864c819a054ab1e054080f63c0a8101e54a819c053a31e054080f018c2a540ce029d4a9503380a73009401900150054003401300150034003400b0025002600540070015001600340039212868d03340a95035300ed (by decide +kernel)

private def split138 := drop split135
private def state139 := pick split138
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch140 : Closed state139 :=
  part state139 0x1878150203ca96320407952c34080f93240c702d4ca96320407952c34080f52a40c702d4c015008108f002d201d23268a8101e54b190203c10952a063416c21e3150203c3a62a040780850212a540c682d90a95031a0b610054015000d004c001c01180150034003400b00070026005400700150016001c00392128387031c0b53038100eb (by decide +kernel)

private def split141 := drop split138
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch131 : Closed state130 :=
  divide state130 233 (by decide +kernel)
    (step split132 branch134
    (step split135 branch137
    (step split138 branch140
    (endFork split141 (by decide +kernel)))))

private def split142 := drop split129
private def state143 := pick split142
private def split145 := fork state143 265
private def state146 := pick split145
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch147 : Closed state146 :=
  part state146 0x336148101e66c0d0203cc99032c0ad3336188101e64c819a054a25c90c080f06066c610203ccd88a0407808b00b499b0a4080f336058101e64c8195057199b0c4080f32640cc82a911e28a0407830336308101e66c430203c04980568cd8160407870e063416c266c0d0203c387031c0b5232e308101e65c250203ccb8460407828336188101e66c290203c09d4043801900810b00a3c0c8101f0e9190203cc9a920407821a3c0c8101e64c81a904d2193206a413420248034003200b002480260092009400c801c0016005400c800e00320034005800724259932069413c265c490203e8f0320407993206a8132864d490203c09ae8f0320407993206a8132864c81aa04c9009200d000c802c0092009802480250032007000680160032003800c800d001a001c909664c81a604e961e064080fa3c0c8101ec78190203cc99037008b4012401a0019005801240130049004a006400e0029002c00a400a8019001c00640069212cc99036808f5028c0176 (by decide +kernel)

private def split148 := drop split145
private def state149 := pick split148
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch150 : Closed state149 :=
  part state149 0x1878190203ccb8460407829326a48101e64d0d0203cc99034c09d3326a88101e64c81aa04ca01369934c4080f326948101e952819c053a803201021220c78190203d8f032040799320664154864c81990550805200d000c802c0016009400c801c0052005800580150032003800c800d0016001c90962c5819c053a81b0e1e064080f32e058101f0e1818d05b0997094080f05464e490203cc9c1604079932069413c664e510203cc99035209a4025d327188101e64e290203d1a303380a750064020424818f0320407b1e064080f32640cd02a50c9903340a9200a401a00190058003401300190038003400b0029002a00640070019001a00340039212c68d03380a750352010d (by decide +kernel)

private def split151 := drop split148
private def state152 := pick split151
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch153 : Closed state152 :=
  part state152 0xc3c0c8101e64d430203cc9a46040780320102124064d0d0203c0d48c9903160b840064016000d004c002c01280190038003400b000b002a00640070019001a002c0039212c58b031c0b520361010a (by decide +kernel)

private def split154 := drop split151
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch144 : Closed state143 :=
  divide state143 265 (by decide +kernel)
    (step split145 branch147
    (step split148 branch150
    (step split151 branch153
    (endFork split154 (by decide +kernel)))))

private def split155 := drop split142
private def state156 := pick split155
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch157 : Closed state156 :=
  part state156 0xc78490203d8b2860407b1642c080f00c4020427818b24a0407814931e08c080f02a101ca62e248101ec78450203d8b81a04078062010213a0c5c230203c0a858b8920407b1e10c080f62e058101e018804084f0317094080f029201cb63c148101e04e6c78490203d8f08a0407b162063816a8c59290203d8b24a0407b162065815aac59430203c188062010213a0c78230203c0a858f0920407b1e10c080f62c40c702d518b41a0407b162065815a42c7490203d8b103580973163a48101ec5a290203d8b1036808f3002c01280310032002c00a800b001a002c0038a124031008109e063c128101e0524c78450203d8f0860407b17034080f62c40cb02b4d8b20e0407871d14080f62e128101ec5881b20489072cc4080f0420188040850031e0a4080f027301ce01c9 (by decide +kernel)

private def split158 := drop split155
private def state159 := pick split158
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch160 : Closed state159 :=
  part state159 0x51e0a4080fa34918101f4690b0203c05100810ae0a34a28101e0325478430203c06840b2a8d8520407d1e094080fa36068101e0288040856851b10c080f01a1a36148101f478230203e8d816040780a2010215c146c450203c06480b2e8f092040780b9d1e0a4080fa3c128101f468818e05aa51a524080fa34a28101f46881a604eb51a48c080f0520288040856851e10c080f01a1a3c148101f478230203e8d1031c0b54a3440ce029d28d41a0407d1a2069813a546a490203c58e520407d1a206d011e60288029001600940058015001600340058007142480a2010215c1478450203c064a8f04a0407d1e08c080fa36308101f46c290203c38e4a0407871c8c080f0500288040858051e124080f017302cd02c9 (by decide +kernel)

private def split161 := drop split158
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch115 : Closed state114 :=
  divide state114 32 (by decide +kernel)
    (step split116 branch118
    (step split129 branch131
    (step split142 branch144
    (step split155 branch157
    (step split158 branch160
    (endFork split161 (by decide +kernel)))))))

private def split162 := drop split113
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch112 : Closed start1 :=
  divide start1 188 (by decide +kernel)
    (step split113 branch115
    (endFork split162 (by decide +kernel)))

private def start2 := initial [1,30]
private def split164 := fork start2 309
private def state165 := pick split164
private def split167 := fork state165 8
private def state168 := pick split167
private def split170 := fork state168 123
private def state171 := pick split170
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch172 : Closed state171 :=
  part state171 0xa5c610203f0e1032c0ad3c3840cb02b480610070018401a0061006401840188049005801140150045004c012401280070046484ec3c228101f871070203d4b8c204078200294016bc3840cb02b5402bb0e1034c09d362e308101f870819a054a61c206681524030803800c200d0030803200c200c4028802c008a00a80288029008a00980038023242761d114080fc38838101ec5c610203c0c016980b661c20668152a01dd87081aa04ca61e114080fc3a228101f871070203e4d8c20407805761c2069813a746c610203c03bb0e1035409940e9b08101e0a62d4c20407c59984080fc38838101e05a405241e3610203c1880ad61c2064c160a00fc04d2a5c610203f0e1032a0ae3c3840ca82b840610070018401a00610064018401880490058010c0148049004c010c01280070046484ec3c218101f872070203d4b8c2040782002a4015bc3840ca82b94027b0e1034a09e362e308101f8708199055261c206641542030803800c200d0030803200c200c4028802c00a200a80218029008600940038023242761d10c080fc39038101ec5c610203c0c017180ae61c20664154a01bd87081a904d261e10c080fc3a218101f0e9610203e1cac20407e1c41c080f01d201920e9b08101e0a405a64d8c20407a97184080f336308101e34e070203f0e40e0407804e804f004d018c3840c982c1401f8096b0e103460a06 (by decide +kernel)

private def split173 := drop split170
private def state174 := pick split173
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch175 : Closed state174 :=
  part state174 0x30f04a0407e1d094080f007dc3c118101f874230203c01f70e103260b05 (by decide +kernel)

private def split176 := drop split173
private def state177 := pick split176
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch178 : Closed state177 :=
  part state177 0xe3a48101e1c7290203c3963204078180e38a8101e1c7130203c0e130e81a0407e1d02c080f03c3007c (by decide +kernel)

private def split179 := drop split176
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch169 : Closed state168 :=
  divide state168 123 (by decide +kernel)
    (step split170 branch172
    (step split173 branch175
    (step split176 branch178
    (endFork split179 (by decide +kernel)))))

private def split180 := drop split167
private def state181 := pick split180
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch182 : Closed state181 :=
  part state181 0x2c7450203c58e4a04078b3454080f0202c7190203c58e26040781b261c834080f03c2009cc3c148101f872290203c02770f0460407e1c88c080f009dc3840ca82b952b4c20407e1c2065815a4030803800c200d0030803200c200c4024802c008a00a80248026001600940228023242761e124080fc38858101e08009d006292b4c20407e1c2065815aa015d87081a604e9316984080fc3840ce029d30e103380a73018401c0061006801840190061006201240160051005401440148049004c002c0129213b0e4920407e1c42c080f62d308101e0400b4806330e103380a75010ec3840d6025d30f0920407e1c924080f8b5308101e95a610203cad4c20407e1c42c080f00ad00ae00a902126c610203e4ccc20407c5a984080f4ad308101e54e0b0203c69c160407810015bc3840ca82b9402780a252b4c20407e1c2064c16058708193058080c200e0030803400c200c80308031008a00a80218029008a009800580250086008c909d87081a30501316984080fc3840cc82a930e103320aa1018401c00610068018401900610062014401600510054010c014800b004a010c0119213b0e8160407e1c90c080f62d308101e060404005730e103320aa500dec3840d4826930f0860407e1c90c080f874b08101f0e3610203e2d4c20407a56984080f2a5858101e34e0b0203c0800c4c5a984080f4ad308101e56a610203c69c160407810c3840ca82b940278096f0e1034a09e6009a (by decide +kernel)

private def split183 := drop split180
private def state184 := pick split183
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch185 : Closed state184 :=
  part state184 0x9968a0407932c94080f266868101e04099632040781b1e1c854080f038200dbc3a188101f872310203c03770e8460407e1c88c080f00ddc3840cc82a952acc20407e1c206681524030803800c200d0030803200c200c4028802c00a200a80098029008a00980228023242761d144080fc38898101e06009cc07292acc20407e1c20668152a01dd87081aa04c9295984080fc3840ce029cc0610070018401a0061006401840188051005801440150013005201240130049004a484ec39288101f871130203c08014900e5a95984080fc3840ce029d4043b0e103580973c3a288101f872510203e2ccc20407a55984080fc38898101e01da01dc01d2366610203c0851b184080fa35308101f166610203d2acc2040795384c080f1a7098101e04005730e103320aa500de02c94ab308101f8708193058161c2064c1602030803800c200d0030803200c200c4022802a002600a40228026008600940218023242761c2068c1404a56610203f0e1032a0ae3c3840ca82b840610070018401a00610064018401880490058004c0148049004c010c01280430046484ec3840d28278f0e8860407e1c90c080f872b08101f0e3610203e2ccc20407a55984080f2a7098101e347130203c0800e4c59984080f4ab308101e54e130203c6ccc20407810c3840cc82a94037809730e1035209a600da (by decide +kernel)

private def split186 := drop split183
private def state187 := pick split186
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch188 : Closed state187 :=
  part state187 0x30803800c200d0030803200c200c4014801c004a006801180190052005801180150046004ca09b8708193058100ade1c2065415c6c5c610203d8b4c20407812e61c206a4134987081a904d080c200e0030803400c200c8030803100620070018801a0046006401180150046004c909b87081990552236584080f46ab08101e06009a70e103460a02c3840d1828040610070018401a00610064018401880250034008c00c8025002c008c00a80230026484dc3840c982c091b2c20407a34d84080f020051387081a504f1e1c2069413c2030803800c200d0030803200c200c4014801c0046006401480160046005401180132426e1c2065415c68d5610203d1a6c2040781002c9c3840d4826930e1035209a1018401c0061006801840190061006200c400e00310034008c00c8023002a008c009921370e103320aa4015e015a (by decide +kernel)

private def split189 := drop split186
private def state190 := pick split189
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch191 : Closed state190 :=
  part state190 0x18401c00610068018401900610062012401600450054010c0148049004c010c01280430046504ec3840d182808096f0e1034a09e3c3840cc82a840610070018401a00610064018401880510058014401500430052010c01280430046484ec3840d4826930e103260b01018401c0061006801840190061006201140150043005201140130043004a010c0119213b0e103460a02c3840ca82b840610070018401a00610064018401880490058010c0148049004c010c01280430046484ec3840d28278f0e103320aa1018401c00610068018401900610062014401600510054010c0148043004a010c0119213b0e1035209a4025d025a (by decide +kernel)

private def split192 := drop split189
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch166 : Closed state165 :=
  divide state165 8 (by decide +kernel)
    (step split167 branch169
    (step split180 branch182
    (step split183 branch185
    (step split186 branch188
    (step split189 branch191
    (endFork split192 (by decide +kernel)))))))

private def split193 := drop split164
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch163 : Closed start2 :=
  divide start2 309 (by decide +kernel)
    (step split164 branch166
    (endFork split193 (by decide +kernel)))

private def start3 := initial [1,1]
private def split195 := fork start3 8
private def state196 := pick split195
private def split198 := fork state196 123
private def state199 := pick split198
private def split201 := fork state199 518
private def state202 := pick split201
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch203 : Closed state202 :=
  part state202 0x870c0c382f0c0490068011401900430062012401600450054010c0148049004c010c01280070046484e872838101e032402241c7430203c0cc3c41c080f874838101e015c1c381a604e9074d0c080f0e5a18101e05120680490068011401900430062012401600450054010c0148045004c010c01280070046484e0e1c0d30274c1943c41c080f874838101e015c0821e20e0407c3a41c080f00ae0e1c0d302758387034c09d2010c01880430052010c01280070046002c00a80070026002c00680070016001c00392124387034a09e3870c0c582e100510070011401900430062014401600510054010c0148045004c010c01280070046484e874838101e03a402241cb430203c10c3c41c080f872838101e01dc1c381aa04c9074d0c080f0e3a18101e05920880510070011401900430062014401600450054010c0148045004c010c01280070046484e0e1c0d5026501943c41c080f872838101e01dc0621e20e0407c3941c080f00ee0e1c0d50265838703540992010c01880430052010c01280070046004c00c80070026004c00680070016001c00392124387035209a4870c0c982c140610070018401a00610064010c01880450054010c0148045004c010c01280070046484e878838101e03a403241d3430203c14c3a41c080f872838101e02dc1c381b20489072d0c080f0e3a18101e06920a80610070018401a00450064010c01880450054010c0148045004c010c01280070046484e0e1c0d9024541943a41c080f872838101e02dc0621d20e0407c3941c080f016e0e1c0d90245838703640912010c01880430052010c01280070046008c00c8023002a001c00980070016001c0039212438703620925025a (by decide +kernel)

private def split204 := drop split201
private def state205 := pick split204
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch206 : Closed state205 :=
  part state205 0x35202d2932838101e1e3490203c18c5c81c080f8b5038101e013c1c381a504f0874d14080f0e5a28101e05140c62e40e0407c5a81c080f009e0e1c0d282798387034a09e1011401900450054011401300070046003400b00070026003400700070016001c00392128387034c09d30352a34838101e05241e3510203c18c5c81c080f8b3038101e01bc1c381a904d0874d14080f0e3a28101e05940c62e40e0407c5981c080f00de0e1c0d482698387035209a1011401900450054011401300070046005400d00070026005400700070016001c0039212838703540994c38838101e05a405241e3610203c18c5a81c080f8b3038101e02bc1c381b10490872d14080f0e3a28101e06940c62d40e0407c5981c080f015e0e1c0d88249838703620921011401900450054011401300070046009400d0025002c001c00980070016001c00392128387036409150269 (by decide +kernel)

private def split207 := drop split204
private def state208 := pick split207
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch209 : Closed state208 :=
  part state208 0x3c6460407878c4c080f0e1c0cc82a843c64a0407878c54080f0e1c0cd02a498f09204078300f1b08101e1e3510203c02d8072c3c6460407878c2c080f0e1c0ca82b843c64a0407878c34080f0e1c0cb02b494e8a204078300f1b08101e1e3490203c03d806303c6260407878c2c080f0e1c0c682d843c62a0407878c34080f0e1c0c702d48cd8c204078300f1a88101e1e3490203c05d8043400700810a70 (by decide +kernel)

private def split210 := drop split207
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch200 : Closed state199 :=
  divide state199 518 (by decide +kernel)
    (step split201 branch203
    (step split204 branch206
    (step split207 branch209
    (endFork split210 (by decide +kernel)))))

private def split211 := drop split198
private def state212 := pick split211
private def split214 := fork state212 125
private def state215 := pick split214
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch216 : Closed state215 :=
  part state215 0x3964a0407872c8c080fc3840c982c14396860407872c2c080f0e1c0d2827843968a0407872c34080f0e1c0d302748396a20407874cc4080f0e58c8101e0800a343964a0407872c8c080f52a40c982c14007008108f00e1c0cc82a840250064005401500070046005400d0025002c001c0098015001c001c0058007000e484a2b5038101e05a48d9070203c04483964604078210f18a8101e1c7150203c072438703320aa42a7038101e02b454a8193058293a41c080f035226c838101e03241d3130203c14878c4c080f0e3898101e03940a438703320aa5009401900150054001c01180250034009400b00070026005400700070016001c0039212838703340a94266838101e02d20883c6260407871c4c080f01ca0e1c0cd02a5015078c4c080f0e3898101e03940b00250064005401500070046005400d0025002c001c0098015001c001c0058007000e484a0e1c0cd02a5438703340a92008c01880130052001c01180130032008c00a80070026004c00680070016001c0039212499303260b050384 (by decide +kernel)

private def split217 := drop split214
private def state218 := pick split217
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch219 : Closed state218 :=
  part state218 0x38e4a0407871c8c080fc3840c982c1438e860407871c4c080f0e1c0d48268438e8a0407871c54080f0e1c0d50264838e920407874ca4080f0e38c8101e0600b3438e4a0407871c8c080f62c40c982c14007008108b00e1c0ca82b840250064003401300070046009400d000d002c001c009800d001c001c0058007000e484a029246a838101e02241c7230203c0c878c34080f0e5868101e03121c3819505718d981c080f1a7038101e02b43468193058281a900e90b541c080f0e9858101e0a43c6160407872c2c080f018a0521c381950572804a00c80068026000e008c012801a004a00580038013001a0038003800b000e001c90941c3819605698b941c080f166838101e02d20683c6160407872c2c080f018a0e1c0cb02b4c15078c2c080f0e5858101e03140ac0250064003401300070046009400d000d002c001c009800d001c001c0058007000e484a0e1c0cb02b54387032c0ad2008c018800b004a001c01180230032002c00a80070026002c00680070016001c0039212458b03260b0503c3 (by decide +kernel)

private def split220 := drop split217
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch213 : Closed state212 :=
  divide state212 125 (by decide +kernel)
    (step split214 branch216
    (step split217 branch219
    (endFork split220 (by decide +kernel))))

private def split221 := drop split211
private def state222 := pick split221
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch223 : Closed state222 :=
  part state222 0x38e860407871c8c080f0e1c0d88248438e8a0407871c94080f0e1c0d90244838e920407871ca4080f0e58c8101e0600d3038e2a0407871c4c080fa3440c582e1038e2a0407871c4c080f62c40c582e10007008108b00e1c0c682d840150054003401300070046005400d000d002c001c009800d001c001c0058007000e484a02920192266838101e1c7130203c0c878c34080f0e9868101e02121c3818d05b18d981c080f1ab038101e01b4346818b05c2016900e90b341c080f0e5858101e0843c6160407874c2c080f010a0421c3818d05b2002a00a80068026000e008c00a801a001a00580038013002a0038003800b000e001c90941c3818e05a98b941c080f16a838101e01d20683c6160407874c2c080f010a0e1c0c702d4c11078c2c080f0e9858101e021408c0150054003401300070046005400d000d002c001c009800d001c001c0058007000e484a0e1c0c702d50387031c0b52004c014800b004a001c01180130032002c00a80070026002c00680070016001c0039212458b03160b8403c3007c (by decide +kernel)

private def split224 := drop split221
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch197 : Closed state196 :=
  divide state196 123 (by decide +kernel)
    (step split198 branch200
    (step split211 branch213
    (step split221 branch223
    (endFork split224 (by decide +kernel)))))

private def split225 := drop split195
private def state226 := pick split225
private def split228 := fork state226 154
private def state229 := pick split228
private def split231 := fork state229 486
private def state232 := pick split231
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch233 : Closed state232 :=
  part state232 0x10e1818705e1009200d00228032008600c4024802c008a00a80218029008a009800580250086008c909d0e30b0203c05cc03cc58e860407811878858101f0e90b0203c02b858b034c09d316aa18101e2cd430203c09a458b03460a0216aa18101f0e1818d05b200a200e00248034008600c4028802c00a200a802180290092009800580250086008c909d172430203d2e4860407956944080f1ab058101e0421e2160407c38c2c080f010e162c0d6025cc58e8604078164823014401c00490068010c018804900580144015004300520124013000b004a010c0119213858b035809740210f10b0203e1c61604078087010878858101f0e30b0203c043858b03580976162c0d6025cc0430062010c014800b004a010c01180130032002c00a800b001a004c005800b000e4849162c0d48269059a860407c386065415ca030803800c200d00308032008600c4024802c008600a40248026001600940218023242745a90c080f4ad308101e56a430203c69c160407810874858101f0e30b0203c063858b036808f3163a18101e06920400610070012401a00610064010c01880490058010c0148049004c002c01280430046484e162c0da023d40843a42c080f871858101e031c0421d2160407c38c2c080f018e162c0da023d858b036808f3010c01880430052002c01280430046008c00c800b002a008c009800b001a002c0039212458b03620925025b (by decide +kernel)

private def split234 := drop split231
private def state235 := pick split234
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch236 : Closed state235 :=
  part state235 0x458c2c080f163a48101e04458b03460a01012401a004900580124013000b004a003400b000b002a0034007000b001a002c0039212c58b034c09d293a058101f172490203d2e4920407956944080f1ab058101e0424cc160407806f0b1606a413422d5490203c58e9204078165c9d02c080f0212660b0203c037858b035209a6162c0d482684049006801240160049004c002c01280190038002c00a8019001c002c006800b000e484b162c0d6025d24d8160407c5a924080f4ad308101e56a490203c69c160407810933058101e02bc2c581b104908b3524080f163a48101e069726c0b0203c0849982c080f015e162c0d88249858b03620921012401a004900580124013000b004a00a400e0029002c002c00a800b001a002c0039212c58b036808f50289 (by decide +kernel)

private def split237 := drop split234
private def state238 := pick split237
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch239 : Closed state238 :=
  part state238 0x2e5450203c5ca1a0407810172918101e2c5819305808b94a4080f172868101e2c581960569a5c944080f0602e5610203c5ca8a0407808b00b60b944c080f162c0c582e045ca3204078b9434080f162c0c702d4cad4c20407830172a88101e2e5450203c065803b400b00810a90 (by decide +kernel)

private def split240 := drop split237
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch230 : Closed state229 :=
  divide state229 486 (by decide +kernel)
    (step split231 branch233
    (step split234 branch236
    (step split237 branch239
    (endFork split240 (by decide +kernel)))))

private def split241 := drop split228
private def state242 := pick split241
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch243 : Closed state242 :=
  part state242 0x163948101e2c7230203f0e1032a0ae5163a18101e2c7130203c58b035209a116aa18101e2d5130203c58b035209a116a928101e0a858e9204078b1c64080f162c0d6025cc0b3458e5204078b1c8c080f62c40ca82b9400b008108b0162c0c982c0402900680034013000b004a00a400e000d002c002c00a800d001c002c006800b000e484b0273469858101e01e62c7230203c088b9434080f166868101e02d22c5819305810d982c080f1a7058101e02b63468195057281e10b34a4080f166918101f870819505728b350c080f162c0d18280459a9204078b3434080f162c0d30274c59aa204078b54c4080f1668a8101e08009b459a5204078b348c080f4a940ca82b9400b00810910162c0cc82a8402900680064016000b004a006400e0029002c002c00a8019001c002c006800b000e484b336058101e2e5190203e2c6160407a5c88c080f2b50c8101e3660b0203c080b1c64080f01c9162c0cc82a90c9c16040780ad9932065415ca4e90b0203e2cc160407a5c8a4080f2b5098101e3660b0203c080b944c080f163898101e039604058b03320aa500a401a00190058002c0128029003800a400b000b002a0064007000b001a002c0039212c58b03380a74265858101e03120405ca2604078b1c4c080f01cb162c0ce029d0080b944c080f163898101e039604002900680064016000b004a006400e0029002c002c00a8019001c002c006800b000e484b162c0ce029d458b03380a73008c01880130052002c01280130032002c00a80230026002c00680130016002c00392124993032a0ae50364009d (by decide +kernel)

private def split244 := drop split241
private def state245 := pick split244
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch246 : Closed state245 :=
  part state245 0x2c7430203c58e4604078b1606c412422cd430203c59a4604078b1606c412422cd150203c110b1d24080f163948101e2c581b4047981a60b1c64080f163898101f468818d05b20b1c64080f163898101ec58818d05b20016010211602c5818b05c0803200b000680260016009400c801c001a00580058015001a0038005800d0016001c909604e602e64cb0b0203c58e260407811172868101e2d50d0203c03a458b03160b821b3058101e3560b0203c036c68d031a0b6403c2009c (by decide +kernel)

private def split247 := drop split244
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch227 : Closed state226 :=
  divide state226 154 (by decide +kernel)
    (step split228 branch230
    (step split241 branch243
    (step split244 branch246
    (endFork split247 (by decide +kernel)))))

private def split248 := drop split225
private def state249 := pick split248
private def split251 := fork state249 218
private def state252 := pick split251
private def split254 := fork state252 422
private def state255 := pick split254
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch256 : Closed state255 :=
  part state255 0x26ca18101f0e1818b05c100a200e00228032008600c4028802c008a00a80098029008a009802180250086008c909d274430203d4e886040799704c080f1ab228101e0621e2260407c3944c080f00ee264c0d50265099a86040781349326068c14044d9430203e1c3031a0b63014401c00490068010c0188049005801440150013005201240130043004a010c0119213a2e4860407a5c90c080f2ad098101e356490203c0843c44c080f871898101e021c4c981ac04ba132d0c080f0289264c0d28278c99a860407932d0c080f870c0cc82a940610070018401a00610064010c01880510058014401500130052010c01280430046484e8b3218101e956610203ca9c2604078d990c080f0210e5130203e1c626040780e7132606e0116806920400510070018401a00610064010c01880510058014401500130052010c01280430046484e264c0dc022d40843944c080f871898101e039c0421ca260407c38c4c080f01ce264c0dc022d8993037008b4010c01880130052010c01280430046004c00c8023002a008c0098013001a004c0059212499303620925025c (by decide +kernel)

private def split257 := drop split254
private def state258 := pick split257
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch259 : Closed state258 :=
  part state258 0x458c4c080f265a88101e04499303460a01014401c00510058014401500130052005400d0013003200540070013001a004c0059213099303540992264c0d2827849b2a20407932d44080f028c264c0d2827840510070014401600510054004c01480190038004c00c8019001c004c00680130016484c264c0d6025ce8d8260407d1a84c080f8b3288101e956610203ca9c2604078d9944080f02002bc4c981b10490933544080f265a88101e069946c130203e8d4260407810015e264c0d88249899303620921014401c0051005801440150013005200c400e00310034004c00c8013001a004c00592130993037008b502c9 (by decide +kernel)

private def split260 := drop split257
private def state261 := pick split260
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch262 : Closed state261 :=
  part state261 0x9d28a040793a454080f0204e9230203c99303260b01274988101e4e9150203c99303340a944b9248101e0c09d2c2040793a514080f0116016b264c0c382f049d232040793a454080f264c0c702d506ccc20407830274a48101e4e9450203c075802b401300810ad0 (by decide +kernel)

private def split263 := drop split260
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch253 : Closed state252 :=
  divide state252 422 (by decide +kernel)
    (step split254 branch256
    (step split257 branch259
    (step split260 branch262
    (endFork split263 (by decide +kernel)))))

private def split264 := drop split251
private def state265 := pick split264
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch266 : Closed state265 :=
  part state265 0x132cc4080f265918101f87081990552932d0c080f264c0d2827849b28604079326069413c24d9250203c15132d44080f2658c8101e4c981ac04ba0146932cc4080f265918101ea54819905528026010211e04c981930580806200e000a802a002600a4018801c002a00680098019002a0038009800d0026002c90984e9150203e4ca260407a9d08c080f336098101e366150203c0c133454080f0169264c0c982c08ad426040795384c080f015c2a540cc82a940e0899a62040793348c080fc3840cc82a9499a8604079326068c14024cd490203c9b2520407933434080f0304cd510203c99a2a0407932606a8132804da4cd310203c99a460407a54a0664154a009804084881326065415c20188038003200b0009802900320070018801a0026006400c800e00260034009800b242619b04c080f2748c8101f163130203d2e446040795a84c080f1b30c8101e04099632040780c49326065415c664e130203c0570c9903320aa5036300dd (by decide +kernel)

private def split267 := drop split264
private def state268 := pick split267
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch269 : Closed state268 :=
  part state268 0x133434080f0204cb450203c9964a04078026010212204cb190203c0d8c993030e0bc1006401600150054004c01480190038005400d0013003200540070013001a004c00592130a95031a0b63038200db (by decide +kernel)

private def split270 := drop split267
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch250 : Closed state249 :=
  divide state249 218 (by decide +kernel)
    (step split251 branch253
    (step split264 branch266
    (step split267 branch269
    (endFork split270 (by decide +kernel)))))

private def split271 := drop split248
private def state272 := pick split271
private def split274 := fork state272 346
private def state275 := pick split274
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch276 : Closed state275 :=
  part state275 0x23c514080f478928101e0411a303160b81478988101e8f1250203d1a303340a952b5248101e0c11e2a20407a3c514080f019600eb468c0c382f051e2520407a3c494080f468c0cb02b546cca20407830478a48101e8f1450203c075802b002300810b508b1918101e8d3610203c08a346068c1402030803800c200d00308032004600c4012801a0046006401280160046005401180132426a34606c812248d181a504f0a36584080f469b08101e051a8d181a504f080c200e0030803400c200c801180310052007001180190052005801180150046004c909a8d181b40479a34606a413428d5610203d1a6c204078166a34606a41342030803800c200d00308032004600c4018801c0062006801180190046005401180132426a34606e0116806928d9430203d1aa860407c386064c1604030803800c200d00228032004600c4022802a008600a40228026008600940218023242749b10c080f52e118101e66c430203c69c8a0407818874918101f0e5230203c05b91a3036409150269468c0d1828091b2860407a34d0c080f870c0ca82b8c0610070012401a00610064008c01880490058010c0148049004c010c01280430046484e8b5218101e95a230203cad48604078d3924080f0210e9230203e1c646040780c7234606d011ea05128d181a504f1a3550c080f469a18101f0e18199055200a200e0030803400c200c8011803100a200b0028802a008600a402180250086008c909d166430203d2ac460407953944080f1b3218101e0421ca460407c38c8c080f01ce468c0dc022d40b251a3035209a4025d0126 (by decide +kernel)

private def split277 := drop split274
private def state278 := pick split277
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch279 : Closed state278 :=
  part state278 0x46ca88101e8d9510203d1a62a040782046c8c8101e011804084b8236494080f030246ca88101e8d9510203d1aa32040782046c8a8101e011804084c82364a4080f02e3015c468c0c582e04031007000940190023006200c400e00310034008c00c8025002c008c00a80230026484d62c40c982c091a3031a0b6100c401c00290068008c0188031003800c400d0023003200a400b0023002a008c009921358b1032a0ae3015c02a4 (by decide +kernel)

private def split280 := drop split277
private def state281 := pick split280
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch282 : Closed state281 :=
  part state281 0x235434080f0208d3450203d1a62a04078046010213208d3290203c0b8d1a3030e0bc100a401a00250064008c01880290038009400d00230032009400b0023002a008c009921352a5032a0ae30302015b (by decide +kernel)

private def split283 := drop split280
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch273 : Closed state272 :=
  divide state272 346 (by decide +kernel)
    (step split274 branch276
    (step split277 branch279
    (step split280 branch282
    (endFork split283 (by decide +kernel)))))

private def split284 := drop split271
private def state285 := pick split284
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch286 : Closed state285 :=
  part state285 0x10e50d0203c08438c94080f8718a8101e02180408548438d24080f01e3870c0c382f040490068011401900430062012401600450054010c0148045004c010c01280430046484e8b140d28278c0808096e1d2620407c3a4c4080f8718a8101e0821d23204078086010214e10e9450203c080a1d2620407c3a4c4080f8728c8101e0821d22a04078086010215210e9490203c078c09721c303160b81014401c00450064010c0188051005801440150043005201140130043004a010c0119213a8d103460a02870c0c682d840510070012401a00430062014401600510054010c0148049004c010c01280430046484ea3440d28278c097006921e28a0407c3c494080f0210e1818b05c09568a4080f0510f1310203e1e24a0407814ac3c544080f878a28101f0e181aa04cb0075c386061c1782356310203c1443c4a4080f878928101e05ab0f1490203e1e28a0407c386069813ac0158021804085a84386064c1602030803800c200d00308032008600c4022802a008600a402280260086009402180232427438d84080f4a9a18101e0461c303640912870c0ca82b840610070018401a00610064010c01880490058010c0148049004c010c01280430046484e870c0ca82b861d2c20407c38d84080f018e870c0da023ce1c303320aa1018401c00610068018401900430062014401600510054010c0148043004a010c0119213a1c303320aa1872b08101f0e3610203c073a1c3037008b403490125025a (by decide +kernel)

private def split287 := drop split284
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch194 : Closed start3 :=
  divide start3 8 (by decide +kernel)
    (step split195 branch197
    (step split225 branch227
    (step split248 branch250
    (step split271 branch273
    (step split284 branch286
    (endFork split287 (by decide +kernel)))))))

private def start4 := initial [1,1,15]
private def split289 := fork start4 188
private def state290 := pick split289
private def split292 := fork state290 32
private def state293 := pick split292
private def split295 := fork state293 218
private def state296 := pick split295
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch297 : Closed state296 :=
  part state296 0x274918101e4e90b0203c993032a0ae1274988101e4e9190203c99303380a7453a228101e0c09d2c2040793a524080f00f6018a274918101e4e9070203c99303260b01274988101e4e9150203c99303340a944b9248101e0c09d2c2040793a514080f0116016b2748a8101e4e9070203c68d03160b822748c8101e4e90b0203c68d031a0b6326cb08101e4d9290203c9b24a0407828274988101e4e9230203c0a94037801300810ad0a3c098101e4d9430203e8f02604078077132606a813284cd430203c09a40650065899303540992010c01880130052010c01280430046004c00c80070026004c00680130016001c0039212499303460a0226ca18101f478130203c043899303580974265a18101e051202e802ec4c981ac04b9808600c4009802900860094021802300260064005801500260034009800b0016001c90924c981a504f1e1e04c080fa3c098101ec78130203c993037008b4010c01880130052010c01280430046004c00c8023002a008c0098013001a004c0059212499303620925025c01a6 (by decide +kernel)

private def split298 := drop split295
private def state299 := pick split298
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch300 : Closed state299 :=
  part state299 0x30f0260407932d0c080f265858101e4c981a504f080f0936494080f0544cb510203c996320407932606b012e8051a4cb310203c996460407a9520664154a0098040847831e04c080f0169264c0c982c08ad426040795384c080f015c2a540cc82a958f0260407814a014a9326066815240118031002600a40038023002600640118015000e004c009800d0026002c00380072424870e0664154a0705878130203c99a86040793341c080f264c0d1828040e0808049b252040782b266a88101e4cd150203c99303540994026d266988101e4cd230203d2a503320aa5004c020424418f026040799b04c080f0189264c0ca82b8cc9c26040780ae19320664154ac78130203c09d009d499303380a73008c01880130052002c01280130032002c00a80230026004c00680130016002c0039212458b03320aa5036300dd (by decide +kernel)

private def split301 := drop split298
private def state302 := pick split301
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch303 : Closed state302 :=
  part state302 0x61e04c080f2658c8101e4cb0b0203e4c9031a0b632658c8101e4cb0b0203d4a9031a0b63004c020423c30e2260407b1e04c080f53a0c8101e972150203d1e226040782863c098101ea74190203c99303380a75a3c098101f274190203c9930358097601090500a0993031c0b53172898101e2d5130203c03a4a95031a0b630500a0993031c0b520f1898101e1d3130203c04240d4c0d50993031c0b52004c014800b004a001c01180130032002c00a80070026004c00680130016001c00392124387031a0b63038200db (by decide +kernel)

private def split304 := drop split301
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch294 : Closed state293 :=
  divide state293 218 (by decide +kernel)
    (step split295 branch297
    (step split298 branch300
    (step split301 branch303
    (endFork split304 (by decide +kernel)))))

private def split305 := drop split292
private def state306 := pick split305
private def split308 := fork state306 233
private def state309 := pick split308
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch310 : Closed state309 :=
  part state309 0x2b5128101e56a0d0203ca95032c0ad22b5188101e56a190203ca9503380a7453a218101e0c0ad4c2040795a924080f00f601892b5128101e56a070203ca9503260b022b5188101e54a8199055223c524080f06056a610203cad4860407809300ad95a81c080f162c0c582e04ad432040795a834080f162c0c702d4cab4c204079568a4080f2ad118101e0a0ad462040795a894080f029500ee005402042b828f02a0407c3a454080f2a5a28101e0840690a95035209a1011401900150054011401300450046005400d00070026005400700150016001c00392128a9503460a012ad228101f478150203c0438a95035809742a5a28101e051402e802ec54a81ac04b9808a00c800a802a008a00980228023002a00680068016002a003800a800b001a001c909454a81a604e9e1e054080fa3c0a8101ec78150203ca95037008b4011401900150054011401300450046005400d0025002c00940098015001c005400592128a9503640915026c0196 (by decide +kernel)

private def split311 := drop split308
private def state312 := pick split311
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch313 : Closed state312 :=
  part state312 0x30f02a040795688c080f05254b450203ca961a0407952a069813a454b510203ca96320407952a06b012e8051a54b310203ca964a0407a9520668152a00a8040847831e054080f02a42a540cc82a840250064005401500070046005400d0025002c001c0098015001c00540058007000e484a0e1c0cd02a540e070f02a0407953914080f2a7038101e54a81a3050101c081011568a4080f05654e510203ca95035209a4025d2a7188101e54e250203d1a303340a950054020424818f02a040799b054080f018a2a540cb02b4cc9a2a040780b619320668152ac78150203c09d009d4a9503380a73009401900150054003401300150034003400b0025002600540070015001600340039212868d03340a95035300ed (by decide +kernel)

private def split314 := drop split311
private def state315 := pick split314
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch316 : Closed state315 :=
  part state315 0x30f02a0407952c64080f2a5868101f264818e05a9952c64080f2a5868101ea54818e05a9802a010211e0084a95031a0b610f18a8101e1d3150203c04280d90a95031a0b610054015000d004c001c01180150034003400b00070026005400700150016001c00392128387031c0b53038100eb (by decide +kernel)

private def split317 := drop split314
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch307 : Closed state306 :=
  divide state306 233 (by decide +kernel)
    (step split308 branch310
    (step split311 branch313
    (step split314 branch316
    (endFork split317 (by decide +kernel)))))

private def split318 := drop split305
private def state319 := pick split318
private def split321 := fork state319 265
private def state322 := pick split321
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch323 : Closed state322 :=
  part state322 0xcd852040799b034080f32640cb02b4ccd8620407993206681528972430203c1819b184080f336228101e022c02d266c290203ccd81604079932065415c666c310203cc9903320aa4478a28101e0c0cd8c2040799b10c080f0126015a336058101e1c3818d05b099b034080f0e1c0c702d48cb8c20407997094080f32e118101e0a0cd862040799b0a4080f0275010e006402042c028f0320407c3a464080f326a48101e0840690c99035209a1012401a0019005801240130049004a006400e000b002a00640070019001a002c0039212cc99034a09e132e248101f478190203cc9903540994326a48101e04d6032864c81aa04c9009200d000c802c0092009802480250032007000680160032003800c800d001a001c909664c81a604e961e064080fa3c0c8101ec78190203cc99037008b4012401a0019005801240130049004a006400e0029002c00a400a8019001c00640069212cc99036808f5028c0176 (by decide +kernel)

private def split324 := drop split321
private def state325 := pick split324
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch326 : Closed state325 :=
  part state325 0x30f032040799708c080f05264d490203cc9a1a04079932069813a664d510203cc9903540994026d326988101e64d290203d2a503380a750064020424418f032040781521932066415420148034003200b000580250032007001480160016005400c800e00320034005800724258b16067014ea06c3878190203c0d84cb84a040782a327248101e64e0b0203cc99034a09e3327288101e64c81a904d2012e9938c4080f327148101e8d1819c053a803201021240c78190203c0a50c9903340a9200a401a00190058003401300190038003400b0029002a00640070019001a00340039212c68d03380a750352010d (by decide +kernel)

private def split327 := drop split324
private def state328 := pick split327
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch329 : Closed state328 :=
  part state328 0xc3c0c8101e64d430203cc9a46040780320102124064d0d0203c0d48c9903160b840064016000d004c002c01280190038003400b000b002a00640070019001a002c0039212c58b031c0b520361010a (by decide +kernel)

private def split330 := drop split327
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch320 : Closed state319 :=
  divide state319 265 (by decide +kernel)
    (step split321 branch323
    (step split324 branch326
    (step split327 branch329
    (endFork split330 (by decide +kernel)))))

private def split331 := drop split318
private def state332 := pick split331
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch333 : Closed state332 :=
  part state332 0xc78490203d8b2860407b1642c080f00c4020427818b24a0407814931e08c080f02a101ca62e248101ec78450203d8b81a04078062010213a0c5c230203c0a858b8920407b1e10c080f62e058101e018804084f0317094080f029201cb63c148101e04e6c78490203d8f08a0407b162063816a8c59290203d8b24a0407b162065815aac59430203c188062010213a0c78230203c0a858f0920407b1e10c080f62c40c702d518b41a0407b162065815a42c7490203d8b103580973163a48101ec5a290203d8b1036808f3002c01280310032002c00a800b001a002c0038a124031008109e063c128101e0524c78450203d8f0860407b17034080f62c40cb02b4d8b20e0407871d14080f62e128101ec5881b20489072cc4080f0420188040850031e0a4080f027301ce01c9 (by decide +kernel)

private def split334 := drop split331
private def state335 := pick split334
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch336 : Closed state335 :=
  part state335 0x51e0a4080fa34918101f4690b0203c05100810ae0a34a28101e0325478430203c06840b2a8d8520407d1e094080fa36068101e0288040856851b10c080f01a1a36148101f478230203e8d816040780a2010215c146c450203c06480b2e8f092040780b9d1e0a4080fa3c128101f468818e05aa51a524080fa34a28101f46881a604eb51a48c080f0520288040856851e10c080f01a1a3c148101f478230203e8d1031c0b54a3440ce029d28d41a0407d1a2069813a546a490203c58e520407d1a206d011e60288029001600940058015001600340058007142480a2010215c1478450203c064a8f04a0407d1e08c080fa36308101f46c290203c38e4a0407871c8c080f0500288040858051e124080f017302cd02c9 (by decide +kernel)

private def split337 := drop split334
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch291 : Closed state290 :=
  divide state290 32 (by decide +kernel)
    (step split292 branch294
    (step split305 branch307
    (step split318 branch320
    (step split331 branch333
    (step split334 branch336
    (endFork split337 (by decide +kernel)))))))

private def split338 := drop split289
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch288 : Closed start4 :=
  divide start4 188 (by decide +kernel)
    (step split289 branch291
    (endFork split338 (by decide +kernel)))

private def start5 := initial [1,1,30]
private def split340 := fork start5 309
private def state341 := pick split340
private def split343 := fork state341 8
private def state344 := pick split343
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch345 : Closed state344 :=
  part state344 0x38e920407871ca4080f0e58c8101e06038e2a0407871c4c080f0384c3a068101f8740b0203c0f0c01f30f04a0407e1d094080f007dc3c118101f874230203c01f70e103260b0502d3c3840cb02b480610070018401a0061006401840188049005801140150045004c012401280070046484ec3c228101f871070203d4b8c2040780b5e1c2065815aa015d87081a604e9814a61c206681524030803800c200d0030803200c200c4028802c008a00a80288029008a00980038023242761d114080fc38838101ec5c610203c05b30e103340a9500eec3840d5026530f08a0407e1d114080fc38838101e03a603281d3610203c14c5a984080f8b3308101e0c4056b0e103260b05007e026902e3c3840ca82b840610070018401a00610064018401880490058010c0148049004c010c01280070046484ec3c218101f872070203d4b8c2040780ade1c2065415ca013d87081a504f1815261c206641542030803800c200d0030803200c200c4028802c00a200a80218029008600940038023242761d10c080fc39038101ec5c610203c05730e103320aa500dec3840d4826930f0860407e1d10c080f874b08101f0e5610203c1480b4c9b184080f52e308101e66c610203c69c0e0407804d018c3840c982c1401f8096b0e103460a06007b (by decide +kernel)

private def split346 := drop split343
private def state347 := pick split346
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch348 : Closed state347 :=
  part state347 0x58e8a04078b1c94080f1668a8101e04058e3204078b1c4c080f0364c39068101e07840139878290203f0e4520407804ee1e08c080fc39118101e013b87081950572a56984080fc3840cb02b480610070018401a0061006401840188049005801140150049004c002c01280450046484ec3c248101f8710b0203c06292b4c20407e1c2065815aa015d87081a604e9013a61c2067014e6030803800c200d0030803200c200c4024802c00a200a80288029009200980058025242761c924080fc38858101ec5a610203c06330e103380a75010ec3840d6025d30f0920407e1c924080f8b5308101e95a610203cad4c204078054810936308101f266610203c0800ade1c2065415ca013c051206058708193058080c200e0030803400c200c80308031008a00a80218029008a009800580250086008c909d87081a30501015261c206641542030803800c200d0030803200c200c4028802c00a200a80218029001600940218023242761d02c080fc39218101ec5a610203c05730e103320aa500dec3840d4826930f0860407e1c90c080f874b08101f0e3610203c0800c4c5a984080f4ad308101e56a610203c69c160407810c3840ca82b940278096f0e1034a09e6009a (by decide +kernel)

private def split349 := drop split346
private def state350 := pick split349
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch351 : Closed state350 :=
  part state350 0x132d14080f265928101e4cd0d0203c08132c64080f0363c390a8101e070401b7874310203f0e4620407806ee1d08c080fc39118101e01bb87081990552a55984080fc3840cd02a480610070018401a00610064018401880510058014401500130052011401300450046484ec3a288101f871130203c07292acc20407e1c20668152a01dd87081aa04c9295984080fc3840ce029cc0610070018401a0061006401840188051005801440150013005201240130049004a484ec39288101f871130203c072d4acc20407e1c2067014ea021d87081ac04b9e1d144080fc39288101f166610203d2acc2040780748d9984080f02146c610203e8d4c20407810015cc3840cc82a9403780b240c0b0e103260b01018401c0061006801840190061006201140150013005201140130043004a010c0119213b0e103460a0202e3c3840ca82b840610070018401a00610064018401880490058004c0148049004c010c01280430046484ec3840d28278f0e8860407e1c90c080f872b08101f0e3610203c0800e4c59984080f4ab308101e54e130203c6ccc20407810c3840cc82a94037809730e1035209a600da (by decide +kernel)

private def split352 := drop split349
private def state353 := pick split352
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch354 : Closed state353 :=
  part state353 0x610070018401a00610064018401880290038009400d0023003200a400b0023002a008c009941370e103260b02015bc3840ca82b8d8b8c20407b16984080f025cc3840d4826930e1035209a1018401c0061006801840190061006200c400e00310034008c00c8023002a008c009921370e103320aa40269c3840d18280b0e103460a01018401c00610068018401900610062009400d00230032009400b0023002a008c009921370e103260b020289c3840d28278f0e1034a09e1018401c0061006801840190061006200a400e0023003200a400b0023002a008c009921370e1032a0ae302c9c3840d4826930e1035209a1018401c0061006801840190061006200c400e00310034008c00c8023002a008c009921370e103320aa4015e015a (by decide +kernel)

private def split355 := drop split352
private def state356 := pick split355
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch357 : Closed state356 :=
  part state356 0x18401c00610068018401900610062012401600450054010c0148049004c010c01280430046504ec3840d182808096f0e1034a09e3c3840cc82a840610070018401a00610064018401880510058014401500430052010c01280430046484ec3840d4826930e103260b01018401c0061006801840190061006201140150043005201140130043004a010c0119213b0e103460a02c3840ca82b840610070018401a00610064018401880490058010c0148049004c010c01280430046484ec3840d28278f0e103320aa1018401c00610068018401900610062014401600510054010c0148043004a010c0119213b0e1035209a4025d025a (by decide +kernel)

private def split358 := drop split355
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch342 : Closed state341 :=
  divide state341 8 (by decide +kernel)
    (step split343 branch345
    (step split346 branch348
    (step split349 branch351
    (step split352 branch354
    (step split355 branch357
    (endFork split358 (by decide +kernel)))))))

private def split359 := drop split340
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch339 : Closed start5 :=
  divide start5 309 (by decide +kernel)
    (step split340 branch342
    (endFork split359 (by decide +kernel)))

private def start6 := initial [1,1,31]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch360 : Closed start6 :=
  part start6 0x13d (by decide +kernel)

private def start7 := initial [1,1,62]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch361 : Closed start7 :=
  part start7 0x236 (by decide +kernel)

private def start8 := initial [1,1,63]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch362 : Closed start8 :=
  part start8 0x23e (by decide +kernel)

private def start9 := initial [1,1,126]
private def split364 := fork start9 8
private def state365 := pick split364
private def split367 := fork state365 123
private def state368 := pick split367
private def split370 := fork state368 518
private def state371 := pick split370
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch372 : Closed state371 :=
  part state371 0x3c393a218101f26c430203c01f81043c41c080f874838101e015c1c381a604e9074d0c080f0e5a18101e0513478430203d8f086040799702c080f2ad038101e01ba01b4080cb816040782802a500db0e1c0c682d914b816040782002a4015b0e1c0ca82b940278387034a09e3a3c218101e070946c430203c01f80c43c41c080f872838101e01dc1c381aa04c9074d0c080f0e3a18101e0593274430203d4e886040799704c080f1ab038101e013a013c0134060cb826040782802e5007e009c0e1c0c682d8d8b826040781802e3015c0e1c0cc82a940378387035209a4c3c218101f874430203c0c1401f80c43a41c080f872838101e02dc1c381b20489072d0c080f0e3a18101e069326c430203d4b846040799b10c080f1a7038101e0138013c01340614b84604078200364007e009d0e1c0ca82b8d8b84604078180363007e00dd0e1c0cc82a90057838703620925025a (by decide +kernel)

private def split373 := drop split370
private def state374 := pick split373
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch375 : Closed state374 :=
  part state374 0x1045c81c080f8b5038101e013c1c381a504f0874d14080f0e5a28101e0515478450203d8f08a0407997034080f00ed00e926c838101e080cb81a0407828029500eb0e1c0c702d514b81a04078200294016b0e1c0cb02b5402b8387034c09d3031172070203e2cc0e0407806f070e06a413421d3450203c38e8a0407816549d114080f53a228101e65c150203c02b402b802a45aa0e040781832e0a8101e0a00b5401f802b0387031c0b5362e0a8101e0600b4c05b038703340a9500ee0e1c0d5026500c45a81c080f8b3038101e02bc1c381b10490872d14080f0e3a28101e069526c450203d4b84a040799b114080f00ac00ae00a9166838101e0614b84a04078200354007e00ad0e1c0cb02b4d8b84a04078180353007e00ed0e1c0cd02a5005b8387036409150269 (by decide +kernel)

private def split376 := drop split373
private def state377 := pick split376
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch378 : Closed state377 :=
  part state377 0x3c6460407878c4c080f0e1c0cc82a843c64a0407878c54080f0e1c0cd02a498f09204078300f1b08101e1e3510203c02d8072c3c6460407878c2c080f0e1c0ca82b843c64a0407878c34080f0e1c0cb02b494e8a204078300f1b08101e1e3490203c03d806303c6260407878c2c080f0e1c0c682d843c62a0407878c34080f0e1c0c702d48cd8c204078300f1a88101e1e3490203c05d8043400700810a70 (by decide +kernel)

private def split379 := drop split376
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch369 : Closed state368 :=
  divide state368 518 (by decide +kernel)
    (step split370 branch372
    (step split373 branch375
    (step split376 branch378
    (endFork split379 (by decide +kernel)))))

private def split380 := drop split367
private def state381 := pick split380
private def split383 := fork state381 125
private def state384 := pick split383
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch385 : Closed state384 :=
  part state384 0xe5928101e1cb230203f0e103260b050e5a18101e1cb0b0203c387034a09e10e5a28101e1cb0d0203c387034c09d20e5a88101e1d3310203c396320407820028d0e5928101e1cb230203d4a903260b05001c020423c14e84a0407830019600e90e1c0cb02b4e4ca0e0407a9d094080f3360a8101e0158015a03ac01522e5070203c0c61d094080f01d303004da1c381b2048b00b495a81c080f0301e3150203c38e2a040780e4870e0664154854e070203c0568a9503260b05274838101e0603c6260407871c4c080f01ca4b9038101e054a956070203c036838703340a94266838101e02d2a74230203c1800d3006d070e065415c7266070203d4e846040799b04c080f1b3038101e0138013a03cc01340630e846040780f1818025d0e1c0d882498056899303260b050384 (by decide +kernel)

private def split386 := drop split383
private def state387 := pick split386
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch388 : Closed state387 :=
  part state387 0xe3928101e1c7230203f0e103260b050e3a18101e1c7130203c387035209a10e3a28101e1c7150203c387035409920e3a48101e1d3290203c38e32040781802cd0e3928101e1c7230203d8b103260b05001c020422c28d20e0407b1e094080f336068101e01dc01d64e9070203c1031e094080f060032c01da1c3819a054a61e094080f040032804da1c381b2048b00b48200f1868101e1cb0d0203c0624387032a0ae31b3038101e34e070203c056868d03260b050401e30b0203c39616040780c525c81c080f02e54ad038101e01341c3819605698b941c080f166838101e02d346a070203d8f046040799b02c080f2b5038101e01bc01b60818f046040783001a600dd0e1c0cc82a930f046040782001a4025d0e1c0d882498056858b03260b0503c3 (by decide +kernel)

private def split389 := drop split386
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch382 : Closed state381 :=
  divide state381 125 (by decide +kernel)
    (step split383 branch385
    (step split386 branch388
    (endFork split389 (by decide +kernel))))

private def split390 := drop split380
private def state391 := pick split390
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch392 : Closed state391 :=
  part state391 0xe3a18101e1c7230203c387036209210e3a28101e1c7250203c387036409120e3a48101e1c7290203c396320407818034c0e38a8101e1c7130203e8d103160b840e38a8101e1c7130203d8b103160b84001c020422c30e20e0407b1e054080f53a068101e02dc02d68f1070203c1431e054080f060022c02d81c3819a054ad1e054080f050022a04d81c381aa04cb00748280f1868101e1d30d0203c0424387031a0b631b3038101e356070203c036868d03160b840501e30b0203c3a6160407808501b215a81c080f2ad038101e01341c3818e05a98b941c080f16a838101e01d3872070203d8f0260407a9d02c080f4b9038101e02bc02b60a18f02604078300126015c0e1c0cc82a968f02604078280125025c0e1c0d482698036858b03160b8403c3007c (by decide +kernel)

private def split393 := drop split390
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch366 : Closed state365 :=
  divide state365 123 (by decide +kernel)
    (step split367 branch369
    (step split380 branch382
    (step split390 branch392
    (endFork split393 (by decide +kernel)))))

private def split394 := drop split364
private def state395 := pick split394
private def split397 := fork state395 154
private def state398 := pick split397
private def split400 := fork state398 486
private def state401 := pick split400
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch402 : Closed state401 :=
  part state401 0x1e145c90c080f8b5218101e013c0821e2160407c3a42c080f00ae162c0d30274c5aa8604078b350c080f0269162c0d1828085aa860407d1e10c080f0364a35218101e013c0421e2160407c38c2c080f010e162c0d6025cc58e860407816495684c080f162c0c582e0a2e4860407a5c90c080f2ad098101e3560b0203c0831684c080f030202002b82c581990552806f0b1606a413482cd430203f0f0860407e1c90c080f02e5009e0210e90b0203e1c616040780c70b1606d011e62c7430203c0d252b44604078b16064c160516a430203d2b446040795a90c080f1a7058101e0418b446040781c1010009e00dd162c0cc82a90057858b03620925025b (by decide +kernel)

private def split403 := drop split400
private def state404 := pick split403
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch405 : Closed state404 :=
  part state404 0xb16068c14022d5490203c59a9204078135d1e124080f63c248101e021a021255a0d0203c9b216040782005004ea021455a0d0203c58b031c0b5404004e8031495a0d0203c58b032c0ad500ae162c0d30274a4e8160407810933058101e01bc2c581a904d08b5524080f163a48101e0597172490203d2e4920407956864080f00ad00ae00a902055a190203c14016a804f00560b16063816a4c5a190203c08016900c60b16067014ea021c2c581ac04ba49b02c080f0212660b0203c057858b03620921166a48101e2c7490203c0d2e2d4920407a568a4080f2b5248101e0158015c01520412b45204078200354009e00ad162c0cb02b498b45204078100352009e010d162c0ce029d0063858b036808f50289 (by decide +kernel)

private def split406 := drop split403
private def state407 := pick split406
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch408 : Closed state407 :=
  part state407 0x2e5450203c5ca1a0407810172918101e2c5819305808b94a4080f172868101e2c581960569a5c944080f0602e5610203c5ca8a0407808b00b60b944c080f162c0c582e045ca3204078b9434080f162c0c702d4cad4c20407830172a88101e2e5450203c065803b400b00810a90 (by decide +kernel)

private def split409 := drop split406
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch399 : Closed state398 :=
  divide state398 486 (by decide +kernel)
    (step split400 branch402
    (step split403 branch405
    (step split406 branch408
    (endFork split409 (by decide +kernel)))))

private def split410 := drop split397
private def state411 := pick split410
private def split413 := fork state411 157
private def state414 := pick split413
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch415 : Closed state414 :=
  part state414 0xb34a4080f166918101f870819505728b350c080f162c0d18280459a9204078b3434080f162c0d30274c59aa204078b54c4080f1668a8101e08009b459a5204078b348c080f4a940ca82b9400b008109104b9148101e0c005d8042458b032c0ad28b1858101e972290203cad43204078056005680eb0054810c39148101e03a40400a3458b036808f60189336058101e2e5190203c080b1c64080f01c9162c0cc82a90c9c16040780ad9932065415ca4e90b0203c080b944c080f163898101e0396a740b0203c0a954ac160407806d8b16067014e84cb0b0203c06252e44604078b16064c16051660b0203d2e446040795a84c080f1b3058101e0430e44604078101010025d162c0d882498056c993032a0ae50364 (by decide +kernel)

private def split416 := drop split413
private def state417 := pick split416
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch418 : Closed state417 :=
  part state417 0x163948101e2c7230203f0e1032a0ae5163a18101e2c7130203c58b035209a1163a28101e2d5250203c58e2a0407810163a48101e2c7190203c58b0358097302cd163948101e2c7230203d8b1032a0ae5002c020422c28d2160407b1e0a4080f010e010a2b5068101e4e90b0203c1031e0a4080f06002ec021a2c5819c053a61e0a4080f04002e8051a2c581b4047b00c4820172868101e2cd0d0203c05a458b03260b021b3058101e34e0b0203c056c68d032a0ae503c2 (by decide +kernel)

private def split419 := drop split416
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch412 : Closed state411 :=
  divide state411 157 (by decide +kernel)
    (step split413 branch415
    (step split416 branch418
    (endFork split419 (by decide +kernel))))

private def split420 := drop split410
private def state421 := pick split420
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch422 : Closed state421 :=
  part state421 0x163a18101e2c7230203c58b03620921163a28101e2c7250203c59a2a0407810163a48101e2c7290203c58b036808f3034c1638c8101e2c7130203e8d1031a0b641638c8101e2c7130203d8b1031a0b64002c020422c30e2160407b1e064080f018e018a4b9068101e8f10b0203c1431e064080f06001ec03182c5819c053ad1e064080f05001ea05182c581ac04bb0084828172868101e2d50d0203c03a458b03160b821b3058101e3560b0203c036c68d031a0b6403c2009c (by decide +kernel)

private def split423 := drop split420
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch396 : Closed state395 :=
  divide state395 154 (by decide +kernel)
    (step split397 branch399
    (step split410 branch412
    (step split420 branch422
    (endFork split423 (by decide +kernel)))))

private def split424 := drop split394
private def state425 := pick split424
private def split427 := fork state425 218
private def state428 := pick split427
private def split430 := fork state428 422
private def state431 := pick split430
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch432 : Closed state431 :=
  part state431 0x26ca18101e0705172430203e2cc860407806f018878898101f0e5130203c03b899303540994266a18101e04d24c981a3050113650c080f93a218101e06c7266430203c03780843c44c080f871898101e021c4c981ac04ba132d0c080f0289264c0d28278c99a860407932d0c080fc3a218101f872430203c0a9403780843944c080f871898101e039c4c981b8045a01a4a5588c080f264c0c982c094ac4604079326065415c7166430203d2ac46040795384c080f1b3218101e040057899303620925025c (by decide +kernel)

private def split433 := drop split430
private def state434 := pick split433
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch435 : Closed state434 :=
  part state434 0x1326068c14024d9510203c99aa20407813649d144080f53a288101e021a0212356150203c0c0280275010a1ab0a8101e4c9818e05a9818027301ca4ab0a8101e4c9819a054a8077132606a813244c981a504f0936544080f265a88101e0519172510203d2e4a204078076807700748d5864080f0200a00a54037803ac6ac3204079326063816a40400a48072d4ac3204079326067014ea021c4c981ac04b9d1b04c080fa35098101e040057899303620921266a88101e4cb510203c0d322cca20407a558c4080f035300ee00e91b3288101e0412ac620407818035300de00ed264c0cd02a494ac620407810035200de010d264c0ce029cc0738993037008b502c9 (by decide +kernel)

private def split436 := drop split433
private def state437 := pick split436
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch438 : Closed state437 :=
  part state437 0x9d28a040793a454080f0204e9230203c99303260b01274988101e4e9150203c99303340a944b9248101e0c09d2c2040793a514080f0116016b264c0c382f049d232040793a454080f264c0c702d506ccc20407830274a48101e4e9450203c075802b401300810ad0 (by decide +kernel)

private def split439 := drop split436
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch429 : Closed state428 :=
  divide state428 422 (by decide +kernel)
    (step split430 branch432
    (step split433 branch435
    (step split436 branch438
    (endFork split439 (by decide +kernel)))))

private def split440 := drop split427
private def state441 := pick split440
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch442 : Closed state441 :=
  part state441 0x265988101e4cb230203f0e103320aa5265a18101e4c981a504f0932d14080f26c928101e4cb0d0203c08132d44080f2658c8101e4c981ac04ba0146932cc4080f265918101ea54819905528026010211e1265130203d4e8620407808700850d9854080f030a74310203c1800bb00869326067014e7874310203c0c00b98166932606e0116c03924e9150203c0c133454080f0169264c0c982c08ad426040795384c080f015c2a540cc82a940e0899a62040793348c080fc3840cc82a9499a8604079326068c14024cd490203c9b2520407933434080f0304cd510203c99a2a0407932606a8132804da4cd310203c99a460407a54a0664154a0098040848825c8c4080f06002ec02124c9819a0549458c4c080f4b9188101e01d601da032c01d2366190203c0861c8c4080f0192020059a4c981b8045b00e499b04c080f2748c8101e04099632040780c49326065415c664e130203c0570c9903320aa5036300dd (by decide +kernel)

private def split443 := drop split440
private def state444 := pick split443
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch445 : Closed state444 :=
  part state444 0x99a1a0407810265a28101e4cb250203c013008109102658c8101e06c7871130203c073807294e8320407a5c854080f478898101e0a018005b00e5a9d064080f264c0ce029d414005a8165c9d064080f264c0d6025d80424a95031a0b63038200db (by decide +kernel)

private def split446 := drop split443
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch426 : Closed state425 :=
  divide state425 218 (by decide +kernel)
    (step split427 branch429
    (step split440 branch442
    (step split443 branch445
    (endFork split446 (by decide +kernel)))))

private def split447 := drop split424
private def state448 := pick split447
private def split450 := fork state448 346
private def state451 := pick split450
private def split453 := fork state451 294
private def state454 := pick split453
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch455 : Closed state454 :=
  part state454 0x23650c080f46aa18101e060516a430203e2cc86040780af018874918101f0e5230203c05b91a3036409150269468c0d1828091b2860407a34d0c080f936218101e05c7266430203c05780843a48c080f871918101e031c8d181b4047a8144a346069413c68d5430203d1a6860407d1b10c080fa35218101e054802bc0421ca460407c38c8c080f01ce468c0dc022d40b251a3035209a4025d (by decide +kernel)

private def split456 := drop split453
private def state457 := pick split456
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch458 : Closed state457 :=
  part state457 0x11a303460a0146cb08101e8d5610203c09b64d8c20407813a00c499b184080f1a7128101e06010013a00c50d3894080f468c0cb02b4c0c013980e5153894080f468c0cd02a5005b91a303640912468c0d2827851b2c20407a34d84080f028d8b5308101e052802dc02d256a610203c69c520407810040052802bc02d634e290203d1a3032c0ad20200524039664e290203d1a303380a74018e468c0da023cd1a3035209a146ab08101e8d3610203c0b362ccc20407816980b700b49538c4080f1b3308101e0400c016980af00b61538c4080f468c0cd02a4808016900af00c61938c4080f468c0ce029cc07391a3037008b40349 (by decide +kernel)

private def split459 := drop split456
private def state460 := pick split459
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch461 : Closed state460 :=
  part state460 0x23c514080f478928101e0411a303160b81478988101e8f1250203d1a303340a952b5248101e0c11e2a20407a3c514080f019600eb468c0c382f051e2520407a3c494080f468c0cb02b546cca20407830478a48101e8f1450203c075802b002300810b50 (by decide +kernel)

private def split462 := drop split459
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch452 : Closed state451 :=
  divide state451 294 (by decide +kernel)
    (step split453 branch455
    (step split456 branch458
    (step split459 branch461
    (endFork split462 (by decide +kernel)))))

private def split463 := drop split450
private def state464 := pick split463
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch465 : Closed state464 :=
  part state464 0x46ca88101e8d9510203d1a62a040782046c8c8101e011804084b8236494080f030246ca88101e8d9510203d1aa32040782046c8a8101e011804084c82364a4080f02e3015c06001ec0314366250203d1a3032c0ad3932918101e031801ec031466c310203c6cc4a040781800f30300695166250203d1a303640916016962c40c982c0818005b00e48d98a4080f468c0cb02b4a2c646040780b580b6008b00b495a8c4080f1b3148101e04004480801a5c998a4080f468c0da023d806258b1032a0ae3015c02a4 (by decide +kernel)

private def split466 := drop split463
private def state467 := pick split466
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch468 : Closed state467 :=
  part state467 0x235434080f0208d3450203d1a62a04078046010213208d3290203c0b8e8d246040780e700e519b0a4080f2b5128101e08018005b00e599b0a4080f468c0ce029d010005a01a5c9b0a4080f468c0da023d806252a5032a0ae30302015b (by decide +kernel)

private def split469 := drop split466
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch449 : Closed state448 :=
  divide state448 346 (by decide +kernel)
    (step split450 branch452
    (step split463 branch465
    (step split466 branch468
    (endFork split469 (by decide +kernel)))))

private def split470 := drop split447
private def state471 := pick split470
private def split473 := fork state471 602
private def state474 := pick split473
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch475 : Closed state474 :=
  part state474 0x10f1450203e1e24a0407810870c0c582e04ab4520407828878988101f0f1250203c0a561e2a20407c3c514080f870c0d50265803ae1c3030e0bc11ab188101e0a21e2520407c3c494080f02d5878a48101f0f1450203e1c3034c09d600ac010c02042d4005d00a254b8c20407997184080f1a7228101e0601000ba01450d3914080f870c0d30274c0c00b98165153914080f870c0d50265009b61c303260b01874b08101f0e5610203c05ba1c3036409120194026d02694ad308101e55a610203c69c920407810040032804ba04d634e490203e1c3034c09d20200324059664e490203e1c303580974028d870c0ca82b861d2c20407c38d84080f018e870c0da023cc074c09b409a52acc20407953944080f1ab308101e0400c00e9812e8136153944080f870c0d5026480800e9012e8146193944080f870c0d6025cc0b361c303320aa1872b08101f0e3610203c073a1c3037008b403490125 (by decide +kernel)

private def split476 := drop split473
private def state477 := pick split476
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch478 : Closed state477 :=
  part state477 0x874988101f0e9310203e1c62a04078208748c8101e0218040853843a514080f0202874988101f0e9310203e1ca3204078208748a8101e0218040854843a524080f01e3025c05001ea0514356450203e1c3034c09d3028c00f5028a52aa18101e65c510203c6ac8a040781800f30300694956450203e1c3036409150269a3440d18280814005a81648d5924080f870c0d30274809ac09b0045409a52a6860407956944080f1ab248101e04004480801a5a95924080f870c0da023d40a268d1034a09e3025c01a4 (by decide +kernel)

private def split479 := drop split476
private def state480 := pick split479
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch481 : Closed state480 :=
  part state480 0x439434080f0210e3250203e1c62a04078086010215210e3490203c078c02d40b298b2860407997124080f2ad228101e08014005a8165997124080f870c0d6025d010005a01a5a97124080f870c0da023d40a262c5034a09e30202025b (by decide +kernel)

private def split482 := drop split479
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch472 : Closed state471 :=
  divide state471 602 (by decide +kernel)
    (step split473 branch475
    (step split476 branch478
    (step split479 branch481
    (endFork split482 (by decide +kernel)))))

private def split483 := drop split470
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch363 : Closed start9 :=
  divide start9 8 (by decide +kernel)
    (step split364 branch366
    (step split394 branch396
    (step split424 branch426
    (step split447 branch449
    (step split470 branch472
    (endFork split483 (by decide +kernel)))))))

private def start10 := initial [1,1,15,15]
private def split485 := fork start10 188
private def state486 := pick split485
private def split488 := fork state486 32
private def state489 := pick split488
private def split491 := fork state489 218
private def state492 := pick split491
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch493 : Closed state492 :=
  part state492 0x4e9230203c9d21604079326065415c24e9310203c9d23204079326067014e80c09d2c2040793a524080f00f6018a274918101e4e9070203c99303260b01274988101e4e9150203c99303340a940604e9610203c9d28a0407808b00b593a454080f274838101e346818b05c113a464080f274858101e346818d05b1828274988101e4e9230203c0a94037801300810ad0a3c098101e4d9430203c065099a860407813480c9008600c4009802900860094021802300260064003801300260034009800b000e001c90924c981a3050113650c080f0174265a18101e051202e60218031002600a402180250086008c009801900160054009800d0026002c005800724249326069413c7878130203c993037008b4010c01880130052010c01280430046004c00c8023002a008c0098013001a004c0059212499303620925025c01a6 (by decide +kernel)

private def split494 := drop split491
private def state495 := pick split494
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch496 : Closed state495 :=
  part state495 0xc3c098101e03c20a805d00a34996620407932c8c080f52a40cc82a94013008108f063c098101e060456a130203ca9c26040780ae152a0664154ac78130203c0a480230062004c01480070046004c00c8023002a001c0098013001a004c0058007000e48490e1c0cc82a940e0b0f0260407810082b0194026d266988101e4cd230203d2a503320aa5004c020424418f026040799b04c080f02e3327098101e02b864c81990552b1e04c080f0273008c01880130052002c01280130032002c00a80230026004c00680130016002c0039212458b03320aa5036300dd (by decide +kernel)

private def split497 := drop split494
private def state498 := pick split497
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch499 : Closed state498 :=
  part state498 0x30f0260407932c64080f265858101f264818d05b1932c64080f265858101ea54818d05b18026010211e00a009d405d804240d4c5ca2604078b544c080f00e92a540c682d8c0d483c6260407874c4c080f01090352004c014800b004a001c01180130032002c00a80070026004c00680130016001c00392124387031a0b63038200db (by decide +kernel)

private def split500 := drop split497
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch490 : Closed state489 :=
  divide state489 218 (by decide +kernel)
    (step split491 branch493
    (step split494 branch496
    (step split497 branch499
    (endFork split500 (by decide +kernel)))))

private def split501 := drop split488
private def state502 := pick split501
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch503 : Closed state502 :=
  part state502 0x30f02a0407952c64080f2a5868101f264818e05a9952c64080f2a5868101ea54818e05a9802a010211e006c21e3150203c3a62a0407808501b0802a00a80068026000e008c00a801a001a00580038013002a003800a800b000e001c90941c3818e05a981c08075e1e054080f05203a402e8051a54b310203ca964a0407a9520668152a00a8040847831e054080f02a1009401900150054001c01180150034009400b00070026005400700150016001c0039212838703340a950381c3c0a8101e04040ac06900974a9c620407953894080f468c0cd02a540150081092063c0a8101e66c150203c0b4cc9a2a040780b619320668152ac78150203c09cc02500640054015000d004c005400d000d002c00940098015001c0054005800d000e484a1a340cd02a540d4c03b4ad44a040795a834080f2a540cb02b48ad462040795a864080f2a540ce029d01815a984080f2b5248101e01ec031256a250203cad40e0407952a064c160456a310203ca9503320aa406056a610203cad4860407809300ad95a81c080f162c0c582e04ad432040795a834080f162c0c702d4c1415a8c4080f2b5128101e052a01dc00a8040857051e054080f8748a8101e54b450203c1080d0808a00c800a802a008a00980228023002a00680038013002a003800a800b000e001c909454a81a30500956914080f01742a5a28101e051402e60228032002a00a80228026008a008c00a801a001a005800a800e002a002c00680072425152a069813a7878150203ca95037008b4011401900150054011401300450046005400d0025002c00940098015001c005400592128a9503640915026c019600e9 (by decide +kernel)

private def split504 := drop split501
private def state505 := pick split504
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch506 : Closed state505 :=
  part state505 0xc3c0c8101e64d430203cc9a46040780320102124064d0d0203c0d480e1001900580034013000b004a006400e000d002c002c00a8019001c0064006800b000e484b162c0c702d480d84042b0f032040782901d30194026d326988101e64d290203d2a503380a750064020424418f03204078150805200d000c802c0016009400c801c0052005800580150032003800c800d0016001c90962c5819c053a81b0e1e064080f05403c6034804ba64e310203cc9c520407a346067014ea00c8040849031e064080f029200a401a00190058003401300190038003400b0029002a00640070019001a00340039212c68d03380a750352010d336148101e66c0d0203cc99032c0ad3336188101e64c819a054a030336308101e66c450203c045805a4cd852040799b02c080f32640ca82b8ccd86204079932066415480c0cd8c2040799b10c080f0126015a336058101e1c3818d05b099b034080f0e1c0c702d481419b0c4080f336148101e04ea021c00c8040858051e064080f8748c8101e64d490203c1080d0809200d000c802c0092009802480250032007000580150032003800c800d0016001c909664c81a504f0997124080f0194326a48101e04d603240248034003200b002480260092009400c801c001a005800c800e00320034006800724259932069813a5878190203cc99037008b4012401a0019005801240130049004a006400e0029002c00a400a8019001c00640069212cc99036808f5028c01760109 (by decide +kernel)

private def split507 := drop split504
private def state508 := pick split507
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch509 : Closed state508 :=
  part state508 0x18f0920407b1650c080f62c858101e018804084f0316494080f029263c118101e05420394c5c490203d8f08a0407b17034080f00c4020427418b84604078150b17124080f63c218101ec5c0b0203c031008109e062e128101e05240396c78290203c09cd8f0920407b1e114080f035402d562ca18101e0c4031008109d063c118101e0542c78490203d8f086040781aa016900b9807980160094018801900160054005800d0016001c5092018804084f031e094080f029263c228101ec78430203c0b4d8b20e04078089072cc4080f0420188040850031e0a4080f027301ce01c9 (by decide +kernel)

private def split510 := drop split507
private def state511 := pick split510
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch512 : Closed state511 :=
  part state511 0xa3c148101f469230203e8d216040780a2010215c1469450203c064a8f086040780d0816551b0a4080fa3c128101f46c0d0203c05100810ad0a36218101e034346c290203e8f0460407d1b02c080f014402042b828d88a040780c90165d1e124080f0173a3c148101f478250203c0d50075a8d2460407829014402042b428f086040780d0d1e0a4080fa3c118101e06a804e803a401e60288029001600940058015001600340058007142480a2010215c1478450203c064a8f04a0407d1e08c080fa36308101f46c290203c38e4a0407871c8c080f0500288040858051e124080f017302cd02c9 (by decide +kernel)

private def split513 := drop split510
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch487 : Closed state486 :=
  divide state486 32 (by decide +kernel)
    (step split488 branch490
    (step split501 branch503
    (step split504 branch506
    (step split507 branch509
    (step split510 branch512
    (endFork split513 (by decide +kernel)))))))

private def split514 := drop split485
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch484 : Closed start10 :=
  divide start10 188 (by decide +kernel)
    (step split485 branch487
    (endFork split514 (by decide +kernel)))

private def start11 := initial [1,1,15,23]
private def split516 := fork start11 188
private def state517 := pick split516
private def split519 := fork state517 251
private def state520 := pick split519
private def split522 := fork state520 40
private def state523 := pick split522
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch524 : Closed state523 :=
  part state523 0x28f0460407c9d08c080f02e3008c020425c14e846040780b4a54a065415c6a74230203c0124387032a0ae30302015ba3c118101f274230203c0a900230081097063c118101e02d29528199055231e08c080f00490e1c0cc82a900c0a8f046040781360152004601021320a74230203d8f046040780248b160664154805c602b806c204ea02ec0214060405c6054802bc060405c6054802bc011804085a861d08c080f02690049468c0d18280a4e84604078024a346069413c7478230203c01251a3035209a4025d0126015a (by decide +kernel)

private def split525 := drop split522
private def state526 := pick split525
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch527 : Closed state526 :=
  part state526 0x51e094080f93a128101e05a6012804084b829d094080f004a0e1c0cb02b4c0c0405ae8f04a0407c9d094080f02940094020425c18f04a04078025070e066815280603478250203c09700a50025008109a053a128101ec78250203c012868d03340a9402d3016c0352027501760109030102d30294016e030102d30294016e009402042d830e84a0407829004a4a940d1828064e84a04078025254a069813a7478250203c01292a503540994026d01160169 (by decide +kernel)

private def split528 := drop split525
private def state529 := pick split528
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch530 : Closed state529 :=
  part state529 0xa4020426814aa1a0407816929d02c080f02e1018a53a288101ea74450203c09d00290081099053a058101e05c2a74510203d4e8860407813a005201021340a740d0203c0b4806314e8a20407a9d114080f062014804084c829d02c080f02e153a288101ea74430203c0130052004c00584124029008109a053a068101e05a4a74450203d4e886040782900a4020428014e8620407a9d064080f0274018e0189 (by decide +kernel)

private def split531 := drop split528
private def state532 := pick split531
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch533 : Closed state532 :=
  part state532 0xc4020427818b22a0407814931e04c080f02a101ca00c4020427418b826040781508062010213c0c5c150203c0a48072d8f03204078139c9d0c4080f63c228101e0c4031008109d063c098101e0543274310203d8f086040780160094005800708248062010213c0c78150203c0a498f08a0407b1e10c080f0520188040850031e064080f027301ce01c9 (by decide +kernel)

private def split534 := drop split531
private def state535 := pick split534
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch536 : Closed state535 :=
  part state535 0x6100810b60c38a28101e0225874430203c04840d2b0e8320407e1e054080fc3a068101e030804085a861d10c080f0121c3a0c8101f878130203f0e816040780c2010216c1874450203c04480d2f0e8320407e1e054080fc3a068101e030804085a861d10c080f0121c3a0c8101f878130203f0e816040780c2010216c1874450203c044b0e8320407e1e054080fc3a068101e030804085a861d114080fc3a068101f87081a604e961d114080fc3c0a8101f87081aa04c961e124080fc3a0c8101f87081ac04b9829034c0349 (by decide +kernel)

private def split537 := drop split534
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch521 : Closed state520 :=
  divide state520 40 (by decide +kernel)
    (step split522 branch524
    (step split525 branch527
    (step split528 branch530
    (step split531 branch533
    (step split534 branch536
    (endFork split537 (by decide +kernel)))))))

private def split538 := drop split519
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch518 : Closed state517 :=
  divide state517 251 (by decide +kernel)
    (step split519 branch521
    (endFork split538 (by decide +kernel)))

private def split539 := drop split516
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch515 : Closed start11 :=
  divide start11 188 (by decide +kernel)
    (step split516 branch518
    (endFork split539 (by decide +kernel)))

private def start12 := initial [1,1,15,30]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch540 : Closed start12 :=
  part start12 0x30f08a0407e1c206a81325878490203f0e103580973c3c218101f87081a904d0e1e114080fc3840d50264b0f0920407e1c206b012e6059a0593878250203f0e103340a92c3c148101f870819c0539e1e08c080fc3840cc82a870f04a0407e1c206681525878290203f0e103380a7301ce01c9c3c0c8101f878150203f0f0260407820013500bc (by decide +kernel)

private def start13 := initial [1,1,15,51]
private def split542 := fork start13 188
private def state543 := pick split542
private def split545 := fork state543 474
private def state546 := pick split545
private def split548 := fork state546 48
private def state549 := pick split548
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch550 : Closed state549 :=
  part state549 0x18f086040780f180f18086010214e1166430203e4cc8604078024870e069413c6040404b6c78430203c0630069004300810a708b3218101f478430203c0124387035209a4020263c218101e02d803480218040854849990c080fa3c218101e00922c581a904d200f1812e01b0813a80bb008501c0814a80cb00758d990c080f010c02042d430f0860407c5990c080f0049468c0d18280a4cc8604078024a346069413c7478430203c01251a3035209a4025d0125025a (by decide +kernel)

private def split551 := drop split548
private def state552 := pick split551
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch553 : Closed state552 :=
  part state552 0x63c228101f166290203e2cc320407808a010214e1166070203c080409ad8f08a0407c598a4080f8b30c8101e0228040853845981c080f02018b3148101e01180190046005420931660b0203c04500810ae08b3288101f166150203c065009b22cc320407810080260064009800d082480ca0136c5982c080f011402042d822ccc20407c59894080f01150269 (by decide +kernel)

private def split554 := drop split551
private def state555 := pick split554
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch556 : Closed state555 :=
  part state555 0x63c248101f266250203e4cc2a04078092010215212660b0203c07840a298f0920407c99894080f9330a8101e0248040854849982c080f01e1933128101e01180190046004c2093266070203c04900810b00933288101f266190203c05d00a324cc2a040780f080260064009800b082480ba0146c9981c080f012402042e024ccc20407c998a4080f00f50289 (by decide +kernel)

private def split557 := drop split554
private def state558 := pick split557
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch559 : Closed state558 :=
  part state558 0x14402042b828d22a040780c951e04c080f01a102ca014402042b428d826040780d080a2010215c146c150203c06480b2e8f032040780b9d1e0a4080fa3c128101e366510203c05100810ad0a3c098101e0343478290203e8f0460407801600540058007082480a2010215c1478150203c064a8f04a0407d1e08c080f0620288040858051e064080f017302cd02c9 (by decide +kernel)

private def split560 := drop split557
private def state561 := pick split560
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch562 : Closed state561 :=
  part state561 0x18402042d830e24a0407808961e08c080f0121034a018402042d430e8460407809080c2010216c1874250203c04480d2f0f05204078079e1e064080fc3c0a8101e366610203c06100810b50c3c118101e0243878190203f0f0260407801600340058007082480c2010216c1878250203c044b0f02a0407e1e04c080f062030804085c061e0a4080f00f3034c0349 (by decide +kernel)

private def split563 := drop split560
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch547 : Closed state546 :=
  divide state546 48 (by decide +kernel)
    (step split548 branch550
    (step split551 branch553
    (step split554 branch556
    (step split557 branch559
    (step split560 branch562
    (endFork split563 (by decide +kernel)))))))

private def split564 := drop split545
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch544 : Closed state543 :=
  divide state543 474 (by decide +kernel)
    (step split545 branch547
    (endFork split564 (by decide +kernel)))

private def split565 := drop split542
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch541 : Closed start13 :=
  divide start13 188 (by decide +kernel)
    (step split542 branch544
    (endFork split565 (by decide +kernel)))

private def start14 := initial [1,1,15,54]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch566 : Closed start14 :=
  part start14 0xa3c248101ec78490203c012e4c9031a0b61010a93240c702d498f0920407d1e124080f63c248101f26481b8045a009200d0024802c0092009802480250032007001480160052005400c800e003200349097264819c053a80d0809200d0024802c0092009802480250032007000580150032003800c800d0016001c9097264818d05b080c9009200d0024802c0092009802480250032007000680160032003800c800d001a001c9097264818e05a931e124080f93240dc022d0049006801240160049004c01240128019003800a400b0029002a00640070019001a484b93240ce029d404380424a96320407952c34080f93240c702d4e4e8320407c9d034080f93240c702d4c0e0403ac14152cc4080f2a5928101e052b265070203c0e064ca320407c99434080f93240c702d4c03b68f0920407812d00774992068c1403274450203c0d4e4ca8a0407807761e124080f016e93240d90245409b24c90354099600e993a0c8101f2740b0203e4c9031a0b6300db0504cb310203c9964604078152c99854080f933038101e0705266190203e4cc160407c992063416c601bb478490203c09a4037a4c903460a0293a218101e06c7266430203c037b0f092040780af499206c4124a04b926481a904d3006d02001f300bc (by decide +kernel)

private def start15 := initial [1,1,15,113]
private def split568 := fork start15 188
private def state569 := pick split568
private def split571 := fork state569 969
private def state572 := pick split571
private def split574 := fork state572 33
private def state575 := pick split574
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch576 : Closed state575 :=
  part state575 0x30f026040781b181b18026010211e002122c7130203ca95031a0b630e3898101e070401b7878130203c0a340a94013008108f063c098101e02b854a81990552871c4c080f0382c3c098101e04da054a0098040848831e04c080f015c32640cc82a9458e26040781b1806e8170813a007b00c50180814a008b00b58d1c4c080f004c02042b428f02604078134871c4c080f264c0d1828080a2458e2604079326069413c7878130203c057899303620925025c01a600da (by decide +kernel)

private def split577 := drop split574
private def state578 := pick split577
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch579 : Closed state578 :=
  part state578 0xd84078c06852a5031c0b52055878150203c015008108f01a340da023cc0d480d84078c06852a503320aa105434681b4047980e981b080f180d0a54a065415ca0aa2c503160b84c3c0a8101e00a8040847800c901a9816981490139c38606b012e60c4c99036808f30173468c0da023cc1481a9814a80cb0074871d24080f012402042e030f0920407807ad1e0a4080f00f600ee00a4020426430f05204078146a34606d011ec2c7290203c0b868f0520407807b005201021341878290203c0a352a5036808f61a3948101e05a401ec01ec1c7290203c02900810a0063c148101f878290203c0a34c99036808f60274018e00f3 (by decide +kernel)

private def split580 := drop split577
private def state581 := pick split580
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch582 : Closed state581 :=
  part state581 0xd480b480a4809ce1c3035409920628d1818d05b0817280160102122005c206a403a4032402e68d1819a0549029870c0c682d84079800b0081091001e10384020601a1019252a40d88248415c38606c812248d181b204890090952a06c812240880d4809d405d8042458e8a0407808a010216c1878450203c04568f04a040781460087004a010212e1878250203c09b51a3036409160e3928101e0603478250203c0458025008109a002e10274018a1a3928101e05a60512022c2c7250203c025008109e063c128101f878250203c09b4a95036409160294016e0112 (by decide +kernel)

private def split583 := drop split580
private def state584 := pick split583
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch585 : Closed state584 :=
  part state584 0x1808101193206a8132408c0a28023008109d0162c0d3027480b840c040818c99034a09e10470e181a604e90b16069813a403c206c203c2034202e6952818e05a902a870c0cc82a840a28023008109d001212a540d3027481131e114080f0201011402042a80078405d00a28074d8f08a040780ae008a0102154003c202e8051403a604d6060205c205aa018803800620070018801a00620064006800e14260d1c8c080f003402042a8068e9204078d1d14080f01d601d2 (by decide +kernel)

private def split586 := drop split583
private def state587 := pick split586
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch588 : Closed state587 :=
  part state587 0x1b081708150813981348322a540cb02b480d480c1408080484c990354099204716281960569152a065815a4032405c203c6024254a8193058282293240cb02b48c99032c0ad20173468c0cb02b4814d1e094080f03010094020426800b8409d006280b4e8f04a0407812e004a0102134005c204e8031405a602d6040203c2028803800a200b0028802a00a200a4006800e14260d1d0c080f00340204268068e5204078d1c94080f02d502d2 (by decide +kernel)

private def split589 := drop split586
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch573 : Closed state572 :=
  divide state572 33 (by decide +kernel)
    (step split574 branch576
    (step split577 branch579
    (step split580 branch582
    (step split583 branch585
    (step split586 branch588
    (endFork split589 (by decide +kernel)))))))

private def split590 := drop split571
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch570 : Closed state569 :=
  divide state569 969 (by decide +kernel)
    (step split571 branch573
    (endFork split590 (by decide +kernel)))

private def split591 := drop split568
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch567 : Closed start15 :=
  divide start15 188 (by decide +kernel)
    (step split568 branch570
    (endFork split591 (by decide +kernel)))

private def start16 := initial [1,1,15,114]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch592 : Closed start16 :=
  part start16 0x1478450203c68d03540992a3c248101e34681ac04b981b2013a00f0807980a200a80068026001a0058006800e001a001c5094347430203c068468e8a04078d1a06a81324347490203c68d0358097302cd02c963c128101e346819a054931e0a4080f1a340ce029cc0d900b8405cc03cc00d004c00c400d000d002c0034007000d000e284a1a3918101e0542347250203c68d03340a921a3948101e346819c053980e700e481c2003200b000680260016009400c801c001a00580058015001a003800c800d001a001c9096346818d05b0808531e064080f02941a340cd02a4802900680064016000d004c006400e000d002c00a400a800d001c0064006800d000e484b1a340ce029d68f032040780ca0d1a06a813240248034003200b000680260092009400c801c001a0058006800e00320034006800724258d1a06b012ec021206c200a802a001a00980038023002a00680068016000e004c006800e002a002c006800724250d1a062c170201d6c78150203c09d009d468d03380a73009401900150054003401300150034003400b0025002600340070015001600340039212868d03340a95a3c0a8101e02e802ec34681ac04b9808a00c800a802a001a00980228023002a00680068016001a003800a800b001a001c909434681aa04cb0074808480748d1a063416c602120a068d031a0b631a340c582e08036c6cc2a04078d981c080f1a340c582e086cc3204078d982c080f1a340c682d8c03749d22a040793a41c080f1a340c582e089d232040793a42c080f1a340c682d8c1413a4c4080f274918101e054a01bd478130203c6ac8a04078d581c080f1a340d1828086ac9204078d582c080f1a340d28278c69c260407812e00d3006d02003d200bc (by decide +kernel)

private def start17 := initial [1,1,15,31]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch593 : Closed start17 :=
  part start17 0x13d (by decide +kernel)

private def start18 := initial [1,1,15,55]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch594 : Closed start18 :=
  part start18 0x1fb (by decide +kernel)

private def start19 := initial [1,1,15,62]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch595 : Closed start19 :=
  part start19 0x236 (by decide +kernel)

private def start20 := initial [1,1,15,115]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch596 : Closed start20 :=
  part start20 0x3da (by decide +kernel)

private def start21 := initial [1,1,15,118]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch597 : Closed start21 :=
  part start21 0x3f3 (by decide +kernel)

private def start22 := initial [1,1,30,30]
private def split599 := fork start22 309
private def state600 := pick split599
private def split602 := fork state600 8
private def state603 := pick split602
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch604 : Closed state603 :=
  part state603 0x38e920407871ca4080f0e58c8101e06038e2a0407871c4c080f0384c3a068101f8740b0203c0f0c01f30f04a0407e1d094080f007dc3c118101f874230203c01f70e103260b0502d2018401c0061006801840190061006201240160045005401140130049004a001c0119213b0f08a0407e1c41c080f02d500aec3840d30274c0a480610070018401a00610064018401880510058011401500510052011401300070046484ec3a228101f871070203c0a5403bb0e103540994c3c228101f874450203c1480ad61c2064c160a00fc04d205c2030803800c200d0030803200c200c4024802c008600a40248026008600940038023242761e10c080fc39038101e05ca013d87081a504f1815080c200e0030803400c200c8030803100a200b0028802a008600a40218025000e008c909d874430203f0e40e04078152806f61c206a41349878430203f0e886040780b4818c3840c982c1401f8096b0e103460a06007b (by decide +kernel)

private def split605 := drop split602
private def state606 := pick split605
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch607 : Closed state606 :=
  part state606 0x2c7450203c58e4a04078b3454080f0202c7190203c58e26040781b261c834080f03c2009cc3c148101f872290203c02770f0460407e1c88c080f009dc3840ca82b940b480610070018401a0061006401840188049005801140150049004c002c01280450046484ec3c248101f8710b0203c0b5402bb0e1034c09d20273018401c0061006801840190061006201240160051005401440148049004c002c0129213b0e4920407e1c42c080f0275010ec3840d6025d30f0920407e1c924080f02002b787081950572804f0144818080c200e0030803400c200c80308031008a00a80218029008a009800580250086008c909d87081a30501015080c200e0030803400c200c8030803100a200b0028802a008600a400580250086008c909d8740b0203f0e48604078152806f61c206a41349878430203f0e486040780c4810c3840ca82b940278096f0e1034a09e6009a (by decide +kernel)

private def split608 := drop split605
private def state609 := pick split608
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch610 : Closed state609 :=
  part state609 0x265a28101e4cb250203c99a1a04078102658c8101e06c7872150203c0e08036f0e8620407e1c8c4080f00ddc3a118101f872230203c03770e103320aa50292018401c00610068018401900610062014401600510054004c0148045004c01140119213b0e8a20407e1c44c080f029500eec3840d50264809cc0610070018401a0061006401840188051005801440150013005201240130049004a484ec39288101f871130203c09d4043b0e103580973c3a288101f872510203c0800ae61c20664154a01bc05920602030803800c200d0030803200c200c4022802a002600a40228026008600940218023242761c2068c140405c2030803800c200d0030803200c200c4024802c002600a40248026008600940218023242761c2069413c7874430203f0e486040780e4810c3840cc82a94037809730e1035209a600da (by decide +kernel)

private def split611 := drop split608
private def state612 := pick split611
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch613 : Closed state612 :=
  part state612 0x610070018401a00610064018401880290038009400d0023003200a400b0023002a008c009941370e103260b02015bc3840ca82b8c09730e1035209a4c3840d4826840610070018401a0061006401840188031003800c400d00230032008c00a80230026484dc3840cc82a90080b0e103460a01018401c00610068018401900610062009400d00230032009400b0023002a008c009921370e103260b0201e3c3840d2827840610070018401a00610064018401880290038008c00c8029002c008c00a80230026484dc3840ca82b8c06930e1035209a1018401c0061006801840190061006200c400e00310034008c00c8023002a008c009921370e103320aa4015e015a (by decide +kernel)

private def split614 := drop split611
private def state615 := pick split614
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch616 : Closed state615 :=
  part state615 0x18401c00610068018401900610062012401600450054010c0148049004c010c01280430046504ec3840d182808096f0e1034a09e3c3840cc82a840610070018401a00610064018401880510058014401500430052010c01280430046484ec3840d4826930e103260b01018401c0061006801840190061006201140150043005201140130043004a010c0119213b0e103460a02c3840ca82b840610070018401a00610064018401880490058010c0148049004c010c01280430046484ec3840d28278f0e103320aa1018401c00610068018401900610062014401600510054010c0148043004a010c0119213b0e1035209a4025d025a (by decide +kernel)

private def split617 := drop split614
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch601 : Closed state600 :=
  divide state600 8 (by decide +kernel)
    (step split602 branch604
    (step split605 branch607
    (step split608 branch610
    (step split611 branch613
    (step split614 branch616
    (endFork split617 (by decide +kernel)))))))

private def split618 := drop split599
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch598 : Closed start22 :=
  divide start22 309 (by decide +kernel)
    (step split599 branch601
    (endFork split618 (by decide +kernel)))

private def start23 := initial [1,1,30,46]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch619 : Closed start23 :=
  part start23 0x51b184080fa35308101e0c4057007270e103320aa4c3a288101f872510203c18806e80e4d1b184080fa35308101f874510203f0e4a2040783100dd015cc3840cc82a970e103320aa1015c00ddc3840cc82a868d8c20407d1a584080f06402d80395870819a054a00ae006ee1c206641543874510203f0e2a2040783200ed01caa36308101f469610203f0e8a20407e1c544080f06401da02d9870819a054ae1c20668152402b801bb8708199055080b60076e1c20668152546a610203e8d2c20407808018c01cbc3840ce029d0057003770e103320aa1016c00edc3840cd02a4b0e4a20407e1c544080f010021a039746a610203e8d2c20407e1c944080fc38a88101e020043406330e103380a75c3840ce029cc0610070018401a00610064018401880510058014401500510052384e01b40135 (by decide +kernel)

private def start24 := initial [1,1,30,102]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch620 : Closed start24 :=
  part start24 0x32e308101e04b787081a504f1997184080f0289c3840d28278c09730e1035209a432e308101e64e490203f0e1034a09e3327288101f87081a904d2012e812d19b184080f015bc3840ca82b8ccd8c2040780c4e1c2065415c602b98708199055219b184080f327148101f870819505719938c4080fc3840cc82a900578056b0e8320407806de1d064080fc39188101e01bb874190203f0e4460407806ee1c20664154a04d801dd87081aa04c961d064080fc39288101e054a01bd874190203f0e4a204078152806f0164997184080f0289c3840d28278cc9c260407812e61c206a4134c01b5878190203c02730f0320407e1c8a4080f009dc3c0c8101f872230203c02770e1032a0ae5026b00aec3840d30274b0f0320407e1c924080f02e5009ec3c0c8101f872490203c0b9402780a24cb8c204078164806f61c206a4134864e0b0203c096f0e1034a09e6009ac3a0c8101e66c610203ccb8c20407803d80803730135 (by decide +kernel)

private def start25 := initial [1,1,30,31]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch621 : Closed start25 :=
  part start25 0x13d (by decide +kernel)

private def start26 := initial [1,1,30,47]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch622 : Closed start26 :=
  part start26 0x1bc (by decide +kernel)

private def start27 := initial [1,1,30,62]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch623 : Closed start27 :=
  part start27 0x236 (by decide +kernel)

private def start28 := initial [1,1,30,103]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch624 : Closed start28 :=
  part start28 0x37b (by decide +kernel)

private def start29 := initial [1,1,30,110]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch625 : Closed start29 :=
  part start29 0x3b4 (by decide +kernel)

private def start30 := initial [1,1,15,15,15]
private def split627 := fork start30 188
private def state628 := pick split627
private def split630 := fork state628 32
private def state631 := pick split630
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch632 : Closed state631 :=
  part state631 0x1878130203c0d8c0d8c013008108f0010900e92a540c682d8c04240124387031a0b63038200dbc3c098101e051a054a0098040847831e04c080f015c2a540cc82a958f02604078024870e0664154a0705878130203c09b40a940130081091063c098101e02b864c81990552b1e04c080f0049162c0cc82a940d8c03740b8409d003d806280c040a50045805ac0e080d8c0a94037801300810ad0a3c098101e04d200924c981a30501014480249326069413c7878130203c012499303620925025c01a600da (by decide +kernel)

private def split633 := drop split630
private def state634 := pick split633
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch635 : Closed state634 :=
  part state634 0x1878150203c0d4c0d4c015008108f0010a004a0e1c0c702d4c0e0403af0f02a04078146814a802a010211e0c78150203c012838703340a950381c3c0a8101e04ba052a00a8040849031e054080f016c32640cd02a558f02a040780250d1a0668152a06a601da05a404e801ec031206040548024c02b6070206a6052a01dc00a8040857051e054080f042009454a81a3050081450025152a069813a7878150203c0128a9503640915026c019600e9 (by decide +kernel)

private def split636 := drop split633
private def state637 := pick split636
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch638 : Closed state637 :=
  part state637 0x6402042480c9a1a040781a900258b16063816a406c20215878190203c09b409d40190081091063c0c8101e00962c5819c053a81b0e1e064080f025d02750064020424818f032040780258d1a067014ea06a4021a05a60528022c02d205c60548024c02b406c206a404ea021c00c8040858051e064080f042009664c81a504f0813580259932069813a5878190203c012cc99036808f5028c01760109 (by decide +kernel)

private def split639 := drop split636
private def state640 := pick split639
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch641 : Closed state640 :=
  part state640 0xc4020427818b24a0407814931e08c080f02a101ca00c4020427418b846040781508062010213c0c5c250203c0a48072d8f05204078139b1e124080f63c228101e0c4031008109d063c118101e0542c78490203d8f086040780160094005800708248062010213c0c78250203c0a498f08a0407b1e10c080f0420188040850031e0a4080f027301ce01c9 (by decide +kernel)

private def split642 := drop split639
private def state643 := pick split642
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch644 : Closed state643 :=
  part state643 0x14402042b828d28a040780c951e10c080f01a102ca014402042b428d886040780d080a2010215c146c450203c06480b2e8f092040780b9d1e0a4080fa3c128101e0a405100810ad0a3c218101e0343478290203e8f0460407801600540058007082480a2010215c1478450203c064a8f04a0407d1e08c080f0500288040858051e124080f017302cd02c9 (by decide +kernel)

private def split645 := drop split642
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch629 : Closed state628 :=
  divide state628 32 (by decide +kernel)
    (step split630 branch632
    (step split633 branch635
    (step split636 branch638
    (step split639 branch641
    (step split642 branch644
    (endFork split645 (by decide +kernel)))))))

private def split646 := drop split627
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch626 : Closed start30 :=
  divide start30 188 (by decide +kernel)
    (step split627 branch629
    (endFork split646 (by decide +kernel)))

private def start31 := initial [1,1,15,15,23]
private def split648 := fork start31 188
private def state649 := pick split648
private def split651 := fork state649 251
private def state652 := pick split651
private def split654 := fork state652 40
private def state655 := pick split654
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch656 : Closed state655 :=
  part state655 0x230081097002e302e30302015b008c020425c00a900a900c080230081099053a118101e054805c602b8021402bc02bc011804085a861d08c080f020201e301a4025d0126015a (by decide +kernel)

private def split657 := drop split654
private def state658 := pick split657
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch659 : Closed state658 :=
  part state658 0x250081097002d30301016b0094020425c00a500c04025008109a053a128101e052805a602d8021202dc02dc012804085b061d094080f020101d30194026d01160169 (by decide +kernel)

private def split660 := drop split657
private def state661 := pick split660
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch662 : Closed state661 :=
  part state661 0x16929d02c080f02e1018a00a4020426414e81604078170805201021340a740d0203c0b4806300290081099053a058101e05c2014804084d029d034080f02d200a4020428014e8620407a9d064080f0274018e0189 (by decide +kernel)

private def split663 := drop split660
private def state664 := pick split663
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch665 : Closed state664 :=
  part state664 0x524c78130203c0a8407280a840a48072d8f032040781398062010213a0c78130203c0a84031008109e063c0a8101e05240188040850031e064080f027301ce01c9 (by decide +kernel)

private def split666 := drop split663
private def state667 := pick split666
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch668 : Closed state667 :=
  part state667 0x112c3a218101e02420694030804085a861d10c080f0121018402042d830e88a0407808901a580c2010216a1874430203c048406100810b60c3a228101e0224030804085a800e900c900b9829034c0349 (by decide +kernel)

private def split669 := drop split666
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch653 : Closed state652 :=
  divide state652 40 (by decide +kernel)
    (step split654 branch656
    (step split657 branch659
    (step split660 branch662
    (step split663 branch665
    (step split666 branch668
    (endFork split669 (by decide +kernel)))))))

private def split670 := drop split651
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch650 : Closed state649 :=
  divide state649 251 (by decide +kernel)
    (step split651 branch653
    (endFork split670 (by decide +kernel)))

private def split671 := drop split648
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch647 : Closed start31 :=
  divide start31 188 (by decide +kernel)
    (step split648 branch650
    (endFork split671 (by decide +kernel)))

private def start32 := initial [1,1,15,15,30]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch672 : Closed start32 :=
  part start32 0x30f08a0407e1c206a81325878490203f0e103580973c3c218101f87081a904d0e1e114080fc3840d50264b0f0920407e1c206b012e6059a0593878250203f0e103340a92c3c148101f870819c0539e1e08c080fc3840cc82a870f04a0407e1c206681525878290203f0e103380a7301ce01c9c3c0c8101f878150203f0f0260407820013500bc (by decide +kernel)

private def start33 := initial [1,1,15,15,51]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch673 : Closed start33 :=
  part start33 0x112c3c118101e02420694024202240697878290203c03cc06100810b50c3c118101e0242030804085b061e094080f0112018402042e030f0520407807981a601a480c951e04c080f01a102ca01a1019202cba3c0c8101e02e60288040856851e04c080f01a1014402042b828f02a040780c900a201021601478190203c05cc0b340b2404900810a90933058101e03c205140248040854849982c080f01e1012402042c024cca20407c99864080f0174028c9330a8101e051b266070203c04900810b80933308101f266290203c03d40a2404500810a708b3038101e040204d60228040853845981c080f0201011402042b822cca20407c59854080f0194026c8b30c8101e04db1660b0203c04500810b608b3308101f166250203c045409a404300810a708b3218101e03c6040404b60218040853845990c080f01a40202010c02042a424cc86040780d200f1812e008500758d990c080f010c02042d430f0860407810100f180d2012e8092812d03001da00bc (by decide +kernel)

private def start34 := initial [1,1,15,15,54]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch674 : Closed start34 :=
  part start34 0xa3c248101ec78490203c0d84042a4c9031c0b5263c248101f26481b8045a009200d0024802c0092009802480250032007001480160052005400c800e003200349097264819c053a8025c992063416c20097264818e05a931e124080f004b93240ce029d4043804240d4c0d4c0e0403ac0a564ca0e040781c0c99464080f932868101f264818e05a98076d1e124080f020100ee0115026c93240d50265803a64e8320407c9d02c080f93240c682d8c036c0a964cc2a0407c9981c080f03829330c8101f2660b0203e4c9031a0b6300dda3c248101e040401bc024a04b926481a904d3006d02001f300bc (by decide +kernel)

private def start35 := initial [1,1,15,15,113]
private def split676 := fork start35 188
private def state677 := pick split676
private def split679 := fork state677 969
private def state680 := pick split679
private def split682 := fork state680 33
private def state683 := pick split682
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch684 : Closed state683 :=
  part state683 0x26010211e006c61c7130203c0e08036c013008108f002a50e3898101e07040098040848801528b1c4c080f036300dd018a016b1a3898101e0098040856851e04c080f020201e30125025c01a600da (by decide +kernel)

private def split685 := drop split682
private def state686 := pick split685
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch687 : Closed state686 :=
  part state686 0x5400a804084780d1a06d011e606a40a868d036808f301d3055162818b05c2002a010211e003240c4c99036808f30173468c0da023cc148074871d24080f012402042e030f0920407807a80520102132001ec2c7290203c0b84029008109a000f61a3948101e05a40148040850031e0a4080f00f60274018e00f3 (by decide +kernel)

private def split688 := drop split685
private def state689 := pick split688
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch690 : Closed state689 :=
  part state689 0xc51a3031a0b61002c020424400b8414c386063416c20058040848800f082b870c0d9024491a30364091201212a540d9024481100848b1d14080f011402042d830f08a0407808a804a010212e0022c1c7250203c0c04025008109a0018a1a3928101e05a6012804084f031e094080f01160294016e0112 (by decide +kernel)

private def split691 := drop split688
private def state692 := pick split691
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch693 : Closed state692 :=
  part state692 0x8c023008109d0162c0d3027480b8411c386069813a42c581a604e900f082a870c0cc82a84023008109d001212a540d30274811008a01021540051403a602280408550014500e98135806200e0018801908260d1c8c080f003402042a8068e9204078d1d14080f01d601d2 (by decide +kernel)

private def split694 := drop split691
private def state695 := pick split694
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch696 : Closed state695 :=
  part state695 0x322a540cb02b480d4811c58a065815a454a8196056900c902293240cb02b48c99032c0ad20173468c0cb02b4814804a01021340031405a6012804084d000c5016980b580a200e0028802908260d1d0c080f00340204268068e5204078d1c94080f02d502d2 (by decide +kernel)

private def split697 := drop split694
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch681 : Closed state680 :=
  divide state680 33 (by decide +kernel)
    (step split682 branch684
    (step split685 branch687
    (step split688 branch690
    (step split691 branch693
    (step split694 branch696
    (endFork split697 (by decide +kernel)))))))

private def split698 := drop split679
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch678 : Closed state677 :=
  divide state677 969 (by decide +kernel)
    (step split679 branch681
    (endFork split698 (by decide +kernel)))

private def split699 := drop split676
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch675 : Closed start35 :=
  divide start35 188 (by decide +kernel)
    (step split676 branch678
    (endFork split699 (by decide +kernel)))

private def start36 := initial [1,1,15,15,114]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch700 : Closed start36 :=
  part start36 0x1478450203c68d03540992a3c248101e34681ac04b9801a0058006800708250d1d0c080f01a11a3a28101e34681aa04c90d1d24080f1a340d6025cc0b340b258f04a04078d1a06681524c78290203c68d03380a730034013000d000e104a1a3918101e0542347250203c68d03340a921a3948101e346819c053980e700e480258d1a063416c20214c78190203c0a4802900680064016000d004c006400e000d002c00a400a800d001c0064006800d000e484b1a340ce029d68f032040780c9009200d000c802c001a00980248025003200700068016001a003800c800d001a001c909634681ac04bb008480250d1a062c170201d6c78150203c09cc02500640054015000d004c005400d000d002c0094009800d001c0054005800d000e484a1a340cd02a568f02a040780b9808a00c800a802a001a00980228023002a00680068016001a003800a800b001a001c909434681aa04cb007481b181b18d1a062c170401b6366150203c6cc0e04078d1a062c1704366190203c6cc1604078d1a063416c601ba070406c6054a01bd478130203c0808078c69c260407812e00d3006d02003d200bc (by decide +kernel)

private def start37 := initial [1,1,15,23,27]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch701 : Closed start37 :=
  part start37 0x121034a0121052069602420a41481a601a4815080e500e5b1e064080f027302a10292027301ce01c902e1018a02e102d2018c02e102d20274018e01890301016b030102d3016c030102d30294016e01690302015b030202e3015c008c02042d430e4460407812e809300ad028011a00fb00bc (by decide +kernel)

private def start38 := initial [1,1,15,23,30]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch702 : Closed start38 :=
  part start38 0x1874190203f0f02a0407e1d034080f018402042d430e88a0407e1d034080fc3840d30274b0e88a0407e1e054080fc3840d50264b0f0920407e1d064080fc3840d6025cf0e8460407829013500fb00bc (by decide +kernel)

private def start39 := initial [1,1,15,23,39]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch703 : Closed start39 :=
  part start39 0x4840d28048404480d2c048404481881a601a480d0816500d080c9016580d080c903102cd02c901e1028a01e101d2028c01e101d2062051a0512040204d6040203a604d8022804085b061d114080f026d011502690202025b020201e3025c010c02042d430e8860407812e8092812d030017b00fb00bc (by decide +kernel)

private def start40 := initial [1,1,15,23,43]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch704 : Closed start40 :=
  part start40 0x2420694024202240696024202240c40d300d2406840b280b2e8d432040780b980d0831017302cd02c901e1028a01e101d2028c01e101d20174028d02890201026b020101d3026c011402042d822d4c20407c5a894080f011502690202025b020201e3025c010c02042d430e8860407812e8092812d030019a00fb00bc (by decide +kernel)

private def start41 := initial [1,1,15,23,46]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch705 : Closed start41 :=
  part start41 0x1874510203e8f02a0407d1a206681525478190203e8d103380a7302a10292027301ce01c953a288101f478250203e8f046040782801b400fb00bc (by decide +kernel)

private def start42 := initial [1,1,15,23,57]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch706 : Closed start42 :=
  part start42 0x2420694024202240696024202240a40d300d2406840b280b2e8f032040780b980d080c900b98166816480f0814500f080e9014600f080e900ba0146814480e9813580ca00e98136008a010216c1163610203e2c64a0407808a813480f1812d80d200f1812e0086010216a10e3610203e1c64604078092812d030020900fb00bc (by decide +kernel)

private def start43 := initial [1,1,15,23,58]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch707 : Closed start43 :=
  part start43 0x30e88a0407b1e114080f53a228101e060202d6c78450203c012a2c503340a94030102d30294016e01690302015b030202e3015cc3a228101e04bb16281b1049300ad028021200fb00bc (by decide +kernel)

private def start44 := initial [1,1,15,23,99]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch708 : Closed start44 :=
  part start44 0xe05c602e2817100b80c2010216c0060205c205a4059205420524051204e604da04ba040203a4c58818d05b080c92952063416c28d1818d05b08605c202e021208172a540c682d84002e346818d05b0870e063416c201c01300810910327098101e06c60058040848819382c080f004903640361036102e102a102738b140d28278419008601021521274430203c078c00b00810a9093a058101e009203cc03c206c205c2054204e716281a904d0832010c02042b428f086040780d20026010215a1478130203c0124069806840d8c0b840a8409ce2c5035809730640248040858049d144080f0174036101760275010e01730301016b030102d3016c009402042d830e84a04078136808b00b482a035a00fb00bc (by decide +kernel)

private def start45 := initial [1,1,15,23,102]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch709 : Closed start45 :=
  part start45 0xc3a0c8101ec78190203d4e8320407818080b5b1e064080f016c32640cd02a5005bb0e83204078136808b00b4817180adb1e064080f015c32640cc82a90057b0e8320407812e809300ad028037300fb00bc (by decide +kernel)

private def start46 := initial [1,1,15,23,105]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch710 : Closed start46 :=
  part start46 0x6c203c20342952818e05a902a005402042480a9632040781a9801a01021240021454b0d0203c0d500d480d84078406852a5034c09d205403a603a604d60068040855049d034080f026b01d601d2036101e101a14a940d50264815008a010215c1478450203c065001500810ae02a5a88101e54b450203c065806480d4c0b480a4809ce1c3035809730620248040858049d144080f0174036103520275010e01730302015b030202e3015c008c02042d430e8460407812e809300ad029038900fb00bc (by decide +kernel)

private def start47 := initial [1,1,15,23,106]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch711 : Closed start47 :=
  part start47 0x61e054080f63c0a8101ea740d0203ca95032c0ad253a188101ea74190203ca9503380a7402e102d20274018e01890301016b030102d3016cc3a128101e009454a81b2048b00b4818100adb1e054080f015c2a540cc82a90057b0e8460407812e809300ad028039200fb00bc (by decide +kernel)

private def start48 := initial [1,1,15,23,120]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch712 : Closed start48 :=
  part start48 0xc3a228101e1c381b204890090808901a580908089029034c034963c0a8101e1c3819a054900e5b1e064080f027302a10292027301ce01c953a068101e1c3819605690170816900c601708169013a00c700c4816980b5b1e094080f004a0e1c0cd02a530e84a04078025070e06c8122c02d205c602b6c78230203c012438703320aa4c3a118101e00921c381b1049300ad028040100fb00bc (by decide +kernel)

private def start49 := initial [1,1,15,30,30]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch713 : Closed start49 :=
  part start49 0x30f08a0407e1c206a81325878490203f0e103580973c3c218101f87081a904d0e1e114080fc3840d50264b0f0920407e1c206b012e6059a0593878250203f0e103340a92c3c148101f870819c0539e1e08c080fc3840cc82a870f04a0407e1c206681525878290203f0e103380a7301ce01c9c3c0c8101f878150203f0f0260407820013500bc (by decide +kernel)

private def start50 := initial [1,1,15,30,46]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch714 : Closed start50 :=
  part start50 0x30f0460407e1e04c080fc3840cc82a870f04a0407e1e054080fc3840cd02a4b0f0520407e1e064080fc3840ce029cc0610070018401a00610064018401880510058014401500510052384e01b4013500bc (by decide +kernel)

private def start51 := initial [1,1,15,30,51]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch715 : Closed start51 :=
  part start51 0x1878190203f0f02a04078d9984080f018402042d430f04a04078d9984080fc3840cb02b4b0f04a0407e1e054080fc3840cd02a4b0f0520407e1e064080fc3840ce029cf0f086040783101da013500bc (by decide +kernel)

private def start52 := initial [1,1,15,30,54]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch716 : Closed start52 :=
  part start52 0x61e124080f01f3013500bc (by decide +kernel)

private def start53 := initial [1,1,15,30,99]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch717 : Closed start53 :=
  part start53 0xc3c228101f87081aa04c961e124080fc3840d6025cc0684064805cc0b340b270f04a0407e1c206681525878290203f0e103380a7302a10292027301ce01c9c3c0c8101f878150203f0f0260407820035a013500bc (by decide +kernel)

private def start54 := initial [1,1,15,30,102]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch718 : Closed start54 :=
  part start54 0x61e064080f0373013500bc (by decide +kernel)

private def start55 := initial [1,1,15,30,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch719 : Closed start55 :=
  part start55 0x1878190203f0f02a0407810080f080c200e0030803400c200c80308031001a0058509a030804085a861e114080f1a3a48101e347450203f0e1034c09d6c3840d30274b0f08a0407e1e054080fc3840d50264b0f0920407e1e064080fc3840d6025cf0f046040782903c9013500bc (by decide +kernel)

private def start56 := initial [1,1,15,30,114]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch720 : Closed start56 :=
  part start56 0x30f08a0407e1c206a81325878490203f0e1035809731ab308101e032402e6059a0593878250203f0e103340a92c3c148101f870819c05398d9984080f0292027301ce01c9c3c0c8101f878150203f0f026040782003d2013500bc (by decide +kernel)

private def start57 := initial [1,1,15,51,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch721 : Closed start57 :=
  part start57 0x8b3218101e366430203e1c3034c09d28b3218101f478430203e2cc860407c38606a8132d0e181aa04c949990c080fa3c218101f266430203e1c303580976870c0d6025ce2cc860407e1e10c080f8b3218101f0e181b2048b438606c81225266430203f0f0860407c9990c080f870c0da023da1c3036808f3a3c218101ec78430203e1c3037008b4010c01880430052010c012804300462049022101da00bc (by decide +kernel)

private def start58 := initial [1,1,15,51,85]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch722 : Closed start58 :=
  part start58 0x36101e101a101734a940c702d4815002a01021240021406a6006804084900d9864080f1b30a8101e06a806a4060404020242022464c8196056902302d302d3016b0034020426814aa1a04078d9894080f02d502d2030202010121011232640cd02a4811804a010213c0c78250203c0a50015008109e063c0a8101e02d8052a052406c603c2034202e6952819c053982a00a4020428014aa620407813a01b081a900bb008681398101012d810100f1812e0086010216a1878430203d1aa8604078092812d03102e901da00bc (by decide +kernel)

private def start59 := initial [1,1,15,51,86]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch723 : Closed start59 :=
  part start59 0xc3c148101f478290203e4cc520407c598a4080f01e3025b020201e3025cc3c148101e04baa5481b10492812d03002f301da00bc (by decide +kernel)

private def start60 := initial [1,1,15,51,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch724 : Closed start60 :=
  part start60 0x30f0460407d1e08c080f01e1028a01e10174028c933308101f266290203d1a3036808f502890201026b02010194026c8b3308101f166250203d1a30364091502690202025ba3c118101e00928d181a904d2010100f180d2012e812d030032101da00bc (by decide +kernel)

private def start61 := initial [1,1,15,54,54]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch725 : Closed start61 :=
  part start61 0xa3c248101ec78490203c0d84042a4c9031c0b5263c248101f26481b8045a009200d0024802c0092009802480250032007001480160052005400c800e003200349097264819c053a8025c992063416c20097264818e05a931e124080f004b93240ce029d4043804240d4c0d4c0e0403ac0a564ca0e040781c0c99464080f932868101f264818e05a98076d1e124080f020100ee0115026c93240d50265803a64e8320407c9d02c080f93240c682d8c036c0a964cc2a0407c9981c080f03829330c8101f2660b0203e4c9031a0b6300dda3c248101e040401bc024a04b926481a904d3006d02001f300bc (by decide +kernel)

private def start62 := initial [1,1,15,54,58]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch726 : Closed start62 :=
  part start62 0x28f0920407b1e124080f010a93240c702d4a2c6920407c5c924080f03528b1a48101e021c0213274450203c03ae4ca8a0407c9d114080f0353932a28101e01dc01d3172490203e4e88a0407c5c924080f00dda3c248101e04b926481a904d3006d020021201f300bc (by decide +kernel)

private def start63 := initial [1,1,15,54,86]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch727 : Closed start63 :=
  part start63 0x30f0920407c99206c4124b878490203c09764c90362092693240d8824870f0920407c99206c8122b878490203c09b64c90364091693240d90244a8f0920407b1e124080f93240dc022d0049006801240160049004c01240128029003800a400b0029002a384b02f301f300bc (by decide +kernel)

private def start64 := initial [1,1,15,54,90]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch728 : Closed start64 :=
  part start64 0x51e124080f63c248101e0215264818e05a931e124080f010d93240ce029d52e492040781a9013a80870084c9d094080f00eb93a128101e06a601db478490203c09b24c90354099600e94b9248101f266250203d2ac920407806d020031201f300bc (by decide +kernel)

private def start65 := initial [1,1,15,54,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch729 : Closed start65 :=
  part start65 0x854992063816a6347490203e4c9031c0b52018a93240cb02b4c68e920407c992065815a4c78490203c05b18f0920407814a01c081a980cb0076809201021520c78490203e4c903380a7463c248101e0319264819c053ac992067014e6040404b7478490203c09724c9035209a4c3c248101e02bd26481b10492812d03103c901f300bc (by decide +kernel)

private def start66 := initial [1,1,15,54,114]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch730 : Closed start66 :=
  part start66 0x26993240d18280809a4096a4c903460a0693240d1828068f0920407c99206a81329478490203c09b24c90354099693240d50264b0f0920407c99206c8122b878490203c09b64c90364091693240d902448049006801240160049004c0124012800d002c0034007000d000e384b03d201f300bc (by decide +kernel)

private def start67 := initial [1,1,15,54,120]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch731 : Closed start67 :=
  part start67 0x1478490203d8f092040780854992063816a41e3490203c0d840d483c69204078087008481a98075c9941c080fa3c248101e04d926481aa04cb007481b1806dc9981c080fa3c248101e04b926481a904d3006d020040101f300bc (by decide +kernel)

private def start68 := initial [1,1,15,114,114]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch732 : Closed start68 :=
  part start68 0x1478450203c68d03540992a3c248101e34681ac04b9801a0058006800708250d1d0c080f01a11a3a28101e34681aa04c90d1d24080f1a340d6025cc0b340b258f04a04078d1a06681524c78290203c68d03380a730034013000d000e104a1a3918101e0542347250203c68d03340a921a3948101e346819c053980e700e480258d1a063416c20214c78190203c0a4802900680064016000d004c006400e000d002c00a400a800d001c0064006800d000e484b1a340ce029d68f032040780c9009200d000c802c001a00980248025003200700068016001a003800c800d001a001c909634681ac04bb008480250d1a062c170201d6c78150203c09cc02500640054015000d004c005400d000d002c0094009800d001c0054005800d000e484a1a340cd02a568f02a040780b9808a00c800a802a001a00980228023002a00680068016001a003800a800b001a001c909434681aa04cb007481b181b18d1a062c170401b6366150203c6cc0e04078d1a062c1704366190203c6cc1604078d1a063416c601ba070406c6054a01bd478130203c0808078c69c260407812e00d3006d02003d200bc (by decide +kernel)

private def start69 := initial [1,1,15,114,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch733 : Closed start69 :=
  part start69 0xe91a340c582e0803a4036868d03160b841a340c582e0405a468d03260b020169015a1a340c982c1468d03260b0102691a340d18280809a4096868d03460a061a340d18280400d004c002c012800d002c002c00a800d001c002c006800d000e384b03e103d200bc (by decide +kernel)

private def start70 := initial [1,1,30,30,30]
private def split735 := fork start70 309
private def state736 := pick split735
private def split738 := fork state736 8
private def state739 := pick split738
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch740 : Closed state739 :=
  part state739 0x180e38a8101e1c7130203c0e130e81a0407e1d02c080f03c3007cc3c128101f874250203c01f70f0460407e1d08c080f007dc3840c982c14013802bb0e1034c09d3004e00eec3840d5026530f08a0407e1d114080f0305007e0269004e009ec3840d28278c0138037b0e1035209a4c3c218101f874430203c0c1401f8096b0e103460a06007b (by decide +kernel)

private def split741 := drop split738
private def state742 := pick split741
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch743 : Closed state742 :=
  part state742 0x202c7190203c58e26040781b261c834080f03c2009cc3c148101f872290203c02770f0460407e1c88c080f009dc3840ca82b94013802bb0e1034c09d2004e010ec3840d6025d30f0920407e1c924080f02e5009e0289004ec3840d1828080138037b0e1035209a4c3c218101f872430203c0b940278096f0e1034a09e6009a (by decide +kernel)

private def split744 := drop split741
private def state745 := pick split744
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch746 : Closed state745 :=
  part state745 0x4099632040781b1e1c854080f038200dbc3a188101f872310203c03770e8460407e1c88c080f00ddc3840cc82a94013803bb0e103540992004e010ec3840d6025cf0e8a20407e1c944080f02a500de02c9004ec3840d182808013b0e1034a09e3c3a218101f872430203c0a94037809730e1035209a600da (by decide +kernel)

private def split747 := drop split744
private def state748 := pick split747
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch749 : Closed state748 :=
  part state748 0x1370e103260b02015bc3840ca82b8c06930e1035209a1018401c0061006801840190061006200c400e00310034008c00c8023002a008c009921370e103320aa40201018401c00610068018401900610062009400d00230032009400b0023002a008c009921370e103260b0201e1018401c0061006801840190061006200a400e0023003200a400b0023002a008c009921370e1032a0ae301a1018401c0061006801840190061006200c400e00310034008c00c8023002a008c009921370e103320aa4015e015a (by decide +kernel)

private def split750 := drop split747
private def state751 := pick split750
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch752 : Closed state751 :=
  part state751 0x13b0e103460a02025bc3840d28278f0e103320aa1018401c00610068018401900610062014401600510054010c0148043004a010c0119213b0e1035209a40301018401c0061006801840190061006201140150043005201140130043004a010c0119213b0e103460a0202e1018401c0061006801840190061006201240160043005201240130043004a010c0119213b0e1034a09e302a1018401c00610068018401900610062014401600510054010c0148043004a010c0119213b0e1035209a4025d025a (by decide +kernel)

private def split753 := drop split750
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch737 : Closed state736 :=
  divide state736 8 (by decide +kernel)
    (step split738 branch740
    (step split741 branch743
    (step split744 branch746
    (step split747 branch749
    (step split750 branch752
    (endFork split753 (by decide +kernel)))))))

private def split754 := drop split735
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch734 : Closed start70 :=
  divide start70 309 (by decide +kernel)
    (step split735 branch737
    (endFork split754 (by decide +kernel)))

private def start71 := initial [1,1,30,30,46]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch755 : Closed start71 :=
  part start71 0x57007270e103320aa400dd01c9a36308101f46a610203c037405730e103320aa5c3840cc82a840a8405b0072b0e103340a9402a100ed01caa36308101f469610203c03b405b30e103340a95c3840cd02a480a840a480630072f0e103380a7402a10292010d01cba35308101f469610203c043406330e103380a75c3840ce029cc0610070018401a00610064018401880510058014401500510052384e01b40135 (by decide +kernel)

private def start72 := initial [1,1,30,30,102]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch756 : Closed start72 :=
  part start72 0x32e308101e04b787081a504f1997184080f01e3025cc3840d482690cb8c20407993924080fc3840d28278cc9ca20407e1c206a4134804ba04b466c610203c056f0e1032a0ae3336308101e05c602b98708199055219b184080f327148101f870819505719938c4080fc3840cc82a900578056b0e8320407806de1d064080fc39188101e01bb874190203f0e4460407806ee1c20664154a032401bc01bc059265c610203c078cc9c260407812e61c206a4134c01b5878190203c02730f0320407e1c8a4080f009dc3c0c8101f872230203c02770e1032a0ae501d2009e009e028932e308101e034864e0b0203c096f0e1034a09e6009ac3a0c8101e66c610203ccb8c20407803d80803730135 (by decide +kernel)

private def start73 := initial [1,1,30,46,54]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch757 : Closed start73 :=
  part start73 0x1cbc3840ce029d0072c06330e103380a75c3840ce029cc0610070018401a0061006401840188051005801440150051005201240130049004a484e01f301b40135 (by decide +kernel)

private def start74 := initial [1,1,30,46,78]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch758 : Closed start74 :=
  part start74 0x316984080f62e308101ec5a610203c09718b8c20407b16984080f02004ba04b546a610203e8d8c20407d1a984080f015ca36308101f46a610203c0800af00ad61c944080fc3a288101f872510203c03770e8a20407e1c944080f02001bc01b5872510203e8d4c20407b16984080f009ac3a288101f46c610203d8b8c20407803d80802b401b40135 (by decide +kernel)

private def start75 := initial [1,1,30,46,86]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch759 : Closed start75 :=
  part start75 0x96f0e1034a09e352b308101ea5c610203c078d4acc20407812e812d51a984080f015cc3840cc82a928d8c20407d1a984080f02a4015e015ac39288101e01ba01bb87081990552a95984080f00dac39288101f46a610203c0a24096f0e1034a09e6009ac3a288101f46c610203d4b8c20407803d80802f301b40135 (by decide +kernel)

private def start76 := initial [1,1,30,46,114]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch760 : Closed start76 :=
  part start76 0x4b787081a504f18d5984080f1a7288101e04b546a610203c6ccc204078d3944080f015ac39288101e366610203c6acc20407806d61c944080fa35308101e051204b787081a504f3004d61d144080fa36308101e04d204b587081a30503003d80803d201b40135 (by decide +kernel)

private def start77 := initial [1,1,30,102,120]
private def split762 := fork start77 309
private def state763 := pick split762
private def split765 := fork state763 883
private def state766 := pick split765
private def split768 := fork state766 1025
private def state769 := pick split768
private def split771 := fork state769 7
private def state772 := pick split771
private def split774 := fork state772 7
private def state775 := pick split774
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch776 : Closed state775 :=
  part state775 0x30f0320407e1d064080fc39038101f871070203ca02e66c610203c0b840b480b240a840a480a243c6c204078134812d197184080f01e101d201c901a1019201890e9b08101e02d202b464e070203cc9a0e04079205c3963204078074806d071c64080f00a9009a200b807 (by decide +kernel)

private def split777 := drop split774
private def state778 := pick split777
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch779 : Closed state778 :=
  part state778 0x61c81c080f02e501e6009a (by decide +kernel)

private def split780 := drop split777
private def state781 := pick split780
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch782 : Closed state781 :=
  part state781 0x61c41c080f02d501d600a9 (by decide +kernel)

private def split783 := drop split780
private def state784 := pick split783
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch785 : Closed state784 :=
  part state784 0x71c64080f (by decide +kernel)

private def split786 := drop split783
private def state787 := pick split786
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch788 : Closed state787 :=
  part state787 0x61c81c080f02a501a600da (by decide +kernel)

private def split789 := drop split786
private def state790 := pick split789
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch791 : Closed state790 :=
  part state790 0x61c41c080f0295019600e9 (by decide +kernel)

private def split792 := drop split789
private def state793 := pick split792
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch794 : Closed state793 :=
  part state793 0x72c64080f (by decide +kernel)

private def split795 := drop split792
private def state796 := pick split795
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch797 : Closed state796 :=
  part state796 0x61e064080fc3a0c8101f872070203f0e20e04079805ccd8c20407817081690164815081490144878d84080f0269025a32e308101e03c203a403920342032403121d3610203c05a40568c9c0e040799341c080f2c0b807 (by decide +kernel)

private def split798 := drop split795
private def state799 := pick split798
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch800 : Closed state799 :=
  part state799 0x19341c080f (by decide +kernel)

private def split801 := drop split798
private def state802 := pick split801
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch803 : Closed state802 :=
  part state802 0x19381c080f (by decide +kernel)

private def split804 := drop split801
private def state805 := pick split804
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch806 : Closed state805 :=
  part state805 0x2e302a4015a (by decide +kernel)

private def split807 := drop split804
private def state808 := pick split807
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch809 : Closed state808 :=
  part state808 0x2d302940169 (by decide +kernel)

private def split810 := drop split807
private def state811 := pick split810
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch812 : Closed state811 :=
  part state811 0x74d84080f (by decide +kernel)

private def split813 := drop split810
private def state814 := pick split813
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch815 : Closed state814 :=
  part state814 0x169078d84080f0189 (by decide +kernel)

private def split816 := drop split813
private def state817 := pick split816
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch818 : Closed state817 :=
  part state817 0x6530e103540992 (by decide +kernel)

private def split819 := drop split816
private def state820 := pick split819
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch821 : Closed state820 :=
  part state820 0x6930e1035209a1 (by decide +kernel)

private def split822 := drop split819
private def state823 := pick split822
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch824 : Closed state823 :=
  part state823 0x149078d84080f01c9 (by decide +kernel)

private def split825 := drop split822
private def state826 := pick split825
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch827 : Closed state826 :=
  part state826 0x9af0e1034c09d2 (by decide +kernel)

private def split828 := drop split825
private def state829 := pick split828
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch830 : Closed state829 :=
  part state829 0x96f0e1034a09e1 (by decide +kernel)

private def split831 := drop split828
private def state832 := pick split831
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch833 : Closed state832 :=
  part state832 0x197184080f (by decide +kernel)

private def split834 := drop split831
private def state835 := pick split834
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch836 : Closed state835 :=
  part state835 0x25a (by decide +kernel)

private def split837 := drop split834
private def state838 := pick split837
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch839 : Closed state838 :=
  part state838 0x269 (by decide +kernel)

private def split840 := drop split837
private def state841 := pick split840
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch842 : Closed state841 :=
  part state841 0x78d84080f (by decide +kernel)

private def split843 := drop split840
private def state844 := pick split843
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch845 : Closed state844 :=
  part state844 0x289 (by decide +kernel)

private def split846 := drop split843
private def state847 := pick split846
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch848 : Closed state847 :=
  part state847 0x292 (by decide +kernel)

private def split849 := drop split846
private def state850 := pick split849
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch851 : Closed state850 :=
  part state850 0x2a1 (by decide +kernel)

private def split852 := drop split849
private def state853 := pick split852
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch854 : Closed state853 :=
  part state853 0x2c9 (by decide +kernel)

private def split855 := drop split852
private def state856 := pick split855
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch857 : Closed state856 :=
  part state856 0x2d2 (by decide +kernel)

private def split858 := drop split855
private def state859 := pick split858
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch860 : Closed state859 :=
  part state859 0x2e1 (by decide +kernel)

private def split861 := drop split858
private def state862 := pick split861
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch863 : Closed state862 :=
  part state862 0x19b184080f (by decide +kernel)

private def split864 := drop split861
private def state865 := pick split864
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch866 : Closed state865 :=
  part state865 0xc3c0c8101f874190203f0e40e0407e1c41c080f340b807 (by decide +kernel)

private def split867 := drop split864
private def state868 := pick split867
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch869 : Closed state868 :=
  part state868 0x61c41c080f (by decide +kernel)

private def split870 := drop split867
private def state871 := pick split870
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch872 : Closed state871 :=
  part state871 0x61c81c080f (by decide +kernel)

private def split873 := drop split870
private def state874 := pick split873
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch875 : Closed state874 :=
  part state874 0x61d064080f (by decide +kernel)

private def split876 := drop split873
private def state877 := pick split876
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch878 : Closed state877 :=
  part state877 0x61e064080f (by decide +kernel)

private def split879 := drop split876
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch773 : Closed state772 :=
  divide state772 7 (by decide +kernel)
    (step split774 branch776
    (step split777 branch779
    (step split780 branch782
    (step split783 branch785
    (step split786 branch788
    (step split789 branch791
    (step split792 branch794
    (step split795 branch797
    (step split798 branch800
    (step split801 branch803
    (step split804 branch806
    (step split807 branch809
    (step split810 branch812
    (step split813 branch815
    (step split816 branch818
    (step split819 branch821
    (step split822 branch824
    (step split825 branch827
    (step split828 branch830
    (step split831 branch833
    (step split834 branch836
    (step split837 branch839
    (step split840 branch842
    (step split843 branch845
    (step split846 branch848
    (step split849 branch851
    (step split852 branch854
    (step split855 branch857
    (step split858 branch860
    (step split861 branch863
    (step split864 branch866
    (step split867 branch869
    (step split870 branch872
    (step split873 branch875
    (step split876 branch878
    (endFork split879 (by decide +kernel)))))))))))))))))))))))))))))))))))))

private def split880 := drop split771
private def state881 := pick split880
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch882 : Closed state881 :=
  part state881 0x61c81c080f009d009dc3840ca82b940a24096f0e1034a09e6009a (by decide +kernel)

private def split883 := drop split880
private def state884 := pick split883
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch885 : Closed state884 :=
  part state884 0x61c41c080f00ad00adc3840cb02b540a2809af0e1034c09d600a9 (by decide +kernel)

private def split886 := drop split883
private def state887 := pick split886
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch888 : Closed state887 :=
  part state887 0x71c64080f (by decide +kernel)

private def split889 := drop split886
private def state890 := pick split889
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch891 : Closed state890 :=
  part state890 0x61c81c080f01c900ddc3840cc82a940b2409730e1035209a600da (by decide +kernel)

private def split892 := drop split889
private def state893 := pick split892
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch894 : Closed state893 :=
  part state893 0x61c41c080f01ca00edc3840cd02a540b2809b30e10354099600e9 (by decide +kernel)

private def split895 := drop split892
private def state896 := pick split895
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch897 : Closed state896 :=
  part state896 0x72c64080f (by decide +kernel)

private def split898 := drop split895
private def state899 := pick split898
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch900 : Closed state899 :=
  part state899 0x30f0320407e1d064080fc39038101f871070203f0f0320407e1d064080fc39038101f871070203d002e01ccd8c20407817081690164815081490144878d84080f0269025a32e308101e04b787081a504f08135e1c2069813a405241e3610203c072406930e1035209a10194c3840d5026480b483c6c2040780c4874d84080f02d30294016902e302a4015a327038101e64d070203f0f0320407e1d064080fc39038101f871070203cf02e66c610203c0b840b480b240a840a480a243c6c204078134812d197184080f01e101d201c901a1019201890e9b08101e02d202b464e070203cc9a0e04079c05c03807 (by decide +kernel)

private def split901 := drop split898
private def state902 := pick split901
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch903 : Closed state902 :=
  part state902 0x19341c080f (by decide +kernel)

private def split904 := drop split901
private def state905 := pick split904
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch906 : Closed state905 :=
  part state905 0x19381c080f (by decide +kernel)

private def split907 := drop split904
private def state908 := pick split907
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch909 : Closed state908 :=
  part state908 0x15bc3840ca82b8c07270e103320aa4015a (by decide +kernel)

private def split910 := drop split907
private def state911 := pick split910
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch912 : Closed state911 :=
  part state911 0x16bc3840cb02b4c072b0e103340a940169 (by decide +kernel)

private def split913 := drop split910
private def state914 := pick split913
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch915 : Closed state914 :=
  part state914 0x74d84080f (by decide +kernel)

private def split916 := drop split913
private def state917 := pick split916
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch918 : Closed state917 :=
  part state917 0x187081960569078d84080f0189 (by decide +kernel)

private def split919 := drop split916
private def state920 := pick split919
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch921 : Closed state920 :=
  part state920 0x2cac3840d5026530e103540992 (by decide +kernel)

private def split922 := drop split919
private def state923 := pick split922
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch924 : Closed state923 :=
  part state923 0x2c9c3840d4826930e1035209a1 (by decide +kernel)

private def split925 := drop split922
private def state926 := pick split925
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch927 : Closed state926 :=
  part state926 0x1870819a0549078d84080f01c9 (by decide +kernel)

private def split928 := drop split925
private def state929 := pick split928
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch930 : Closed state929 :=
  part state929 0x65c610203c09af0e1034c09d2 (by decide +kernel)

private def split931 := drop split928
private def state932 := pick split931
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch933 : Closed state932 :=
  part state932 0x65c610203c096f0e1034a09e1 (by decide +kernel)

private def split934 := drop split931
private def state935 := pick split934
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch936 : Closed state935 :=
  part state935 0x197184080f (by decide +kernel)

private def split937 := drop split934
private def state938 := pick split937
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch939 : Closed state938 :=
  part state938 0x25a (by decide +kernel)

private def split940 := drop split937
private def state941 := pick split940
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch942 : Closed state941 :=
  part state941 0x269 (by decide +kernel)

private def split943 := drop split940
private def state944 := pick split943
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch945 : Closed state944 :=
  part state944 0x78d84080f (by decide +kernel)

private def split946 := drop split943
private def state947 := pick split946
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch948 : Closed state947 :=
  part state947 0x289 (by decide +kernel)

private def split949 := drop split946
private def state950 := pick split949
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch951 : Closed state950 :=
  part state950 0x292 (by decide +kernel)

private def split952 := drop split949
private def state953 := pick split952
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch954 : Closed state953 :=
  part state953 0x2a1 (by decide +kernel)

private def split955 := drop split952
private def state956 := pick split955
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch957 : Closed state956 :=
  part state956 0x2c9 (by decide +kernel)

private def split958 := drop split955
private def state959 := pick split958
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch960 : Closed state959 :=
  part state959 0x2d2 (by decide +kernel)

private def split961 := drop split958
private def state962 := pick split961
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch963 : Closed state962 :=
  part state962 0x2e1 (by decide +kernel)

private def split964 := drop split961
private def state965 := pick split964
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch966 : Closed state965 :=
  part state965 0x19b184080f (by decide +kernel)

private def split967 := drop split964
private def state968 := pick split967
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch969 : Closed state968 :=
  part state968 0x61e064080fc3a0c8101f872070203f0e20e0407e1e064080fc3a0c8101f872070203f0e20e0407a205c03807 (by decide +kernel)

private def split970 := drop split967
private def state971 := pick split970
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch972 : Closed state971 :=
  part state971 0x61c41c080f (by decide +kernel)

private def split973 := drop split970
private def state974 := pick split973
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch975 : Closed state974 :=
  part state974 0x61c81c080f (by decide +kernel)

private def split976 := drop split973
private def state977 := pick split976
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch978 : Closed state977 :=
  part state977 0x61d064080f (by decide +kernel)

private def split979 := drop split976
private def state980 := pick split979
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch981 : Closed state980 :=
  part state980 0x61e064080f (by decide +kernel)

private def split982 := drop split979
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch770 : Closed state769 :=
  divide state769 7 (by decide +kernel)
    (step split771 branch773
    (step split880 branch882
    (step split883 branch885
    (step split886 branch888
    (step split889 branch891
    (step split892 branch894
    (step split895 branch897
    (step split898 branch900
    (step split901 branch903
    (step split904 branch906
    (step split907 branch909
    (step split910 branch912
    (step split913 branch915
    (step split916 branch918
    (step split919 branch921
    (step split922 branch924
    (step split925 branch927
    (step split928 branch930
    (step split931 branch933
    (step split934 branch936
    (step split937 branch939
    (step split940 branch942
    (step split943 branch945
    (step split946 branch948
    (step split949 branch951
    (step split952 branch954
    (step split955 branch957
    (step split958 branch960
    (step split961 branch963
    (step split964 branch966
    (step split967 branch969
    (step split970 branch972
    (step split973 branch975
    (step split976 branch978
    (step split979 branch981
    (endFork split982 (by decide +kernel)))))))))))))))))))))))))))))))))))))

private def split983 := drop split768
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch767 : Closed state766 :=
  divide state766 1025 (by decide +kernel)
    (step split768 branch770
    (endFork split983 (by decide +kernel)))

private def split984 := drop split765
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch764 : Closed state763 :=
  divide state763 883 (by decide +kernel)
    (step split765 branch767
    (endFork split984 (by decide +kernel)))

private def split985 := drop split762
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch761 : Closed start77 :=
  divide start77 309 (by decide +kernel)
    (step split762 branch764
    (endFork split985 (by decide +kernel)))

private def start78 := initial [1,2]
private def split987 := fork start78 8
private def state988 := pick split987
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch989 : Closed state988 :=
  part state988 0x387031a0e1c14644d8c0160054003801300070045005800d000e002c001c009400e001c001c0055014838e2604078e1c0a2a17081c3818d070e0a3226c600a802a001a00980038023002a00680068016000e004c006800e000e002c00380072425071a4c100f1a340c582e13170260807802600a40058025000e008c009801900160054003801300160034003800b000e001c4c9f0c128248b16062c2c5828a89c201e1803e070e06541c382948971804c00c80070026000e008a013001a001c00580038012801c0038003800aa029071c8c080f1c3814942c14387032a0e1c14a44b8c0250064003401300070046009400d000d002c001c009800d001c001c0058007000e484a0e3518201e34681930582d2e08c100f008c018800b004a001c01180230032002c00a80070026002c00680070016001c00391a3e1825049162c0c9858b0525130503c30e1c0cc8387053112a4009801900160054001c01140160034009800b0007002500580070007000d40520e5918101e58b02928582870e06641c382988952004a00c800a802a000e008c00a801a004a00580038013002a0038003800b000e001c90941caa30403ca9503260b0595a118201e0118031002600a40038023002600640118015000e004c009800d000e002c00380072347a304a0924c9819313260a4a260a070800fa1e3250203c3c62a0407870e06681524c5a070203c046006401180150046004c003800b00070025003800700070015001c00350148387054c09cb0f1928101e1e30d0203c387032c0ad252b038101e0230032008c00a80230026002c00680038012802c0038003800a800e001a80a41c382aa04c6078c54080f0f1868101e1c3818e05a919381c080f011801900460054011801300260034009800b00070025001c0054007000d40520e1c1590243400700810a700e9a28101e1cb450203c38705340a8a64d038201e0228032008a00a80228026000e008c0068016000e004c006800e000e002c00380072425070e069813a61d3450203c38e8a0407870e0a581594a96070403c045006401140150045004c001c01180150034001c0098015001c001c0058007000e484a0e1c0d5026503968a0407871d14080f0e1c14702d28d1c0e0807808a00c8022802a008a00980038023004a00680128016000e004c003800b000e001c90941c381b2048a800e010414d2c9a070403c0430062010c0148043004a001c011800b002a001c009800b001a001c0058007000e0e1da6094124387034a0e1c1524478d52c0e0807808600c4021802900860094003802300260064003801300260034003800b000e001c1c3acc12824870e06a41c382a888d21a381c100f010c01880430052010c01280070046008c00c8023002a001c00980070016001c0038387398250490e1c0d8838705611125025a0206007b (by decide +kernel)

private def split990 := drop split987
private def state991 := pick split990
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch992 : Closed state991 :=
  part state991 0x2c5818b0b160a2a270400d002c001c0098005802480340070007001600160052007000e0016003280a62c7130203c70e05190b64162c0c5858b051513820064016000d004c002c01280190038003400b000b002a0034007000b001a002c0039212c58d2608078d1a063416c8078401382c581930b160a4a26040150034001c0098005802480540070007001600160052007000e0016003280a62c7230203c70e05290ae5162c0c9858b0525130200a401a000d004c002c01280290038003400b000b002a0034007000b001a002c0039212c58d4608078d1a065415ca07842c581990b160a6225480150034003400b000580248034007001500160016005200d000e0016001a80a62cd230203cd1a05290ae5162c0cc858b053112a400a401a00190058002c0128019003800a400b000b002a0064007000b001a002c0039212c5994608079932065415cb1b2230403c0230062004c014800b004a004c00c800b002a008c009800b001a004c005800b000e468f26094124993032a264c14a44b940d9002745ca5204078b9464080f162c0ce029cd8b8160407809400d0025002c00940098007001600160052007000e001600320058006a0298b160a9813942e5290203c5ca1a04078b16065815a69560b0203c04a00680128016004a004c006800e000b00290068007000b0019002c0035014c58b0558096c1728c8101e2e50d0203c58b031c0b532a7058101e0250034009400b0025002600540070015001600160052005800c8016001a80a62c582b404768016010215202d5490203c59a9204078b160a7014d6c9c0b0403c049006801240160049004c002c012800d002c002c00a800d001c002c006800b000e484b162c0d3027485aa9204078b1d24080f162c14b02b2d32c160807809200d0024802c00920098005802500320070005801500320038005800d0016001c90962c581ac04ba0b3524080f163a48101e2c5828e05a596382c100f012401a004900580124013000b004a00a400e0029002c002c00a800b001a002c0039212c58b036808f5002c02082a2458b0346162c1514480932c160807808600c4021802900160094021802300260064005801500160034009800b0016001c2c5acc128248b1606a42c582a888d216382c100f010c01880430052002c01280430046008c00c800b002a008c009800b001a002c003858b39825049162c0d8858b05611125025b01e6009a (by decide +kernel)

private def split993 := drop split990
private def state994 := pick split993
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch995 : Closed state994 :=
  part state994 0x4c9818713260a1a278400d002c002c00a800980288034007000b001a0026006200b000e0026003280a858b028c85b19326061c4c9828689e1003200b000a802a002600a400c801c002a00680098019002a0038009800d0026002c909854a818d05b181c1006d9326064c4c982928981006400e000b002a002600a2019001c002c00680098018802c0038009800ca02a132c8c080f2c5814c42a949930326264c14944c08031007000540150013005200c400e00150034004c00c8015001c004c00680130016484c265518201e54a8199055281c1132606544c982948971806400e000d002c002600a200d001c00640068009801880340038009800aa02a13348c080f346814c42a94993032a264c14a44b8c0310070006401600130052006400e00310034004c00c8019001c004c00680130016484c266518201e64c8199055281b1806e93a4c4080f2748c8101e4c9819c053a29704c080f014801c00520058014801500160034004c00c4016001c004c006401300154054264c155026289d262040793a454080f264c0cd02a512b426040780a400e0029002c00a400a800d001c0026006200d000e00260032009800aa02a13260ab012d64e9190203c9d22a04079326063816a834e130203c052007001480160052005400c800e00320034004c00c40130019004c00550150993057008ad004c02042b409b2a20407933544080f264c14e029b153826080780a200e0028802c00a200a80098029002a00680098019002a0038009800d0026002c90984c981aa04c9136544080f265a88101e4c9829a054626684c100f014401c00510058014401500130052006400e0013003200640070013001a004c0059213099303580973266a88101e4cb510203c993051c0b4c1c7098201e028803800a200b0028802a002600a4018801c00620068009801900260034009800b2426132606e0116a009804105649326068c4c982a28901132606944c982a488f18e384c100f010c01880130052010c01280430046004c00c8023002a008c0098013001a004c005899339825049264c0d8899305611125025c01a600da (by decide +kernel)

private def split996 := drop split993
private def state997 := pick split996
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch998 : Closed state997 :=
  part state997 0x11a3030e468c14344f0802a006800980190023006100a800e00260034008c00c4026002c008c00a5015532605290ae3468c0c391a3050d13c200a401a00250064008c01880290038009400d00230032009400b0023002a008c009921352a5032a0ae30302015b468c0c591a30515138200c801c00260064008c0184032003800c800d0026002c008c00a40230025405564c814942c091a3031a468c14644d8c032007000a801a0023006100c800e0032003400a800b00230029008c0095015593205290ae3015c468c0c591a30515138200c401c00250064008c0188031003800c400d00230032009400b0023002a008c009921358b103260b02468c0c691a30519136300c401c00290068008c0188031003800c400d0023003200a400b0023002a008c009921358b1032a0ae3015c02a4478988101e8f1290203d1a303380a7532e118101e031003800c400d00310032004c00680118018804c005801180148046004a80aa8d182b2048523c4c4080f478928101e8d1819a054a95688c080f018801c006200680188019002a0038008c00c402a002c008c00a402300254055468c15a023ad1e2520407a3c494080f468c0cb02b546ac46040780c400e0031003400c400c8019001c006400680118018804600520118012a02aa3460ae01158011804085a8236584080f46ab08101e8d1829c05369a708c100f018401c00610068018401900230062009400d00230032009400b0023002a008c009921351a30364091246cb08101e8d3610203d1a305340a8d2cd118201e030803800c200d00308032004600c4014801c0046006401480160046005401180132426a34606d011e68d5610203d1a6c20407a3460a58159a396230403c0610070018401a00610064008c0188031003800c400d00230032008c00a80230026484d468c0dc022d002300820b49468c0d191a305451202468c0d291a3054911e3468c0d491a3055111a4025d0126015a (by decide +kernel)

private def split999 := drop split996
private def state1000 := pick split999
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1001 : Closed state1000 :=
  part state1000 0x21c3030e870c14344f0804a0068011801900430061012801600460054010c0144046004c010c0125015a346054909e3870c0c3a1c3050d13c2012401a00450064010c0188049005801140150043005201140130043004a010c0119213a2c5034a09e30202025b870c0c5a1c305151382014801c00460064010c0184052005801480150046004c010c012404300454056a5481514280a1c3031a870c14644d8c0520070012801a00430061014801600520054012801300430049010c0115015a952054909e3025c870c0c5a1c305151382014401c00450064010c0188051005801440150043005201140130043004a010c0119213a8d103460a02870c0c6a1c305191363014401c00490068010c0188051005801440150043005201240130043004a010c0119213a8d1034a09e3025c01a4336218101e031003800c400d00310032008c00a80218028808c009802180248086008a80ad0f1510203e1e2920407c38606b012ed0e182b2048515a90c080f018801c006200680188019004a0058010c014404a004c010c012404300454056878a88101f0f1450203e1c303540996870c15a023ac6cc86040780c400e0031003400c400c8029002c00a400a80218028808600920218022a02b43c524080f878a28101f0e181a604eb43860ae01158021804085a81ab10c100f018401c0061006801840190043006201140150043005201140130043004a010c0119213a1d2c20407c39584080f870c156025ba1c3036409122d5218201e030803800c200d00308032008600c4024802c008600a40248026008600940218023242743a584080f871b08101f0e182aa04c7438606d011e63a6430403c0610070018401a00610064010c01880510058014401500430052010c01280430046484e872b08101f0e3610203e1c3054c09ce870c0dc022d004300820b490125025a (by decide +kernel)

private def split1002 := drop split999
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch986 : Closed start78 :=
  divide start78 8 (by decide +kernel)
    (step split987 branch989
    (step split990 branch992
    (step split993 branch995
    (step split996 branch998
    (step split999 branch1001
    (endFork split1002 (by decide +kernel)))))))

private def start79 := initial [1,2,15]
private def split1004 := fork start79 188
private def state1005 := pick split1004
private def split1007 := fork state1005 32
private def state1008 := pick split1007
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1009 : Closed state1008 :=
  part state1008 0xc3c098101e4cb450203c9964a04078026010212204cb0b0203cb1605190b63c5c098201e4cac60403c9954c08078026010412124ca8b0403ca95031a0b63c5a058201e0098029001600940038023002600640058015000e004c009800d0026002c00380070b17a304a0921c3818d070e0a3226c6070401b6cb8130403c996460407962c0a62154ac78130203c995460807952a0664154b2b4230403c0230062004c01480070046004c00c8023002a001c0098013001a004c0058007000e468f4609412438703320e1c14c44a940e0997026080793348c080f346814c42a958f026040793328c100f32640cc82a96364460807804600c4009802900160094009801900160054011801300260034009800b0016001c8d1e4c128248b1606642c58298895281b1806ed2e04c100fa3c098101ea9c130403c0430062004c0148043004a010c01180130032001c0098013001a004c0058007000e264dc60941249930346264c15144809334260807808600c4009802900860094021802300260064005801500260034009800b0016001c4c9b4c12824932606944c982a488f18e384c100f010c01880130052010c01280430046004c00c8023002a008c0098013001a004c005899339825049264c0d8899305611125025c01a600da (by decide +kernel)

private def split1010 := drop split1007
private def state1011 := pick split1010
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1012 : Closed state1011 :=
  part state1011 0xa54814542e1193205150b84346814542e131702c0807802c010411d20870f02a040795688c080f0532b4320403e5684c08078146cad148100f95a230201f2a502aa04c7002a010211e0c78150203e54c0e0807804a00c800a802a000e008c00a801a004a00580038013002a003800a800b000e001c90941c3819a054a8094010417038b84a0403c03b697054080795a8c4080f2b50c8101e54a819c053a29d10c080f06056a610203cad4920407807b0054010413138b82a0403cad462040795a894080f468c0cd02a551a3056808eec5c150201e54e0b0203c02a00680128016004a004c002c012402a003800a800b002a0029002c006400b000d4853162c15a023b801500810ae0a3c0a8101f0f1450203e1ca8a0407c3860ad011dca96070403c045006400540150045004c011401180150034001c0098015001c00540058007000e484a2a540d1802a0082120165c150201f878150203c0a2802a00680068016000e004c00a800e002a002c00a800a401a001c0068006400e000d4853011401900150054011401300450046005400d0025002c00940098015001c005400592128a9503640915026c019600eb (by decide +kernel)

private def split1013 := drop split1010
private def state1014 := pick split1013
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1015 : Closed state1014 :=
  part state1014 0x14a9028c85b232640a3216c98b81a0403c01a008209092c581590242810e1e064080f32e118101e0a6364640807c6c8a8100f026d8d9290201f1b24a0403e3460558096e0064020424418f0320407c6982c100f00a401a00190058002c0128019003800a400b000b002a00640070019001a002c0039212c58b03380a75011802082d871708c08078086d2e098100f336188101e64c819a054a25c90c080f06066c610203ccd88a0407808b004c010412d38b8260403ccd862040799b0a4080f468c0ce029d51a30564090ec5c130201e64e070203c026006401180150046004c001c01140260034009800b00260025001c003501483870564090e006402042c028f0320407c3c524080f871a48101f0e182b2048726582c100f012401a0019005801240130049004a006400e000b002a00640070019001a002c0039212cc99034a0098020847859704c0807e1e064080f026b009801900160054003801300260034009800b002600250058007000e000d4052012401a0019005801240130049004a006400e0029002c00a400a8019001c00640069212cc99036808f5028c0176010a (by decide +kernel)

private def split1016 := drop split1013
private def state1017 := pick split1016
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1018 : Closed state1017 :=
  part state1017 0x295205310aa465c250201e019004104e49a340a98139458b02a604e502165c230201ec5c230203c04600820aa163c218101ec5c0b0203e346054900c4020447818b84a0407814900e5b1e0a4080f027363c248101ec78450203d8b103261c3814944c158b1032a1c3814a44b958b2a20407806400e0019001c006400680190018801c003850a8018804084e831e08c080f003802082a858f0860407b1702c080f012801a004a00580038013004a0049003800b000b00290038007000e000d40531c381524031008111e063c128101e0524c78430203d8b40e0407808c00c8023002a001c00980230022801c00580038012801c00380070006a0290e1c0a8a0188040890031e0a4080f027301ce01ca (by decide +kernel)

private def split1019 := drop split1016
private def state1020 := pick split1019
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1021 : Closed state1020 :=
  part state1020 0x14688199055251a206681525468819c053980a200e0030803400c200c8030803100a200b0028802a00a200a4709d87081a9162c0aa223480695478290203e8f04a0407d1e08c080f0514b8260403e8d8860407804c01041343478230203e8d8160407a64c0a520288040897051b114080f019202cba3c248101e02e746881a30e1c0a8a240d46881a50e1c0a9223cc029003800a400b0029002a00a400a2007000e142a51e10c080f0038020826868f0460407d1b02c080f00a801a000e004c002c012402a0038003800b002a00290038007000e000d40531c3814a4051008112e0a3c228101e0325478230203e8d40e0407804c00c80070026000e008a013001a001c00580130012801c00380070006a0290e1c0a4a0288040898051e124080f017302cd02ca (by decide +kernel)

private def split1022 := drop split1019
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1006 : Closed state1005 :=
  divide state1005 32 (by decide +kernel)
    (step split1007 branch1009
    (step split1010 branch1012
    (step split1013 branch1015
    (step split1016 branch1018
    (step split1019 branch1021
    (endFork split1022 (by decide +kernel)))))))

private def split1023 := drop split1004
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1003 : Closed start79 :=
  divide start79 188 (by decide +kernel)
    (step split1004 branch1006
    (endFork split1023 (by decide +kernel)))

private def start80 := initial [1,2,29]
private def split1025 := fork start80 301
private def state1026 := pick split1025
private def split1028 := fork state1026 8
private def state1029 := pick split1028
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1030 : Closed state1029 :=
  part state1029 0xc5a070201f8b2070403c0150054003401300070046005400d000d002c001c009800d001c001c0058007000e484a0e3498201e346818b05c262d02c100f03c3007cc5c130201f8b4260403c01f51e20e0407e2c40a4a160a1e3510203c0620070018801a006200640188018404a005801180150046004c0128012400700454856c5c230201e1e3610203c3c6a20407805b62c40a9813961e3490203c0620070018801a006200640188018405200580118015005200510118013000700454856c5a230201e1e3610203c3c6920407807b62c40aa813198b8460403f1688c0807874d84080f0e9988101e1d3290203c3c64a04078280f1918101f8b102928582803f000e010214e10f1070203f16205450a06007b (by decide +kernel)

private def split1031 := drop split1028
private def state1032 := pick split1031
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1033 : Closed state1032 :=
  part state1032 0x18b20e0403f168160807803200b000680260016009400c801c001a00580058015001a0038005800d0016001c90962c6930403c68d031a0b6403c2009cc5c150201f8b22a0403c02751e2160407e2c40a5215ca2e5510203c0620070018801a006200640188018404a00580118015004a004c002c012404600454856c5c250201e2e5610203c5caa20407805b62c40a9813942e5450203c0620070018801a006200640188018404a00580148015005200510128013000b00494856c59250201e2e5610203c5ca8a0407808b62c40ab012d98b84a0403f1649408078b5584080f16a988101e2e5290203c5aa4a0407828172918101f8b102948572804f0016010215210f10b0203f162054909e6009a (by decide +kernel)

private def split1034 := drop split1031
private def state1035 := pick split1034
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1036 : Closed state1035 :=
  part state1035 0x31642c0807e2e04c100f006401600150054004c01480190038005400d0013003200540070013001a004c00592130a95031a0b63038200dbc5a190201f8b2320403c03751e2260407e2c40a62154a4e9490203c0620070018801a006200640188018405200580148015001300510118013004600454856c5a290201e4e9610203c9d2920407807b62c40aa813144e9450203c0620070018801a006200640188018405200580148015001300510128013004a00494856c59290201e4e9610203c9d28a0407808b62c40ab012d78b4520403f164a40807936584080f274988101e4d9290203c9b24a0407828274918101f8b102988552806f0026010215a10f1130203f162055109a600da (by decide +kernel)

private def split1037 := drop split1034
private def state1038 := pick split1037
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1039 : Closed state1038 :=
  part state1038 0x18801c0062006801880190062006100a800e00260034008c00c402a002c008c00a402300255055c58814942c08056f16205290ae3468c0d4b162055111a4018801c0062006801880190062006100c800e00320034008c00c40230029008c0095215716205310aa4468c0d1b16205451202018801c00620068018801900620061009800d00230031009800b00230029008c0095215716205250b02468c0d2b162054911e3018801c0062006801880190062006100a800e0023003100a800b00230029008c0095215716205290ae3468c0d4b162055111a4018801c0062006801880190062006100c800e00320034008c00c40230029008c0095215716205310aa4015e015a (by decide +kernel)

private def split1040 := drop split1037
private def state1041 := pick split1040
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1042 : Closed state1041 :=
  part state1041 0x18801c00620068018801900620061012801600460054010c014404a004c010c012404300455056c58815142808096f162054909e3870c0ccb162053112a4018801c00620068018801900620061014801600520054010c01440430049010c0115215b162055109a4870c0c9b16205251302018801c00620068018801900620061011801500430051011801300430049010c0115215b16205450a02870c0cab162052912e3018801c00620068018801900620061012801600430051012801300430049010c0115215b162054909e3870c0ccb162053112a4018801c00620068018801900620061014801600520054010c01440430049010c0115215b162055109a4025d025a (by decide +kernel)

private def split1043 := drop split1040
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1027 : Closed state1026 :=
  divide state1026 8 (by decide +kernel)
    (step split1028 branch1030
    (step split1031 branch1033
    (step split1034 branch1036
    (step split1037 branch1039
    (step split1040 branch1042
    (endFork split1043 (by decide +kernel)))))))

private def split1044 := drop split1025
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1024 : Closed start80 :=
  divide start80 301 (by decide +kernel)
    (step split1025 branch1027
    (endFork split1044 (by decide +kernel)))

private def start81 := initial [1,2,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1045 : Closed start81 :=
  part start81 0xcb8430403c0490068011401900430062012401600450054010c0148045004c010c01280430046484e026b870c0d30274d56886080780a200e00228032008600c4028802c008a00a80218029008a009802180250086008c909d0e181aa04ca1ab10c100f018401c0061006801140190043006201140150043005201140130043004a010c0119213a1c303640915010c020829a52e486040780a400e00250034008600c2025002c00a400a802180288094009802180248086008a90ad0e182ac04b643a584080f872b08101f0e182ac04b743a514080f872a28101f0e182ac04b7438606c8122d0e182ac04b595a90c080f018801c004a0068018801900430061012801600430051012801300430049010c0115215a1c3056808ed878a88101f0e5510203e1c3056808ee878a28101f0e5450203e1c3056808ee870c0d50265a1c3056808eb1b3218101e029003800c400d00310032008600c2029002c00a400a80218028808600920218022a42b43860ae0115b0f1490203e1d2920407c3860ae0115d0f1450203e1d28a0407c3860ae0115d0e181a604eb43860ae011580218031008600a402180250086008c009801900160054003801300260034003800b000e001d0e1f0c12c24c386061d0e1828689e1803e4386062d0e1828a89c21ab10c100f010c01880430052010c01280430046008c00c8023002a001c00980070016001c003a1c3b1825049870c0c9a1c30525130565c218201e0218031008600a402180250086008c0058015000e004c005800d000e002c00380074387c304a0930e1818743860a1a2786ab4430403c0430062010c0148043004a010c01180130032001c0098013001a001c0058007000e870f460941261c30316870c14544e10d58860807808600c40218029008600940218023004600640118015000e004c003800b000e001d0e1d8c12824c386064d0e182928982803f003d8100226 (by decide +kernel)

private def start82 := initial [1,2,31]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1046 : Closed start82 :=
  part start82 0x13d (by decide +kernel)

private def start83 := initial [1,2,61]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1047 : Closed start83 :=
  part start83 0x22e (by decide +kernel)

private def start84 := initial [1,2,124]
private def split1049 := fork start84 8
private def state1050 := pick split1049
private def split1052 := fork state1050 123
private def state1053 := pick split1052
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1054 : Closed state1053 :=
  part state1053 0x3c64a0407878c54080f0e1c0cd02a498f09204078300f1b08101e1e3510203c02d8387054c09cb0f1928101e1e30d0203c387032c0ad253a288101e0c03c6c20407878d24080f00f60e1c155026303c62a0407878c34080f0e1c0c702d48cd8c204078300f1a88101e1e3490203c05d83870564090d001c020429c03a68a0407872d14080f0e1c14d02a29970940807878c34080f0621e2e20403c3c5a408078057070e069813a61d3450203c38e8a0407870e0a581594ab4520403c3c62a04078310f1710201e1e2ca0403c03b8387035409940e5a28101e1c7450203c387051c0b4a356310201e1e3250203c18878b48100f0f1650201e02dc1c381b2048a800e010414d2c9a070403c0430062010c0148043004a001c011800b002a001c009800b001a001c0058007000e0e1da6094124387034a0e1c1524478d52c0e0807808600c4021802900860094003802300260064003801300260034003800b000e001c1c3acc12824870e06a41c382a888d21a381c100f010c01880430052010c01280070046008c00c8023002a001c00980070016001c0038387398250490e1c0d8838705611125025a0206 (by decide +kernel)

private def split1055 := drop split1052
private def state1056 := pick split1055
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1057 : Closed state1056 :=
  part state1056 0x3a65204078180e3a48101e1c7190203c007008109700e3918101e38702928582874aa8100f0e3928101e06438d940807871a68100f001c020825a438d4608078d1a064c160b4b8230403c0230062002c01280070046008c00c800b002a001c009800b001a001c0058007000e468f8609412458b0326162c14944c140f0c396a20407872d44080f0e9988101e080396320407800e010212e01cb230203cb1605250b050e5690201e1cad20403c3a5640807872c94080f0421ca9a0403c007008209690e5518201e54a81930582cad08c100f008c01880130052001c01180130032008c00a80070026004c00680070016001c00391a3d1825049264c0c98993052513050384007d (by decide +kernel)

private def split1058 := drop split1055
private def state1059 := pick split1058
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1060 : Closed state1059 :=
  part state1059 0xe58c8101e06038e920407871ca4080f001c020423c038e2604078e1c0a2a17081ca9a0403c38e2a04078190e3650201e1c6aa0403c007008208e90e3498201e346818b05c262e04c100f004c014800b004a001c01180130032002c00a80070026002c00680070016001c0038993e1825049162c0c5858b0515138403c3007c (by decide +kernel)

private def split1061 := drop split1058
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1051 : Closed state1050 :=
  divide state1050 123 (by decide +kernel)
    (step split1052 branch1054
    (step split1055 branch1057
    (step split1058 branch1060
    (endFork split1061 (by decide +kernel)))))

private def split1062 := drop split1049
private def state1063 := pick split1062
private def split1065 := fork state1063 154
private def state1066 := pick split1065
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1067 : Closed state1066 :=
  part state1066 0x5ca5204078b9464080f162c0ce029cc58e8a04078b9434080f0202c582a604e50b94a4080f172868101e2c581960569a5c944080f0602e5610203c5ca8a0407808b0b160ab012d82e5190203c5ca1a04078b16063816a656a610203c180b9544080f172a28101e032c2c582b404768016010215202d5490203c59a9204078b160a7014d62c6c60403c58e920407811162c0d3027485aa9204078b1d24080f162c14b02b2d364a408078b9464080f0622e4e20403c5c98c080780870b1606b012e82cd490203c58e9204078b160a3816965aa620403c5ca520407831172690201e2e4c60403c063858b036808f5002c02082a2458b0346162c1514480932c160807808600c4021802900160094021802300260064005801500160034009800b0016001c2c5acc128248b1606a42c582a888d216382c100f010c01880430052002c01280430046008c00c800b002a008c009800b001a002c003858b39825049162c0d8858b05611125025b01e6 (by decide +kernel)

private def split1068 := drop split1065
private def state1069 := pick split1068
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1070 : Closed state1069 :=
  part state1069 0xb5494080f0202c7450203c58e2a04078016010213202c7230203c70e05290ae516a530201e2c7290203c088b1b18100f1634b0201e005804104c48b1a8c100f1a340ca82b940f0859aa204078b3544080f16a988101e08059a2a04078016010213202cd230203cd1a05290ae5166690201e2ccd20403c5a96408078b34a4080f0422cc960403c00b00820989166518201e64c81950572c6c88c100f008c01880130052002c01280130032002c00a80230026002c00680130016002c00391a3c9825049264c0ca8993052912e50364009d (by decide +kernel)

private def split1071 := drop split1068
private def state1072 := pick split1071
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1073 : Closed state1072 :=
  part state1072 0x2cd150203c080b1d14080f163928101e005804084880b1c4c080f1c3814642d905992c08078b1c64080f0222c6c60403c58d4c08078016010412122c6930403c68d031a0b6403c2009c (by decide +kernel)

private def split1074 := drop split1071
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1064 : Closed state1063 :=
  divide state1063 154 (by decide +kernel)
    (step split1065 branch1067
    (step split1068 branch1070
    (step split1071 branch1073
    (endFork split1074 (by decide +kernel)))))

private def split1075 := drop split1062
private def state1076 := pick split1075
private def split1078 := fork state1076 218
private def state1079 := pick split1078
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1080 : Closed state1079 :=
  part state1079 0x13a4c4080f2748c8101e4c9819c053a132d14080f2748a8101e0409930554098a274988101e4e9150203c99303340a944b9248101e0c09d2c2040793a514080f0116264c156025ac9d232040793a454080f264c0c702d506ccc20407830274a48101e4e9450203c0758993057008ad004c02042b409b2a20407933544080f264c14e029b09958c0807932d44080f0224c981aa04c9136544080f265a88101e4c9829a054613a464080f4d9250201e0c49d1c4080793a318100f010e264c0d6025cc99aa20407932d44080f264c14702d3074cc4080793a4c4080f0624e8ca0403c9d18c080780e7132606e0116a009804105649326068c4c982a28901132606944c982a488f18e384c100f010c01880130052010c01280430046004c00c8023002a008c0098013001a004c005899339825049264c0d8899305611125025c01a6 (by decide +kernel)

private def split1081 := drop split1078
private def state1082 := pick split1081
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1083 : Closed state1082 :=
  part state1082 0x26c928101e0409968a0407932c34080f004c02042740996460407962c0a62154a4d8a60403c996620407811265630201e4ca8e0403c013008209c9265518201e54a8199055281c1133524080f266a48101e4d9290203c0c133434080f004c0204274099a4604079a340a62154a4ccca0403c9999408079362a8100f266988101e0649991c08078026010413924cca30403cc9903320aa5036300dd (by decide +kernel)

private def split1084 := drop split1081
private def state1085 := pick split1084
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1086 : Closed state1085 :=
  part state1085 0x133434080f0204cb450203c9964a040780260102122058b028c85b1932c64080f266470201e0449958c0807932a98100f004c02082424a95031a0b63038200db (by decide +kernel)

private def split1087 := drop split1084
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1077 : Closed state1076 :=
  divide state1076 218 (by decide +kernel)
    (step split1078 branch1080
    (step split1081 branch1083
    (step split1084 branch1086
    (endFork split1087 (by decide +kernel)))))

private def split1088 := drop split1075
private def state1089 := pick split1088
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1090 : Closed state1089 :=
  part state1089 0x8d50d0203c08234d14080f4698a8101e011804084c8264c0a5215c68d3290203d1a91c0807811469630201e8d2960403c023008209894a940ca82b8c0c08056d1b2a20407a36544080f4698a8101e0811b23204078046010212e0c9902928581236544080f46ca88101e8d5190203c10236454080f008c0204264193205290ae3015c46c690201e8d8d20403d1b24a0407a34a58100f0428d89a0403c0230082096962c40c982c091b1a40807a36348100f46c948101e8d49a0403c10a36258100f008c020826258b1032a0ae3015c02a4478988101e8f1290203d1a303380a75469a28101e8f1250203c0823460ac812148f1310203d1e24a0407a3460668152a56a490203c1823c544080f478a28101e032c8d182b40475a3c4a4080f478928101e8d18196056a8d9944080f0608f1490203d1e28a040780eb23460ae01158011804085a8236584080f46ab08101e8d1829c0536a34b18100f469b08101e0451a30364091246cb08101e8d3610203d1a305340a8d478948101e5aa4a0403c18a3c348100f478630201e031c8d181b40479a35584080f469b08101e8d182960566a3c4c4080f1d3290201e0c51e1940807a3c318100f01ce468c0dc022d002300820b49468c0d191a305451202468c0d291a3054911e3468c0d491a3055111a4025d0126015a (by decide +kernel)

private def split1091 := drop split1088
private def state1092 := pick split1091
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1093 : Closed state1092 :=
  part state1092 0x10e50d0203c08438c94080f8718a8101e02180408548468c0a9213c70e3490203e1c91c0807811871530201f0e2960403c04300820a898b140d28278c0808096e1d2620407c3a4c4080f8718a8101e0821d23204078086010214e14a902a2850143a4c4080f874988101f0e5190203c1043a454080f010c02042a42952054909e3025c874590201f0e9450203e1d1640807c38a58100f0430e89a0403c04300820a69a3440d18280a1d1640807c3a524080f874590201f0e49a0403c10c3a258100f010c02082a268d1034a09e3025c01a4878a28101f0e3250203c0843c544080f878a48101f0e181ac04bb43860ac8121455a290203c1443c4c4080f878928101e052b0f1510203e1e28a0407c38606a8132d0e182b404758d58c4080f0510f1290203e1e24a0407816ac3c524080f878a28101f0e181a604eb43860ae01158021804085a8438d84080f871530201e0461d2c20407c39584080f870c156025ba1c303640912878a48101e59a2a0403c14c3c2c8100f878530201e051b0e9610203e1c6c20407c3860aa8131d0e181b40479c3c544080f1cb190201e0a61e1540807c3c298100f02cd872b08101f0e3610203e1c3054c09ce870c0dc022d004300820b490125025a (by decide +kernel)

private def split1094 := drop split1091
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1048 : Closed start84 :=
  divide start84 8 (by decide +kernel)
    (step split1049 branch1051
    (step split1062 branch1064
    (step split1075 branch1077
    (step split1088 branch1090
    (step split1091 branch1093
    (endFork split1094 (by decide +kernel)))))))

private def start85 := initial [1,2,63]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1095 : Closed start85 :=
  part start85 0x23e (by decide +kernel)

private def start86 := initial [1,2,125]
private def split1097 := fork start86 8
private def state1098 := pick split1097
private def split1100 := fork state1098 123
private def state1101 := pick split1100
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1102 : Closed state1101 :=
  part state1101 0x1e3250203c3c62a0407870e066815251b2070403e3540e0807c6981c100f1cb038201e38e070403c007004600c400d00070026001c0058007000e284a0f1b08101e1e3510203c02d8387054c09cb0f1928101e1e30d0203c387032c0ad28d9038201f1aa070403e34c0e080796681c100f2c7038201e0038023005200580038013000e002c00380071425078d84080f0f1a48101e01ec1c382aa04c6078c54080f0f1868101e1c3818e05a946c81c100f8d5038201f1a6070403d3340e0807a6581c100f001c01180070026006400700070016001c0038a1283c6a20407878d24080f01760e1c1590243400700810a700e9a28101e1cb450203c38705340a8a64d038201e0228032008a00a80228026000e008c0068016000e004c006800e000e002c00380072425070e069813a61d3450203c38e8a0407870e0a581594a96070403c045006401140150045004c001c01180150034001c0098015001c001c0058007000e484a0e1c0d5026503968a0407871d14080f0e1c14702d28d1c0e0807808a00c8022802a008a00980038023004a00680128016000e004c003800b000e001c90941c381b2048a800e010414d2c9a070403c0430062010c0148043004a001c011800b002a001c009800b001a001c0058007000e0e1da6094124387034a0e1c1524478d52c0e0807808600c4021802900860094003802300260064003801300260034003800b000e001c1c3acc12824870e06a41c382a888d21a381c100f010c01880430052010c01280070046008c00c8023002a001c00980070016001c0038387398250490e1c0d8838705611125025a0206 (by decide +kernel)

private def split1103 := drop split1100
private def state1104 := pick split1103
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1105 : Closed state1104 :=
  part state1104 0x13340e0807b2e098100f1c7038201e6ac0e0403c0510070014401600510054014401480070016284c0e3a48101e1c7190203c007008109700e3918101e38702928582870e06541c382948971804a00c80068026000e008c012801a001a00580038013001a0038003800b000e001c90941c6a30403c68d03260b05a5c118201e0118031001600940038023004600640058015000e004c005800d000e002c00380072347c304a0922c581930b160a4a260a07861cb510203d32c0e0807aad098100f2c7038201e6ac160403c049006801240160049004c01240128007000e284b0e58c8101e003804084b8072c8c080f2c5814942c1438703320e1c14c44a900250064005401500070046005400d0025002c001c0098015001c001c0058007000e484a0e5518201e54a81930582cad08c100f008c01880130052001c01180130032008c00a80070026004c00680070016001c00391a3d1825049264c0c98993052513050384007d (by decide +kernel)

private def split1106 := drop split1103
private def state1107 := pick split1106
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1108 : Closed state1107 :=
  part state1107 0x59a070403d9702c08078e581c100f55a070201e030803800c200d0030803200c200c400380131426871d24080f0e3948101e00380408478071c4c080f1c3814542e10387031a0e1c14644d8c0150054003401300070046005400d000d002c001c009800d001c001c0058007000e484a0e3498201e346818b05c262e04c100f004c014800b004a001c01180130032002c00a80070026002c00680070016001c0038993e1825049162c0c5858b0515138403c3007c (by decide +kernel)

private def split1109 := drop split1106
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1099 : Closed state1098 :=
  divide state1098 123 (by decide +kernel)
    (step split1100 branch1102
    (step split1103 branch1105
    (step split1106 branch1108
    (endFork split1109 (by decide +kernel)))))

private def split1110 := drop split1097
private def state1111 := pick split1110
private def split1113 := fork state1111 154
private def state1114 := pick split1113
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1115 : Closed state1114 :=
  part state1114 0x5ca5204078b9464080f162c0ce029ce568160807cab02c100f953058201e3960b0403c71c16080780160094018801c00160054005800d0016001c50962e5610203c5caa20407805b0b160a9813942e5290203c5ca1a04078b16065815a71b24a0403d2a6160407966868100f163928101e0445cac204078b9514080f0116162c156025b05ca3204078b9434080f162c0c702d4e354940807a668a8100f2a5858101e2c7150203c088b9544080f172a28101e032c2c582b404768016010215202d5490203c59a9204078b160a7014d6c9c0b0403c049006801240160049004c002c012800d002c002c00a800d001c002c006800b000e484b162c0d3027485aa9204078b1d24080f162c14b02b2d32c160807809200d0024802c00920098005802500320070005801500320038005800d0016001c90962c581ac04ba0b3524080f163a48101e2c5828e05a596382c100f012401a004900580124013000b004a00a400e0029002c002c00a800b001a002c0039212c58b036808f5002c02082a2458b0346162c1514480932c160807808600c4021802900160094021802300260064005801500160034009800b0016001c2c5acc128248b1606a42c582a888d216382c100f010c01880430052002c01280430046008c00c800b002a008c009800b001a002c003858b39825049162c0d8858b05611125025b01e6 (by decide +kernel)

private def split1116 := drop split1113
private def state1117 := pick split1116
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1118 : Closed state1117 :=
  part state1117 0x2a702c100f65c150201e38e0b0403cb541c080780a200e0028802c00a200a802880290016003450982c7450203c58e2a04078016010213202c7230203c70e05290ae5162c0c9858b0525130200a401a000d004c002c01280290038003400b000b002a0034007000b001a002c0039212c58d4608078d1a065415ca07842cd510203d52c160807a6c8a8100f347058201e5aa1a0403c045006401140150045004c0114011800b000e284a1668a8101e005804084c80b348c080f346814a42b9458b0332162c14c44a9002900680064016000b004a006400e0029002c002c00a8019001c002c006800b000e484b166518201e64c81950572c6c88c100f008c01880130052002c01280130032002c00a80230026002c00680130016002c00391a3c9825049264c0ca8993052912e50364009d (by decide +kernel)

private def split1119 := drop split1116
private def state1120 := pick split1119
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1121 : Closed state1120 :=
  part state1120 0xd38160807b2e068100f1cb058201e9b20e0403c0610070018401a006100640184018800b002a284d163a28101e2c7250203c00b00810910163898101e387028c85b20b16062c2c5828a89c1003200b000680260016009400c801c001a00580058015001a0038005800d0016001c90962c6930403c68d031a0b6403c2009c (by decide +kernel)

private def split1122 := drop split1119
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1112 : Closed state1111 :=
  divide state1111 154 (by decide +kernel)
    (step split1113 branch1115
    (step split1116 branch1118
    (step split1119 branch1121
    (endFork split1122 (by decide +kernel)))))

private def split1123 := drop split1110
private def state1124 := pick split1123
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1125 : Closed state1124 :=
  part state1124 0x69c130403cb34260807aad068100f4d90b0201e030803800c200d0030803200c200c400980191426932d14080f265928101e00980408488162c0a3216c64c9818713260a1a278400c802c002a00a800980290032007000a801a0026006400a800e00260034009800b2426152a063416c6070401b6c9c130403d56864080796384c100f1d30b0201e0248034009200b0024802600920094009800d1425932d14080f265868101e009804084e8132c8c080f2c5814c42a949930326264c14944c08031007000540150013005200c400e00150034004c00c8015001c004c00680130016484c265518201e54a8199055281c1133524080f64d098201e9b2320403cd1c2608078e9868100f011401900450054011401300450046004c0058a12899a1a04078026010213a04cd230203cd1a05310aa5264c0ca8993052912e300c401c00190058004c0148019003800c400d0013003200640070013001a004c0059213099946080799320664154a06c601ba4e9310203c9d23204079326067014e92b4520403d4aa2604079334a4080f1cb0b0201e0649d2c2040793a524080f00f6264c155026289d262040793a454080f264c0cd02a52364a40807a54c4c080f265928101e3961a0403c0893a584080f274a28101e022c4c982ac04b593a464080f2748a8101e4c9818e05aa469948100f4cb190201e4cb0d0203c68e260407811274a48101e4e9450203c0758993057008ad004c02042b409b2a20407933544080f264c14e029b153826080780a200e0028802c00a200a80098029002a00680098019002a0038009800d0026002c90984c981aa04c9136544080f265a88101e4c9829a054626684c100f014401c00510058014401500130052006400e0013003200640070013001a004c0059213099303580973266a88101e4cb510203c993051c0b4c1c7098201e028803800a200b0028802a002600a4018801c00620068009801900260034009800b2426132606e0116a009804105649326068c4c982a28901132606944c982a488f18e384c100f010c01880130052010c01280430046004c00c8023002a008c0098013001a004c005899339825049264c0d8899305611125025c01a600da (by decide +kernel)

private def split1126 := drop split1123
private def state1127 := pick split1126
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1128 : Closed state1127 :=
  part state1127 0x1538460807a6688c100f356150201e5aa260403c0510070014401600510054014401480230032284c469a28101e8d3150203c023008109904c9814a42b8d1a3030e468c14344f08029006800940190023006200a400e00250034008c00c8025002c008c00a80230026484d4a940ca82b8c0c08056d1b2a20407b2708c100f4cb118201e6ac320403c74c4c0807809200d0024802c0092009802480250046005450968d9190203c0230081097064c814942c091b2a20407b2688c100f54b118201e5aa320403c74c540807808a00c8022802a008a009802280230046004c50948d9150203c0230081099064c814a42b8c05711a30316468c14544e08031007000940190023006200c400e00310034008c00c8025002c008c00a80230026484d62c40c982c091a3031a468c14644d8c031007000a401a0023006200c400e00310034008c00c8029002c008c00a80230026484d62c40ca82b8c05700a911e2620407a3c4a4080f468c0ce029d6558c40807a35464080f326918101e38e260403c0ca3c544080f478a48101e02ec8d182b2048523c4c4080f478928101e8d1819a054ac6a988100f4698a8101e54b230203c71c540807811478a88101e8f1450203c06591a3056808eb478948101e8f1250203d1a3032c0ad58d3310201e8d30d0203cb1c6408078d1c8c080f0228f1490203d1e28a040780eb23460ae01158011804085a8236584080f46ab08101e8d1829c05369a708c100f018401c00610068018401900230062009400d00230032009400b0023002a008c009921351a30364091246cb08101e8d3610203d1a305340a8d2cd118201e030803800c200d00308032004600c4014801c0046006401480160046005401180132426a34606d011e68d5610203d1a6c20407a3460a58159a396230403c0610070018401a00610064008c0188031003800c400d00230032008c00a80230026484d468c0dc022d002300820b49468c0d191a305451202468c0d291a3054911e3468c0d491a3055111a4025d0126015a (by decide +kernel)

private def split1129 := drop split1126
private def state1130 := pick split1129
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1131 : Closed state1130 :=
  part state1130 0x2558860807c6a90c100f34e250201e59a460403c0310070010c0148031003800c400d00310032284c871928101f0e3150203c04300810a908d181524278e1c3030e870c14344f080490068011401900430062012401600450054010c0148045004c010c01280430046484e8b140d28278c0808096e1d2620407d2b10c100f8d3218201e69c520403c72c8c0807805200d002180250052007001480160052005450970e9190203c04300810a70a5481514280a1d2620407d2a90c100f953218201e59a520403c72c940807804a00c80218023004a00680128016004a004c50950e9150203c04300810a90a5481524278c09721c30316870c14544e080510070011401900430062014401600510054010c0148045004c010c01280430046484ea3440d18280a1c3031a870c14644d8c0510070012401a00430062014401600510054010c0148049004c010c01280430046484ea3440d28278c097006921ca320407aa7188100f326a18101e38e460403c0cc3c4c4080f878948101e04eb0f1510203e1e2920407c38606b012ed0e182b20485438c54080f4cd310201e54b430203c71c940807811878988101f0f1250203c0a561e2a20407c3c514080f870c0d50265a1c3056808eb871868101e996620403cb1ca408078d1d0c080f0230f1290203e1e24a0407816ac3c524080f878a28101f0e181a604eb43860ae01158021804085a81ab10c100f018401c0061006801840190043006201140150043005201140130043004a010c0119213a1d2c20407c39584080f870c156025ba1c3036409122d5218201e030803800c200d00308032008600c4024802c008600a40248026008600940218023242743a584080f871b08101f0e182aa04c7438606d011e63a6430403c0610070018401a00610064010c01880510058014401500430052010c01280430046484e872b08101f0e3610203e1c3054c09ce870c0dc022d004300820b490125025a (by decide +kernel)

private def split1132 := drop split1129
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1096 : Closed start86 :=
  divide start86 8 (by decide +kernel)
    (step split1097 branch1099
    (step split1110 branch1112
    (step split1123 branch1125
    (step split1126 branch1128
    (step split1129 branch1131
    (endFork split1132 (by decide +kernel)))))))

private def start87 := initial [1,2,15,15]
private def split1134 := fork start87 188
private def state1135 := pick split1134
private def split1137 := fork state1135 32
private def state1138 := pick split1137
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1139 : Closed state1138 :=
  part state1138 0xc3c098101e4cb450203c9964a04078026010212204cb0b0203cb1605190b63c5c098201e4cac60403c9954c08078026010412124ca8b0403ca95031a0b63c5a058201e0098029001600940038023002600640058015000e004c009800d0026002c00380070b17a304a0921c3818d070e0a3226c6070401b6cb8130403c996460407962c0a62154ac78130203c995460807952a0664154b2b4230403c0230062004c01480070046004c00c8023002a001c0098013001a004c0058007000e468f4609412438703320e1c14c44a940e0997026080793348c080f346814c42a958f026040793328c100f32640cc82a96364460807804600c4009802900160094009801900160054011801300260034009800b0016001c8d1e4c128248b1606642c58298895281b1806ed2e04c100fa3c098101ea9c130403c0430062004c0148043004a010c01180130032001c0098013001a004c0058007000e264dc60941249930346264c15144809334260807808600c4009802900860094021802300260064005801500260034009800b0016001c4c9b4c12824932606944c982a488f18e384c100f010c01880130052010c01280430046004c00c8023002a008c0098013001a004c005899339825049264c0d8899305611125025c01a600da (by decide +kernel)

private def split1140 := drop split1137
private def state1141 := pick split1140
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1142 : Closed state1141 :=
  part state1141 0xa54814542e1193205150b84346814542e131702c0807802c010411d20870f02a040782995a190201f2b4260403c0a36568a40807cad118100f952815502638015008108f063c0a8101f2a6070403c0250064005401500070046005400d0025002c001c0098015001c00540058007000e484a0e1c0cd02a5404a00820b81c5c250201e01db4b82a0403cad462040795a864080f2a540ce029d01815a984080f2b5248101e01ec015004104c4e2e0a8100f2b5188101e56a250203d1a303340a95468c15a023bb17054080795382c080f00a801a004a00580128013000b004900a800e002a002c00a800a400b0019002c0035214c58b056808ee005402042b828f02a0407c3c514080f872a28101f0e182b404772a581c100f011401900150054011401300450046005400d00070026005400700150016001c00392128a95034600a802084805970540807e1e054080f0053011401900150054011401300450046005400d0025002c00940098015001c005400592128a9503640915026c019600eb (by decide +kernel)

private def split1143 := drop split1140
private def state1144 := pick split1143
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1145 : Closed state1144 :=
  part state1144 0x52a40a3216c8c99028c85b262e068100f006802082424b160564090a043878190203c14c6c8c8100f8d9150201e04db1b2520403e364940807c68c0ab012dc00c8040848831e064080f8d3058201e0148034003200b000580250032007001480160016005400c800e00320034005800724258b16067014ea023004105b0e2e118100f010da5c130201e66c310203cc9903340a9406066c610203ccd88a0407808b004c010412d38b8260403ccd862040799b0a4080f468c0ce029d51a30564090ec5c130201e64e070203c026006401180150046004c001c01140260034009800b00260025001c003501483870564090e006402042c028f0320407c3c524080f871a48101f0e182b2048726582c100f012401a0019005801240130049004a006400e000b002a00640070019001a002c0039212cc99034a0098020847859704c0807e1e064080f0052012401a0019005801240130049004a006400e0029002c00a400a8019001c00640069212cc99036808f5028c0176010a (by decide +kernel)

private def split1146 := drop split1143
private def state1147 := pick split1146
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1148 : Closed state1147 :=
  part state1147 0x295205310aa465c250201e019004104e49a340a98139458b02a604e502165c230201ec5c230203c04600820aa163c218101ec5c0b0203e346054900c4020447818b84a0407814900e5b1e0a4080f027363c248101ec78450203c0c140b958b2a20407806400e0019001c006400680190018801c003850a8018804084e831e08c080f003802082a858f0860407b1702c080f012801a004a00580038013004a0049003800b000b00290038007000e000d40531c381524031008111e063c128101e0524c78430203d8b40e0407808c00c8023002a001c00980230022801c00580038012801c00380070006a0290e1c0a8a0188040890031e0a4080f027301ce01ca (by decide +kernel)

private def split1149 := drop split1146
private def state1150 := pick split1149
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1151 : Closed state1150 :=
  part state1150 0x14688199055251a206681525468819c053980a200e0030803400c200c8030803100a200b0028802a00a200a4709d87081a9162c0aa223480695478290203e8f04a0407d1e08c080f0514b8260403e8d8860407804c01041343478230203e8d8160407a64c0a520288040897051b114080f019202cba3c248101e02e746881a30e1c0a8a240d46881a50e1c0a9223cc029003800a400b0029002a00a400a2007000e142a51e10c080f0038020826868f0460407d1b02c080f00a801a000e004c002c012402a0038003800b002a00290038007000e000d40531c3814a4051008112e0a3c228101e0325478230203e8d40e0407804c00c80070026000e008a013001a001c00580130012801c00380070006a0290e1c0a4a0288040898051e124080f017302cd02ca (by decide +kernel)

private def split1152 := drop split1149
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1136 : Closed state1135 :=
  divide state1135 32 (by decide +kernel)
    (step split1137 branch1139
    (step split1140 branch1142
    (step split1143 branch1145
    (step split1146 branch1148
    (step split1149 branch1151
    (endFork split1152 (by decide +kernel)))))))

private def split1153 := drop split1134
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1133 : Closed start87 :=
  divide start87 188 (by decide +kernel)
    (step split1134 branch1136
    (endFork split1153 (by decide +kernel)))

private def start88 := initial [1,2,15,23]
private def split1155 := fork start88 188
private def state1156 := pick split1155
private def split1158 := fork state1156 251
private def state1159 := pick split1158
private def split1161 := fork state1159 40
private def state1162 := pick split1161
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1163 : Closed state1162 :=
  part state1162 0x55a118201e8d30b0203d32605290ae353a118101e8d28b0403d2a5032a0ae3162ec6082124387032a0e1c14a44b8c0c08056d970460807a34c4c080f4c9814c42a918f0460407a34a4c100f4a940cc82a90993b18208490e1c0cc8387053112a4030255a118201ea74230203c993a9820849162c0cc858b053112a402e3015cc5a118201f874230203d1a371820849468c0d191a305451202468da60821251a3034a468c1524478d1a359820849468c0d491a3055111a4025d0126015a (by decide +kernel)

private def split1164 := drop split1161
private def state1165 := pick split1164
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1166 : Closed state1165 :=
  part state1165 0x62c40a4a160ac9902928582aa540a4a160b4b8260403c026008209690532b4260403d8f04a04078025070e0668152802500410580cad148100f016cc5a0d0201e04ea02ec00d00410484d2e068100f95a0d0201e4c982ac04b752e068100f95a0d0201e2c582ac04b7004a010216c1874250203c05b801292a50346006802084805970340807aad068100f026d0116016b (by decide +kernel)

private def split1167 := drop split1164
private def state1168 := pick split1167
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1169 : Closed state1168 :=
  part state1168 0xc58814a42b9593205290ae555a290201e015004104c4a64c0aa813140a55688c0807a9d02c080f011802082b869708c080780c629d144080f53a228101e0c40290081099053a058101e00b00410570d2e058100f53a218101e034c58b02a8805201022340a740d0203c046006400580150046004c0118011401600340058007001600153852018e018a (by decide +kernel)

private def split1170 := drop split1167
private def state1171 := pick split1170
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1172 : Closed state1171 :=
  part state1171 0x18b102988552cad0c8100f00c80208272552a054c09ca4c981530272814b2e118100f62e098101e02300410550cad118100f01cb63c0c8101e04e7274310203d8f08a040783100c4020427418f0260407801c010415432b40e0403d8f086040780290e1c0a8a0188040890031e064080f027301ce01ca (by decide +kernel)

private def split1173 := drop split1170
private def state1174 := pick split1173
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1175 : Closed state1174 :=
  part state1174 0x62d068100f018802082d25932051c0b4a54a814702d29326051c0b4a0538b8160403f0e8860407802c01041243878130203f0e8160407962c0a32030804089b061d114080f0112034bc5a070201f874430203c00e00820921c3c098101f8740b0203c70e0519018402044d830e88a0407808961e04c080fc3a058101e387028c80c2010226c1874450203c0160054003801300160034003800b000e001c0058005400e000d3852034c034a (by decide +kernel)

private def split1176 := drop split1173
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1160 : Closed state1159 :=
  divide state1159 40 (by decide +kernel)
    (step split1161 branch1163
    (step split1164 branch1166
    (step split1167 branch1169
    (step split1170 branch1172
    (step split1173 branch1175
    (endFork split1176 (by decide +kernel)))))))

private def split1177 := drop split1158
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1157 : Closed state1156 :=
  divide state1156 251 (by decide +kernel)
    (step split1158 branch1160
    (endFork split1177 (by decide +kernel)))

private def split1178 := drop split1155
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1154 : Closed start88 :=
  divide start88 188 (by decide +kernel)
    (step split1155 branch1157
    (endFork split1178 (by decide +kernel)))

private def start89 := initial [1,2,15,29]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1179 : Closed start89 :=
  part start89 0x62e068100fc5c0b0201f871070203f0e10346c5881514480b0e2160407e1c206958b102a488f180c400e0031003400c400c80310030801c005850aa031004105a4e2e118100fc5c250201f8b8460403f162054c09cec5881530272b1708c0807e2e058100fc5881550262b170940807e2e068100fc588156025af170460807828012d00bc (by decide +kernel)

private def start90 := initial [1,2,15,51]
private def split1181 := fork start90 188
private def state1182 := pick split1181
private def split1184 := fork state1182 474
private def state1185 := pick split1184
private def split1187 := fork state1185 48
private def state1188 := pick split1187
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1189 : Closed state1188 :=
  part state1188 0x8d3218201f166430203c58b718208490e1c0d28387054911e30202025b8d3218201f166430203c993718208490e1c0d48387055111a40202953218201f266430203c99369820849162c0d4858b055111a401e3025cc5c218201f878430203d1a371820849468c0d191a305451202468da60821251a3034a468c1524478d1a359820849468c0d491a3055111a4025d0125025a (by decide +kernel)

private def split1190 := drop split1187
private def state1191 := pick split1190
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1192 : Closed state1191 :=
  part state1191 0xc5881514281a95205450a069528151428199708c0807808c010414d20c634c540807c5981c080f00a8020828059705408078136459864080f65c0d0201e03284c9829c0536c5982c080f011402042d822ccc20407c59894080f0115026b (by decide +kernel)

private def split1193 := drop split1190
private def state1194 := pick split1193
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1195 : Closed state1194 :=
  part state1194 0xc5881524279a952054909e665c250201e02500410544c68c0a6815140c654c4c0807c9982c080f0098020827859704c08078146499854080f65c0b0201e02e84c9829a0546c9981c080f012402042e024ccc20407c998a4080f00f5028a (by decide +kernel)

private def split1196 := drop split1193
private def state1197 := pick split1196
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1198 : Closed state1197 :=
  part state1197 0xc5881544269a97054080780a4010415932a502960565468c0a5815940c69704c0807d1b04c080f00980208268405100810ae0a360a8101e03240597478190203c05cc74ca40807d1e04c080f00380208268474c5408078e9898100f02cd02ca (by decide +kernel)

private def split1199 := drop split1196
private def state1200 := pick split1199
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1201 : Closed state1200 :=
  part state1200 0xc5c0d0201e031004105a4d2a40a3816952a5028e05a5468c0a3816940c71702c0807e1d08c080f00580208248406100810b60c3a128101e02240697878290203c03cc74cc40807e1e08c080f00380208248474c3408078e9858100f034c034a (by decide +kernel)

private def split1202 := drop split1199
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1186 : Closed state1185 :=
  divide state1185 48 (by decide +kernel)
    (step split1187 branch1189
    (step split1190 branch1192
    (step split1193 branch1195
    (step split1196 branch1198
    (step split1199 branch1201
    (endFork split1202 (by decide +kernel)))))))

private def split1203 := drop split1184
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1183 : Closed state1182 :=
  divide state1182 474 (by decide +kernel)
    (step split1184 branch1186
    (endFork split1203 (by decide +kernel)))

private def split1204 := drop split1181
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1180 : Closed start90 :=
  divide start90 188 (by decide +kernel)
    (step split1181 branch1183
    (endFork split1204 (by decide +kernel)))

private def start91 := initial [1,2,15,53]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1205 : Closed start91 :=
  part start91 0x1878130203c5cac20407ca940a32030804089b061e094080f0112952814702d2f0f0520407809400d0025002c0094009800d001c001c0058007000e003400320070006a029cad038100fc3c148101e01e72a5028e05a64a940a381695478230203c5caa20407ca940a520288040897051e054080f0192952814b02b2e8f0320407809400d0025002c00940098015001c001c00580150014801c00380070006a029cab038100fa3c0c8101e02e72a502960566ca940a581594cb84a0403c10c9948c080f932838101e02480408580499544080f9328c8101e02e8cb84a0403c0a3014962ac8100f2c5530201e051b265130203e4ca0e0407809201021701265610203e4ca520407807a809401041512cb84a0403e54a05380a6c65c250201f4b84a0403d970940807ca940ae011580250034009400b002500260094009200d001c0054005801500148034003800d000ca429ca940a7014db2a5029c0535b1e10c080f872948101f0e5190203c04300810a70872838101f2a502a28501012dd2e128100f872898101f2a502a884d262e128100f872918101f2a502b08492812d03001eb00bc (by decide +kernel)

private def start92 := initial [1,2,15,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1206 : Closed start92 :=
  part start92 0x51e10c080f63c218101f8b8430403e1c30564090da3c218101f0f1490203e1c6920407c3860ac8121d0e181ac04bb43860ac812158b8430403e1c3056808eda3c218101f0f1450203e1ca8a0407c3860ad011dd0e181aa04cb43860ad011d70e1e8c10424c386062d0e1828a89c1006dc38606350e1828c89b18e990c100f010c01880430052010c01280430046004c00c8023002a008c0098013001a004c005a1c399825049870c0cca1c3053112a555a218201e0218031008600a402180250086008c0098019000e004c009800d0026002c00380074387a304a0930e1818b43860a2a27049b2430403c0430062010c0148043004a010c01180130032002c00a8013001a004c005800b000e870f260941261c3031a870c14644d8c74c860807808600c402180290086009402180230026006401180150046004c009800d0026002d0e1ccc12824c38606650e182988952806f006d020022600bc (by decide +kernel)

private def start93 := initial [1,2,15,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1207 : Closed start93 :=
  part start93 0x387028c85b20e1c0a7014d83964a0403c72c1608078e1c0a9213c654a8196056900a400a80070026001c0058007000e102952e128100f1c38156025ac0818079805100700144016005100540144014800d001c284c1a3a18101e006804084d00d1ca4080f1a3928101e05aa05a4387028c85b20e98a8100f1d3058201e38702948571a54a069813a454a81a604e9001c0098019001a001c0058007000e102932e0a8100f1c3814e029ac0c140b95931a40807806200e0018801c006200680188019001a00385098347230203c00d00810aa01a3a48101e347450203c0758074870e05150b8493240c6870e0519136452a40c6870e051913640068016000e004c006800e000e002c0038007001a001900380034e14d97034080781460e1c0a6815140150034003400b0007002600340070007001600540052007000e003400320070006a4298e1c0a7014db4b81a0403c063070e0554098a012801a001a00580038013004a0049006800e000e002c0038007001a001900380035214c70e0558096e0112c59070201ecb8160403d5681c0807a6c838100f468c0d902448148e1c0a3216c9162818b0e1c0a2a2708952818b0e1c0a2a270800b002a001c009800b001a001c0058007000e002c002a00700069c2932e058100fc3c248101f16281b4047a804c00c800b002a001c009800b001a001c00580130012801c003800b000a801c001a90a4387029a0546d2e058100f016c01161c38156025ac04600640058015000e004c011801140160034003800b000e001c0058005400e000d48521c381550263803cc01300810910265858101e387028c85b1871c4c080f1c3814542e08036c74c2c0807871c4c080f1c3814542e0874c3408078b1c4c080f1c3814642d8c0376970260807d1e04c080f0e3898101e4c981a30e1c0a8a24042c7130203c993034a1c381524478c71c260807812e00d3006d02103ca00bc (by decide +kernel)

private def start94 := initial [1,2,15,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1208 : Closed start94 :=
  part start94 0xa3c248101e2c581ac04b9d1b02c080f00a801a000e004c002c012402a0038003800b000b00290038007000b000d4053163a48101e2c581ac04b98b160a58159a2c58296056531e0a4080f162c0ce029cd8b8160407809400d0025002c001c00980058024801c00580058014801c00380058006a0298b1ca4080f162c0ce029cc58b054c09ce162c1530272b168160807803200b000680260016009400c801c001a0058005801500320038005800d0016001c909602142c5818e05a931e064080f8d3058201e0148034003200b000580250032007001480160016005400c800e00160034005800724258b16067014eb478190203d32c160807809200d000c802c00920098005802500320070005801500320038005800d0016001c90962c581ac04bb0016010412138b84a0403c58b056808edc5c150201e54e0b0203c02a00680128016004a004c002c012402a003800a800b000b0029002c006400b000d4853162c15a023b858b056808ebc5a058201e0098029001600940038023002600640058015000e004c005800d0026002c00580070b17a304a0922c5818b0b160a2a270401b71a60b0403c0230062004c014800b004a004c00c800b002a008c009800b001a004c005800b000e162e6609412458b0332162c14c44a9532c160807808600c4009802900160094021802300260064005801500160034009800b0016001c2c5acc128248b1606a42c582a888d3006d02003e300bc (by decide +kernel)

private def start95 := initial [1,2,15,31]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1209 : Closed start95 :=
  part start95 0x13d (by decide +kernel)

private def start96 := initial [1,2,15,55]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1210 : Closed start96 :=
  part start96 0x1fb (by decide +kernel)

private def start97 := initial [1,2,15,61]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1211 : Closed start97 :=
  part start97 0x22e (by decide +kernel)

private def start98 := initial [1,2,15,115]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1212 : Closed start98 :=
  part start98 0x3da (by decide +kernel)

private def start99 := initial [1,2,15,117]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1213 : Closed start99 :=
  part start99 0x3eb (by decide +kernel)

private def start100 := initial [1,2,15,124]
private def split1215 := fork start100 188
private def state1216 := pick split1215
private def split1218 := fork state1216 32
private def state1219 := pick split1218
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1220 : Closed state1219 :=
  part state1219 0xc3c098101e4cb450203c9964a04078026010212204cb0b0203cb1605190b63c5c098201e4cac60403c9954c08078026010412124ca8b0403ca95031a0b63c5a058201e0098029001600940038023002600640058015000e004c009800d0026002c00380070b17a304a0921c3818d070e0a3226c6070401b6cb8130403c996460407962c0a62154ac78130203c995460807952a0664154b2b4230403c0230062004c01480070046004c00c8023002a001c0098013001a004c0058007000e468f4609412438703320e1c14c44a940e0997026080793348c080f346814c42a958f026040793328c100f32640cc82a96364460807804600c4009802900160094009801900160054011801300260034009800b0016001c8d1e4c128248b1606642c58298895281b1806ed2e04c100fa3c098101ea9c130403c0430062004c0148043004a010c01180130032001c0098013001a004c0058007000e264dc60941249930346264c15144809334260807808600c4009802900860094021802300260064005801500260034009800b0016001c4c9b4c12824932606944c982a488f18e384c100f010c01880130052010c01280430046004c00c8023002a008c0098013001a004c005899339825049264c0d8899305611125025c01a600da (by decide +kernel)

private def split1221 := drop split1218
private def state1222 := pick split1221
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1223 : Closed state1222 :=
  part state1222 0xa54814542e1193205150b84346814542e131702c0807802c010411d20870f02a040782995a190201f2b4260403c0a36568a40807cad118100f952815502638015008108f063c0a8101e086568a40807cad068100f016c0e1c0cd02a5404a00820b81c5c250201e01db4b82a0403cad462040795a864080f2a540ce029d01815a984080f2b5248101e01ec015004104c4e2e0a8100f2b5188101e56a250203d1a303340a95468c15a023bb1705408078282b5188101e56a250203c0a5458b056808ee005402042b828f02a0407c3c514080f872a28101f0e182b404772a7148100f2a5a28101e084a95034600a802084805970540807e1e054080fa5c150201e901754a8156025b8a9503640915026c019600eb (by decide +kernel)

private def split1224 := drop split1221
private def state1225 := pick split1224
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1226 : Closed state1225 :=
  part state1225 0x14a9028c85b232640a3216c98b81a0403c01a008209092c581590242810e1e064080f0531b2320403e3645408078136c6c948100f8d9250201f1a302ac04b7003201021220c78190203c10c6c948100f8d90b0201e03182c5819c053a808c010416c38b8460403c04369704c080799b0c4080f32640cd02a501819b184080f336228101e022c013004104b4e2e098100f336188101e66c290203d1a303380a75468c1590243b1704c0807828336188101e66c290203c09d43870564090e006402042c028f0320407c3c524080f871a48101f0e182b20487266948100f326a48101e084c99034a0098020847859704c0807e1e064080fa5c130201e98174c9815502638c99036808f5028c0176010a (by decide +kernel)

private def split1227 := drop split1224
private def state1228 := pick split1227
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1229 : Closed state1228 :=
  part state1228 0x14a90298855232e128100f00c802082724d1a054c09ca2c581530272810b2e118100f62e118101e02300410550b1e10c080f62e058101f1a302a48062010223c0c5c250203c0a48072d8f05204078139b1e124080f63c228101e3a6620403c74ca40807b1650c080f062018804084e831e08c080f003802082a858f0860407d2e128100f62c858101e2cd310203cb341c08078211c381524031008111e063c128101e0524c78430203e9708c0807b1641c080f34e070201e1cb310203c108e1c0a8a0188040890031e0a4080f027301ce01ca (by decide +kernel)

private def split1230 := drop split1227
private def state1231 := pick split1230
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1232 : Closed state1231 :=
  part state1231 0x1469610203e8d1036264c8158444970e1035234681544469010e1c206a458b02a888d201a551e0a4080fa3c128101f478230203c1452e098100fa36218101e013004104d0d1e08c080fa36058101e993029480a2010225c146c450203c06480b2e8f092040780b9d1e0a4080fa3c128101e396620403c72c640807d1a48c080f0520288040856851e10c080f0038020826868f0460407d1a984080f163948101f46a250203c58e4604078281c3814a4051008112e0a3c228101e0325478230203e8d8c20407d1b0a4080f0e3928101e1c7230203c140e1c0a4a0288040898051e124080f017302cd02ca (by decide +kernel)

private def split1233 := drop split1230
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1217 : Closed state1216 :=
  divide state1216 32 (by decide +kernel)
    (step split1218 branch1220
    (step split1221 branch1223
    (step split1224 branch1226
    (step split1227 branch1229
    (step split1230 branch1232
    (endFork split1233 (by decide +kernel)))))))

private def split1234 := drop split1215
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1214 : Closed start100 :=
  divide start100 188 (by decide +kernel)
    (step split1215 branch1217
    (endFork split1234 (by decide +kernel)))

private def start101 := initial [1,2,29,29]
private def split1236 := fork start101 301
private def state1237 := pick split1236
private def split1239 := fork state1237 8
private def state1240 := pick split1239
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1241 : Closed state1240 :=
  part state1240 0xc5a070201f8b2070403c0150054003401300070046005400d000d002c001c009800d001c001c0058007000e484a0e3498201e346818b05c262d02c100f03c3007cc5c130201f8b4260403c01f51e20e0407e2c40a4a160a1e3510203c0620070018801a006200640188018404a005801180150046004c0128012400700454856c5c230201e1e3610203c3c6a20407805b62c40a9813961e3490203c0620070018801a006200640188018405200580118015005200510118013000700454856c5a230201e1e3610203c3c6920407807b62c40aa813198b8460403f1688c08078280f1918101f8b102928582803f000e010214e10f1070203f16205450a06007b (by decide +kernel)

private def split1242 := drop split1239
private def state1243 := pick split1242
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1244 : Closed state1243 :=
  part state1243 0x18b20e0403f168160807803200b000680260016009400c801c001a00580058015001a0038005800d0016001c90962c6930403c68d031a0b6403c2009cc5c150201f8b22a0403c02751e2160407e2c40a5215ca2e5510203c0620070018801a006200640188018404a00580118015004a004c002c012404600454856c5c250201e2e5610203c5caa20407805b62c40a9813942e5450203c0620070018801a006200640188018404a00580148015005200510128013000b00494856c59250201e2e5610203c5ca8a0407808b62c40ab012d98b84a0403f164940807828172918101f8b102948572804f0016010215210f10b0203f162054909e6009a (by decide +kernel)

private def split1245 := drop split1242
private def state1246 := pick split1245
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1247 : Closed state1246 :=
  part state1246 0x31642c0807e2e04c100f006401600150054004c01480190038005400d0013003200540070013001a004c00592130a95031a0b63038200dbc5a190201f8b2320403c03751e2260407e2c40a62154a4e9490203c0620070018801a006200640188018405200580148015001300510118013004600454856c5a290201e4e9610203c9d2920407807b62c40aa813144e9450203c0620070018801a006200640188018405200580148015001300510128013004a00494856c59290201e4e9610203c9d28a0407808b62c40ab012d78b4520403f164a40807828274918101f8b102988552806f0026010215a10f1130203f162055109a600da (by decide +kernel)

private def split1248 := drop split1245
private def state1249 := pick split1248
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1250 : Closed state1249 :=
  part state1249 0x18801c0062006801880190062006100a800e00260034008c00c402a002c008c00a402300255055c58814942c08056f16205290ae3468c0d4b162055111a4018801c0062006801880190062006100c800e00320034008c00c40230029008c0095215716205310aa4468c0d1b16205451202018801c00620068018801900620061009800d00230031009800b00230029008c0095215716205250b02468c0d2b162054911e3018801c0062006801880190062006100a800e0023003100a800b00230029008c0095215716205290ae3468c0d4b162055111a4018801c0062006801880190062006100c800e00320034008c00c40230029008c0095215716205310aa4015e015a (by decide +kernel)

private def split1251 := drop split1248
private def state1252 := pick split1251
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1253 : Closed state1252 :=
  part state1252 0x18801c00620068018801900620061012801600460054010c014404a004c010c012404300455056c58815142808096f162054909e3870c0ccb162053112a4018801c00620068018801900620061014801600520054010c01440430049010c0115215b162055109a4870c0c9b16205251302018801c00620068018801900620061011801500430051011801300430049010c0115215b16205450a02870c0cab162052912e3018801c00620068018801900620061012801600430051012801300430049010c0115215b162054909e3870c0ccb162053112a4018801c00620068018801900620061014801600520054010c01440430049010c0115215b162055109a4025d025a (by decide +kernel)

private def split1254 := drop split1251
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1238 : Closed state1237 :=
  divide state1237 8 (by decide +kernel)
    (step split1239 branch1241
    (step split1242 branch1244
    (step split1245 branch1247
    (step split1248 branch1250
    (step split1251 branch1253
    (endFork split1254 (by decide +kernel)))))))

private def split1255 := drop split1236
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1235 : Closed start101 :=
  divide start101 301 (by decide +kernel)
    (step split1236 branch1238
    (endFork split1255 (by decide +kernel)))

private def start102 := initial [1,2,29,30]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1256 : Closed start102 :=
  part start102 0xc3840d2b162054911e3c3840d4b162055111a4c3840d1b16205451202c3840d2b162054911e3c3840d4b162055111a4025d025ac3840cab162052912e3c3840ccb162053112a4c3840c9b16205251302c3840cab162052912e3c3840ccb162053112a4015e015ac38898101f8710b0203f0e20e04078080135012d (by decide +kernel)

private def start103 := initial [1,2,29,45]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1257 : Closed start103 :=
  part start103 0x18b0d20403e951c40807c386069813ac0c3168a40807e2c948100f06001ba009804084e813a48c080fc58814c42a9716205310aa4478a48101e4e9490203f1620531012402044a828d292040780258d1a06b012e803a58b1029a054623c524080f274a48101f8b10298809201022541871490203c012c68d036808f501d2a56310201f469490203f0e29204078025993206d011ea02e98b1029a0546e2c40a6815148f1450203c9d28a0407e2c40a620228040895000ba007ae2c40a681515469450203c012868d0354099401d3c58814e029b11e28a040793a514080fc58814c4045008112a0017400f5c58814d02a2b0e28a040780250d1a06c8122a03a74aa620403e8d28a0407e1c514080f004a2a540d902454065316205380a6dc58814e029ac0620070018801a00620064018801840520058014801500520051385601ac012d (by decide +kernel)

private def start104 := initial [1,2,29,46]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1258 : Closed start104 :=
  part start104 0x43c544080f478a88101e4e8e20403f1641c0807d1e064080fa3c098101f468818d05b201e1004e62e0a8100fc59150201e013a8f1510203f16205290ae5878a88101f46881a562c40a9223cc0135478150203e8f0260407d1a2062c170800f98b8260403f1684c0807803ea3c544080fc58814942c161e2a20407d1a2068d8b102a28903003d80801b4012d (by decide +kernel)

private def start105 := initial [1,2,29,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1259 : Closed start105 :=
  part start105 0x43c41c080f870c0c9b16205251302878858101f0e1819562c40a5225c70f1130203e1c30332c58814c44a900620070018801a00620064018801840430051010c0124043004538560226012d (by decide +kernel)

private def start106 := initial [1,2,29,101]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1260 : Closed start106 :=
  part start106 0x34e310201e04b78b102a484f19a7188100f010c02042a43162054909e3025cc58815442690d38c408079a3928100fc5881524278cd1ca40807e2c40aa2134804ba04b46ac620403c056f16205290ae3356310201e011804084c862c40a5215c602b98b1029885521ab188100f347150201f8b1029485719a38c8100fc58814c42a900578056b168340807806de2d068100fc59190201e01ba4cd230203f16205310aa5266948101f8b41a0403f164a408078152806f133434080f004c02042b4099a860407e2c40aa2134c01b58b81a0403c0273170340807e2c8a8100f009d166918101f8b1029485728b34c4080fc5c0d0201f8b24a0403c0b94027859a2a04078016010215202cd430203f162054909e6009ac5a0d0201e6ac620403cd38c40807803d808036b012d (by decide +kernel)

private def start107 := initial [1,2,29,102]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1261 : Closed start107 :=
  part start107 0x193206958b102a488f1993206a58b102a888d219b10c080f018801c00620068018801900620061011801500430051011801300430049010c0115215b16205450a0232640d2b162054911e332640d4b162055111a4025d025a32640cab162052912e332640ccb162053112a432e118101e031003800c400d0031003200c400c2013001a004600620130016004600520118012a42ae2c40a4a160464c819562c40a5225c664c819962c40a62254802bc02b58b8130403c0190058005401500130052006400e00150034004c00c8019001c006400680130016484c32640c582e08036d1e2260407993206658b102988952c3c44c080f32640d4b162055111a600dac5a058201e00c802c001a009800580250032007000680160016005400c800e00320034005800724259932061c178401388f10b0203cc99032ac58814a44b961e2160407993206958b102a488f3004d00c400e00310034082a871a4c100f32640c582e131681608079932061c178600f98b8260403f1684c0807803ea3c41c080fc58814942c171708c0807e2d118100f0501e3230203f16205250b05007e878838101f8b102a28503003d8080373012d (by decide +kernel)

private def start108 := initial [1,2,29,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1262 : Closed start108 :=
  part start108 0x61c44c080f26c710201ea56310203d4ac3204079326067014e84e9310203c9d23204079326067014e805a58b102aa04c662d148100f52b308101ea56490203c03d89961a04078169132cc4080f2658c8101e4c9819c053a62c40aa8131d8b102aa04c513a4c4080f2748a8101e4c9819a054a62c40ab012d98b2520403d2acc20407a55914080f0116266948101e4cd0d0203c0b4c99a620407933454080f264c0cd02a531620558096ec588156025ad1e226040782803a4012d (by decide +kernel)

private def start109 := initial [1,2,29,31]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1263 : Closed start109 :=
  part start109 0x13d (by decide +kernel)

private def start110 := initial [1,2,29,47]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1264 : Closed start110 :=
  part start110 0x1bc (by decide +kernel)

private def start111 := initial [1,2,29,61]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1265 : Closed start111 :=
  part start111 0x22e (by decide +kernel)

private def start112 := initial [1,2,29,62]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1266 : Closed start112 :=
  part start112 0x236 (by decide +kernel)

private def start113 := initial [1,2,29,103]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1267 : Closed start113 :=
  part start113 0x37b (by decide +kernel)

private def start114 := initial [1,2,29,109]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1268 : Closed start114 :=
  part start114 0x3ac (by decide +kernel)

private def start115 := initial [1,2,29,110]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1269 : Closed start115 :=
  part start115 0x3b4 (by decide +kernel)

private def start116 := initial [1,2,29,124]
private def split1271 := fork start116 301
private def state1272 := pick split1271
private def split1274 := fork state1272 8
private def state1275 := pick split1274
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1276 : Closed state1275 :=
  part state1275 0xc5a070201e1c6ca0403c38d540807872a68100f0e38a8101e06438d2608078d1a062c17098b40b0403c0f0c01f31704c0807e2d098100f007d478838101f8b102928582878c94080f0f18a8101e1c3819a054962e118100f0f1b08101e1e3510203c02db162054c09cb0f1928101e1e30d0203c387032c0ad2c5a230201e1e3610203c3c6920407807b62c40aa813198b8460403f1688c08078280f1918101f8b102928582803f000e010214e10f1070203f16205450a06007b (by decide +kernel)

private def split1277 := drop split1274
private def state1278 := pick split1277
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1279 : Closed state1278 :=
  part state1278 0x18b20e0403c58d8c08078b1a98100f1664b0201e2c7190203c088b1a4c100f1a340c682d900f080273170540807e2c8a8100f009d478858101f8b1029485728b94a4080f1728c8101e2c5819c0539e2e128100f172b08101e2e5510203c02db162054c09ca172948101e2e50d0203c58b032c0ad3c59250201e2e5610203c5ca8a0407808b62c40ab012d98b84a0403f164940807828172918101f8b102948572804f0016010215210f10b0203f162054909e6009a (by decide +kernel)

private def split1280 := drop split1277
private def state1281 := pick split1280
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1282 : Closed state1281 :=
  part state1281 0x31642c0807932b18100f265530201e4cb190203c9991c08078112a540c682d8c0e08036f168640807e2c8c8100f00dd478898101f8b10298855293a4c4080f2748c8101e4c9819c053a62d148100f274b08101e4e9490203c03db1620554098a274988101e4e9150203c99303340a94c59290201e4e9610203c9d28a0407808b62c40ab012d78b4520403f164a40807828274918101f8b102988552806f0026010215a10f1130203f162055109a600da (by decide +kernel)

private def split1283 := drop split1280
private def state1284 := pick split1283
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1285 : Closed state1284 :=
  part state1284 0x11e2a20407a35524080f46a8c8101e011804084b862c40a4a160402b78b102948571a36544080f478a48101e8d9190203c02300810970c58814942c091b2a20407a3c514080f46c8a8101e011804084c862c40a5215c602b98b10298855223c544080f478a48101f2ac620403d1aa32040799348c080f1c7130201e06402300810970c58814942c091e2a20407a3c514080f8d5310201e8d3150203ca964604078e38a8100f022011804084c862c40a5215c68f1490203d1e28a0407c69988100f469868101e58e320403c68e460407811008c0204274316205310aa4015e015a (by decide +kernel)

private def split1286 := drop split1283
private def state1287 := pick split1286
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1288 : Closed state1287 :=
  part state1287 0x21e2620407c394a4080f8728c8101e0218040853862c40a8a140404b78b102a484f1c3a4c4080f878948101f0e9190203c04300810a70c5881514280a1d2620407c3c494080f8748a8101e0218040854862c40a9213c604b98b102a884d243c4c4080f878948101f0e3610203cc9c6204079938a4080f871928101e0a004300810a70c5881514280a1e2620407c3c494080f872b08101e54e310203e1ca520407953894080f0500218040854862c40a9213c70f1290203e1e24a0407c3a584080f874988101e34e290203c69c4a0407828010c02042b43162055109a4025d025a (by decide +kernel)

private def split1289 := drop split1286
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1273 : Closed state1272 :=
  divide state1272 8 (by decide +kernel)
    (step split1274 branch1276
    (step split1277 branch1279
    (step split1280 branch1282
    (step split1283 branch1285
    (step split1286 branch1288
    (endFork split1289 (by decide +kernel)))))))

private def split1290 := drop split1271
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1270 : Closed start116 :=
  divide start116 301 (by decide +kernel)
    (step split1271 branch1273
    (endFork split1290 (by decide +kernel)))

private def start117 := initial [1,2,60,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1291 : Closed start117 :=
  part start117 0xcb8430403c0490068011401900430062012401600450054010c0148045004c010c01280430046484e026b870c0d30274d56886080780a200e00228032008600c4028802c008a00a80218029008a009802180250086008c909d0e181aa04ca1ab10c100f018401c0061006801140190043006201140150043005201140130043004a010c0119213a1c303640915010c020829a52e486040780a400e00250034008600c2025002c00a400a802180288094009802180248086008a90ad0e182ac04b643a584080f872b08101f0e182ac04b743a514080f872a28101f0e182ac04b7438606c8122d0e182ac04b595a90c080f018801c004a0068018801900430061012801600430051012801300430049010c0115215a1c3056808ed878a88101f0e5510203e1c3056808ee878a28101f0e5450203e1c3056808ee870c0d50265a1c3056808eb1b3218101e029003800c400d00310032008600c2029002c00a400a80218028808600920218022a42b43860ae0115b0f1490203e1d2920407c3860ae0115d0f1450203e1d28a0407c3860ae0115d0e181a604eb43860ae011580218031008600a402180250086008c009801900160054003801300260034003800b000e001d0e1f0c12c24c386061d0e1828689e1803e4386062d0e1828a89c21ab10c100f010c01880430052010c01280430046008c00c8023002a001c00980070016001c003a1c3b1825049870c0c9a1c30525130565c218201e0218031008600a402180250086008c0058015000e004c005800d000e002c00380074387c304a0930e1818743860a1a2786ab4430403c0430062010c0148043004a010c01180130032001c0098013001a001c0058007000e870f460941261c30316870c14544e10d58860807808600c40218029008600940218023004600640118015000e004c003800b000e001d0e1d8c12824c386064d0e182928982803f003d8100226 (by decide +kernel)

private def start118 := initial [1,2,60,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1292 : Closed start118 :=
  part start118 0x10e2a30403d1a5860807c3948c080f46aa18101f0e182b40475c3a48c080f46ca18101f0e182b80456008600c402180290086009402180230046006401180150046004c009800d000e002c00380074387a304b0930e1818b43860a2a27086ac430403c0430062010c0148043004a010c01180230032008c00a80230026001c0058007000e870ec6094124d38460807808600c402180290086009402180230046006401180150046004c003800b000e001c8d1b8c12824803d81003250226 (by decide +kernel)

private def start119 := initial [1,2,31,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1293 : Closed start119 :=
  part start119 0x13d (by decide +kernel)

private def start120 := initial [1,2,60,61]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1294 : Closed start120 :=
  part start120 0x22e (by decide +kernel)

private def start121 := initial [1,2,60,93]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1295 : Closed start121 :=
  part start121 0x32d (by decide +kernel)

private def start122 := initial [1,2,60,124]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1296 : Closed start122 :=
  part start122 0x21c6920407b26838100f022c9c260403d9382c080781450135c386069813a70e3510203d52c2c080781154e130201ea9c0e0403c0b2a1d16408078136438606a813290e3610203cd1c4c08078118714b0201f0e28e0403c0d2a1c303640915010c020829a52ac920407a56864080f4ab058101e0612ac620407814a4394a4080f02d3870c156025b21d2c20407c39584080f870c156025ba1d28a0407c39514080f870c156025ba1c303640916870c156025aca9c9204079568a4080f2a7058101e060a9c620407953894080f02958728c8101e06a70e182b40476c3c544080f872a88101f0e182b4047743c514080f872a28101f0e182b40477438606a8132d0e182b404758d3944080f1ab188101e34e130203c100d38a4080f1a7128101e05ab0e9190203e1d22a040781aa43860ae0115b0f1490203e1d2920407c3860ae0115d0f1450203e1d28a0407c3860ae0115d0e181a604eb43860ae011580218031008600a402180250086008c009801900160054003801300260034003800b000e001d0e1f0c12c24c386061d0e1828689e1803e4386062d0e1828a89c21ab10c100f010c01880430052010c01280430046008c00c8023002a001c00980070016001c003a1c3b1825049870c0c9a1c30525130565c218201e0218031008600a402180250086008c0058015000e004c005800d000e002c00380074387c304a0930e1818743860a1a2786ab4430403c0430062010c0148043004a010c01180130032001c0098013001a001c0058007000e870f460941261c30316870c14544e10d58860807808600c40218029008600940218023004600640118015000e004c003800b000e001d0e1d8c12824c386064d0e182928982803f003d8100226 (by decide +kernel)

private def start123 := initial [1,2,31,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1297 : Closed start123 :=
  part start123 0x13d (by decide +kernel)

private def start124 := initial [1,2,15,15,15]
private def split1299 := fork start124 188
private def state1300 := pick split1299
private def split1302 := fork state1300 32
private def state1303 := pick split1302
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1304 : Closed state1303 :=
  part state1303 0x4c02042440996160407962c0a3216c600980410484932a2c100f2a540c682d8c58bd18208490e1c0c6838705191363038200db65c098201e4cb230203cb1605310aa563c098101e4caa30403ca9503320aa5468f4608212438703320e1c14c44a940e0997026080793348c080f346814c42a958f026040793328c100f32640cc82a951a3c9820849162c0cc858b053112a5036300dda5c098201f478130203c99371820849264c0d1899305451202264da6082124993034a264c1524478c99339820849264c0d8899305611125025c01a600da (by decide +kernel)

private def split1305 := drop split1302
private def state1306 := pick split1305
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1307 : Closed state1306 :=
  part state1306 0x14a9028a85c232640a2a170868d028a85c262e058100f0058020823a410e1e054080f028d018e0054020423c18f02a04078025070e0668152a025004105c0e2e128100f00eda5c150201e04e801ec015004104c4e2e0a8100f0295468c15a023bb17054080780298b160ad011dc00a8040857051e054080f00ee004a2a540d1802a0082120165c150201f878150203c0128a9503640915026c019600eb (by decide +kernel)

private def split1308 := drop split1305
private def state1309 := pick split1308
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1310 : Closed state1309 :=
  part state1309 0x14a9028c85b232640a3216c98b81a0403c01a008209092c581590242810e1e064080f026d016e0064020424418f032040780258b16067014ea023004105b0e2e118100f010da5c130201e0528022c013004104b4e2e098100f0275468c1590243b1704c08078029070e0ac8121c00c8040858051e064080f010e004b32640d28026008211e165c130201f878190203c012cc99036808f5028c0176010a (by decide +kernel)

private def split1311 := drop split1308
private def state1312 := pick split1311
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1313 : Closed state1312 :=
  part state1312 0x52a40a621548cb84a0403c032008209c9346815302728b16054c09ca042cb8460403d8b8460407808c01041542018804084f0317094080f029201cb63c148101e04e6c78490203d8f08a0407806400e00190018882a0062010213a0c78230203c00e00820aa163c218101e00a638702a48062010223c0c78250203c0a498f086040780290e1c0a8a0188040890031e0a4080f027301ce01ca (by decide +kernel)

private def split1314 := drop split1311
private def state1315 := pick split1314
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1316 : Closed state1315 :=
  part state1315 0x548052404e6028803800c200d0030803200c200c4028802c00a200a802880291c2761c206a458b02a888d201a551e0a4080fa3c128101f478230203c1452e098100fa36218101e013004104d080a2010215c146c450203c06480b2e8f092040780b9810300f300a400e0029002c00a400a80290028801c003850a9478430203c00e008209a1a3c118101e00a6387029480a2010225c1478450203c064a8f046040780290e1c0a4a0288040898051e124080f017302cd02ca (by decide +kernel)

private def split1317 := drop split1314
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1301 : Closed state1300 :=
  divide state1300 32 (by decide +kernel)
    (step split1302 branch1304
    (step split1305 branch1307
    (step split1308 branch1310
    (step split1311 branch1313
    (step split1314 branch1316
    (endFork split1317 (by decide +kernel)))))))

private def split1318 := drop split1299
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1298 : Closed start124 :=
  divide start124 188 (by decide +kernel)
    (step split1299 branch1301
    (endFork split1318 (by decide +kernel)))

private def start125 := initial [1,2,15,15,23]
private def split1320 := fork start125 188
private def state1321 := pick split1320
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1322 : Closed state1321 :=
  part state1321 0x316834080780c401041692c99028e05a52a540a381694993028e05a5029c5c0b0201f874430203c01600820921018402042d830e88a0407808901a5e2d038100fc3a218101e0070041049080c2010216c1874450203c044806100810b60c3a228101e00b002a001c009800b001a001c0058007000e002c002a00700069c2901a601a562c40a62154b2b4320403c032008209c954a815302729326054c09ca05202300410550cad118100f01cb63c0c8101e04e6018804084e831e04c080f003802082a865681c0807806201021400c78190203c09cc0738072b16205290ae564c814a42b95568a4080780540104131299302aa04c502955a230201ea740b0203c04600820ae1a5c230201e0318014804084c829d02c080f005802082b869702c0807805201021340a740d0203c046006400580150046004c0118011401600340058007001600153852018e018ac58814942c1593205250b0554a814942c169704c0807804c010412d20a65684c0807814a0094010416032b4520403c05b001a00820909016e016e009402042d830e84a0407803401041402cb81a0403d5683408078136808b00b5817181718171818100ad81520152015201812ad08c100f53a118101e054805c602b98b4230403f0e8460407810100f180d2012e809300ad02800fb (by decide +kernel)

private def split1323 := drop split1320
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1319 : Closed start125 :=
  divide start125 188 (by decide +kernel)
    (step split1320 branch1322
    (endFork split1323 (by decide +kernel)))

private def start126 := initial [1,2,15,15,29]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1324 : Closed start126 :=
  part start126 0x62e068100fc5c0b0201f871070203f0e10346c5881514480b0e2160407e1c206958b102a488f180c400e0031003400c400c80310030801c005850aa031004105a4e2e118100fc5c250201f8b8460403f162054c09cec5881530272b1708c0807e2e058100fc5881550262b170940807e2e068100fc588156025af170460807828012d00bc (by decide +kernel)

private def start127 := initial [1,2,15,15,51]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1325 : Closed start127 :=
  part start127 0x62e068100f018802082d26952051c0b4a952814702d2a346051c0b4a06200b00410490808901a5e1e0a4080f00f31d3310201f878230203c00e008209211d30d0201e3a6160403c0d300d2b162055109a6a5c150201e02900410564ca940a5815951a30296056503100980208268406480b2e8f032040780b98e9948100fa3c098101e007004104d08e98a8100f1d3130201e059a05958b102a484f352a40a9213cccb84a0403c04a00820a898d1814d02a2818ca9898100f933058101e013004104f0b2e098100f028c9330a8101e051b266070203c04900810b80933308101f266290203c03d40a2b16205450a06a5481514281a54a05450a0665c230201e023004105348318d3150201f166070203c02a00820a0165c150201e04d9166190203c09b62cc160407808a010216c1166610203e2cc4a0407808a8135c6990c100f8b3218101e03c6040404b71a6430403e2cc86040780d201014a990c100f933218101e034803c604b98b8430403f0f0860407810100f180d2012e8092812d03001da00bc (by decide +kernel)

private def start128 := initial [1,2,15,15,53]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1326 : Closed start128 :=
  part start128 0x18402042d830f04a040780894a940a381697878290203c04a00680128016004a004c006800e000e002c0038007001a001900380035014e5681c0807e1e0a4080f00f3952814702d3254a051c0b4a014402042b828f02a040780c94a940a581597478190203c04a00680128016004a004c00a800e000e002c00a800a400e001c00380035014e5581c0807d1e064080f0173952814b02b3654a052c0aca65c250201e02480408580499544080f9328c8101e02e8cb84a0403c0a300a364ca260407c9941c080f012402042e024cac20407c994a4080f00f5012802082a25970940807ca940a7014d8cb84a0403e54a057008ac012801a004a00580128013004a0049006800e002a002c00a800a401a001c00680065214e54a05380a6d952814e029ac04300810a70872838101f2a502a28501012dd2e128100f872898101f2a502a884d262e128100f872918101f2a502b08492812d03001eb00bc (by decide +kernel)

private def start129 := initial [1,2,15,15,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1327 : Closed start129 :=
  part start129 0x28f0860407b1e10c080fc5c218201f0e182b20486d1e10c080f878a48101f0e3490203e1c30564090e870c0d6025da1c30564090ac5c218201f0e182b40476d1e10c080f878a28101f0e5450203e1c3056808ee870c0d50265a1c3056808eb038200db870c0c6a1c3051913631d3218201e0218031008600a402180250086008c009801900460054011801300260034009800b43873304a0930e1819943860a62254b0e1e8c10424c386062d0e1828a89c14387930410930e1818d43860a3226c70e1ccc10424c38606650e182988952806f006d020022600bc (by decide +kernel)

private def start130 := initial [1,2,15,15,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1328 : Closed start130 :=
  part start130 0x1c3814642d9070e05380a6c1cb250201e3960b0403c70e054909e32a540cb02b4805200540038013000e002c00380070814a9709408078e1c0ab012d6028803800a200a42098347430203c00d008109a01a3948101e347250203c0b540b4870e05190b641d3150201e3a60b0403c70e05290ae34a940d302748a95034c09d2003801300320034003800b000e001c205265c150201e387029c0535806200e0018801908260d1c8c080f003402042a8068e9204078d1d14080f01d601d21c3814542e124c9031a1c3814644d914a9031a1c3814644d9001a00580038013001a0038003800b000e001c0068006400e000d385365c0d0201e05140150034003400b0007002600340070007001600540052007000e003400320070006a4298e1c0a7014db4b81a0403c062804a00680068016000e004c0128012401a0038003800b000e001c0068006400e000d48531c38156025b80448148e1c0a3216c9162818b0e1c0a2a2708952818b0e1c0a2a270800b002a001c009800b001a001c0058007000e002c002a00700069c2932e058100f00f5009801900160054003801300160034003800b0026002500380070016001500380035214870e05340a8da5c0b0201e02d60230032002c00a80070026008c008a00b001a001c0058007000e002c002a0070006a4290e1c0aa8131c01e606c61c7130203c70e05150b8200db1d30b0201e1c7130203c70e05150b821d30d0201e2c7130203c70e05190b6300dda5c098201f478130203c0808078c71c260807812e00d3006d02103ca00bc (by decide +kernel)

private def start131 := initial [1,2,15,15,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1329 : Closed start131 :=
  part start131 0x28f09204078b1606b012e746c0b0203c02a00680038013000b004900a800e000e002c002c00a400e001c002c0035014c58e9204078b1606b012e62c5829605668b160a581594c78290203c58b03380a7362e058101e0250034009400b0007002600160092007001600160052007000e0016001a80a62c7290203c58b03380a73162c1530273858b054c09ca004b010a162c0c702d498f0320407c6982c100f00a401a00190058002c0128019003800a400b000b002a0064007000b001a002c0039212c58b03380a75a3c0c8101e9960b0403c049006800640160049004c002c01280190038002c00a8019001c002c006800b000e484b162c0d6025d800b00820909c5c250201e2c582b40476e2e0a8100f2a7058101e0150034009400b0025002600160092015001c005400580058014801600320058006a4298b160ad011dc2c582b404758b17a30410922c5818b0b160a2a270401b71a60b0403c0230062004c014800b004a004c00c800b002a008c009800b001a004c005800b000e162e6609412458b0332162c14c44a9532c160807808600c4009802900160094021802300260064005801500160034009800b0016001c2c5acc128248b1606a42c582a888d3006d02003e300bc (by decide +kernel)

private def start132 := initial [1,2,15,23,27]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1330 : Closed start132 :=
  part start132 0xc401041692c99028e05a52a540a381694993028e05a50290058020824841481a5801c010412420a41481a601a562c40a62154a019004104e4aa540a98139499302a604e502901cb63c0c8101e04e600700410550cad038100f8d9070201e039c03958b102948572b2640a5215ca015004104c4a64c0aa813140a404600820ae18d9290201e031800b00410570d2e058100f8d90b0201e031c03158b102928582b2640a4a160aa9502928582804c010412d20a404a00820b0195a290201e02d800d00410580d2e068100f95a0d0201e02dc02d6060402b6060405c602b98b2230403f0e4460407812e809300ad028011a00fb00bc (by decide +kernel)

private def start133 := initial [1,2,15,23,29]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1331 : Closed start133 :=
  part start133 0x18b41a0403f1702c0807e2d038100f018802082d271688c0807e2d038100fc5881530272b1688c0807e2e058100fc5881550262b170940807e2d068100fc588156025af168460807828012d00fb00bc (by decide +kernel)

private def start134 := initial [1,2,15,23,39]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1332 : Closed start134 :=
  part start134 0x31004105a4d2a40a3816952a5028e05a5468c0a3816940c4016008209213560b0201e0696007004104909ab038100f0052034c034ac5881544269805200820ac9952814b02b2a346052c0aca062013004104d0aad098100f02cb0038020826855681c080780290166816562c40a9213cd4a902a484f30094010415131a3029a05450310098020827859704c08078146002c010413c2cb8160403c01480a340a2b16205450a06a5481514281a54a05450a060118020829a418805401041402ab4320403c09b004500810b60c3a228101e04da022a04d6040404b6040403c604b98b4430403f0e8860407812e8092812d030017b00fb00bc (by decide +kernel)

private def start135 := initial [1,2,15,23,43]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1333 : Closed start135 :=
  part start135 0x31004105a4d2a40a3816952a5028e05a5468c0a3816940c4016008209212d50d0201e069600700410490808916a838100f034c034ac5881544269805200820ac9952814b02b2a346052c0aca062059746a190203c05cc00e008209a155a070201e02e6059a05958b102a484f352a40a9213cc02500410544c68c0a6815140c4026008209e165c130201e051800b004104f096a8c8100f2d5130201e051a05158b102a2850352a40a8a140d2a502a28503008c010414d20c402a00820a0155a190201e04d8022804085b045a984080f8b5128101e022a04d6040404b6040403c604b98b4430403f0e8860407812e8092812d030019a00fb00bc (by decide +kernel)

private def start136 := initial [1,2,15,23,45]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1334 : Closed start136 :=
  part start136 0xa5c0b0201f4b81a0403e9702c0807d2a40a3816994a9028e05a52ad148100fa5c130201e0a5568a40807d2e098100f02cd014802082b269704c0807d2e058100fa54814d02a29568a40807d2e068100fa54814e029ae97086080783001ac00fb00bc (by decide +kernel)

private def start137 := initial [1,2,15,23,57]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1335 : Closed start137 :=
  part start137 0x2251a3028e05a580890029468c0a3816991a3028e05a52ad118100f8d1814b02b2d5688c08078029468c0a58159b1a30296056532e118100f8d1814d02a319708c08078029468c0a68151b1a3029a054532e118100f55a230201e022804085b0458d84080f8b1928101e022a0230041053480f1812dd2e118100f871898101f1a302a884d262d118100f871918101f1a302b08492812d030020a00fb00bc (by decide +kernel)

private def start138 := initial [1,2,15,23,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1336 : Closed start138 :=
  part start138 0xc3a218101ec78430203d4e8860407cad10c100fc3a218101e02dd0e181b2048b43860ab012d602b70e1819543860a5225c70e1ccc10424c38606650e18298895201810171815200af00ad028022600fb00bc (by decide +kernel)

private def start139 := initial [1,2,15,23,99]
private def split1338 := fork start139 188
private def state1339 := pick split1338
private def split1341 := fork state1339 251
private def state1342 := pick split1341
private def split1344 := fork state1342 858
private def state1345 := pick split1344
private def split1347 := fork state1345 42
private def state1348 := pick split1347
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1349 : Closed state1348 :=
  part state1348 0x1b181718152468c0ab012d604d60c804a00820b0195a290201e02d8012804085b061d094080f026d0116016b (by decide +kernel)

private def split1350 := drop split1347
private def state1351 := pick split1350
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1352 : Closed state1351 :=
  part state1351 0x1b1817181520139c58a06b012e60c804900810b0093a288101e02e8013004105b0e2d098100f0275010e0173 (by decide +kernel)

private def split1353 := drop split1350
private def state1354 := pick split1353
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1355 : Closed state1354 :=
  part state1354 0x364014802082b840a929708c0807c58a06a413480c80d9005100810ae002a48d1814b02b2a8f08a0407832a5c098201f478130203c9933982084901a601a4 (by decide +kernel)

private def split1356 := drop split1353
private def state1357 := pick split1356
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1358 : Closed state1357 :=
  part state1357 0x36302e3012802082a865688c0807c58a069413c60c80d8c0b8c04900810aa08d1814d02a2a4e88a040783295a058201f2740b0203c58b3982084901e601e3 (by decide +kernel)

private def split1359 := drop split1356
private def state1360 := pick split1359
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1361 : Closed state1360 :=
  part state1360 0x2102f00177c0be2d068100f018402042d8001a00820b0102e3347290201e0594054868e4a0403c0a28d1c8c08078136812e80340104140268e320403d8b1031a0b63347150201ea54818d05b1a346063416c6f017740bb805ca95031a0b63347098201ed8171a340c682d8cd1c0e0807807680bb205d802e031004105b0e1d064080f006402042c000b8c0b48c9ca2040781520149193924080f0275327228101e04ba00c8040850032640a3216c664e310203d52a05190b63327148101e8d1828c85b1ae05c01900810910580b962c0ac81214a817327098101e38702b204852805cc9c0e0407807347058201e64e0b0203c58b3982084903640363 (by decide +kernel)

private def split1362 := drop split1359
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1346 : Closed state1345 :=
  divide state1345 42 (by decide +kernel)
    (step split1347 branch1349
    (step split1350 branch1352
    (step split1353 branch1355
    (step split1356 branch1358
    (step split1359 branch1361
    (endFork split1362 (by decide +kernel)))))))

private def split1363 := drop split1344
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1343 : Closed state1342 :=
  divide state1342 858 (by decide +kernel)
    (step split1344 branch1346
    (endFork split1363 (by decide +kernel)))

private def split1364 := drop split1341
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1340 : Closed state1339 :=
  divide state1339 251 (by decide +kernel)
    (step split1341 branch1343
    (endFork split1364 (by decide +kernel)))

private def split1365 := drop split1338
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1337 : Closed start139 :=
  divide start139 188 (by decide +kernel)
    (step split1338 branch1340
    (endFork split1365 (by decide +kernel)))

private def start140 := initial [1,2,15,23,101]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1366 : Closed start140 :=
  part start140 0xc5a0d0201ecb81a0403d5683408079ab188100fa5c0d0201f2b41a0403cd588c08079ab10c100f062cb81a0403c05d0d1a05340a8c0176c5a0d0201e04ea021c02e605c602b6cb81a0403c99a4604079a340a6215498b41a0403f0e8460407812e809300ad029036b00fb00bc (by decide +kernel)

private def start141 := initial [1,2,15,23,105]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1367 : Closed start141 :=
  part start141 0x62e058100f65c0b0201e06c6054a95281aa04c90d1a06a8132400b002a002c00680150016002c003840a4ab4320403d568340807962c0a7014d800a80408570152d44080f2a5a28101e032c0324054b162819305828d1a064c160a0130032002c00a800b001a004c00580130012802c003800b000a9c29009201021601274510203c05d31684c08078029162c0ac8121c02e6060402b6cb8160403c996460407962c0a6215498b4230403f0e8460407812e809300ad029038a00fb00bc (by decide +kernel)

private def start142 := initial [1,2,15,23,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1368 : Closed start142 :=
  part start142 0x30f0260407b1e04c080fa5c098201e4c982aa04c652e04c100f0274264c155026389930554098a95a290201e4c982ac04b652e04c100f95a0d0201e4c982ac04b713260ab012d602b64c9819513260a5225c6060405c602b84c99cc10424932606c44c982b0889300ad02803a400fb00bc (by decide +kernel)

private def start143 := initial [1,2,15,23,120]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1369 : Closed start143 :=
  part start143 0x2241c3828e05a580890029070e0a3816981c3828e05a54ad118100f0e1c1530272e5681c08078029070e0a98139c1c382a604e552e118100f0e1c155026329702c08078029070e0aa8131c1c382aa04c5016980b5b1e094080f004a0e1c0cd02a530e84a04078025070e06c8122c003804104b480ad870e06541c382948971870f330410921c38199070e0a6225481c39cc10424870e06c41c382b0889300ad028040200fb00bc (by decide +kernel)

private def start144 := initial [1,2,15,29,29]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1370 : Closed start144 :=
  part start144 0x62e068100fc5c0b0201f871070203f0e10346c5881514480b0e2160407e1c206958b102a488f180c400e0031003400c400c80310030801c005850aa031004105a4e2e118100fc5c250201f8b8460403f162054c09cec5881530272b1708c0807e2e058100fc5881550262b170940807e2e068100fc588156025af170460807828012d00bc (by decide +kernel)

private def start145 := initial [1,2,15,29,30]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1371 : Closed start145 :=
  part start145 0x30f0320407e1c44c080fc38858101e030804085b061c42c080fc3840d2b162054911e3c38898101f87081a962c40aa223498b0a60403f0e24a040782a0135012d00bc (by decide +kernel)

private def start146 := initial [1,2,15,29,45]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1372 : Closed start146 :=
  part start146 0x62c348100fa54710201f8b8430403c1862e04c100fc58814c42a931704c0807e2e058100fc58814d02a2b170540807e2e068100fc58814e029ac0620070018801a00620064018801840520058014801500520051385601ac012d00bc (by decide +kernel)

private def start147 := initial [1,2,15,29,46]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1373 : Closed start147 :=
  part start147 0xc38a88101f8b8460403f170940807e2e118100fc5881530273b162054c09caa3c148101f478250203d1e2a2040782801b4012d00bc (by decide +kernel)

private def start148 := initial [1,2,15,29,51]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1374 : Closed start148 :=
  part start148 0x18b81a0403f1702c08078e9988100f018802082d271704c08078e9988100fc58814b02b2b1704c0807e2e058100fc58814d02a2b170540807e2e068100fc58814e029af17086080783001da012d00bc (by decide +kernel)

private def start149 := initial [1,2,15,29,53]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1375 : Closed start149 :=
  part start149 0x62e128100f01eb012d00bc (by decide +kernel)

private def start150 := initial [1,2,15,29,54]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1376 : Closed start150 :=
  part start150 0xc38a48101ec78490203f1708c0807e2e058100fc5881550262a549c40807e2e068100fc588156025ad1e292040782801f3012d00bc (by decide +kernel)

private def start151 := initial [1,2,15,29,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1377 : Closed start151 :=
  part start151 0x62e10c100f0226012d00bc (by decide +kernel)

private def start152 := initial [1,2,15,29,99]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1378 : Closed start152 :=
  part start152 0xa900a3009b00620070018801a006200640188018405200580148015005200513856c5c250201f8b102ac04b5801a0102134034e290203c69c4a0407816a816900d22952066415489528199055200c400e0031003400c400c8031003080640070019001a0064006270ab8b82a0403f16205380a6b003402042a8069c9204078d3914080f01d601d2c5c0d0201f8b8160403f170260807821035a012d00bc (by decide +kernel)

private def start153 := initial [1,2,15,29,101]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1379 : Closed start153 :=
  part start153 0x62e068100f036b012d00bc (by decide +kernel)

private def start154 := initial [1,2,15,29,102]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1380 : Closed start154 :=
  part start154 0xc3c0c8101ec78190203f1708c0807e2e058100fc5881550262b170940807e2e068100fc588156025af1704608078280373012d00bc (by decide +kernel)

private def start155 := initial [1,2,15,29,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1381 : Closed start155 :=
  part start155 0x62e04c100f03a4012d00bc (by decide +kernel)

private def start156 := initial [1,2,15,29,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1382 : Closed start156 :=
  part start156 0x72cc40807e2e128100fc588156025ac72cc408078d1ca4080f1a3928101e05aa05a43a6620403f170540807e2c40a7014d63a6620403c68e9204078d1d14080f01d601d2c5c0d0201f8b8160403f17026080782103ca012d00bc (by decide +kernel)

private def start157 := initial [1,2,15,29,114]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1383 : Closed start157 :=
  part start157 0x18b81a0403f1702c0807810100f180c400e0031003400c400c80310030801c005850aa031004105a4e2e118100f1c3650201e386c60403f162054c09cec5881530272b1708c0807e2e058100fc5881550262b170940807e2e068100fc588156025af17046080782803d2012d00bc (by decide +kernel)

private def start158 := initial [1,2,15,29,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1384 : Closed start158 :=
  part start158 0x18710b0203f1708c0807e2e128100fc5c230201f8b102a604e762c40a9813942d4e20403f170940807e2e068100fc588156025ad1e216040782803e3012d00bc (by decide +kernel)

private def start159 := initial [1,2,15,51,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1385 : Closed start159 :=
  part start159 0x65c218201f166430203f170860807ca990c100f870c15a023ba1c303540992933218101f8b8430403e34c860807c3860ac8121d0e181ac04b9c5990c080fa5c218201f2a6430403e1c30558096e870c0d90244a4cc860407d2e10c100f8d3218201f0e182aa04c7438606d011e63a6430403c0430062010c0148043004a010c011a1c399822849022601da00bc (by decide +kernel)

private def start160 := initial [1,2,15,51,85]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1386 : Closed start160 :=
  part start160 0x62e0a8100fa5c150201f2a62a0403e34c54080780f1812d810100f1812e62e0a8100f46aa18101ea9502b08492812d03102eb01da00bc (by decide +kernel)

private def start161 := initial [1,2,15,51,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1387 : Closed start161 :=
  part start161 0x1878230203e8f0460407b2e08c100f468c14d02a324ccc20407c998a4080f468c0da023d51a305340a8a65c118201e8d1829c0536459984080f8b3128101e8d181b2048aa3460a7014d604b68d181a523460a9223c68d1acc10424a34606a48d182a888d2010100f180d2012e812d030032501da00bc (by decide +kernel)

private def start162 := initial [1,2,15,53,53]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1388 : Closed start162 :=
  part start162 0x18402042d830f04a040780894a940a381697878290203c04a00680128016004a004c006800e000e002c0038007001a001900380035014e5681c0807e1e0a4080f00f3952814702d3254a051c0b4a014402042b828f02a040780c94a940a581597478190203c04a00680128016004a004c00a800e000e002c00a800a400e001c00380035014e5581c0807d1e064080f0173952814b02b3654a052c0aca65c250201e02480408580499544080f9328c8101e02e8cb84a0403c0a300a364ca260407c9941c080f012402042e024cac20407c994a4080f00f5012802082a25970940807ca940a7014d8cb84a0403e54a057008ac012801a004a00580128013004a0049006800e002a002c00a800a401a001c00680065214e54a05380a6d952814e029ac04300810a70872838101f2a502a28501012dd2e128100f872898101f2a502a884d262e128100f872918101f2a502b08492812d03001eb00bc (by decide +kernel)

private def start163 := initial [1,2,15,53,54]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1389 : Closed start163 :=
  part start163 0x24ca260407c99206352a5028c89b2499206352a5028c89b1c9948c080f93240caa54a052912e593240caa54a052912e363c248101f265230203e4ca2604078092010215412a4c60403e4ca8a040783201f301eb00bc (by decide +kernel)

private def start164 := initial [1,2,15,53,57]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1390 : Closed start164 :=
  part start164 0x112952814702d2c044803ce54a051c0b4c952814702d28064a54a052c0acb01920173952814b02b3654a052c0aca952630201f1a2ca0403c10812dd2e128100f871898101f2a502a884d262e128100f871918101f2a502b08492812d030020a01eb00bc (by decide +kernel)

private def start165 := initial [1,2,15,53,58]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1391 : Closed start165 :=
  part start165 0x932a28101e2e5450203e2c5034a09e3872a28101f16281a94a940aa2234d16281a94a940aa22349265450203f170940807c68b28100f95281590243a2c503580973872a28101f16281b14a940ac2224d16281b14a940ac2224b265450203e970940807c68b28100f95281550263a2c5036808f3a3c228101ec78450203e2c5037008b4011401900450054011401300450046204a021201eb00bc (by decide +kernel)

private def start166 := initial [1,2,15,53,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1392 : Closed start166 :=
  part start166 0x52e128100f65c250201f0e5450203e1cac20407c39514080f870c0d90245a1c303640912872b08101f0e181b4047ac394a4080f870c0da023ce1ca260407821022601eb00bc (by decide +kernel)

private def start167 := initial [1,2,15,53,85]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1393 : Closed start167 :=
  part start167 0x62e128100fc5c250201e8d5430203e54a05610926952815842497170940807ca940ac8121b8b84a0403c09d654a0564090e95281590242a970940807b2e128100f952815c022b004a00680128016004a004c0128012402a003800a800b002a0029385302eb01eb00bc (by decide +kernel)

private def start168 := initial [1,2,15,53,86]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1394 : Closed start168 :=
  part start168 0x1878290203e8f0520407c994a4080f54a650201f878290203c09b54a903640915952814e029ae1ca52040783002f301eb00bc (by decide +kernel)

private def start169 := initial [1,2,15,53,89]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1395 : Closed start169 :=
  part start169 0x14b84a0403d970940807a6c928100f65c250201e022b2a5029c0536a6c928100f4a9b08101e953450203c0458044a5684c0807cad098100f932b08101e01eb4b84a0403c09d254a0554098e00f34d9250201f2a6260403d32c940807806d021030a01eb00bc (by decide +kernel)

private def start170 := initial [1,2,15,53,90]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1396 : Closed start170 :=
  part start170 0xc3c128101f478250203d97094080780ba264ac8100f028c932b08101f265290203d2a5036808f5012802082a25970940807ca940a7014d8cb84a0403c014e54a05380a6d952814e029ac0808096e970940807c3944c080f9528154426921ca460407a54a06c52a502b08892812d030031201eb00bc (by decide +kernel)

private def start171 := initial [1,2,15,53,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1397 : Closed start171 :=
  part start171 0x61e08c080fa3c118101f265230203d970940807ca940a7014d9878230203c09b51a303640915952814e029ae1ca460407830032501eb00bc (by decide +kernel)

private def start172 := initial [1,2,15,53,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1398 : Closed start172 :=
  part start172 0x14b84a0403d9389408079a7128100f00f3264c0ce029cc10800e010214e01c7430203e54a05450a0695281514280a970940807ca940aa813194b84a0403c09d254a0554098e95281550262b170940807ca940ac8121b8b84a0403c09d654a0564090e95281590242804a00680128016004a004c0128012400e002c0038007000e000d385303ca01eb00bc (by decide +kernel)

private def start173 := initial [1,2,15,53,114]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1399 : Closed start173 :=
  part start173 0x1878290203c68d036808f31c3650201f2a5028e05a551e064080f1a340d6025cc70d940807ca940a5815952650d0203d970940807ca940a7014d9878450203c012868d03640915952814e029ae1ca1a040783003d201eb00bc (by decide +kernel)

private def start174 := initial [1,2,15,53,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1400 : Closed start174 :=
  part start174 0xb941c080f162c0d1a54a05451202172898101e2c581a94a940aa223482e5230203c58b036295281584449404a00680128016004a004c0128012400b0029002c006400b000d385303e301eb00bc (by decide +kernel)

private def start175 := initial [1,2,15,53,120]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1401 : Closed start175 :=
  part start175 0x112952814702d2c044803ce54a051c0b4c952814702d28064a54a052c0acb01920173952814b02b3654a052c0aca932838101e1e2ca0403e1ca0e0407830040201eb00bc (by decide +kernel)

private def start176 := initial [1,2,15,60,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1402 : Closed start176 :=
  part start176 0x28f0860407b1e10c080fc5c218201f0e182b20486d1e10c080f878a48101f0e3490203e1c30564090e870c0d6025da1c30564090ac5c218201f0e182b40476d1e10c080f878a28101f0e5450203e1c3056808ee870c0d50265a1c3056808eb038200db870c0c6a1c3051913631d3218201e0218031008600a402180250086008c009801900460054011801300260034009800b43873304a0930e1819943860a62254b0e1e8c10424c386062d0e1828a89c14387930410930e1818d43860a3226c70e1ccc10424c38606650e182988952806f006d020022600bc (by decide +kernel)

private def start177 := initial [1,2,15,60,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1403 : Closed start177 :=
  part start177 0x871518201e8d2c30403e1c303640912872518201e8d4c30403e1c3036808f3a3c218101ec78430203e1c3037008b4010c01880430052010c01280430046008c00c8023002a008c009a1c3e18240490325022600bc (by decide +kernel)

private def start178 := initial [1,2,15,60,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1404 : Closed start178 :=
  part start178 0x2970860807b2e10c100f871470201f4b8430403c045a1c30558096e870c0d90244a1c91c0807d2e10c100f00f6870c1550263a1c3036808f3163a18101f0e1818d43860a3226c63a6430403c0e080d8c74c860807806f006d02103ca022600bc (by decide +kernel)

private def start179 := initial [1,2,15,60,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1405 : Closed start179 :=
  part start179 0x32e10c100fa3c218101f0e181ac04ba0b330c100f870c0d6025cf0f0860407c38606d011ea2d4c30403e1c3036808f3010c01880430052010c01280430046002c00a800b001a002c003a1c3e182404903e3022600bc (by decide +kernel)

private def start180 := initial [1,2,15,113,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1406 : Closed start180 :=
  part start180 0x1c3814642d9070e05380a6c1cb250201e3960b0403c70e054909e32a540cb02b4805200540038013000e002c00380070814a9709408078e1c0ab012d6028803800a200a42098347430203c00d008109a01a3948101e347250203c0b540b4870e05190b641d3150201e3a60b0403c70e05290ae34a940d302748a95034c09d2003801300320034003800b000e001c205265c150201e387029c0535806200e0018801908260d1c8c080f003402042a8068e9204078d1d14080f01d601d21c3814542e124c9031a1c3814644d914a9031a1c3814644d9001a00580038013001a0038003800b000e001c0068006400e000d385365c0d0201e05140150034003400b0007002600340070007001600540052007000e003400320070006a4298e1c0a7014db4b81a0403c062804a00680068016000e004c0128012401a0038003800b000e001c0068006400e000d48531c38156025b80448148e1c0a3216c9162818b0e1c0a2a2708952818b0e1c0a2a270800b002a001c009800b001a001c0058007000e002c002a00700069c2932e058100f00f5009801900160054003801300160034003800b0026002500380070016001500380035214870e05340a8da5c0b0201e02d60230032002c00a80070026008c008a00b001a001c0058007000e002c002a0070006a4290e1c0aa8131c01e606c61c7130203c70e05150b8200db1d30b0201e1c7130203c70e05150b821d30d0201e2c7130203c70e05190b6300dda5c098201f478130203c0808078c71c260807812e00d3006d02103ca00bc (by decide +kernel)

private def start181 := initial [1,2,15,113,114]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1407 : Closed start181 :=
  part start181 0x347230203c68d032a1c3814a44b9468d032a1c3814a44b8c68e8604078d1a069438702a488f30d1a069438702a488f1801a003800680070825001c01041242347430203c68e460407801a01021240386960403c68e2a040782203d203ca00bc (by decide +kernel)

private def start182 := initial [1,2,15,113,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1408 : Closed start182 :=
  part start182 0xb1c4c080f162c0c5870e05151384162c0c5870e05151382163918101e2c581930e1c0a4a260a2c581930e1c0a4a26042c7430203c58b03461c381514481858b03461c381514480800e004c002c012400e002c002c00a400e001c002c006400e000d385303e303ca00bc (by decide +kernel)

private def start183 := initial [1,2,15,116,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1409 : Closed start183 :=
  part start183 0x28f09204078b1606b012e746c0b0203c02a00680038013000b004900a800e000e002c002c00a400e001c002c0035014c58e9204078b1606b012e62c5829605668b160a581594c78290203c58b03380a7362e058101e0250034009400b0007002600160092007001600160052007000e0016001a80a62c7290203c58b03380a73162c1530273858b054c09ca004b010a162c0c702d498f0320407c6982c100f00a401a00190058002c0128019003800a400b000b002a0064007000b001a002c0039212c58b03380a75a3c0c8101e9960b0403c049006800640160049004c002c01280190038002c00a8019001c002c006800b000e484b162c0d6025d800b00820909c5c250201e2c582b40476e2e0a8100f2a7058101e0150034009400b0025002600160092015001c005400580058014801600320058006a4298b160ad011dc2c582b404758b17a30410922c5818b0b160a2a270401b71a60b0403c0230062004c014800b004a004c00c800b002a008c009800b001a004c005800b000e162e6609412458b0332162c14c44a9532c160807808600c4009802900160094021802300260064005801500160034009800b0016001c2c5acc128248b1606a42c582a888d3006d02003e300bc (by decide +kernel)

private def start184 := initial [1,2,15,116,120]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1410 : Closed start184 :=
  part start184 0x3a61604078b541c080f0e9858101e2c5829605668b160a5815941e30b0203c5ca0e0407878c2c080f162c1530273858b054c09ca166438201e1ca8b0403f170260807802600a40058025000e008c009801900160054003801300160034003800b0016001c4c9f0c12824820040203e300bc (by decide +kernel)

private def start185 := initial [1,2,29,29,29]
private def split1412 := fork start185 301
private def state1413 := pick split1412
private def split1415 := fork state1413 8
private def state1416 := pick split1415
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1417 : Closed state1416 :=
  part state1416 0x62d038100f004a0e3498201e346818b05c262d02c100f03c3007cc5c130201f8b4260403c01f51e20e0407e2c40a4a160a00ac016d8b102a604e5802b007b62c40aa813198b8460403f1688c08078182803f000e010214e10f1070203f16205450a06007b (by decide +kernel)

private def split1418 := drop split1415
private def state1419 := pick split1418
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1420 : Closed state1419 :=
  part state1419 0xc59070201e00962c6930403c68d031a0b6403c2009cc5c150201f8b22a0403c02751e2160407e2c40a5215ca00ac016d8b102a604e5002b008b62c40ab012d98b84a0403f1649408078172804f0016010215210f10b0203f162054909e6009a (by decide +kernel)

private def split1421 := drop split1418
private def state1422 := pick split1421
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1423 : Closed state1422 :=
  part state1422 0x18b2160403c0130a95031a0b63038200dbc5a190201f8b2320403c03751e2260407e2c40a62154a00ac01ed8b102aa04c5002b008b62c40ab012d78b4520403f164a408078152806f0026010215a10f1130203f162055109a600da (by decide +kernel)

private def split1424 := drop split1421
private def state1425 := pick split1424
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1426 : Closed state1425 :=
  part state1425 0x55c58814942c08056f16205290ae3468c0d4b162055111a4018801c0062006801880190062006100c800e00320034008c00c40230029008c0095215716205310aa40202018801c00620068018801900620061009800d00230031009800b00230029008c0095215716205250b0201e3018801c0062006801880190062006100a800e0023003100a800b00230029008c0095215716205290ae301a4018801c0062006801880190062006100c800e00320034008c00c40230029008c0095215716205310aa4015e015a (by decide +kernel)

private def split1427 := drop split1424
private def state1428 := pick split1427
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1429 : Closed state1428 :=
  part state1428 0x56c58815142808096f162054909e3870c0ccb162053112a4018801c00620068018801900620061014801600520054010c01440430049010c0115215b162055109a40302018801c00620068018801900620061011801500430051011801300430049010c0115215b16205450a0202e3018801c00620068018801900620061012801600430051012801300430049010c0115215b162054909e302a4018801c00620068018801900620061014801600520054010c01440430049010c0115215b162055109a4025d025a (by decide +kernel)

private def split1430 := drop split1427
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1414 : Closed state1413 :=
  divide state1413 8 (by decide +kernel)
    (step split1415 branch1417
    (step split1418 branch1420
    (step split1421 branch1423
    (step split1424 branch1426
    (step split1427 branch1429
    (endFork split1430 (by decide +kernel)))))))

private def split1431 := drop split1412
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1411 : Closed start185 :=
  divide start185 301 (by decide +kernel)
    (step split1412 branch1414
    (endFork split1431 (by decide +kernel)))

private def start186 := initial [1,2,29,29,30]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1432 : Closed start186 :=
  part start186 0xc3840d2b162054911e3c3840d4b162055111a4c3840d1b16205451202c3840d2b162054911e3c3840d4b162055111a4025d025ac3840cab162052912e3c3840ccb162053112a4c3840c9b16205251302c3840cab162052912e3c3840ccb162053112a4015e015ac38898101f8710b0203f0e20e04078080135012d (by decide +kernel)

private def start187 := initial [1,2,29,29,45]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1433 : Closed start187 :=
  part start187 0x3161a40807d2a388100f870c0d30275818006e8026010213a04e9230203f16205310aa5c58814c42a9004900810aa0017401d2c58814d02a3004900810aa000f501d2a56310201f469490203c03d405d316205340a8dc58814d02a2804500810aa0028a019401d3c58814e029b004500810aa0028a011501d3a55310201f469450203c0454065316205380a6dc58814e029ac0620070018801a00620064018801840520058014801500520051385601ac012d (by decide +kernel)

private def start188 := initial [1,2,29,29,46]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1434 : Closed start188 :=
  part start188 0x43c544080f478a88101e4e8e20403f1641c080781b201e1004e62e0a8100fc59150201e013a8f1510203f16205290ae5878a88101f46881a562c40a9223cc0135478150203e8f0260407d1a2062c170800f98b8260403f1684c0807803ea3c544080fc58814942c161e2a20407d1a2068d8b102a28903003d80801b4012d (by decide +kernel)

private def start189 := initial [1,2,29,29,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1435 : Closed start189 :=
  part start189 0x43c41c080f870c0c9b16205251302878858101f0e1819562c40a5225c70f1130203e1c30332c58814c44a900620070018801a00620064018801840430051010c0124043004538560226012d (by decide +kernel)

private def start190 := initial [1,2,29,29,101]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1436 : Closed start190 :=
  part start190 0x34e310201e04b78b102a484f19a7188100f01e3025cc58815442690d38c408079a3928100fc5881524278cd1ca40807e2c40aa2134804ba04b46ac620403c056f16205290ae3356310201e05c602b98b1029885521ab188100f347150201f8b1029485719a38c8100fc58814c42a900578056b168340807806de2d068100fc59190201e01ba4cd230203f16205310aa5266948101e01bc4cd0d0203c01300810ad0266a18101f8b102a884d3006d62e068100f009cc5c0d0201f8b22a0403c027459a460407e2c40a5215ca2cd310203c027859a2a04078016010215202cd430203f162054909e6009ac5a0d0201e6ac620403cd38c40807803d808036b012d (by decide +kernel)

private def start191 := initial [1,2,29,29,102]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1437 : Closed start191 :=
  part start191 0xc99034ac5881524478cc990352c58815444690015b16205450a0232640d2b162054911e332640d4b162055111a4025d025a32640cab162052912e332640ccb162053112a40055c58814942c08c99032ac58814a44b8cc990332c58814c44a90057805680130c9903160b8200db478898101e64c819962c40a62254b0f1130203cc990352c588154446980368012cc99030e0bc2009c478858101e64c819562c40a5225cb0f10b0203cc99034ac5881524479802680e131681608079932061c178600f98b8260403f1684c0807803ea3c41c080fc58814942c171708c0807e2d118100f0305007e878838101f8b102a28503003d8080373012d (by decide +kernel)

private def start192 := initial [1,2,29,29,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1438 : Closed start192 :=
  part start192 0x1871130203c9b1c40807813a013a016962c40aa8131801ec4cb0d0203c0b48996620407932c64080f264c0ce029d31620554098ec588155026289d262040793a454080f264c0cd02a531620558096c0116266948101e4cd0d0203c0b4c99a620407933454080f264c0cd02a531620558096ec588156025ad1e226040782803a4012d (by decide +kernel)

private def start193 := initial [1,2,29,30,45]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1439 : Closed start193 :=
  part start193 0x62c348100f01ac0135012d (by decide +kernel)

private def start194 := initial [1,2,29,30,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1440 : Closed start194 :=
  part start194 0x61c41c080fc3840c9b16205251302c38858101f870819562c40a5225c7871130203f0e10332c58814c44a900610070018401a00610064018401880430052010c01280430046384e02260135012d (by decide +kernel)

private def start195 := initial [1,2,29,30,101]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1441 : Closed start195 :=
  part start195 0x30e1034ac5881524478f0e10352c58815444690d38c4080780f180d2012e812d61c206558b102948971e1c206658b1029889521ab188100f02e302a4015e015ac38898101f8710b0203f0e20e0407808036b0135012d (by decide +kernel)

private def start196 := initial [1,2,29,30,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1442 : Closed start196 :=
  part start196 0x61c44c080f03a40135012d (by decide +kernel)

private def start197 := initial [1,2,29,45,53]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1443 : Closed start197 :=
  part start197 0x1d3c58814e029b0074c065316205380a6dc58814e029ac0620070018801a006200640188018405200580148015005200510128013004a0049485601eb01ac012d (by decide +kernel)

private def start198 := initial [1,2,29,45,54]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1444 : Closed start198 :=
  part start198 0x874a48101e8f1490203c9d29204078b9388100fc5a290201f4ac620403e1d2920407c992068d8b102a28903003d80801f301ac012d (by decide +kernel)

private def start199 := initial [1,2,29,45,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1445 : Closed start199 :=
  part start199 0x10f1130203e1c30332c58814c44a900620070018801a00620064018801840520058014801500520051010c012404300454856022601ac012d (by decide +kernel)

private def start200 := initial [1,2,29,45,77]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1446 : Closed start200 :=
  part start200 0x326988100f64e310201ec9a620403c0971938c40807b26988100f02204ba04b54aa620403e958c40807d2a988100f015ca56310201f4aa620403c0880af00ad62c948100fc5a290201f8b2520403c0377168a40807e2c948100f02201bc01b58b2520403e954c40807b26988100f009ac5a290201f4ac620403d938c40807803d80802ac01ac012d (by decide +kernel)

private def start201 := initial [1,2,29,45,78]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1447 : Closed start201 :=
  part start201 0x1931c4080793a4c4080fc58814c42a91931c40807e2c40a681519871310203c0a358b1036808f5c58814d02a29931c40807e2c40a7014d9871310203c09b58b103640915c58814e029ac0620070018801a00620064018801840520058014801500520051385602b401ac012d (by decide +kernel)

private def start202 := initial [1,2,29,45,85]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1448 : Closed start202 :=
  part start202 0x96f162054909e354b310201ea9c620403c078d52cc40807812e812d52a988100f015cc58814c42a92958c40807d2a988100f02a4015e015ac59290201e01ba8d5130203f16205310aa554b310201e01b58b2520403e954c408078016010215202d5430203f162054909e6009ac5a290201f4ac620403d538c40807803d80802eb01ac012d (by decide +kernel)

private def start203 := initial [1,2,29,45,86]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1449 : Closed start203 :=
  part start203 0x4e9230203d4a90332c58814c44a954a90332c58814c44a90074b16205340a8c01d20174c58814d02a3716205340a8a54a710201f871290203c09b54a903640915c58814e029ac0620070018801a00620064018801840520058014801500520051385602f301ac012d (by decide +kernel)

private def start204 := initial [1,2,29,45,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1450 : Closed start204 :=
  part start204 0x3161a40807d1a48c080f478a48101e8f1450203e1d2460407830032501ac012d (by decide +kernel)

private def start205 := initial [1,2,29,45,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1451 : Closed start205 :=
  part start205 0x12de2c40a9213c6396620403c71ca40807812d52a988100f1d3310201e38e520403c056b164a408078e9988100f1cb310201e01b58b2520403e954c408078016010215202c7430203f162054909e6009ac5a290201f4ac620403c00700810a700e3a18101f8b102a28503003d80803ca01ac012d (by decide +kernel)

private def start206 := initial [1,2,29,45,114]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1452 : Closed start206 :=
  part start206 0xae62c40a62154801ba4e9230203f16205310aa5c58814c400d008112a00174c58814d02a330e292040780258d1a06d011eb8b1029a054500ca62c40a7014d9871450203c012868d03640915c58814e029ac0620070018801a00620064018801840520058014801500520051385603d201ac012d (by decide +kernel)

private def start207 := initial [1,2,29,45,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1453 : Closed start207 :=
  part start207 0x18710b0203e8d21604078b9388100f01d3c58814e029b0074c065316205380a6dc58814e029ae1d216040783003e301ac012d (by decide +kernel)

private def start208 := initial [1,2,29,46,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1454 : Closed start208 :=
  part start208 0x43c544080f022601b4012d (by decide +kernel)

private def start209 := initial [1,2,29,46,86]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1455 : Closed start209 :=
  part start209 0x878a88101e8f1510203c9d1c408078b5388100f53a288101f46c290203d4b8a20407803d80802f301b4012d (by decide +kernel)

private def start210 := initial [1,2,29,46,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1456 : Closed start210 :=
  part start210 0x23c544080f032501b4012d (by decide +kernel)

private def start211 := initial [1,2,29,46,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1457 : Closed start211 :=
  part start211 0x21e2a20407a3c544080f274710201f8b20e0403c027458e460407e2c40a5215ca2c7430203e8d1034ac58815244798026b1681c0807803e871c8c080fc58814942c1438e860407d1a2068d8b102a28903003d80803ca01b4012d (by decide +kernel)

private def start212 := initial [1,2,29,46,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1458 : Closed start212 :=
  part start212 0x1871510203c072e8d103380a73172a88101e04e78b102a604e762c40a9813942d4e20403c5caa204078b3544080fc588156025ad1e2a2040782803e301b4012d (by decide +kernel)

private def start213 := initial [1,2,29,60,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1459 : Closed start213 :=
  part start213 0x43c41c080f870c0c9b16205251302878858101f0e1819562c40a5225c70f1130203e1c30332c58814c44a900620070018801a00620064018801840430051010c0124043004538560226012d (by decide +kernel)

private def start214 := initial [1,2,29,60,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1460 : Closed start214 :=
  part start214 0x871918101e8d3430203e1e2920407c3c4a4080f870c0da023ce1e2a20407c3c4c4080f870c0dc022d21e20e040781103250226012d (by decide +kernel)

private def start215 := initial [1,2,29,60,101]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1461 : Closed start215 :=
  part start215 0x10f1310203e1e252040799350c080f010c020429c21e292040799350c080f870c0d6025ce1e2920407c3c4a4080f870c0da023ce1e2a20407c3c4c4080f870c0dc022d21e20e0407811036b0226012d (by decide +kernel)

private def start216 := initial [1,2,29,60,102]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1462 : Closed start216 :=
  part start216 0x19b10c080f878858101f0e1819562c40a5225c70f1130203e1c30332c58814c44a900620070018801a00620064018801840430051010c01240430045385603730226012d (by decide +kernel)

private def start217 := initial [1,2,29,60,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1463 : Closed start217 :=
  part start217 0x43c44c080f03a40226012d (by decide +kernel)

private def start218 := initial [1,2,29,101,120]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1464 : Closed start218 :=
  part start218 0x31640e08078b341c080f0e1c0cab162052912e3266838101e1c3819962c40a6225482cd070203c387034ac5881524478c99a0e0407870e06a58b102a888d21a381c100f001c01180070026001c0058007000e204a0402036b012d (by decide +kernel)

private def start219 := initial [1,2,29,102,120]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1465 : Closed start219 :=
  part start219 0x30e20e0407814962c40a9813961c7190203f162054c09ca02d2c58815502630396320407e2c40aa813141d2e20403d1e20e040782804020373012d (by decide +kernel)

private def start220 := initial [1,2,29,108,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1466 : Closed start220 :=
  part start220 0x1871130203c9b1c40807813a013a016962c40aa8131801ec4cb0d0203c0b48996620407932c64080f264c0ce029d31620554098ec588155026289d262040793a454080f264c0cd02a531620558096c0116266948101e4cd0d0203c0b4c99a620407933454080f264c0cd02a531620558096ec588156025ad1e226040782803a4012d (by decide +kernel)

private def start221 := initial [1,2,29,108,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1467 : Closed start221 :=
  part start221 0xc38898101e4d8e20403c5a9c408078b944c080f274858101e2e5130203f1620558096ec588156025ad1e226040782803e303a4012d (by decide +kernel)

private def start222 := initial [1,2,60,60,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1468 : Closed start222 :=
  part start222 0xcb8430403c0490068011401900430062012401600450054010c0148045004c010c01280430046484e026b870c0d30274d56886080780a200e00228032008600c4028802c008a00a80218029008a009802180250086008c909d0e181aa04ca1ab10c100f018401c0061006801140190043006201140150043005201140130043004a010c0119213a1c303640915010c020829a52e486040780a400e00250034008600c2025002c00a400a802180288094009802180248086008a90ad0e182ac04b643a584080f872b08101f0e182ac04b743a514080f872a28101f0e182ac04b7438606c8122d0e182ac04b595a90c080f018801c004a0068018801900430061012801600430051012801300430049010c0115215a1c3056808ed878a88101f0e5510203e1c3056808ee878a28101f0e5450203e1c3056808ee870c0d50265a1c3056808eb1b3218101e029003800c400d00310032008600c2029002c00a400a80218028808600920218022a42b43860ae0115b0f1490203e1d2920407c3860ae0115d0f1450203e1d28a0407c3860ae0115d0e181a604eb43860ae011590e1f0c10424c386061d0e1828689e1803e4386062d0e1828a89c21ab10c100f010c01880430052010c01280430046008c00c8023002a001c00980070016001c003a1c3b1825049870c0c9a1c30525130565c218201e0218031008600a402180250086008c0058015000e004c005800d000e002c00380074387c304a0930e1818743860a1a2786ab4430403c0430062010c0148043004a010c01180130032001c0098013001a001c0058007000e870f460941261c30316870c14544e10d58860807808600c40218029008600940218023004600640118015000e004c003800b000e001d0e1d8c12824c386064d0e182928982803f003d8100226 (by decide +kernel)

private def start223 := initial [1,2,60,60,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1469 : Closed start223 :=
  part start223 0x10e2a30403d1a5860807c3948c080f46aa18101f0e182b40475c3a48c080f46ca18101f0e182b80456008600c402180290086009402180230046006401180150046004c009800d000e002c00380074387a304b0930e1818b43860a2a27086ac430403c0430062010c0148043004a010c01180230032008c00a80230026001c0058007000e870ec6094124d38460807808600c402180290086009402180230046006401180150046004c003800b000e001c8d1b8c12824803d81003250226 (by decide +kernel)

private def start224 := initial [1,2,60,92,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1470 : Closed start224 :=
  part start224 0x21c5460807a34b0c100f265618201f0e9230203d1b2860407c3860ae011580218031008600a402180250086008c011801900460054011801300260034009800b000e001d0e1e8c12c24808600c402180290086009402180230046006401180150046004c009800d0026002c003800743876304b0920218031008600a402180250086008c011801900460054011801300260034009800b000e001c8d1b8c12c24803d81003a403250226 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
lemma starts_done : ClosedList starts :=
  (insert_start (xs := [1]) branch1
    (insert_start (xs := [1,15]) branch112
    (insert_start (xs := [1,30]) branch163
    (insert_start (xs := [1,1]) branch194
    (insert_start (xs := [1,1,15]) branch288
    (insert_start (xs := [1,1,30]) branch339
    (insert_start (xs := [1,1,31]) branch360
    (insert_start (xs := [1,1,62]) branch361
    (insert_start (xs := [1,1,63]) branch362
    (insert_start (xs := [1,1,126]) branch363
    (insert_start (xs := [1,1,15,15]) branch484
    (insert_start (xs := [1,1,15,23]) branch515
    (insert_start (xs := [1,1,15,30]) branch540
    (insert_start (xs := [1,1,15,51]) branch541
    (insert_start (xs := [1,1,15,54]) branch566
    (insert_start (xs := [1,1,15,113]) branch567
    (insert_start (xs := [1,1,15,114]) branch592
    (insert_start (xs := [1,1,15,31]) branch593
    (insert_start (xs := [1,1,15,55]) branch594
    (insert_start (xs := [1,1,15,62]) branch595
    (insert_start (xs := [1,1,15,115]) branch596
    (insert_start (xs := [1,1,15,118]) branch597
    (insert_start (xs := [1,1,30,30]) branch598
    (insert_start (xs := [1,1,30,46]) branch619
    (insert_start (xs := [1,1,30,102]) branch620
    (insert_start (xs := [1,1,30,31]) branch621
    (insert_start (xs := [1,1,30,47]) branch622
    (insert_start (xs := [1,1,30,62]) branch623
    (insert_start (xs := [1,1,30,103]) branch624
    (insert_start (xs := [1,1,30,110]) branch625
    (insert_start (xs := [1,1,15,15,15]) branch626
    (insert_start (xs := [1,1,15,15,23]) branch647
    (insert_start (xs := [1,1,15,15,30]) branch672
    (insert_start (xs := [1,1,15,15,51]) branch673
    (insert_start (xs := [1,1,15,15,54]) branch674
    (insert_start (xs := [1,1,15,15,113]) branch675
    (insert_start (xs := [1,1,15,15,114]) branch700
    (insert_start (xs := [1,1,15,23,27]) branch701
    (insert_start (xs := [1,1,15,23,30]) branch702
    (insert_start (xs := [1,1,15,23,39]) branch703
    (insert_start (xs := [1,1,15,23,43]) branch704
    (insert_start (xs := [1,1,15,23,46]) branch705
    (insert_start (xs := [1,1,15,23,57]) branch706
    (insert_start (xs := [1,1,15,23,58]) branch707
    (insert_start (xs := [1,1,15,23,99]) branch708
    (insert_start (xs := [1,1,15,23,102]) branch709
    (insert_start (xs := [1,1,15,23,105]) branch710
    (insert_start (xs := [1,1,15,23,106]) branch711
    (insert_start (xs := [1,1,15,23,120]) branch712
    (insert_start (xs := [1,1,15,30,30]) branch713
    (insert_start (xs := [1,1,15,30,46]) branch714
    (insert_start (xs := [1,1,15,30,51]) branch715
    (insert_start (xs := [1,1,15,30,54]) branch716
    (insert_start (xs := [1,1,15,30,99]) branch717
    (insert_start (xs := [1,1,15,30,102]) branch718
    (insert_start (xs := [1,1,15,30,113]) branch719
    (insert_start (xs := [1,1,15,30,114]) branch720
    (insert_start (xs := [1,1,15,51,60]) branch721
    (insert_start (xs := [1,1,15,51,85]) branch722
    (insert_start (xs := [1,1,15,51,86]) branch723
    (insert_start (xs := [1,1,15,51,92]) branch724
    (insert_start (xs := [1,1,15,54,54]) branch725
    (insert_start (xs := [1,1,15,54,58]) branch726
    (insert_start (xs := [1,1,15,54,86]) branch727
    (insert_start (xs := [1,1,15,54,90]) branch728
    (insert_start (xs := [1,1,15,54,113]) branch729
    (insert_start (xs := [1,1,15,54,114]) branch730
    (insert_start (xs := [1,1,15,54,120]) branch731
    (insert_start (xs := [1,1,15,114,114]) branch732
    (insert_start (xs := [1,1,15,114,116]) branch733
    (insert_start (xs := [1,1,30,30,30]) branch734
    (insert_start (xs := [1,1,30,30,46]) branch755
    (insert_start (xs := [1,1,30,30,102]) branch756
    (insert_start (xs := [1,1,30,46,54]) branch757
    (insert_start (xs := [1,1,30,46,78]) branch758
    (insert_start (xs := [1,1,30,46,86]) branch759
    (insert_start (xs := [1,1,30,46,114]) branch760
    (insert_start (xs := [1,1,30,102,120]) branch761
    (insert_start (xs := [1,2]) branch986
    (insert_start (xs := [1,2,15]) branch1003
    (insert_start (xs := [1,2,29]) branch1024
    (insert_start (xs := [1,2,60]) branch1045
    (insert_start (xs := [1,2,31]) branch1046
    (insert_start (xs := [1,2,61]) branch1047
    (insert_start (xs := [1,2,124]) branch1048
    (insert_start (xs := [1,2,63]) branch1095
    (insert_start (xs := [1,2,125]) branch1096
    (insert_start (xs := [1,2,15,15]) branch1133
    (insert_start (xs := [1,2,15,23]) branch1154
    (insert_start (xs := [1,2,15,29]) branch1179
    (insert_start (xs := [1,2,15,51]) branch1180
    (insert_start (xs := [1,2,15,53]) branch1205
    (insert_start (xs := [1,2,15,60]) branch1206
    (insert_start (xs := [1,2,15,113]) branch1207
    (insert_start (xs := [1,2,15,116]) branch1208
    (insert_start (xs := [1,2,15,31]) branch1209
    (insert_start (xs := [1,2,15,55]) branch1210
    (insert_start (xs := [1,2,15,61]) branch1211
    (insert_start (xs := [1,2,15,115]) branch1212
    (insert_start (xs := [1,2,15,117]) branch1213
    (insert_start (xs := [1,2,15,124]) branch1214
    (insert_start (xs := [1,2,29,29]) branch1235
    (insert_start (xs := [1,2,29,30]) branch1256
    (insert_start (xs := [1,2,29,45]) branch1257
    (insert_start (xs := [1,2,29,46]) branch1258
    (insert_start (xs := [1,2,29,60]) branch1259
    (insert_start (xs := [1,2,29,101]) branch1260
    (insert_start (xs := [1,2,29,102]) branch1261
    (insert_start (xs := [1,2,29,108]) branch1262
    (insert_start (xs := [1,2,29,31]) branch1263
    (insert_start (xs := [1,2,29,47]) branch1264
    (insert_start (xs := [1,2,29,61]) branch1265
    (insert_start (xs := [1,2,29,62]) branch1266
    (insert_start (xs := [1,2,29,103]) branch1267
    (insert_start (xs := [1,2,29,109]) branch1268
    (insert_start (xs := [1,2,29,110]) branch1269
    (insert_start (xs := [1,2,29,124]) branch1270
    (insert_start (xs := [1,2,60,60]) branch1291
    (insert_start (xs := [1,2,60,92]) branch1292
    (insert_start (xs := [1,2,31,60]) branch1293
    (insert_start (xs := [1,2,60,61]) branch1294
    (insert_start (xs := [1,2,60,93]) branch1295
    (insert_start (xs := [1,2,60,124]) branch1296
    (insert_start (xs := [1,2,31,108]) branch1297
    (insert_start (xs := [1,2,15,15,15]) branch1298
    (insert_start (xs := [1,2,15,15,23]) branch1319
    (insert_start (xs := [1,2,15,15,29]) branch1324
    (insert_start (xs := [1,2,15,15,51]) branch1325
    (insert_start (xs := [1,2,15,15,53]) branch1326
    (insert_start (xs := [1,2,15,15,60]) branch1327
    (insert_start (xs := [1,2,15,15,113]) branch1328
    (insert_start (xs := [1,2,15,15,116]) branch1329
    (insert_start (xs := [1,2,15,23,27]) branch1330
    (insert_start (xs := [1,2,15,23,29]) branch1331
    (insert_start (xs := [1,2,15,23,39]) branch1332
    (insert_start (xs := [1,2,15,23,43]) branch1333
    (insert_start (xs := [1,2,15,23,45]) branch1334
    (insert_start (xs := [1,2,15,23,57]) branch1335
    (insert_start (xs := [1,2,15,23,60]) branch1336
    (insert_start (xs := [1,2,15,23,99]) branch1337
    (insert_start (xs := [1,2,15,23,101]) branch1366
    (insert_start (xs := [1,2,15,23,105]) branch1367
    (insert_start (xs := [1,2,15,23,108]) branch1368
    (insert_start (xs := [1,2,15,23,120]) branch1369
    (insert_start (xs := [1,2,15,29,29]) branch1370
    (insert_start (xs := [1,2,15,29,30]) branch1371
    (insert_start (xs := [1,2,15,29,45]) branch1372
    (insert_start (xs := [1,2,15,29,46]) branch1373
    (insert_start (xs := [1,2,15,29,51]) branch1374
    (insert_start (xs := [1,2,15,29,53]) branch1375
    (insert_start (xs := [1,2,15,29,54]) branch1376
    (insert_start (xs := [1,2,15,29,60]) branch1377
    (insert_start (xs := [1,2,15,29,99]) branch1378
    (insert_start (xs := [1,2,15,29,101]) branch1379
    (insert_start (xs := [1,2,15,29,102]) branch1380
    (insert_start (xs := [1,2,15,29,108]) branch1381
    (insert_start (xs := [1,2,15,29,113]) branch1382
    (insert_start (xs := [1,2,15,29,114]) branch1383
    (insert_start (xs := [1,2,15,29,116]) branch1384
    (insert_start (xs := [1,2,15,51,60]) branch1385
    (insert_start (xs := [1,2,15,51,85]) branch1386
    (insert_start (xs := [1,2,15,51,92]) branch1387
    (insert_start (xs := [1,2,15,53,53]) branch1388
    (insert_start (xs := [1,2,15,53,54]) branch1389
    (insert_start (xs := [1,2,15,53,57]) branch1390
    (insert_start (xs := [1,2,15,53,58]) branch1391
    (insert_start (xs := [1,2,15,53,60]) branch1392
    (insert_start (xs := [1,2,15,53,85]) branch1393
    (insert_start (xs := [1,2,15,53,86]) branch1394
    (insert_start (xs := [1,2,15,53,89]) branch1395
    (insert_start (xs := [1,2,15,53,90]) branch1396
    (insert_start (xs := [1,2,15,53,92]) branch1397
    (insert_start (xs := [1,2,15,53,113]) branch1398
    (insert_start (xs := [1,2,15,53,114]) branch1399
    (insert_start (xs := [1,2,15,53,116]) branch1400
    (insert_start (xs := [1,2,15,53,120]) branch1401
    (insert_start (xs := [1,2,15,60,60]) branch1402
    (insert_start (xs := [1,2,15,60,92]) branch1403
    (insert_start (xs := [1,2,15,60,113]) branch1404
    (insert_start (xs := [1,2,15,60,116]) branch1405
    (insert_start (xs := [1,2,15,113,113]) branch1406
    (insert_start (xs := [1,2,15,113,114]) branch1407
    (insert_start (xs := [1,2,15,113,116]) branch1408
    (insert_start (xs := [1,2,15,116,116]) branch1409
    (insert_start (xs := [1,2,15,116,120]) branch1410
    (insert_start (xs := [1,2,29,29,29]) branch1411
    (insert_start (xs := [1,2,29,29,30]) branch1432
    (insert_start (xs := [1,2,29,29,45]) branch1433
    (insert_start (xs := [1,2,29,29,46]) branch1434
    (insert_start (xs := [1,2,29,29,60]) branch1435
    (insert_start (xs := [1,2,29,29,101]) branch1436
    (insert_start (xs := [1,2,29,29,102]) branch1437
    (insert_start (xs := [1,2,29,29,108]) branch1438
    (insert_start (xs := [1,2,29,30,45]) branch1439
    (insert_start (xs := [1,2,29,30,60]) branch1440
    (insert_start (xs := [1,2,29,30,101]) branch1441
    (insert_start (xs := [1,2,29,30,108]) branch1442
    (insert_start (xs := [1,2,29,45,53]) branch1443
    (insert_start (xs := [1,2,29,45,54]) branch1444
    (insert_start (xs := [1,2,29,45,60]) branch1445
    (insert_start (xs := [1,2,29,45,77]) branch1446
    (insert_start (xs := [1,2,29,45,78]) branch1447
    (insert_start (xs := [1,2,29,45,85]) branch1448
    (insert_start (xs := [1,2,29,45,86]) branch1449
    (insert_start (xs := [1,2,29,45,92]) branch1450
    (insert_start (xs := [1,2,29,45,113]) branch1451
    (insert_start (xs := [1,2,29,45,114]) branch1452
    (insert_start (xs := [1,2,29,45,116]) branch1453
    (insert_start (xs := [1,2,29,46,60]) branch1454
    (insert_start (xs := [1,2,29,46,86]) branch1455
    (insert_start (xs := [1,2,29,46,92]) branch1456
    (insert_start (xs := [1,2,29,46,113]) branch1457
    (insert_start (xs := [1,2,29,46,116]) branch1458
    (insert_start (xs := [1,2,29,60,60]) branch1459
    (insert_start (xs := [1,2,29,60,92]) branch1460
    (insert_start (xs := [1,2,29,60,101]) branch1461
    (insert_start (xs := [1,2,29,60,102]) branch1462
    (insert_start (xs := [1,2,29,60,108]) branch1463
    (insert_start (xs := [1,2,29,101,120]) branch1464
    (insert_start (xs := [1,2,29,102,120]) branch1465
    (insert_start (xs := [1,2,29,108,108]) branch1466
    (insert_start (xs := [1,2,29,108,116]) branch1467
    (insert_start (xs := [1,2,60,60,60]) branch1468
    (insert_start (xs := [1,2,60,60,92]) branch1469
    (insert_start (xs := [1,2,60,92,108]) branch1470
    no_starts)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Seven.Search
end

section
namespace Seven

open Finset SimpleGraph
open scoped Classical

/- The seven columns can be renamed by specifying just a prefix of distinct
columns. The remaining columns have no restrictions at this stage. -/
private lemma place (v : List (Fin 7)) (hn : v.Nodup) (hl : v.length ≤ 7) :
    ∃ p : Equiv.Perm (Fin 7), ∀ i : Fin v.length, p (Fin.castLE hl i) = v.get i :=
  Equiv.Perm.exists_extending_pair _ _ (Fin.castLE_injective hl)
    (List.nodup_iff_injective_get.mp hn)

private lemma singleton_code {S : Fin 11 → Finset (Fin 7)} {p : Equiv.Perm (Fin 7)}
    {j : Fin 11} (a : Fin 7) {n : ℕ} (h : S j = {p a})
    (hn : Nat.ofBits (fun t : Fin 7 => decide (t = a)) = n) :
    code S p j = n := by
  unfold code
  rw [← hn]
  apply congrArg Nat.ofBits
  funext t
  exact decide_eq_decide.mpr (by simp [h])

private lemma place_one (S : Fin 11 → Finset (Fin 7)) (i : Fin 11)
    (hi : (S i).card = 1) : ∃ p : Equiv.Perm (Fin 7), code S p i = 1 := by
  obtain ⟨a,ei⟩ := card_eq_one.mp hi
  obtain ⟨p,hp⟩ := place [a] (by simp) (by simp)
  have pa : p 0 = a := hp ⟨0, by simp⟩
  exact ⟨p, singleton_code 0 (by rw [ei, pa]) (by decide)⟩

/-- Distinct singleton rows need not occupy distinct columns. -/
private lemma place_two (S : Fin 11 → Finset (Fin 7)) (i j : Fin 11)
    (hi : (S i).card = 1) (hj : (S j).card = 1) :
    ∃ p : Equiv.Perm (Fin 7), [code S p i, code S p j] ∈ seeds := by
  obtain ⟨a,ei⟩ := card_eq_one.mp hi
  obtain ⟨b,ej⟩ := card_eq_one.mp hj
  by_cases eq : a = b
  · obtain ⟨p,hp⟩ := place_one S i hi
    have e : code S p j = code S p i := by simp only [code,ei,ej,eq]
    exact ⟨p, by rw [e,hp]; decide⟩
  obtain ⟨p,hp⟩ := place [a,b] (by simp [eq]) (by simp)
  have pa : p 0 = a := hp ⟨0, by simp⟩
  have pb : p 1 = b := hp ⟨1, by simp⟩
  have u : code S p i = 1 := singleton_code 0 (by rw [ei,pa]) (by decide)
  have v : code S p j = 2 := singleton_code 1 (by rw [ej,pb]) (by decide)
  exact ⟨p, by rw [u,v]; decide⟩

/-- Reorder indices first and then take codes. Thus a repeated support is counted twice. -/
private lemma seed_first (S : Fin 11 → Finset (Fin 7)) (hpos : ∀ j, (S j).Nonempty)
    (hz : (univ.filter fun j => (S j).card = 2).card = 0)
    (D : List (Fin 11)) (hd : D.Nodup)
    (he : (univ.filter fun j => (S j).card = 1) = D.toFinset)
    (p : Equiv.Perm (Fin 7)) (hb : D.map (code S p) ∈ seeds) :
    ∃ (p : Equiv.Perm (Fin 7)) (B R : List ℕ), B ∈ seeds ∧
      ((List.finRange 11).map (code S p)).Perm (B ++ R) ∧ ∀ r ∈ R, 3 ≤ (cols r).card := by
  let T := D.toFinsetᶜ
  have nd : (D ++ T.toList).Nodup := by
    refine hd.append (nodup_toList T) ?_
    intro x hx hy
    exact (mem_compl.mp (mem_toList.mp hy)) (List.mem_toFinset.mpr hx)
  have hp : (List.finRange 11).Perm (D ++ T.toList) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange 11) nd).mpr
    intro x
    simp [T]
    exact Classical.em _
  refine ⟨p, D.map (code S p), T.toList.map (code S p), hb, ?_, ?_⟩
  · simpa only [List.map_append] using hp.map (code S p)
  · intro r hr
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    have hj' : j ∉ D.toFinset := mem_compl.mp (mem_toList.mp hj)
    rw [← he, mem_filter] at hj'
    rw [code_card]
    have hne : (S j).card ≠ 1 := fun e => hj' ⟨mem_univ j,e⟩
    have hn2 : (S j).card ≠ 2 := by
      intro h
      have hm : j ∈ (univ.filter fun i => (S i).card = 2) := mem_filter.mpr ⟨mem_univ j,h⟩
      rw [Finset.card_eq_zero.mp hz] at hm
      exact notMem_empty _ hm
    have := Finset.card_pos.mpr (hpos j)
    omega

lemma normalize (S : Fin 11 → Finset (Fin 7)) (hpos : ∀ j, (S j).Nonempty)
    (hl : 1 ≤ (univ.filter fun j => (S j).card = 1).card)
    (hu : (univ.filter fun j => (S j).card = 1).card ≤ 2)
    (hz : (univ.filter fun j => (S j).card = 2).card = 0) :
    ∃ (p : Equiv.Perm (Fin 7)) (B R : List ℕ), B ∈ seeds ∧
      ((List.finRange 11).map (code S p)).Perm (B ++ R) ∧ ∀ r ∈ R, 3 ≤ (cols r).card := by
  let D := univ.filter fun j => (S j).card = 1
  have one (i) (hi : i ∈ D) : (S i).card = 1 := (mem_filter.mp hi).2
  change 1 ≤ D.card at hl
  change D.card ≤ 2 at hu
  rcases show D.card = 1 ∨ D.card = 2 by omega with ds|ds
  · obtain ⟨i,di⟩ := card_eq_one.mp ds
    obtain ⟨p,hp⟩ := place_one S i (one i (by simp [di]))
    refine seed_first S hpos hz [i] (by simp) (by simpa using di) p ?_
    simp only [List.map_cons, List.map_nil, hp]
    decide
  · obtain ⟨i,j,ij,dij⟩ := card_eq_two.mp ds
    obtain ⟨p,hp⟩ := place_two S i j (one i (by simp [dij])) (one j (by simp [dij]))
    exact seed_first S hpos hz [i,j] (by simp [ij]) (by simpa using dij) p hp

end Seven
end

section
namespace Seven

open Finset

/-- Rename columns by taking the bits in the specified order. -/
private def recode (f : Fin 7 → Fin 7) (n : ℕ) : ℕ :=
  Nat.ofBits (fun a : Fin 7 => n.testBit (f a).val)

/-- Lower bound on incidences when the remaining rows are all of size at least three. -/
private def baseCost (B : List ℕ) : ℕ :=
  (B.map (fun x => (cols x).card)).sum + 3 * (11 - B.length)

private def moveExtra (B : List ℕ) (u : ℕ) : Prop :=
  ∃ q : Equiv.Perm (Fin 7), ∃ D ∈ starts, ((B ++ [u]).map (recode q)).Perm D

/- In each table, slot u occupies 29 bits. Seven groups of three bits
specify the column permutation, and eight bits give an index in starts.
Each entry used below is checked for injectivity and for exact equality
of the multiset of rows after renaming, including multiplicities. -/
private def ordering (word : ℕ) (i : Fin 7) : Fin 7 :=
  Fin.ofNat 7 ((word >>> (3 * i.val)) % 8)

private def checkedSlot (B : List ℕ) (table u : ℕ) : Bool :=
  let word := table >>> (29 * u)
  let f := ordering word
  let d := (word >>> 21) % 256
  decide (d < starts.length ∧ (∀ i j, f i = f j → i = j) ∧
    ((B ++ [u]).map (recode f)).Perm (starts.getD d []))

private def extensible (B : List ℕ) : Prop :=
  ∀ u : ℕ, u < 128 → 3 < (cols u).card → baseCost B + (cols u).card ≤ 35 → moveExtra B u

private lemma slot_sound (B : List ℕ) (m table : ℕ) (limit : baseCost B + m = 35)
    (test : ∀ i : Fin 128, 3 < (cols i.val).card → (cols i.val).card ≤ m →
      checkedSlot B table i.val = true) : extensible B := by
  intro u hu hc ht
  have bound : (cols u).card ≤ m := by omega
  have ok : checkedSlot B table u = true := test ⟨u,hu⟩ hc bound
  simp only [checkedSlot, decide_eq_true_eq] at ok
  let w := table >>> (29 * u)
  let d := (w >>> 21) % 256
  have inj : Function.Injective (ordering w) := fun {i j} h => ok.2.1 i j h
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),
    starts.getD d [], ?_, ok.2.2⟩
  rw [List.getD_eq_getElem starts [] (show d < starts.length from ok.1)]
  exact List.getElem_mem _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot0 : extensible [1] :=
  slot_sound [1] 4 0x48eb18000000000000000000000004ceb1000000000135ac2005a3ac000000000000000000000000000000050ead000000000145ab200623ab0000000000000000147aa200633aa00000000018d6a400000000000000000000000000000000000000000000054e8d000000000155a32006a3a30000000000000000157a22006b3a20000000001ad6840000000000000000000000000000001599a2006c39a0000000001b1664000000000000000000000001b1e440000000000000000000000000000000000000000000000000000000000000000000000000058d8d0000000001656320072363000000000000000016762200733620000000001cd5840000000000000000000000000000001695a2007435a0000000001d1564000000000000000000000001d1d440000000000000000000000000000000000000000000000000000000000016b1a2007531a0000000001d5464000000000000000000000001d5c4400000000000000000000000000000000000000000000000000001d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot1 : extensible [1,1] :=
  slot_sound [1,1] 6 0x4eb1a2020eb1a00e758d0085ac6403ad6320191d6300a8eb18087ac4403bd6220199d6200aceb10066b58402b5ac2011a3ac00000000089ab4403cd5a201a1d5a00b0ead0068b56402c5ab201223ab00000000068f54402c7aa201233aa00000000048d6a4000000000000000000000008ba34403dd1a201a9d1a00b4e8d006ab46402d5a32012a3a30000000006af44402d7a22012b3a20000000004ad684000000000000000000000006b334402d99a2012c39a0000000004b1664000000000000000000000004b1e4400000000000000000000000000000000000000000000000000008d634403eb1a201b1b1a00b8d8d006cac6402e563201323630000000006cec4402e762201333620000000004cd584000000000000000000000006d2b4402e95a2013435a0000000004d1564000000000000000000000004d1d4400000000000000000000000000000000000000000000000000006d634402eb1a2013531a0000000004d5464000000000000000000000004d5c4400000000000000000000000000000000000000000000000000004d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot2 : extensible [1,1,15] :=
  slot_sound [1,1,15] 5 0x2bac2d000000000aeb132053588b021ac45800000000aeb1a205358ca021ac65014d6344086b1a203f58d100000000000000009cd5a204a6a5a01d352d0129aa64074d5320366a8b00000000129ab44074d5a20366aca000000000d9ab440000000000000000000000000000009dd1a204ae85a01d742d012ba264075d132036e88b0000000012ba344075d1a2036e8ca000000000dba344000000000000000000000011b334406599a202ecc5a000000000bb326400000000000000000000000bb3344000000000000000000000000000000000000000000000000000000000009eb1a204b585a01dac2d012d6264076b132037588b0000000012d6344076b1a203758ca000000000dd6344000000000000000000000011d2b4406695a202f4a5a000000000bd2a6400000000000000000000000bd2b4400000000000000000000000000000000000000000000000000011d6344066b1a202f585a000000000bd626400000000000000000000000bd63440000000000000000000000000000000000000000000000000000ad63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot3 : extensible [1,1,30] :=
  slot_sound [1,1,30] 5 0x3ba98d000000000eeaa320735463031aa31800000000eeae220735662031ab3101cd5a840c6ad42041a3ac0000000000000000eeb1a2073585a031ac2d01cd62640c6b13204223ab000000001cd63440c6b1a204233aa00000000108d6a4000000000000000000000000000000ddd1a206ae31a02f718d01ab94640bdca3203aa3a3000000001ab9c440bdce2203ab3a2000000000ead68400000000000000000000001aba3440bdd1a203ac39a000000000eb166400000000000000000000000eb1e4400000000000000000000000000000000000000000000000000000000000deb1a206b531a02fa98d01ad54640beaa3203b2363000000001ad5c440beae2203b3362000000000ecd58400000000000000000000001ad63440beb1a203b435a000000000ed156400000000000000000000000ed1d4400000000000000000000000000000000000000000000000000019d63440b6b1a2033531a000000000cd546400000000000000000000000cd5c440000000000000000000000000000000000000000000000000000cd63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot4 : extensible [1,1,31] :=
  slot_sound [1,1,31] 4 0x388eb18000000000000000000000038ceb1000000000e35ac2051a3ac000000000000000000000000000000390ead000000000e45ab205223ab0000000000000000e47aa205233aa00000000148d6a400000000000000000000000000000000000000000000354e8d000000000d55a3204aa3a30000000000000000d57a2204ab3a20000000012ad684000000000000000000000000000000d599a204ac39a0000000012b1664000000000000000000000012b1e440000000000000000000000000000000000000000000000000000000000000000000000000358d8d000000000d6563204b23630000000000000000d6762204b33620000000012cd584000000000000000000000000000000d695a204b435a0000000012d1564000000000000000000000012d1d4400000000000000000000000000000000000000000000000000000000000ceb1a2047531a0000000011d5464000000000000000000000011d5c4400000000000000000000000000000000000000000000000000011d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot5 : extensible [1,1,62] :=
  slot_sound [1,1,62] 4 0x3a8eb1800000000000000000000003aceb1000000000eb5ac2055a3ac0000000000000000000000000000003b0ead000000000ec5ab205623ab0000000000000000ec7aa205633aa00000000158d6a4000000000000000000000000000000000000000000003b4e8d000000000ed5a32056a3a30000000000000000ed7a22056b3a20000000015ad684000000000000000000000000000000ed99a2056c39a0000000015b1664000000000000000000000015b1e440000000000000000000000000000000000000000000000000000000000000000000000000378d8d000000000de563204f23630000000000000000de762204f33620000000013cd584000000000000000000000000000000de95a204f435a0000000013d1564000000000000000000000013d1d4400000000000000000000000000000000000000000000000000000000000deb1a204f531a0000000013d5464000000000000000000000013d5c4400000000000000000000000000000000000000000000000000013d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot6 : extensible [1,1,15,15] :=
  slot_sound [1,1,15,15] 4 0x49ac458000000000000000000000049ac6500000000126b1a208f58d100000000000000000000000000000045352d00000000114d5320866a8b000000000000000114d5a20866aca00000000219ab440000000000000000000000000000000000000000000045742d00000000115d132086e88b000000000000000115d1a2086e8ca0000000021ba3440000000000000000000000000000010599a207ecc5a000000001fb326400000000000000000000001fb3344000000000000000000000000000000000000000000000000000000000000000000000000045ac2d00000000116b132087588b000000000000000116b1a208758ca0000000021d63440000000000000000000000000000010695a207f4a5a000000001fd2a6400000000000000000000001fd2b440000000000000000000000000000000000000000000000000000000000106b1a207f585a000000001fd626400000000000000000000001fd63440000000000000000000000000000000000000000000000000001ed63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot7 : extensible [1,1,15,23] :=
  slot_sound [1,1,15,23] 4 0x61ac68800000000000000000000005fab850000000017eae220bb57110000000000000000000000000000005fac650000000017eb1a20bb58d100000000000000016eb1a20b358ca000000002cd6344000000000000000000000000000000000000000000005774650000000015dd1a20aae8d100000000000000014dce220a2e70a0000000028b9c440000000000000000000000000000014dd1a20a2e8ca0000000028ba344000000000000000000000027ba344000000000000000000000000000000000000000000000000000000000000000000000000057ac650000000015eb1a20ab58d100000000000000014eae220a3570a0000000028d5c440000000000000000000000000000014eb1a20a358ca0000000028d6344000000000000000000000027d63440000000000000000000000000000000000000000000000000000000000136b1a209758ca0000000025d634400000000000000000000001fd5c440000000000000000000000000000000000000000000000000001fd63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot8 : extensible [1,1,15,30] :=
  slot_sound [1,1,15,30] 4 0x71ac458000000000000000000000071ac65000000001c6b1a20df58d10000000000000000000000000000006dac2d000000001b6b1320d7588b0000000000000001b6b1a20d758ca0000000035d63440000000000000000000000000000000000000000000069742d000000001a5d1320cee88b0000000000000001a5d1a20cee8ca0000000033ba34400000000000000000000000000000195d1a20a6cc5a0000000029b3264000000000000000000000029b3344000000000000000000000000000000000000000000000000000000000000000000000000069ac2d000000001a6b1320cf588b0000000000000001a6b1a20cf58ca0000000033d634400000000000000000000000000000196b1a20a74a5a0000000029d2a64000000000000000000000029d2b44000000000000000000000000000000000000000000000000000000000018eb1a209b585a0000000026d6264000000000000000000000026d634400000000000000000000000000000000000000000000000000020d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot9 : extensible [1,1,15,51] :=
  slot_sound [1,1,15,51] 4 0x7993b080000000000000000000000799ab0800000001ab5ac20b9ac6c00000000000000000000000000000079a568800000001de95320eb4a990000000000000001de95a20eb4ad1000000002c6b4a40000000000000000000000000000000000000000000079ac68800000001deb1320eb58990000000000000001deb1a20eb58d1000000002c6b584000000000000000000000000000001ad99a20bacc5a000000002cb326400000000000000000000002cb3344000000000000000000000000000000000000000000000000000000000000000000000000073ac688000000019e4ec20ab266c00000000000000019e6ac20ab346c0000000021cd5840000000000000000000000000000019e95a20ab4a5a0000000028d1564000000000000000000000028d1d44000000000000000000000000000000000000000000000000000000000019eb1a20ab585a0000000028d5464000000000000000000000028d5c4400000000000000000000000000000000000000000000000000021d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot10 : extensible [1,1,15,54] :=
  slot_sound [1,1,15,54] 4 0x87ac688000000000000000000000085ac6500000000216b1a210758d100000000000000000000000000000081a5650000000020695a20f26a8b0000000000000001fe95a20ee6aca000000003b9ab440000000000000000000000000000000000000000000081ac6500000000206b1a20f2e88b0000000000000001feb1a20eee8ca000000003bba344000000000000000000000000000001b599a20becc5a000000002fb326400000000000000000000002db334400000000000000000000000000000000000000000000000000000000000000000000000007dac65000000001f6b1a20e7588b0000000000000001eeb1a20cf33620000000033cd584000000000000000000000000000001a695a20af4a5a000000002bd2a64000000000000000000000029d1d4400000000000000000000000000000000000000000000000000000000001a6b1a20af585a000000002bd6264000000000000000000000029d5c4400000000000000000000000000000000000000000000000000022d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot11 : extensible [1,1,15,113] :=
  slot_sound [1,1,15,113] 4 0x6e8bd6000000000000000000000006ecad6000000001bb475808da3ac00000000000000000000000000000083352d0000000020cd5320b918f500000000000000020cd5a20b998b5000000002e6a1d40000000000000000000000000000000000000000000083742d0000000020dd1320b91af400000000000000020dd1a20b99ab4000000002e6a9d0000000000000000000000000000001bd99a20bac39a000000002eb166400000000000000000000002eb1e44000000000000000000000000000000000000000000000000000000000000000000000000083ac2d0000000020eb1320b91cec00000000000000020eb1a20b99cac000000002e6b1b0000000000000000000000000000001be95a20bb435a000000002ed156400000000000000000000002ed1d4400000000000000000000000000000000000000000000000000000000001beb1a20bb531a000000002ed546400000000000000000000002ed5c4400000000000000000000000000000000000000000000000000023d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot12 : extensible [1,1,15,114] :=
  slot_sound [1,1,15,114] 4 0x8bac4c800000000000000000000008bac6880000000226b1a20dda3ac00000000000000000000000000000087352d00000000214d5320f223ab000000000000000214d5a20f233aa00000000356a6a40000000000000000000000000000000000000000000087742d00000000215d1320f2a3a3000000000000000215d1a20f2b3a200000000356ae84000000000000000000000000000001c599a20c2cc5a000000002fb166400000000000000000000002fb1e44000000000000000000000000000000000000000000000000000000000000000000000000087ac2d00000000216b1320f32363000000000000000216b1a20f3336200000000356b584000000000000000000000000000001c695a20c34a5a000000002fd156400000000000000000000002fd1d4400000000000000000000000000000000000000000000000000000000001c6b1a20c3585a000000002fd546400000000000000000000002fd5c4400000000000000000000000000000000000000000000000000024d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot13 : extensible [1,1,30,30] :=
  slot_sound [1,1,30,30] 4 0x91aa318000000000000000000000091ab3100000000246ad42111a3ac00000000000000000000000000000091ac2d00000000246b13211223ab000000000000000246b1a211233aa00000000448d6a4000000000000000000000000000000000000000000008f718d0000000023dca320f6a3a300000000000000023dce220f6b3a2000000003dad6840000000000000000000000000000023dd1a20f6c39a000000003db166400000000000000000000003db1e4400000000000000000000000000000000000000000000000000000000000000000000000008fa98d0000000023eaa320f7236300000000000000023eae220f73362000000003dcd5840000000000000000000000000000023eb1a20f7435a000000003dd156400000000000000000000003dd1d440000000000000000000000000000000000000000000000000000000000236b1a20c7531a0000000031d5464000000000000000000000031d5c4400000000000000000000000000000000000000000000000000031d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot14 : extensible [1,1,30,46] :=
  slot_sound [1,1,30,46] 4 0x99ac458000000000000000000000099ac6500000000266b1a2115a3ac00000000000000000000000000000097a52d0000000025e953210a23ab00000000000000025e95a210a33aa00000000428d6a40000000000000000000000000000000000000000000097ac2d0000000025eb13210aa3a300000000000000025eb1a210ab3a20000000042ad68400000000000000000000000000000256b1a20fec39a000000003fb166400000000000000000000003fb1e44000000000000000000000000000000000000000000000000000000000000000000000000093ac2d0000000024eb1320fb236300000000000000024eb1a20fb3362000000003ecd5840000000000000000000000000000023e95a20d3435a0000000034d1564000000000000000000000034d1d44000000000000000000000000000000000000000000000000000000000023eb1a20d3531a0000000034d5464000000000000000000000034d5c4400000000000000000000000000000000000000000000000000032d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot15 : extensible [1,1,30,102] :=
  slot_sound [1,1,30,102] 4 0x9bac688000000000000000000000098e1d5000000002638b5210da3350000000000000000000000000000009919d5000000002646b5210e22f50000000000000002447aa20e233aa00000000388d6a40000000000000000000000000000000000000000000099718d00000000265ca3210ea3a300000000000000025d7a22102b3a20000000040ad6840000000000000000000000000000025d99a2102c39a0000000040b16640000000000000000000000368ee44000000000000000000000000000000000000000000000000000000000000000000000000099a98d00000000266aa3210f236300000000000000025e762210333620000000040cd5840000000000000000000000000000025e95a2103435a0000000040d15640000000000000000000000368f5440000000000000000000000000000000000000000000000000000000000246b1a20e3531a0000000038d5464000000000000000000000036d5c4400000000000000000000000000000000000000000000000000036d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot16 : extensible [1,2] :=
  slot_sound [1,2] 6 0x2b6b1a055b58d10a9ac688555ac6429ad63054d6b190a2b58c8557ac4429bd62054deb110a2f5888526b5842835ac0541ad6100000000559ab4429cd5a054e6ad10a335688528b5642845ab05422d5900000000528f5442847aa05423d51000000004f8d6a4000000000000000000000055ba34429dd1a054ee8d10a37468852ab4642855a30542ad190000000052af4442857a20542bd11000000004fad684000000000000000000000052b334428599a0542ccd1000000004fb166400000000000000000000004fb1e4400000000000000000000000000000000000000000000000000055d634429eb1a054f58d10a3ac68852cac6428656305432b190000000052cec4428676205433b11000000004fcd584000000000000000000000052d2b4428695a05434ad1000000004fd156400000000000000000000004fd1d4400000000000000000000000000000000000000000000000000052d6344286b1a054358d1000000004fd546400000000000000000000004fd5c440000000000000000000000000000000000000000000000000004fd63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot17 : extensible [1,2,15] :=
  slot_sound [1,2,15] 5 0xc9ac688000000031eb13058f58990bdac4c8000000031eb1a058f58d10bdac68862d63442eeb1a057758d100000000000000030cd5a05866ad10b935688609aa642dcd53056e6a9900000000609ab442dcd5a056e6ad1000000005a9ab440000000000000000000000000000030dd1a0586e8d10b97468860ba2642ddd13056ee8990000000060ba3442ddd1a056ee8d1000000005aba34400000000000000000000005fb33442cd99a0566ccd10000000058b3264000000000000000000000058b3344000000000000000000000000000000000000000000000000000000000030eb1a058758d10b9ac68860d62642deb13056f58990000000060d63442deb1a056f58d1000000005ad634400000000000000000000005fd2b442ce95a05674ad10000000058d2a64000000000000000000000058d2b440000000000000000000000000000000000000000000000000005fd63442ceb1a056758d10000000058d6264000000000000000000000058d634400000000000000000000000000000000000000000000000000057d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot18 : extensible [1,2,29] :=
  slot_sound [1,2,29] 5 0xe9ac688000000039eaa321cb55190d9aa8c8000000039eae221cb57110d9ab88871d5a8435ead421ab56a100000000000000039eb1a21cb58d10d9ac68871d626435eb1321ab58990000000071d634435eb1a21ab58d1000000005d8d6a400000000000000000000000000000385d1a21bee8d10d3746886eb9464345ca3219ee519000000006eb9c44345ce2219ee711000000005bad68400000000000000000000006eba344345d1a219ee8d1000000005bb166400000000000000000000005bb1e440000000000000000000000000000000000000000000000000000000000386b1a21bf58d10d3ac6886ed5464346aa3219f5519000000006ed5c44346ae2219f5711000000005bcd58400000000000000000000006ed6344346b1a219f58d1000000005bd156400000000000000000000005bd1d440000000000000000000000000000000000000000000000000006dd6344336b1a219758d10000000059d5464000000000000000000000059d5c4400000000000000000000000000000000000000000000000000059d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot19 : extensible [1,2,60] :=
  slot_sound [1,2,60] 5 0xf5ac68800000003ce56305e72b190ed958c800000003ce76205e73b110ed9d8887b6b5843635ac05b1ad610000000000000003ce95a05e74ad10eda56887b8b5643645ab05b22d59000000007b8f5443647aa05b23d51000000005e8d6a4000000000000000000000000000003ceb1a05e758d10edac6887bab4643655a305b2ad19000000007baf4443657a205b2bd11000000005ead68400000000000000000000007bb334436599a05b2ccd1000000005eb166400000000000000000000005eb1e4400000000000000000000000000000000000000000000000000000000003c6b1a05e358d10ebac68877cac6434e56305a72b190000000077cec4434e76205a73b11000000005ccd584000000000000000000000077d2b4434e95a05a74ad1000000005cd156400000000000000000000005cd1d4400000000000000000000000000000000000000000000000000077d634434eb1a05a758d1000000005cd546400000000000000000000005cd5c440000000000000000000000000000000000000000000000000005cd63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot20 : extensible [1,2,31] :=
  slot_sound [1,2,31] 4 0xf7aa8c80000000000000000000000f7ab888000000038b5ac05c5ad61000000000000000000000000000000f7ac688000000038c5ab05c62d5900000000000000038c7aa05c63d5100000000628d6a400000000000000000000000000000000000000000000ef7468800000003755a305baad190000000000000003757a205babd110000000060ad6840000000000000000000000000000037599a05baccd10000000060b1664000000000000000000000060b1e440000000000000000000000000000000000000000000000000000000000000000000000000efac688000000037656305bb2b1900000000000000037676205bb3b110000000060cd5840000000000000000000000000000037695a05bb4ad10000000060d1564000000000000000000000060d1d44000000000000000000000000000000000000000000000000000000000036eb1a05b758d1000000005fd546400000000000000000000005fd5c440000000000000000000000000000000000000000000000000005fd63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot21 : extensible [1,2,61] :=
  slot_sound [1,2,61] 4 0xf2b58c80000000000000000000000f2f5888000000039b5ac05c9ad61000000000000000000000000000000f335688000000039c5ab05ca2d5900000000000000039c7aa05ca3d5100000000638d6a400000000000000000000000000000000000000000000f374688000000039d5a305caad1900000000000000039d7a205cabd110000000063ad6840000000000000000000000000000039d99a05caccd10000000063b1664000000000000000000000063b1e440000000000000000000000000000000000000000000000000000000000000000000000000f1ac688000000038656305bf2b1900000000000000038676205bf3b110000000061cd5840000000000000000000000000000038695a05bf4ad10000000061d1564000000000000000000000061d1d440000000000000000000000000000000000000000000000000000000000386b1a05bf58d10000000061d5464000000000000000000000061d5c4400000000000000000000000000000000000000000000000000061d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot22 : extensible [1,2,124] :=
  slot_sound [1,2,124] 4 0xf4b58c80000000000000000000000f4f588800000003a35ac05d1ad61000000000000000000000000000000f53568800000003a45ab05d22d590000000000000003a47aa05d23d5100000000648d6a400000000000000000000000000000000000000000000f57468800000003a55a305d2ad190000000000000003a57a205d2bd110000000064ad684000000000000000000000000000003a599a05d2ccd10000000064b1664000000000000000000000064b1e440000000000000000000000000000000000000000000000000000000000000000000000000f5ac68800000003a656305d32b190000000000000003a676205d33b110000000064cd584000000000000000000000000000003a695a05d34ad10000000064d1564000000000000000000000064d1d4400000000000000000000000000000000000000000000000000000000003a6b1a05d358d10000000064d5464000000000000000000000064d5c4400000000000000000000000000000000000000000000000000064d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot23 : extensible [1,2,15,15] :=
  slot_sound [1,2,15,15] 4 0x107ac4c8000000000000000000000107ac6880000000416b1a060b58d100000000000000000000000000000103356880000000404d5306026a99000000000000000404d5a06026ad1000000007f9ab440000000000000000000000000000000000000000000103746880000000405d130602e899000000000000000405d1a0602e8d1000000007fba344000000000000000000000000000003f599a05faccd1000000007db326400000000000000000000007db3344000000000000000000000000000000000000000000000000000000000000000000000000103ac6880000000406b1306035899000000000000000406b1a060358d1000000007fd6344000000000000000000000000000003f695a05fb4ad1000000007dd2a6400000000000000000000007dd2b4400000000000000000000000000000000000000000000000000000000003f6b1a05fb58d1000000007dd626400000000000000000000007dd63440000000000000000000000000000000000000000000000000007cd63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot24 : extensible [1,2,15,23] :=
  slot_sound [1,2,15,23] 4 0x11fac68800000000000000000000011dab888000000046eae2063757110000000000000000000000000000011dac688000000046eb1a063758d1000000000000000466b1a063358d1000000008bd6344000000000000000000000000000000000000000000011574688000000044dd1a0626e8d1000000000000000445ce20622e7110000000087b9c4400000000000000000000000000000445d1a0622e8d10000000087ba344000000000000000000000086ba344000000000000000000000000000000000000000000000000000000000000000000000000115ac688000000044eb1a062758d1000000000000000446ae2062357110000000087d5c4400000000000000000000000000000446b1a062358d10000000087d6344000000000000000000000086d6344000000000000000000000000000000000000000000000000000000000042eb1a061758d10000000084d634400000000000000000000007dd5c440000000000000000000000000000000000000000000000000007dd63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot25 : extensible [1,2,15,29] :=
  slot_sound [1,2,15,29] 4 0x13dac4c800000000000000000000013dac68800000004eeb1a227358d100000000000000000000000000000137ac68800000004d6b13226758990000000000000004d6b1a226758d10000000098d6344000000000000000000000000000000000000000000012f7468800000004b5d132256e8990000000000000004b5d1a2256e8d10000000094ba3440000000000000000000000000000049dd1a224ae8d10000000088b3264000000000000000000000088b334400000000000000000000000000000000000000000000000000000000000000000000000012fac68800000004b6b13225758990000000000000004b6b1a225758d10000000094d63440000000000000000000000000000049eb1a224b58d10000000088d2a64000000000000000000000088d2b44000000000000000000000000000000000000000000000000000000000048eb1a224358d10000000085d6264000000000000000000000085d63440000000000000000000000000000000000000000000000000007ed63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot26 : extensible [1,2,15,51] :=
  slot_sound [1,2,15,51] 4 0x14393b080000000000000000000001439ab0800000004c35ac0661ad6100000000000000000000000000000143a5688000000050695306834a9900000000000000050695a06834ad1000000008b6b4a40000000000000000000000000000000000000000000143ac6880000000506b1306835899000000000000000506b1a068358d1000000008b6b584000000000000000000000000000004c599a0662ccd1000000008bb326400000000000000000000008bb334400000000000000000000000000000000000000000000000000000000000000000000000013fac68800000004a64ec065327610000000000000004a66ac06533561000000007fcd584000000000000000000000000000004a695a06534ad10000000087d1564000000000000000000000087d1d4400000000000000000000000000000000000000000000000000000000004a6b1a065358d10000000087d5464000000000000000000000087d5c440000000000000000000000000000000000000000000000000007fd63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot27 : extensible [1,2,15,53] :=
  slot_sound [1,2,15,53] 4 0x15fac68800000000000000000000015dac688000000056eb1a22b358d100000000000000000000000000000157a5688000000055695a22a74ad100000000000000054695a229f4ad100000000a09ab440000000000000000000000000000000000000000000157ac6880000000556b1a22a758d1000000000000000546b1a229f58d100000000a0ba344000000000000000000000000000004d599a0666ccd1000000008db326400000000000000000000008cb334400000000000000000000000000000000000000000000000000000000000000000000000014dac688000000052eb1a229358d100000000000000051eb1a228b58d10000000094cd584000000000000000000000000000004b695a06574ad10000000089d2a64000000000000000000000088d1d4400000000000000000000000000000000000000000000000000000000004b6b1a065758d10000000089d6264000000000000000000000088d5c4400000000000000000000000000000000000000000000000000080d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot28 : extensible [1,2,15,60] :=
  slot_sound [1,2,15,60] 4 0x167ac4c8000000000000000000000167ac6880000000596b1a06cb58d100000000000000000000000000000163a5688000000055cd5306ae6a9900000000000000055cd5a06ae6ad100000000a19ab440000000000000000000000000000000000000000000163ac688000000055dd1306aee89900000000000000055dd1a06aee8d100000000a1ba344000000000000000000000000000004dd99a066eccd1000000008eb326400000000000000000000008eb3344000000000000000000000000000000000000000000000000000000000000000000000000161ac6880000000536b13069b5899000000000000000536b1a069b58d1000000009fd6344000000000000000000000000000004be95a065f4ad1000000008ad2a6400000000000000000000008ad2b4400000000000000000000000000000000000000000000000000000000004beb1a065f58d1000000008ad626400000000000000000000008ad634400000000000000000000000000000000000000000000000000081d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot29 : extensible [1,2,15,113] :=
  slot_sound [1,2,15,113] 4 0x16dac4c800000000000000000000016dac68800000005aeb1a22d358d10000000000000000000000000000016535688000000056cd5306b26a9900000000000000056cd5a06b26ad100000000986a6a4000000000000000000000000000000000000000000016574688000000056dd1306b2e89900000000000000056dd1a06b2e8d100000000986ae84000000000000000000000000000004ed99a0672ccd1000000008db166400000000000000000000008db1e44000000000000000000000000000000000000000000000000000000000000000000000000165ac688000000056eb1306b3589900000000000000056eb1a06b358d100000000986b584000000000000000000000000000004ee95a06734ad1000000008dd156400000000000000000000008dd1d4400000000000000000000000000000000000000000000000000000000004eeb1a067358d1000000008dd546400000000000000000000008dd5c4400000000000000000000000000000000000000000000000000082d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot30 : extensible [1,2,15,116] :=
  slot_sound [1,2,15,116] 4 0x171ac68800000000000000000000016fac68800000005b6b1a06db58d10000000000000000000000000000016735688000000057cd5306be6a99000000000000000574d5a06ba6ad100000000a18d6a4000000000000000000000000000000000000000000016774688000000057dd1306bee899000000000000000575d1a06bae8d100000000a1ad684000000000000000000000000000004f599a067accd1000000008fb326400000000000000000000008eb1e44000000000000000000000000000000000000000000000000000000000000000000000000167ac688000000057eb1306bf5899000000000000000576b1a06bb58d100000000a1cd584000000000000000000000000000004f695a067b4ad1000000008fd2a6400000000000000000000008ed1d4400000000000000000000000000000000000000000000000000000000004f6b1a067b58d1000000008fd626400000000000000000000008ed5c4400000000000000000000000000000000000000000000000000083d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot31 : extensible [1,2,29,29] :=
  slot_sound [1,2,29,29] 4 0x181aa8c8000000000000000000000181ab88800000005fead422fb56a100000000000000000000000000000181ac68800000005feb1322fb58990000000000000005feb1a22fb58d100000000b48d6a4000000000000000000000000000000000000000000017b7468800000005e5ca322eee5190000000000000005e5ce222eee71100000000a2ad684000000000000000000000000000005e5d1a22eee8d100000000a2b16640000000000000000000000a2b1e4400000000000000000000000000000000000000000000000000000000000000000000000017bac68800000005e6aa322ef55190000000000000005e6ae222ef571100000000a2cd584000000000000000000000000000005e6b1a22ef58d100000000a2d15640000000000000000000000a2d1d4400000000000000000000000000000000000000000000000000000000005d6b1a22e758d10000000090d5464000000000000000000000090d5c4400000000000000000000000000000000000000000000000000090d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot32 : extensible [1,2,29,30] :=
  slot_sound [1,2,29,30] 4 0x189aa8c8000000000000000000000189ab888000000061ead4070f56a100000000000000000000000000000189ac688000000061eb13070f589900000000000000061eb1a070f58d100000000b58d6a4000000000000000000000000000000000000000000018574688000000060dca30706e51900000000000000060dce20706e71100000000a3ad6840000000000000000000000000000060dd1a0706e8d100000000a3b16640000000000000000000000a3b1e44000000000000000000000000000000000000000000000000000000000000000000000000185ac688000000060eaa30707551900000000000000060eae20707571100000000a3cd5840000000000000000000000000000060eb1a070758d100000000a3d15640000000000000000000000a3d1d4400000000000000000000000000000000000000000000000000000000005d6b1a06eb58d10000000091d5464000000000000000000000091d5c4400000000000000000000000000000000000000000000000000091d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot33 : extensible [1,2,29,45] :=
  slot_sound [1,2,29,45] 4 0x19fac4c800000000000000000000019fac6880000000676b1a233758d100000000000000000000000000000199a5688000000065e953232b4a9900000000000000065e95a232b4ad100000000ac8d6a40000000000000000000000000000000000000000000199ac688000000065eb13232b589900000000000000065eb1a232b58d100000000acad6840000000000000000000000000000064eb1a232358d100000000a7b16640000000000000000000000a7b1e4400000000000000000000000000000000000000000000000000000000000000000000000018fac6880000000636b1323175899000000000000000636b1a231758d100000000a4cd5840000000000000000000000000000060e95a22ef4ad10000000095d1564000000000000000000000095d1d44000000000000000000000000000000000000000000000000000000000060eb1a22ef58d10000000095d5464000000000000000000000095d5c4400000000000000000000000000000000000000000000000000092d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot34 : extensible [1,2,29,46] :=
  slot_sound [1,2,29,46] 4 0x1a9ac4c80000000000000000000001a9ac688000000069e95a074f58d1000000000000000000000000000001a5a5681000000065ccab07474a9820000000000000065ccea07474ad020000000ad8d6a080000000000000000000000000000000000000000001a5ac688000000068eb13232ee51900000000000000068eb1a232ee71100000000adad6840000000000000000000000000000064cd5a0726e8d100000000a8b16640000000000000000000000a8b1e440000000000000000000000000000000000000000000000000000000000000000000000001a1ac68800000006368ab071b55190000000000000006368ea071b571100000000a5cd584000000000000000000000000000005e695a07074ad10000000096d1560800000000000000000000096d1d40800000000000000000000000000000000000000000000000000000000060eb1a06f358d10000000096d5464000000000000000000000096d5c4400000000000000000000000000000000000000000000000000093d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot35 : extensible [1,2,29,60] :=
  slot_sound [1,2,29,60] 4 0x1b3aa8c80000000000000000000001b3ab88800000006c6ad4235f56a1000000000000000000000000000001b3ac68800000006c6b13235f58990000000000000006c6b1a235f58d100000000b68d6a400000000000000000000000000000000000000000001adac6880000000695ca32332e519000000000000000695ce22332e71100000000aead68400000000000000000000000000000695d1a2332e8d100000000aeb16640000000000000000000000aeb1e440000000000000000000000000000000000000000000000000000000000000000000000001abac6880000000686aa3231f5519000000000000000686ae2231f571100000000a6cd58400000000000000000000000000000686b1a231f58d100000000a6d15640000000000000000000000a6d1d440000000000000000000000000000000000000000000000000000000000616b1a22f758d10000000097d5464000000000000000000000097d5c4400000000000000000000000000000000000000000000000000097d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot36 : extensible [1,2,29,101] :=
  slot_sound [1,2,29,101] 4 0x1b5ac6880000000000000000000001aee6a88000000069b8b52335c5a9000000000000000000000000000001af1ea88000000069c6b5233635a900000000000000061c7aa22fa3d51000000009c8d6a400000000000000000000000000000000000000000001af74688000000069dca32336e51900000000000000068d7a2072abd1100000000a9ad6840000000000000000000000000000068d99a072accd100000000a9b16640000000000000000000000998ee440000000000000000000000000000000000000000000000000000000000000000000000001afac688000000069eaa32337551900000000000000068e762072b3b1100000000a9cd5840000000000000000000000000000068e95a072b4ad100000000a9d15640000000000000000000000998f544000000000000000000000000000000000000000000000000000000000061eb1a22fb58d1000000009cd5464000000000000000000000099d5c4400000000000000000000000000000000000000000000000000099d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot37 : extensible [1,2,29,102] :=
  slot_sound [1,2,29,102] 4 0x1b7ac6880000000000000000000001b0e6a8100000006738b5074da9a9000000000000000000000000000001b11ea8100000006746b5074e27a90000000000000005fc7aa070e3d51000000009d8d6a080000000000000000000000000000000000000000001b174688000000069d5a3073ae51900000000000000065bb32072ebd1100000000aaad6840000000000000000000000000000065caf2072eccd100000000aab166400000000000000000000009a8ee408000000000000000000000000000000000000000000000000000000000000000000000001b1ac688000000069e563073b551900000000000000065bd2a072f3b1100000000aacd5840000000000000000000000000000065ccea072f4ad100000000aad156400000000000000000000009a8f540800000000000000000000000000000000000000000000000000000000061eb1a06ff58d1000000009dd546400000000000000000000009ad5c440000000000000000000000000000000000000000000000000009ad63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot38 : extensible [1,2,29,108] :=
  slot_sound [1,2,29,108] 4 0x1bbac4c80000000000000000000001bbac68800000006dead4236b56a1000000000000000000000000000001b9ac68800000006c45ab075e2d590000000000000006c47aa075e3d5100000000b28d6a400000000000000000000000000000000000000000001b37468800000006a5ca3233ee5190000000000000006a5ce2233ee71100000000afad6840000000000000000000000000000069599a0732ccd100000000abb16640000000000000000000000abb1e440000000000000000000000000000000000000000000000000000000000000000000000001b3ac68800000006a6aa3233f55190000000000000006a6ae2233f571100000000afcd5840000000000000000000000000000069695a07334ad100000000abd15640000000000000000000000abd1d440000000000000000000000000000000000000000000000000000000000626b1a230358d1000000009ed546400000000000000000000009ed5c440000000000000000000000000000000000000000000000000009bd63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot39 : extensible [1,2,60,60] :=
  slot_sound [1,2,60,60] 4 0x1bf958c80000000000000000000001bf9d88800000006e35ac0771ad61000000000000000000000000000001bfa568800000006e45ab07722d590000000000000006e47aa07723d5100000000b78d6a400000000000000000000000000000000000000000001bfac68800000006e55a30772ad190000000000000006e57a20772bd1100000000b7ad684000000000000000000000000000006e599a0772ccd100000000b7b16640000000000000000000000b7b1e440000000000000000000000000000000000000000000000000000000000000000000000001bdac68800000006ae56307572b190000000000000006ae76207573b1100000000b0cd584000000000000000000000000000006ae95a07574ad100000000b0d15640000000000000000000000b0d1d4400000000000000000000000000000000000000000000000000000000006aeb1a075758d100000000b0d54640000000000000000000000b0d5c44000000000000000000000000000000000000000000000000000b0d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot40 : extensible [1,2,60,92] :=
  slot_sound [1,2,60,92] 4 0x1c1aa8c80000000000000000000001c1ab88800000006eb5ac0775ad61000000000000000000000000000001c1ac68800000006ec5ab07762d590000000000000006ec7aa07763d5100000000b88d6a400000000000000000000000000000000000000000001bf7468800000006cd5a30766ad190000000000000006cd7a20766bd1100000000b3ad684000000000000000000000000000006cd99a0766ccd100000000b3b16640000000000000000000000b3b1e440000000000000000000000000000000000000000000000000000000000000000000000001bfac68800000006ce56307672b190000000000000006ce76207673b1100000000b3cd584000000000000000000000000000006ce95a07674ad100000000b3d15640000000000000000000000b3d1d4400000000000000000000000000000000000000000000000000000000006b6b1a075b58d100000000b1d54640000000000000000000000b1d5c44000000000000000000000000000000000000000000000000000b1d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

/- These 41 prefixes have room for at least one further row of size
four or more. The checks cover all 1596 affordable extensions. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma room : ∀ B ∈ starts, 32 ≤ baseCost B ∨
    B = [1] ∨
    B = [1,1] ∨
    B = [1,1,15] ∨
    B = [1,1,30] ∨
    B = [1,1,31] ∨
    B = [1,1,62] ∨
    B = [1,1,15,15] ∨
    B = [1,1,15,23] ∨
    B = [1,1,15,30] ∨
    B = [1,1,15,51] ∨
    B = [1,1,15,54] ∨
    B = [1,1,15,113] ∨
    B = [1,1,15,114] ∨
    B = [1,1,30,30] ∨
    B = [1,1,30,46] ∨
    B = [1,1,30,102] ∨
    B = [1,2] ∨
    B = [1,2,15] ∨
    B = [1,2,29] ∨
    B = [1,2,60] ∨
    B = [1,2,31] ∨
    B = [1,2,61] ∨
    B = [1,2,124] ∨
    B = [1,2,15,15] ∨
    B = [1,2,15,23] ∨
    B = [1,2,15,29] ∨
    B = [1,2,15,51] ∨
    B = [1,2,15,53] ∨
    B = [1,2,15,60] ∨
    B = [1,2,15,113] ∨
    B = [1,2,15,116] ∨
    B = [1,2,29,29] ∨
    B = [1,2,29,30] ∨
    B = [1,2,29,45] ∨
    B = [1,2,29,46] ∨
    B = [1,2,29,60] ∨
    B = [1,2,29,101] ∨
    B = [1,2,29,102] ∨
    B = [1,2,29,108] ∨
    B = [1,2,60,60] ∨
    B = [1,2,60,92] := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private lemma move_extra {B : List ℕ} (hb : B ∈ starts) {u : ℕ}
    (hu : u < 128) (hc : 3 < (cols u).card) (ht : baseCost B + (cols u).card ≤ 35) :
    moveExtra B u := by
  have h : extensible B := by
    rcases room B hb with h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have h' : False := by omega
      exact h'.elim
    · exact slot0
    · exact slot1
    · exact slot2
    · exact slot3
    · exact slot4
    · exact slot5
    · exact slot6
    · exact slot7
    · exact slot8
    · exact slot9
    · exact slot10
    · exact slot11
    · exact slot12
    · exact slot13
    · exact slot14
    · exact slot15
    · exact slot16
    · exact slot17
    · exact slot18
    · exact slot19
    · exact slot20
    · exact slot21
    · exact slot22
    · exact slot23
    · exact slot24
    · exact slot25
    · exact slot26
    · exact slot27
    · exact slot28
    · exact slot29
    · exact slot30
    · exact slot31
    · exact slot32
    · exact slot33
    · exact slot34
    · exact slot35
    · exact slot36
    · exact slot37
    · exact slot38
    · exact slot39
    · exact slot40
  exact h u hu hc ht

end Seven
end

section
namespace Seven

open Finset
open scoped Classical

private lemma recode_map (S : Fin 11 → Finset (Fin 7)) (p q : Equiv.Perm (Fin 7)) :
    (List.finRange 11).map (code S (q.trans p)) =
      ((List.finRange 11).map (code S p)).map (recode q) := by
  have he (j : Fin 11) : code S (q.trans p) j = recode q (code S p j) := by
    unfold code recode
    apply congrArg Nat.ofBits
    funext a
    simp only [Nat.testBit_ofBits, dif_pos (q a).isLt, Equiv.trans_apply]
    rfl
  rw [List.map_map]
  exact congrArg (fun f => (List.finRange 11).map f) (funext he)

private lemma recode_card (q : Equiv.Perm (Fin 7)) (u : ℕ) :
    (cols (recode q u)).card = (cols u).card := by
  have h : cols u = (cols (recode q u)).map q.toEmbedding := by
    ext x
    obtain ⟨i,rfl⟩ := q.surjective x
    change q i ∈ cols u ↔ q.toEmbedding i ∈ (cols (recode q u)).map q.toEmbedding
    rw [mem_map']
    simp only [cols, recode, mem_filter, mem_univ, true_and,
      Nat.testBit_ofBits, dif_pos i.isLt]
  exact ((congrArg Finset.card h).trans (card_map _)).symm

private lemma remaining (T : List ℕ) (h : ∀ t ∈ T, 3 ≤ (cols t).card) :
    3 * T.length ≤ (T.map (fun x => (cols x).card)).sum := by
  induction T with
  | nil => simp
  | cons t T ih =>
    have ht := h t (by simp)
    have hT := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private lemma budget {S : Fin 11 → Finset (Fin 7)} {p : Equiv.Perm (Fin 7)}
    {B T : List ℕ} {u : ℕ}
    (hp : ((List.finRange 11).map (code S p)).Perm (B ++ (u :: T)))
    (hr : ∀ t ∈ T, 3 ≤ (cols t).card) (ht : (∑ j, (S j).card) ≤ 32) :
    baseCost B + (cols u).card ≤ 35 := by
  have len := hp.length_eq
  simp only [List.length_map, List.length_finRange, List.length_append, List.length_cons] at len
  have eq := (hp.map (fun x => (cols x).card)).sum_eq
  have he : (((List.finRange 11).map (code S p)).map (fun x => (cols x).card)).sum =
      ∑ j, (S j).card := by
    rw [Fin.sum_univ_def, List.map_map]
    simp only [Function.comp_def, code_card]
  rw [he, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at eq
  have hT := remaining T hr
  unfold baseCost
  omega

/-- Move one nontriple from the remaining rows into the prefix. Relabeling
preserves the size of every remaining row, so this shortens the list. -/
private lemma expand_aux (S : Fin 11 → Finset (Fin 7)) (ht : (∑ j, (S j).card) ≤ 32)
    (n : ℕ) (p : Equiv.Perm (Fin 7)) (B R : List ℕ)
    (hn : R.length < n) (hb : B ∈ starts)
    (hp : ((List.finRange 11).map (code S p)).Perm (B ++ R))
    (hr : ∀ r ∈ R, 3 ≤ (cols r).card) :
    ∃ (q : Equiv.Perm (Fin 7)) (D T : List ℕ), D ∈ starts ∧
      ((List.finRange 11).map (code S q)).Perm (D ++ T) ∧ ∀ t ∈ T, (cols t).card = 3 := by
  induction n generalizing p B R with
  | zero => omega
  | succ n ih =>
    by_cases h : ∀ r ∈ R, (cols r).card = 3
    · exact ⟨p,B,R,hb,hp,h⟩
    push Not at h
    obtain ⟨u,hu,hu'⟩ := h
    let T := R.erase u
    have splitR : R.Perm (u :: T) := List.perm_cons_erase hu
    have ht' (t) (htm : t ∈ T) : 3 ≤ (cols t).card :=
      hr t (splitR.mem_iff.mpr (List.mem_cons_of_mem _ htm))
    have perm := hp.trans (splitR.append_left B)
    have bound : u < 128 := by
      have m : u ∈ (List.finRange 11).map (code S p) :=
        perm.mem_iff.mpr (by simp)
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
      exact code_lt S p j
    have hu3 : 3 < (cols u).card := lt_of_le_of_ne (hr u hu) (Ne.symm hu')
    obtain ⟨q,D,hD,move⟩ := move_extra hb bound hu3 (budget perm ht' ht)
    refine ih (q.trans p) D (T.map (recode q)) ?_ hD ?_ ?_
    · have hlen := splitR.length_eq
      rw [List.length_cons] at hlen
      rw [List.length_map]
      omega
    · rw [recode_map]
      have pe : ((List.finRange 11).map (code S p)).Perm ((B ++ [u]) ++ T) := by
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using perm
      have pe' := pe.map (recode q)
      rw [List.map_append] at pe'
      exact pe'.trans (move.append_right _)
    · intro v hv
      obtain ⟨t,tm,rfl⟩ := List.mem_map.mp hv
      rw [recode_card]
      exact ht' t tm

lemma expand (S : Fin 11 → Finset (Fin 7)) (p : Equiv.Perm (Fin 7)) (B R : List ℕ)
    (hb : B ∈ seeds) (hp : ((List.finRange 11).map (code S p)).Perm (B ++ R))
    (hr : ∀ r ∈ R, 3 ≤ (cols r).card) (ht : (∑ j, (S j).card) ≤ 32) :
    ∃ (q : Equiv.Perm (Fin 7)) (D T : List ℕ), D ∈ starts ∧
      ((List.finRange 11).map (code S q)).Perm (D ++ T) ∧ ∀ t ∈ T, (cols t).card = 3 := by
  have hs : ∀ D ∈ seeds, D ∈ starts := by decide +kernel
  exact expand_aux S ht (R.length+1) p B R (by omega) (hs B hb) hp hr

end Seven
end

section
namespace Seven

open Finset SimpleGraph
open scoped Classical

-- Shared with our companion H1 argument for the same reduction:
-- https://github.com/lefttosolve2/open-math-agents/pull/377434
-- H2 additionally requires transporting degrees and the singleton profile.

-- Count ordered adjacent pairs, then split each index into its two summands.
private lemma twice_edges {U : Type} [Fintype U] (Y : SimpleGraph U) [DecidableRel Y.Adj] :
    2 * Nat.card Y.edgeSet = ∑ u, ∑ v, if Y.Adj u v then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro u _
  simpa only [Nat.cast_id] using Y.degree_eq_sum_if_adj (R := ℕ) u

/-- Each incidence between a row and a column consumes an edge in addition
to the edges of the exterior graph. Any edges inside the columns only
increase the total, so the estimate does not need independence. -/
lemma mass (G : SimpleGraph V) [DecidableRel G.Adj] (h46 : Nat.card G.edgeSet ≤ 46) :
    let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
    (∑ j, (S j).card) + Nat.card (G.comap Z).edgeSet ≤ 46 := by
  intro S
  have r : (∑ j, ∑ a, if G.Adj (L a) (Z j) then 1 else 0) = ∑ j, (S j).card := by
    simp only [S, sum_boole, Nat.cast_id]
  have lr : (∑ a, ∑ j, if G.Adj (L a) (Z j) then 1 else 0) = ∑ j, (S j).card := by
    rw [sum_comm]
    exact r
  have rl : (∑ j, ∑ a, if G.Adj (Z j) (L a) then 1 else 0) = ∑ j, (S j).card := by
    rw [← r]
    refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
    exact if_congr (G.adj_comm _ _) rfl rfl
  have rr : (∑ j, ∑ k, if G.Adj (Z j) (Z k) then 1 else 0) =
      2 * Nat.card (G.comap Z).edgeSet := (twice_edges (G.comap Z)).symm
  have h := twice_edges G
  simp only [Fintype.sum_sum_type, sum_add_distrib] at h
  rw [lr, rl, rr] at h
  omega

/-- Lift the permutation of codes to a permutation of the original indices.
This step also allows repeated codes. -/
private lemma order_rows (c : Fin 11 → ℕ) (xs : List ℕ)
    (hperm : ((List.finRange 11).map c).Perm xs) :
    ∃ q : Equiv.Perm (Fin 11), ∀ i : Fin 11, xs.getD i.val 0 = c (q i) := by
  have aux : Relation.Comp (fun xs ys => xs = List.map c ys) List.Perm
      xs (List.finRange 11) := by
    rw [List.eq_map_comp_perm]
    exact hperm.symm
  obtain ⟨ys, rfl, hy⟩ := aux
  have len : ys.length = 11 := by simpa only [List.length_finRange] using hy.length_eq
  have nd : ys.Nodup := hy.nodup_iff.mpr (List.nodup_finRange _)
  let f (i : Fin 11) : Fin ys.length := ⟨i.val, by rw [len]; exact i.isLt⟩
  let t (i : Fin 11) := ys.get (f i)
  have ht : Function.Injective t := by
    intro i j h
    have e : f i = f j := (List.nodup_iff_injective_get.mp nd) h
    exact Fin.ext (congrArg (fun x : Fin ys.length => x.val) e)
  refine ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp ht), fun i => ?_⟩
  have hi : i.val < (ys.map c).length := by rw [List.length_map, len]; exact i.isLt
  exact (List.getD_eq_getElem _ _ hi).trans (List.getElem_map c)

-- Keep X abstract so the degree on the left uses exactly the instance
-- used by Realized, even when H has a supplied adjacency decision.
private lemma relabeled_degree (X H : SimpleGraph (Fin 11)) [DecidableRel H.Adj]
    (e : X ≃g H) (i : Fin 11) : X.degree i = H.degree (e i) :=
  (e.degree_eq i).symm

/-- Relabel the two parts independently. Triangle freeness excludes an edge
between rows with a shared column. When two disjoint rows are not adjacent,
their common neighbor must itself be an exterior vertex. -/
lemma realize (G : SimpleGraph V) [DecidableRel G.Adj] :
    let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
    (∀ a b, ¬G.Adj (L a) (L b)) →
    G.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
    Nat.card G.edgeSet ≤ 46 →
    (∀ a b, ∀ f : Fin 10 ↪ V, (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
      ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧
        G.Adj (f i) (f j)) →
    14 ≤ Nat.card (G.comap Z).edgeSet → Nat.card (G.comap Z).edgeSet ≤ 15 →
    (∀ i, (G.comap Z).degree i + (S i).card ≤ 7) →
    (∀ i, (S i).card = 1 → 3 ≤ (G.comap Z).degree i) →
    (¬ ∃ x y z, (S y).card = 3 ∧ (S z).card = 3 ∧
      (S x).card = 1 ∧ S x ⊆ S y ∧ Disjoint (S z) (S x) ∧
        (S z ∩ S y).card = 1 + (if G.Adj (Z z) (Z x) then 1 else 0)) →
    ∀ (p : Equiv.Perm (Fin 7)) (xs : List ℕ),
      ((List.finRange 11).map (code S p)).Perm xs →
      ∃ X : SimpleGraph (Fin 11), Realized xs X := by
  intro S hL htri hcommon h46 havoid h14 h15 hdegree hsingle hmiss p xs hperm
  obtain ⟨q,hq⟩ := order_rows (code S p) xs hperm
  let X := (G.comap Z).comap q
  have mem (a : Fin 7) (i : Fin 11) :
      a ∈ row xs i ↔ G.Adj (L (p a)) (Z (q i)) := by
    rw [row, hq i, code_mem]
    simp only [S, mem_filter, mem_univ, true_and]
  have edges : Nat.card X.edgeSet = Nat.card (G.comap Z).edgeSet :=
    Nat.card_congr (SimpleGraph.Iso.comap q (G.comap Z)).mapEdgeSet
  have rows : (∑ i, (row xs i).card) = ∑ i, (S i).card := by
    rw [← Equiv.sum_comp q (fun i => (S i).card)]
    apply sum_congr rfl
    intro i _
    rw [row, hq i, code_card]
  refine ⟨X, ?_, ?_, ?_, ?_, h14.trans_eq edges.symm, edges.trans_le h15, ?_, ?_, ?_, ?_, ?_⟩
  · let f : Fin 11 ↪ V :=
      ⟨fun i => Z (q i), fun _ _ e => q.injective (Sum.inr.inj e)⟩
    exact htri.comap (SimpleGraph.Embedding.comap f G).isContained
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have adj : G.Adj (Z (q i)) (Z (q j)) := hij
    exact G.isIndepSet_neighborSet_of_triangleFree htri (L (p a))
      ((mem a i).mp ha) ((mem a j).mp hb) adj.ne adj
  · intro i j ne dis
    by_cases h : X.Adj i j
    · exact .inl h
    have neq : Z (q i) ≠ Z (q j) := fun e => ne (q.injective (Sum.inr.inj e))
    obtain ⟨t,hi,hj⟩ := hcommon _ _ neq h
    cases t with
    | inl a =>
      obtain ⟨a,rfl⟩ := p.surjective a
      exact (Finset.disjoint_left.mp dis ((mem a i).mpr hi.symm) ((mem a j).mpr hj.symm)).elim
    | inr k =>
      obtain ⟨k,rfl⟩ := q.surjective k
      exact .inr ⟨k,hi,hj⟩
  · intro i a ha
    have no : ¬ G.Adj (L (p a)) (Z (q i)) := fun e => ha ((mem a i).mpr e)
    obtain ⟨t,ht,hi⟩ := hcommon (L (p a)) (Z (q i)) (by intro h; cases h) no
    cases t with
    | inl b => exact (hL _ _ ht).elim
    | inr k =>
      obtain ⟨k,rfl⟩ := q.surjective k
      exact ⟨k,hi,(mem a k).mpr ht⟩
  · rw [edges, rows, add_comm]
    exact mass G h46
  · intro a b f hf
    let e := Equiv.sumCongr p q
    have lift (u v : V) : G.Adj (e u) (e v) → incidence xs X u v := by
      cases u with
      | inl c =>
        cases v with
        | inl d => exact hL (p c) (p d)
        | inr j => exact (mem c j).mpr
      | inr i =>
        cases v with
        | inl c => exact fun h => (mem c i).mpr h.symm
        | inr j => exact fun h => h
    have hf' (i) : e (f i) = L (p a) ∨ e (f i) = L (p b) ∨ ∃ j, e (f i) = Z j := by
      rcases hf i with h|h|⟨j,h⟩
      · exact .inl (congrArg e h)
      · exact .inr (.inl (congrArg e h))
      · exact .inr (.inr ⟨q j, congrArg e h⟩)
    obtain ⟨i,j,lt,bit,h⟩ := havoid (p a) (p b) (f.trans e.toEmbedding) hf'
    exact ⟨i,j,lt,bit,lift _ _ h⟩
  · intro i
    rw [relabeled_degree X (G.comap Z) (SimpleGraph.Iso.comap q _) i,
      SimpleGraph.Iso.comap_apply, row, hq i, code_card]
    exact hdegree (q i)
  · intro i hi
    rw [row, hq i, code_card] at hi
    rw [relabeled_degree X (G.comap Z) (SimpleGraph.Iso.comap q _) i,
      SimpleGraph.Iso.comap_apply]
    exact hsingle (q i) hi
  · intro i j k hp
    obtain ⟨cy,cz,cx,sub,dis,last⟩ := hp
    have mapped (t : Fin 11) : S (q t) = (row xs t).map p.toEmbedding := by
      rw [row, hq t]
      exact code_map S p (q t)
    apply hmiss
    refine ⟨q i,q j,q k,?_⟩
    rw [mapped i, mapped j, mapped k]
    simp only [card_map, map_subset_map, Finset.disjoint_map, ← map_inter]
    refine ⟨cy,cz,cx,sub,dis,?_⟩
    rcases last with ⟨yes,c⟩|⟨no,c⟩
    · rw [if_pos (show G.Adj (Z (q k)) (Z (q i)) from yes)]
      exact c
    · rw [if_neg (show ¬ G.Adj (Z (q k)) (Z (q i)) from no)]
      exact c

/-- Use the smaller endpoint to orient each edge exactly once. -/
lemma edgeCard (X : SimpleGraph (Fin 11)) :
    Nat.card X.edgeSet = (univ.filter fun ij : Fin 11 × Fin 11 =>
      ij.1 < ij.2 ∧ X.Adj ij.1 ij.2).card := by
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  symm
  refine card_bij (fun ij _ => s(ij.1, ij.2)) ?_ ?_ ?_
  · intro ij hij
    exact mem_edgeFinset.mpr (mem_filter.mp hij).2.2
  · intro a ha b hb h
    rcases Sym2.eq_iff.mp h with e|e
    · exact Prod.ext e.1 e.2
    · have hlt : a.1 < a.2 := (mem_filter.mp ha).2.1
      rw [e.1, e.2] at hlt
      exact (lt_asymm hlt (mem_filter.mp hb).2.1).elim
  · intro e he
    obtain ⟨i,j⟩ := e
    have h : X.Adj i j := mem_edgeFinset.mp he
    rcases lt_or_gt_of_ne h.ne with hij|hji
    · exact ⟨(i,j), mem_filter.mpr ⟨mem_univ _,hij,h⟩, rfl⟩
    · exact ⟨(j,i), mem_filter.mpr ⟨mem_univ _,hji,h.symm⟩, Sym2.eq_swap⟩

end Seven
end

section
namespace Seven

open Finset SimpleGraph
open scoped Classical

/-- Use a common neighbor for every absent column pair and every missing
row-column incidence, as in our companion H1 proof. In the singleton case
we can exclude further choices using the actual adjacency in the graph.

For a singleton x, a triple z disjoint from x and a triple y containing x,
a one-point intersection forces z to be adjacent to x, while a two-point
intersection forbids it. Two triples forced to a common singleton, or two
singletons forced to a common triple, cannot themselves be adjacent. -/
lemma covering (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ a b, ¬G.Adj (L a) (L b)) (htri : G.CliqueFree 3)
    (hcommon : ∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) :
    let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
    (¬ ∃ x y z, (S y).card = 3 ∧ (S z).card = 3 ∧
      (S x).card = 1 ∧ S x ⊆ S y ∧ Disjoint (S z) (S x) ∧
        (S z ∩ S y).card = 1 + (if G.Adj (Z z) (Z x) then 1 else 0)) →
    ∀ p : Equiv.Perm (Fin 7), Cover ((List.finRange 11).map (code S p)) := by
  intro S hmiss p
  let c := code S p
  let l := (List.finRange 11).map c
  have inc (j : Fin 11) (i : Fin 7) :
      i ∈ cols (c j) ↔ G.Adj (L (p i)) (Z j) := by
    change i ∈ cols (code S p j) ↔ _
    rw [code_mem]
    simp only [S, mem_filter, mem_univ, true_and]
  have present (j : Fin 11) : c j ∈ l := List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  have index (t : ℕ) (ht : t ∈ l) : ∃ j, c j = t := by
    obtain ⟨j,_,h⟩ := List.mem_map.mp ht
    exact ⟨j,h⟩
  have blocked (i j k : Fin 11) (d : ℕ) (tok : Token (c i) (c j) (c k) d) :
      d ≠ 1 + (if G.Adj (Z k) (Z i) then 1 else 0) := by
    intro h
    apply hmiss
    refine ⟨i,j,k,?_⟩
    rw [code_map S p i, code_map S p j, code_map S p k, ← h]
    simp only [card_map, map_subset_map, Finset.disjoint_map, ← map_inter]
    exact tok
  have force (i j k : Fin 11) (tok : Token (c i) (c j) (c k) 1) :
      G.Adj (Z k) (Z i) := by
    by_contra hn
    exact blocked i j k 1 tok (by rw [if_neg hn])
  have forbid (i j k : Fin 11) (tok : Token (c i) (c j) (c k) 2) :
      ¬G.Adj (Z k) (Z i) := by
    intro e
    exact blocked i j k 2 tok (by rw [if_pos e])
  have safe (i j : Fin 11) (e : G.Adj (Z i) (Z j)) : Safe l (c i) (c j) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro y hy tok
      obtain ⟨b,rfl⟩ := index _ hy
      exact forbid i b j tok e.symm
    · intro y hy tok
      obtain ⟨b,rfl⟩ := index _ hy
      exact forbid j b i tok e
    · intro x hx y hy w hw tok₁ tok₂
      obtain ⟨a,rfl⟩ := index _ hx
      obtain ⟨b,rfl⟩ := index _ hy
      obtain ⟨d,rfl⟩ := index _ hw
      exact G.isIndepSet_neighborSet_of_triangleFree htri (Z a)
        (force a b i tok₁).symm (force a d j tok₂).symm e.ne e
    · intro z hz y hy w hw tok₁ tok₂
      obtain ⟨a,rfl⟩ := index _ hz
      obtain ⟨b,rfl⟩ := index _ hy
      obtain ⟨d,rfl⟩ := index _ hw
      exact G.isIndepSet_neighborSet_of_triangleFree htri (Z a)
        (force i b a tok₁) (force j d a tok₂) e.ne e
  constructor
  · intro t ht
    obtain ⟨j,rfl⟩ := index _ ht
    exact code_lt S p j
  · intro i j hne
    have ne : L (p i) ≠ L (p j) := fun h => hne (p.injective (Sum.inl.inj h))
    obtain ⟨t,hi,hj⟩ := hcommon _ _ ne (hL _ _)
    cases t with
    | inl a => exact (hL _ a hi).elim
    | inr k => exact ⟨c k,present k,(inc k i).mpr hi,(inc k j).mpr hj⟩
  · intro t ht i hnot
    obtain ⟨j,rfl⟩ := index _ ht
    obtain ⟨v,hi,hj⟩ := hcommon (L (p i)) (Z j) (by simp [L,Z])
      (fun h => hnot ((inc j i).mpr h))
    cases v with
    | inl a => exact (hL _ a hi).elim
    | inr k =>
      refine ⟨c k,present k,(inc k i).mpr hi,disjoint_left.mpr ?_,safe j k hj⟩
      intro a ha hb
      exact G.isIndepSet_neighborSet_of_triangleFree htri (L (p a))
        ((inc j a).mp ha) ((inc k a).mp hb) hj.ne hj
  · intro x hx y hy z hz w hw tok₁ tok₂
    obtain ⟨a,rfl⟩ := index _ hx
    obtain ⟨b,rfl⟩ := index _ hy
    obtain ⟨k,rfl⟩ := index _ hz
    obtain ⟨d,rfl⟩ := index _ hw
    exact forbid a d k tok₂ (force a b k tok₁)

end Seven
end

section
namespace Seven

open Finset SimpleGraph
open scoped Classical

-- The only possible neighbors of an exterior vertex have disjoint rows.
private abbrev hasCol (xs : List ℕ) (i : Fin 11) (a : Fin 7) :=
  (xs.getD i.val 0).testBit a.val = true

private abbrev fits (xs : List ℕ) (i j : Fin 11) :=
  ∀ a : Fin 7, hasCol xs i a → ¬hasCol xs j a

private lemma hasCol_iff {xs : List ℕ} {i : Fin 11} {a : Fin 7} :
    hasCol xs i a ↔ a ∈ row xs i := by
  simp [hasCol, row, cols]

private lemma fits_iff {xs : List ℕ} {i j : Fin 11} :
    fits xs i j ↔ Disjoint (row xs i) (row xs j) := by
  simp only [fits, hasCol_iff, Finset.disjoint_left]

private def plausible (xs : List ℕ) : V → V → Bool
  | .inl _, .inl _ => false
  | .inl a, .inr j => (xs.getD j.val 0).testBit a.val
  | .inr j, .inl a => (xs.getD j.val 0).testBit a.val
  | .inr i, .inr j => decide (fits xs i j)

private lemma plausible_of_incidence {xs : List ℕ} {X : SimpleGraph (Fin 11)}
    (hx : Realized xs X) {u v : V} (h : incidence xs X u v) : plausible xs u v = true := by
  cases u <;> cases v
  · exact h.elim
  · exact hasCol_iff.mpr h
  · exact hasCol_iff.mpr h
  · exact decide_eq_true (fits_iff.mpr (hx.disj _ _ h))


-- For thirty lists, explicit embeddings contradict avoidance even
-- if all disjoint pairs of exterior rows are treated as adjacent.
private lemma embeds {xs : List ℕ} {X : SimpleGraph (Fin 11)} (hx : Realized xs X)
    (a b : Fin 7) (f : Fin 10 → V)
    (hi : ∀ i j, f i = f j → i = j)
    (hr : ∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j)
    (hp : ∀ i j, i < j → (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false →
      plausible xs (f i) (f j) = false) : False := by
  let e : Fin 10 ↪ V := ⟨f, fun {a b} => hi a b⟩
  obtain ⟨i,j,hij,hm,ha⟩ := hx.avoid a b e hr
  change incidence xs X (f i) (f j) at ha
  have yes := plausible_of_incidence hx ha
  rw [hp i j hij hm] at yes
  contradiction

-- A unique possible neighbor supplying a missing column is mandatory.
private lemma unique_cover {xs : List ℕ} {X : SimpleGraph (Fin 11)} (hx : Realized xs X)
    (i j : Fin 11) (a : Fin 7) (miss : ¬hasCol xs i a)
    (uniq : ∀ k, fits xs i k → hasCol xs k a → k = j) : X.Adj i j := by
  obtain ⟨k,hk,hc⟩ := hx.cover i a (mt hasCol_iff.mpr miss)
  rwa [uniq k (fits_iff.mpr (hx.disj _ _ hk)) (hasCol_iff.mpr hc)] at hk

private abbrev EPair := Fin 11 × Fin 11

-- Thirteen disjoint pairs have no common disjoint row. Two further
-- edges are forced by coverage. The resulting total is too high.
private def compulsory : Finset EPair :=
  {(0,1),(0,5),(0,7),(1,2),(1,8),(2,3),(2,7),(3,4),(3,8),
   (4,5),(4,7),(5,8),(6,9),(7,10),(8,10)}

private lemma too_many {xs : List ℕ} {X : SimpleGraph (Fin 11)} (hx : Realized xs X)
    (a b : Fin 7) (ma : ¬ hasCol xs 7 a) (mb : ¬ hasCol xs 8 b)
    (ua : ∀ k, fits xs 7 k → hasCol xs k a → k = 10)
    (ub : ∀ k, fits xs 8 k → hasCol xs k b → k = 10)
    (test : ∀ p ∈ compulsory, p.1 < p.2 ∧
      (p = (7,10) ∨ p = (8,10) ∨
       (fits xs p.1 p.2 ∧ ∀ k, fits xs p.1 k → ¬fits xs p.2 k)))
    (hs : (∑ i, (row xs i).card) = 32) : False := by
  have sub : compulsory ⊆ univ.filter (fun ij : EPair =>
      ij.1 < ij.2 ∧ X.Adj ij.1 ij.2) := by
    intro p hp
    obtain ⟨lt,h⟩ := test p hp
    refine mem_filter.mpr ⟨mem_univ _,lt,?_⟩
    rcases h with rfl|rfl|⟨fit,no⟩
    · exact unique_cover hx 7 10 a ma ua
    · exact unique_cover hx 8 10 b mb ub
    · rcases hx.common _ _ lt.ne (fits_iff.mp fit) with e|⟨k,hk,hk'⟩
      · exact e
      · exact (no k (fits_iff.mpr (hx.disj _ _ hk))
          (fits_iff.mpr (hx.disj _ _ hk'))).elim
  have high := hx.total
  rw [hs] at high
  have low : 15 ≤ Nat.card X.edgeSet := by
    rw [edgeCard, ← show compulsory.card = 15 by decide +kernel]
    exact card_le_card sub
  omega

-- At most one of the two ends of an edge can be joined to a third
-- vertex. We use four such restrictions on disjoint pairs of slots.
private lemma one_slot {X : SimpleGraph (Fin 11)} (ht : X.CliqueFree 3)
    {i j : Fin 11} (e : X.Adj i j) (k : Fin 11) :
    ∃ p : EPair, ∀ u v, X.Adj u v → ((u,v) = (i,k) ∨ (u,v) = (j,k)) → (u,v) = p := by
  by_cases h : X.Adj i k
  · refine ⟨(i,k), ?_⟩
    intro u v huv hit
    rcases hit with h'|h'
    · exact h'
    · obtain ⟨hu,hv⟩ := Prod.mk.inj h'
      rw [hu,hv] at huv
      have tri : X.IsNClique 3 {i,j,k} := is3Clique_triple_iff.mpr ⟨e,h,huv⟩
      exact (tri.not_cliqueFree ht).elim
  · refine ⟨(j,k), ?_⟩
    intro u v huv hit
    rcases hit with h'|h'
    · obtain ⟨hu,hv⟩ := Prod.mk.inj h'
      rw [hu,hv] at huv
      exact (h huv).elim
    · exact h'

private abbrev slot (p : EPair) (i j k : Fin 11) := p = (i,k) ∨ p = (j,k)

private lemma too_few {xs : List ℕ} {X : SimpleGraph (Fin 11)} (hx : Realized xs X)
    (j : Fin 11) (a : Fin 7) (D : Finset EPair) (hd : D.card = 9)
    (ma : ¬hasCol xs 0 a) (mb : ¬hasCol xs 1 2)
    (ua : ∀ k, fits xs 0 k → hasCol xs k a → k = j)
    (ub : ∀ k, fits xs 1 k → hasCol xs k 2 → k = 2)
    (test : ∀ u v, u < v → fits xs u v → (u,v) ∈ D ∨
      slot (u,v) 0 j 6 ∨ slot (u,v) 0 j 7 ∨ slot (u,v) 1 2 6 ∨ slot (u,v) 1 2 7) :
    False := by
  have e := unique_cover hx 0 j a ma ua
  have f := unique_cover hx 1 2 2 mb ub
  obtain ⟨p,hp⟩ := one_slot hx.tri e 6
  obtain ⟨q,hq⟩ := one_slot hx.tri e 7
  obtain ⟨r,hr⟩ := one_slot hx.tri f 6
  obtain ⟨s,hs⟩ := one_slot hx.tri f 7
  have sub : (univ.filter fun ij : EPair => ij.1 < ij.2 ∧ X.Adj ij.1 ij.2) ⊆
      insert p (insert q (insert r (insert s D))) := by
    rintro ⟨u,v⟩ h
    obtain ⟨_,lt,edge⟩ := mem_filter.mp h
    simp only [mem_insert]
    rcases test u v lt (fits_iff.mpr (hx.disj _ _ edge)) with h|h|h|h|h
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inl (hp u v edge h)
    · exact .inr (.inl (hq u v edge h))
    · exact .inr (.inr (.inl (hr u v edge h)))
    · exact .inr (.inr (.inr (.inl (hs u v edge h))))
  have low := hx.low
  rw [edgeCard] at low
  have big := low.trans (card_le_card sub)
  have h₁ := card_insert_le p (insert q (insert r (insert s D)))
  have h₂ := card_insert_le q (insert r (insert s D))
  have h₃ := card_insert_le r (insert s D)
  have h₄ := card_insert_le s D
  omega

set_option maxHeartbeats 2400000 in
private lemma ruleOut0 {X : SimpleGraph (Fin 11)}
    (hx : Realized [14,26,100,28,104,112,1,1,15,23,99] X) : False :=
  too_few hx 5 4 {(3,6),(3,7),(3,10),(4,6),(4,7),(4,9),(5,8),(0,5),(1,2)}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut1 {X : SimpleGraph (Fin 11)}
    (hx : Realized [22,26,100,28,104,112,1,1,15,23,99] X) : False :=
  too_few hx 4 3 {(3,6),(3,7),(3,10),(4,9),(5,6),(5,7),(5,8),(0,4),(1,2)}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut2 {X : SimpleGraph (Fin 11)}
    (hx : Realized [26,26,100,28,104,112,1,1,15,23,99] X) : False :=
  embeds hx 5 0 ![Z 5,Z 10,L 5,L 0,Z 8,Z 9,Z 4,Z 3,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut3 {X : SimpleGraph (Fin 11)}
    (hx : Realized [28,26,100,28,104,112,1,1,15,23,99] X) : False :=
  embeds hx 5 0 ![Z 5,Z 2,L 5,L 0,Z 8,Z 9,Z 4,Z 1,Z 0,Z 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut4 {X : SimpleGraph (Fin 11)}
    (hx : Realized [98,26,100,28,104,112,1,1,15,23,99] X) : False :=
  embeds hx 3 2 ![Z 4,Z 8,L 3,L 2,Z 9,Z 2,Z 1,Z 5,Z 0,Z 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut5 {X : SimpleGraph (Fin 11)}
    (hx : Realized [100,26,100,28,104,112,1,1,15,23,99] X) : False :=
  embeds hx 3 0 ![Z 4,Z 8,L 3,L 0,Z 9,Z 10,Z 3,Z 5,Z 0,Z 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut6 {X : SimpleGraph (Fin 11)}
    (hx : Realized [104,26,100,28,104,112,1,1,15,23,99] X) : False :=
  embeds hx 0 2 ![Z 10,Z 8,L 0,L 2,Z 3,Z 2,Z 1,Z 5,Z 0,Z 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut7 {X : SimpleGraph (Fin 11)}
    (hx : Realized [112,26,100,28,104,112,1,1,15,23,99] X) : False :=
  embeds hx 0 2 ![Z 10,Z 9,L 0,L 2,Z 3,Z 2,Z 1,Z 4,Z 0,Z 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut8 {X : SimpleGraph (Fin 11)}
    (hx : Realized [7,7,7,7,25,97,1,1,30,102,120] X) : False :=
  embeds hx 0 1 ![Z 8,Z 6,Z 7,Z 9,Z 4,Z 5,Z 3,Z 2,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut9 {X : SimpleGraph (Fin 11)}
    (hx : Realized [25,7,7,7,25,97,1,1,30,102,120] X) : False :=
  embeds hx 0 1 ![Z 6,Z 9,Z 4,Z 7,Z 3,Z 8,Z 5,Z 0,Z 1,Z 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut10 {X : SimpleGraph (Fin 11)}
    (hx : Realized [97,7,7,7,25,97,1,1,30,102,120] X) : False :=
  embeds hx 0 1 ![Z 6,Z 8,Z 5,Z 7,Z 3,Z 9,Z 4,Z 0,Z 1,Z 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut11 {X : SimpleGraph (Fin 11)}
    (hx : Realized [25,25,7,7,25,97,1,1,30,102,120] X) : False :=
  embeds hx 1 1 ![Z 3,L 1,Z 7,Z 8,Z 5,Z 6,Z 4,Z 2,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut12 {X : SimpleGraph (Fin 11)}
    (hx : Realized [97,25,7,7,25,97,1,1,30,102,120] X) : False :=
  embeds hx 1 1 ![Z 3,Z 7,Z 10,Z 6,Z 5,L 1,Z 2,Z 4,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut13 {X : SimpleGraph (Fin 11)}
    (hx : Realized [97,97,7,7,25,97,1,1,30,102,120] X) : False :=
  embeds hx 0 1 ![Z 6,Z 10,Z 3,Z 7,Z 5,Z 9,Z 4,Z 2,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut14 {X : SimpleGraph (Fin 11)}
    (hx : Realized [25,25,25,7,25,97,1,1,30,102,120] X) : False :=
  embeds hx 1 1 ![Z 5,Z 8,L 1,Z 6,Z 4,Z 10,Z 3,Z 2,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut15 {X : SimpleGraph (Fin 11)}
    (hx : Realized [97,25,25,7,25,97,1,1,30,102,120] X) : False :=
  embeds hx 1 1 ![Z 6,Z 5,L 1,Z 7,Z 4,Z 10,Z 3,Z 2,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut16 {X : SimpleGraph (Fin 11)}
    (hx : Realized [97,97,25,7,25,97,1,1,30,102,120] X) : False :=
  embeds hx 1 1 ![Z 6,Z 5,L 1,Z 7,Z 4,Z 10,Z 3,Z 2,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut17 {X : SimpleGraph (Fin 11)}
    (hx : Realized [97,97,97,7,25,97,1,1,30,102,120] X) : False :=
  embeds hx 1 1 ![Z 5,Z 7,L 1,Z 9,Z 4,Z 6,Z 3,Z 2,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut18 {X : SimpleGraph (Fin 11)}
    (hx : Realized [74,37,26,69,42,21,112,1,2,15,124] X) : False :=
  too_many hx 2 3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut19 {X : SimpleGraph (Fin 11)}
    (hx : Realized [70,41,22,73,38,25,112,1,2,15,124] X) : False :=
  too_many hx 3 2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut20 {X : SimpleGraph (Fin 11)}
    (hx : Realized [13,25,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 4 1 ![Z 6,Z 3,L 4,Z 9,Z 4,Z 2,Z 1,Z 10,Z 0,Z 8]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut21 {X : SimpleGraph (Fin 11)}
    (hx : Realized [21,25,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 3 1 ![Z 6,Z 3,L 3,Z 8,Z 5,Z 2,Z 1,Z 10,Z 0,Z 9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut22 {X : SimpleGraph (Fin 11)}
    (hx : Realized [25,25,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 2 1 ![Z 5,Z 3,Z 6,L 2,Z 8,Z 9,Z 4,Z 10,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut23 {X : SimpleGraph (Fin 11)}
    (hx : Realized [28,25,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 5 1 ![Z 5,Z 2,L 5,L 1,Z 8,Z 9,Z 4,Z 1,Z 0,Z 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut24 {X : SimpleGraph (Fin 11)}
    (hx : Realized [100,25,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 3 0 ![Z 4,Z 8,L 3,L 0,Z 9,Z 10,Z 3,Z 5,Z 0,Z 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut25 {X : SimpleGraph (Fin 11)}
    (hx : Realized [104,25,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 0 2 ![Z 10,Z 8,L 0,L 2,Z 3,Z 2,Z 1,Z 5,Z 0,Z 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut26 {X : SimpleGraph (Fin 11)}
    (hx : Realized [112,25,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 0 2 ![Z 10,Z 9,L 0,L 2,Z 3,Z 2,Z 1,Z 4,Z 0,Z 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut27 {X : SimpleGraph (Fin 11)}
    (hx : Realized [14,26,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 4 1 ![Z 7,Z 3,L 4,Z 9,Z 4,Z 2,Z 1,Z 10,Z 0,Z 8]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut28 {X : SimpleGraph (Fin 11)}
    (hx : Realized [22,26,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 3 1 ![Z 7,Z 3,L 3,Z 8,Z 5,Z 2,Z 1,Z 10,Z 0,Z 9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut29 {X : SimpleGraph (Fin 11)}
    (hx : Realized [26,26,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 2 1 ![Z 5,Z 3,Z 7,L 2,Z 8,Z 9,Z 4,Z 10,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut30 {X : SimpleGraph (Fin 11)}
    (hx : Realized [28,26,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 5 0 ![Z 5,Z 2,L 5,L 0,Z 8,Z 9,Z 4,Z 1,Z 0,Z 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut31 {X : SimpleGraph (Fin 11)}
    (hx : Realized [100,26,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 3 0 ![Z 4,Z 8,L 3,L 0,Z 9,Z 10,Z 3,Z 5,Z 0,Z 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut32 {X : SimpleGraph (Fin 11)}
    (hx : Realized [104,26,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 0 2 ![Z 10,Z 8,L 0,L 2,Z 3,Z 2,Z 1,Z 5,Z 0,Z 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut33 {X : SimpleGraph (Fin 11)}
    (hx : Realized [112,26,100,28,104,112,1,2,15,23,99] X) : False :=
  embeds hx 0 2 ![Z 10,Z 9,L 0,L 2,Z 3,Z 2,Z 1,Z 4,Z 0,Z 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 1600000 in
lemma excluded {xs : List ℕ} (h : xs ∈ leaves) (X : SimpleGraph (Fin 11))
    (hx : Realized xs X) : False := by
  simp only [leaves, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ruleOut0 hx
  · exact ruleOut1 hx
  · exact ruleOut2 hx
  · exact ruleOut3 hx
  · exact ruleOut4 hx
  · exact ruleOut5 hx
  · exact ruleOut6 hx
  · exact ruleOut7 hx
  · exact ruleOut8 hx
  · exact ruleOut9 hx
  · exact ruleOut10 hx
  · exact ruleOut11 hx
  · exact ruleOut12 hx
  · exact ruleOut13 hx
  · exact ruleOut14 hx
  · exact ruleOut15 hx
  · exact ruleOut16 hx
  · exact ruleOut17 hx
  · exact ruleOut18 hx
  · exact ruleOut19 hx
  · exact ruleOut20 hx
  · exact ruleOut21 hx
  · exact ruleOut22 hx
  · exact ruleOut23 hx
  · exact ruleOut24 hx
  · exact ruleOut25 hx
  · exact ruleOut26 hx
  · exact ruleOut27 hx
  · exact ruleOut28 hx
  · exact ruleOut29 hx
  · exact ruleOut30 hx
  · exact ruleOut31 hx
  · exact ruleOut32 hx
  · exact ruleOut33 hx

end Seven
end

section
namespace Seven

open SimpleGraph Search

/-- Every attempt to avoid the profile either runs out of rows, or ends
with a list incompatible with the required exterior graph. -/
lemma impossible {l B T : List ℕ} (h : Cover l) (hlen : l.length = 11)
    (hreal : ∀ xs : List ℕ, l.Perm xs → ∃ X : SimpleGraph (Fin 11), Realized xs X)
    (hb : B ∈ starts) (hp : l.Perm (B ++ T)) (ht : ∀ t ∈ T, (cols t).card = 3) : False := by
  apply starts_done B hb l T
  refine ⟨h,?_,hp,?_,bits_spec B,?_⟩
  · intro xs hx perm
    obtain ⟨X,hxX⟩ := hreal xs perm
    exact excluded hx X hxX
  · have hc := hp.length_eq
    rw [List.length_append,hlen] at hc
    change T.length = 11 - B.length
    omega
  · intro t hT
    have hv := h.bound t (hp.mem_iff.mpr (List.mem_append.mpr (.inr hT)))
    exact (tri_bit t hv).mpr (ht t hT)

end Seven
end


section
open Finset SimpleGraph

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2
  intro V L Z G inst S hL htri hcommon h46 _small havoid X m A B T
    h14 h15 nonempty hdegree hsingle hA hA' hB _cut
  have hmass : (∑ j, (S j).card) + m ≤ 46 := Seven.mass G h46
  have h32 : (∑ j, (S j).card) ≤ 32 := by omega
  obtain ⟨p,b,r,hb,hp,hr⟩ := Seven.normalize S nonempty hA hA' hB
  obtain ⟨q,d,t,hd,hq,ht⟩ := Seven.expand S p b r hb hp hr h32
  by_contra hmiss
  exact Seven.impossible (Seven.covering G hL htri hcommon hmiss q) (by simp)
    (Seven.realize G hL htri hcommon h46 havoid h14 h15 hdegree hsingle hmiss q) hd hq ht
end
