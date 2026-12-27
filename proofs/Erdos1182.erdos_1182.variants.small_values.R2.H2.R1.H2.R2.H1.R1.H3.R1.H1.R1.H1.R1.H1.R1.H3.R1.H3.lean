import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @Brian-Otten

-- Source: https://www.erdosproblems.com/1182
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374706
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376867
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377434
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377949
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379553
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379668
-- Source: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf

-- The bit tables and query method are adapted from the nearby case in #377949.
-- This case has one singleton and one pair. Use the pair to rule out profiles and the singleton to
-- force edges. From 93 initial lists there are 53 terminal configurations. Explicit embeddings,
-- triangles and edge counts exclude them. The proof shares repeated-row handling and edge transport
-- with our work on H1 and H2.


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

def seeds : List (List ℕ) := [[1,3],[1,6]]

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

end Seven
end

section
namespace Seven

open Finset

/-- In the pair case, x and z meet, hence they cannot be adjacent. -/
def Profile (x y z : Finset (Fin 7)) : Prop :=
  y.card = 3 ∧ z.card = 3 ∧ x.card = 2 ∧ x ⊆ z ∪ y ∧
    (x ∩ z).card = 1 ∧ (z ∩ y).card + (x ∩ y).card = 3

/-- In the singleton case, avoiding the profile forces adjacency. -/
def Token (x y z : ℕ) : Prop :=
  (cols y).card = 3 ∧ (cols z).card = 3 ∧ (cols x).card = 1 ∧ cols x ⊆ cols y ∧
    Disjoint (cols z) (cols x) ∧ (cols z ∩ cols y).card = 1

def Safe (l : List ℕ) (u v : ℕ) : Prop :=
  ∀ x ∈ l, ∀ y ∈ l, ∀ w ∈ l, Token x y u → Token x w v → False

structure Cover (l : List ℕ) : Prop where
  bound : ∀ t ∈ l, t < 128
  pair : ∀ i j : Fin 7, i ≠ j → ∃ t ∈ l, i ∈ cols t ∧ j ∈ cols t
  other : ∀ t ∈ l, ∀ i : Fin 7, i ∉ cols t →
    ∃ r ∈ l, i ∈ cols r ∧ Disjoint (cols t) (cols r) ∧ Safe l t r
  miss : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, ¬Profile (cols x) (cols y) (cols z)

end Seven
end

section
namespace Seven

open Finset SimpleGraph
open scoped Classical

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
  required : ∀ i j k : Fin 11, Token (xs.getD i.val 0) (xs.getD j.val 0)
    (xs.getD k.val 0) → X.Adj k i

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

def hit (x y z : ℕ) : Bool :=
  weight y == 3 && weight z == 3 && weight x == 2 &&
    (x &&& (z ||| y)) == x && weight (x &&& z) == 1 &&
    weight (z &&& y) + weight (x &&& y) == 3

lemma hit_profile (x y z : ℕ) (hx : x < 128) (hy : y < 128) (hz : z < 128)
    (h : hit x y z = true) : Profile (cols x) (cols y) (cols z) := by
  have inter (u v : ℕ) : cols (u &&& v) = cols u ∩ cols v := by
    ext
    simp [cols]
  simp only [hit, Bool.and_eq_true, beq_iff_eq,
    weight_eq y hy, weight_eq z hz, weight_eq x hx,
    weight_eq (x &&& z) (lt_of_le_of_lt Nat.and_le_left hx),
    weight_eq (x &&& y) (lt_of_le_of_lt Nat.and_le_left hx),
    weight_eq (z &&& y) (lt_of_le_of_lt Nat.and_le_left hz), inter] at h
  obtain ⟨⟨⟨⟨⟨hy',hz'⟩,hx'⟩,sub⟩,one⟩,three⟩ := h
  refine ⟨hy',hz',hx',?_,one,three⟩
  intro i hi
  have e := congrArg (fun u : ℕ => u.testBit i.val) sub
  simp only [cols, mem_filter, mem_univ, true_and] at hi
  simp only [Nat.testBit_and, Nat.testBit_or, hi, Bool.true_and, Bool.or_eq_true] at e
  simpa only [mem_union, cols, mem_filter, mem_univ, true_and] using e

def mark (x y z : ℕ) : Bool :=
  weight y == 3 && weight z == 3 && weight x == 1 && (x &&& y) == x &&
    (z &&& x) == 0 && weight (z &&& y) == 1

lemma mark_ok {x y z : ℕ} (hx : x < 128) (hy : y < 128) (hz : z < 128)
    (h : mark x y z = true) : Token x y z := by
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

/-- Eliminate an edge when two triples have a common required singleton
neighbor. The certificate stores the second endpoint and two witnesses.
The normalized singleton is mask one in both possible initial forms. -/
def ban (u A s : ℕ) : Bool :=
  let v := s % 128
  let y := (s >>> 7) % 128
  let w := (s >>> 14) % 128
  A.testBit 1 && A.testBit y && A.testBit w && mark 1 y u && mark 1 w v

def trim (u A : ℕ) : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, t => some (0,t)
  | k+1, t =>
    if ban u A t then
      match trim u A k (t >>> 21) with
      | none => none
      | some (b,a) => some (b ||| 2^(t % 128),a)
    else none

end Seven.Search

end

section
namespace Seven

def leaves : List (List ℕ) :=
  [[82,44,98,28,67,76,112,1,3,15,51],
   [74,70,56,52,67,76,112,1,3,15,51],
   [76,13,56,50,69,74,112,1,3,15,53],
   [50,76,56,50,69,74,112,1,3,15,53],
   [56,76,56,50,69,74,112,1,3,15,53],
   [69,76,56,50,69,74,112,1,3,15,53],
   [74,76,56,50,69,74,112,1,3,15,53],
   [76,76,56,50,69,74,112,1,3,15,53],
   [112,76,56,50,69,74,112,1,3,15,53],
   [28,22,104,112,14,26,98,1,3,29,101],
   [100,22,104,112,14,26,98,1,3,29,101],
   [28,70,56,88,38,26,98,1,3,29,101],
   [100,70,56,88,38,26,98,1,3,29,101],
   [56,76,35,28,67,44,19,112,1,6,15],
   [88,76,35,28,67,44,19,112,1,6,15],
   [104,76,35,28,67,44,19,112,1,6,15],
   [56,74,37,26,69,42,21,112,1,6,15],
   [88,74,37,26,69,42,21,112,1,6,15],
   [104,74,37,26,69,42,21,112,1,6,15],
   [88,56,67,28,35,100,112,1,6,15,27],
   [11,11,56,52,67,76,112,1,6,15,51],
   [49,11,56,52,67,76,112,1,6,15,51],
   [52,11,56,52,67,76,112,1,6,15,51],
   [56,11,56,52,67,76,112,1,6,15,51],
   [67,11,56,52,67,76,112,1,6,15,51],
   [73,11,56,52,67,76,112,1,6,15,51],
   [76,11,56,52,67,76,112,1,6,15,51],
   [112,11,56,52,67,76,112,1,6,15,51],
   [49,73,56,52,67,76,112,1,6,15,51],
   [52,73,56,52,67,76,112,1,6,15,51],
   [56,73,56,52,67,76,112,1,6,15,51],
   [67,73,56,52,67,76,112,1,6,15,51],
   [73,73,56,52,67,76,112,1,6,15,51],
   [76,73,56,52,67,76,112,1,6,15,51],
   [112,73,56,52,67,76,112,1,6,15,51],
   [88,38,104,22,73,70,112,1,6,15,57],
   [88,37,74,42,21,69,112,1,6,15,58],
   [26,104,37,74,21,69,112,1,6,15,58],
   [88,104,37,74,21,69,112,1,6,15,58],
   [76,35,28,67,44,19,112,1,6,15,120],
   [74,37,26,69,42,21,112,1,6,15,120],
   [70,41,22,73,38,25,112,1,6,15,120],
   [56,88,35,28,67,82,100,1,6,27,45],
   [104,21,56,42,69,82,100,1,6,27,45],
   [88,56,67,28,35,21,100,1,6,27,106],
   [11,25,112,100,11,21,97,1,6,30,106],
   [21,25,112,100,11,21,97,1,6,30,106],
   [25,25,112,100,11,21,97,1,6,30,106],
   [97,25,112,100,11,21,97,1,6,30,106],
   [100,25,112,100,11,21,97,1,6,30,106],
   [104,25,112,100,11,21,97,1,6,30,106],
   [112,25,112,100,11,21,97,1,6,30,106],
   [22,14,112,104,7,38,70,1,6,57,89]]

end Seven
end

section
namespace Seven.Search

/- The branching scheme is adapted from
https://github.com/lefttosolve2/open-math-agents/pull/377949.
Here the state records lists, including repeated supports. A pair with two
triples can already force the desired profile. The singleton also
forces edges that rule out other adjacencies by triangle freeness. -/

def ask (n : ℕ) (P : List ℕ) (A R z : ℕ) : Option (ℕ × ℕ) :=
  let op := z % 2048
  let i := op % 8
  let j := op / 8
  let t := z >>> 11
  if op = 7 then
    if 0 < n then some (R,t) else none
  else if op = 15 then
    let a := t % 128
    let b := (t >>> 7) % 128
    let c := (t >>> 14) % 128
    if A.testBit a && A.testBit b && A.testBit c && hit a b c
    then some (0,t >>> 21) else none
  else if op = 23 then
    if n == 0 && leaves[t % 256]? == some P then some (0,t >>> 8) else none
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

private lemma profile_bad (h : Live l P T n A R) (x y w : ℕ)
    (e : (A.testBit x && A.testBit y && A.testBit w && hit x y w) = true) : False := by
  simp only [Bool.and_eq_true] at e
  obtain ⟨⟨⟨b₁,b₂⟩,b₃⟩,bh⟩ := e
  have hx := from_bit h b₁
  have hy := from_bit h b₂
  have hw := from_bit h b₃
  exact h.cover.miss x hx y hy w hw
    (hit_profile x y w (h.cover.bound _ hx) (h.cover.bound _ hy) (h.cover.bound _ hw) bh)

private lemma ban_bad (h : Live l P T n A R) {u s : ℕ} (hu : u ∈ l)
    (hv : s % 128 ∈ l) (safe : Safe l u (s % 128)) (e : ban u A s = true) : False := by
  simp only [ban, Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨bx,by'⟩,bw⟩,a⟩,b⟩ := e
  have hx := from_bit h bx
  have hy := from_bit h by'
  have hw := from_bit h bw
  exact safe _ hx _ hy _ hw
    (mark_ok (h.cover.bound _ hx) (h.cover.bound _ hy) (h.cover.bound _ hu) a)
    (mark_ok (h.cover.bound _ hx) (h.cover.bound _ hw) (h.cover.bound _ hv) b)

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
    · next yes => exact (profile_bad h _ _ _ yes).elim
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
  [[1,3],
   [1,3,15],
   [1,3,29],
   [1,3,30],
   [1,3,60],
   [1,3,31],
   [1,3,61],
   [1,3,62],
   [1,3,124],
   [1,3,15,15],
   [1,3,15,23],
   [1,3,15,29],
   [1,3,15,30],
   [1,3,15,51],
   [1,3,15,53],
   [1,3,15,54],
   [1,3,15,60],
   [1,3,15,113],
   [1,3,15,114],
   [1,3,15,116],
   [1,3,29,29],
   [1,3,29,30],
   [1,3,29,45],
   [1,3,29,46],
   [1,3,29,60],
   [1,3,29,101],
   [1,3,29,102],
   [1,3,29,108],
   [1,3,30,30],
   [1,3,30,46],
   [1,3,30,60],
   [1,3,30,102],
   [1,3,30,108],
   [1,3,60,60],
   [1,3,60,92],
   [1,6],
   [1,6,15],
   [1,6,27],
   [1,6,30],
   [1,6,57],
   [1,6,58],
   [1,6,120],
   [1,6,31],
   [1,6,59],
   [1,6,62],
   [1,6,121],
   [1,6,122],
   [1,6,15,15],
   [1,6,15,23],
   [1,6,15,27],
   [1,6,15,30],
   [1,6,15,51],
   [1,6,15,54],
   [1,6,15,57],
   [1,6,15,58],
   [1,6,15,113],
   [1,6,15,114],
   [1,6,15,120],
   [1,6,27,27],
   [1,6,27,29],
   [1,6,27,30],
   [1,6,27,43],
   [1,6,27,45],
   [1,6,27,46],
   [1,6,27,57],
   [1,6,27,58],
   [1,6,27,60],
   [1,6,27,99],
   [1,6,27,101],
   [1,6,27,102],
   [1,6,27,105],
   [1,6,27,106],
   [1,6,27,108],
   [1,6,27,120],
   [1,6,30,30],
   [1,6,30,46],
   [1,6,30,57],
   [1,6,30,58],
   [1,6,30,102],
   [1,6,30,105],
   [1,6,30,106],
   [1,6,30,120],
   [1,6,57,57],
   [1,6,57,58],
   [1,6,57,89],
   [1,6,57,90],
   [1,6,57,120],
   [1,6,58,58],
   [1,6,58,60],
   [1,6,58,90],
   [1,6,58,92],
   [1,6,58,120],
   [1,6,120,120]]

end Seven
end

section
namespace Seven.Search

private def start0 := initial [1,3]
private def split2 := fork start0 16
private def state3 := pick split2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch4 : Closed state3 :=
  part state3 0x921c180f521c180f321c180fc41c180fa41c180f641c180f00a9a22c180f622c180f321c180f2a2c180fc24c180f622c180f524c180f4a4c180fc24c180fa28c180f928c180f8a8c180fc44c180fa48c180f948c180f8c8c180f650c180f550c180f4d0c180f350c180f2d0c180f1d0c180f00490600a010018 (by decide +kernel)

private def split5 := drop split2
private def state6 := pick split5
private def split8 := fork state6 169
private def state9 := pick split8
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch10 : Closed state9 :=
  part state9 0x1870cc09d6a346604eb32860c078309328180f027502254b0301e051454b0301e0692c988301ea948301e9928301f4518301e0a00b2868da8132c346d4099202740229530301e051403249530301e0592c988301e68c8301e58a8301f8498301e0800d2868dc8122c346e409121a38180f642c180f0331630301f2650301e06949928301e346e40915a22c180f03206940692c988301ea948301e9928301f4518301e0a00b2c68db012e8052b4458301e064c9a0603c09acc9a0603c0d259310603d5290603d3250603e8a30603c140165c9940c0781a4b2620c07aa520c07a64a0c07c9460c078283268180f4c2c180f032346d809761a36c04b9c9940c078312c54180f1a36a04ca61160c07819c388180fa348180f9328180f8b18180f350c180f062c988301e68c8301e58a8301f8498301e0800d2c68dd011ea05298458301e0654aa0603c09ad4aa0603c05cc0b259310603cd190603cb150603f0930603c1001a5c9940c07a9540c07a9540c0781658164b2620c079a320c07962a0c07c9260c078202c2c180f032346e808f61a37404798d1c0c0781101d6 (by decide +kernel)

private def split11 := drop split8
private def state12 := pick split11
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch13 : Closed state12 :=
  part state12 0x14a88301f4a88301f1630301e54b0301e3470301e04468da8132c346d40994a544180fa544180f9328180f52a8180f3268180f1a38180f4c2c180f0329928301e64cac0ad51a36c04bb0d1b6025d29230603c14e2c20c07d2a20c07d2a20c07c9940c07a9540c0799340c078d1c0c07a6160c078194c94180f93256056a8d1b6025d00a331610603e4ca0603d4aa0603cc9a0603c68e0603cb0b0603c0c962a0c07c992702d5068dd011ea05134a88301ea948301f1630301e9530301e54b0301e3470301e0462c55815aa346d40994026cc584180f3464180f8b18180f4a98180f2a58180f1a38180f0231629c0b541a372048a81348d860c0783000ad (by decide +kernel)

private def split14 := drop split11
private def state15 := pick split14
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch16 : Closed state15 :=
  part state15 0x31610603f1610603e2c60603d2a60603c68e0603c088d1b90245868dc8122b8b08301f8b08301f2650301ea550301e64d0301e3470301e5858301e064b150603d4a93816a8346e808f61a374047ae2260c0782100ac (by decide +kernel)

private def split17 := drop split14
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch7 : Closed state6 :=
  divide state6 169 (by decide +kernel)
    (step split8 branch10
    (step split11 branch13
    (step split14 branch16
    (endFork split17 (by decide +kernel)))))

private def split18 := drop split5
private def state19 := pick split18
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch20 : Closed state19 :=
  part state19 0x9324e05a9a952702d4f10b0603c0c19340c07e2c20c07e2c20c07d1a40c07b1640c0799340c07952c0c078e260c078212a578045b152bc022d710b0603c0c81a98075ca920c07952b30274e5490603e8d20603d8b20603cc9a0603ca960603d3130603c10a64a0c079932d02a565490603ca95b012ec54ad80973948c180f0532a48301ea549c0b53c42c180f03054aac0ad262c8180f3268180f2a58180fc44c180f0432a48301e54acc09d32a58180f4a4c180f0438b08301f4a88301f2a48301e03a604d2a618301e0c0a955815a664d0301e02d864cb40a95035300ed2a56604e951a40c07a64a0c07952b9024493130603c10952b3027480a30a960603c0a262c60603c18952bc022d59310603ca95e011680440a2a8d20603c18a64a0c07952b9024553130603c10e1c40c07d1a40c07c9940c07c58c0c07b2860c0783164c4180f4c94180fa28c180f050051854ad809742a58180f02899326a04cb2a520c07d1a40c07952b302748c9a0603ca960603d5130603c10aa520c07952ab02b4ca960603e2930603c10811010a8b18180f010900b4034964c4180f54a4180f4c94180f928c180f05054b0301e051454acc09d33268180f026c3266a04cb15160c0781800e9 (by decide +kernel)

private def split21 := drop split18
private def state22 := pick split21
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch23 : Closed state22 :=
  part state22 0x9325605699932b02b4e90b0603c0c29540c07d2a20c07e1c40c07b1640c07a9540c07a54c0c078e460c07829a544180f4a978045b254bc022d290b0603c0c816980b5d1a2d02a50c996815292898301e0829510603cc996815292898301e08005b18b20603e5490603f0e20603d8b20603d4aa0603d2a60603cb230603c14ca920c07a54ba023d92a5d011e72898301e0852a53816a4c590301ea550301e9530301f4918301e0a58b15815a602d80528952cc09d24a98180fc388180f4a96a04c916460c078294a96604e9254c0c0781468144c58c0c078314a978045ab2620c07a54bc022d0088145254c0c07e1c40c07c992b02b4e4ca0603e2c60603cb430603c18a54ba023d40a264c9c8122d8710301e952cc09d252a8180f4a98180f348c180f0529529c0b524a98180f8a8c180f0529530301e059a952f008b502c964c4180f924c180f040952cc09d352a8180f026d52a72048b1a320c07a5160c078180169 (by decide +kernel)

private def split24 := drop split21
private def state25 := pick split24
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch26 : Closed state25 :=
  part state25 0x295330274cc999813a6c858301e0624ca0603f0e20603e8d20603e4ca0603e2c60603c7430603c18c58bc022d59310603e2c5e01168c858301e064074c09ad8b1a8132864cd40994544c180f040c988301e64cd40994544c180f04004d94690301f8710301f4690301f2650301f1630301e5a18301e0c62c5d011eaa948301f162e808f3544c180f0438710301f4690301f2650301f1630301eca18301e0c59310603d5290603e4a30603c1451a330274c09b006518b1c8122aa54e40915348c180f0518710301f162ac0ad29328180f8b18180f350c180f063162ac0ad28b18180fc388180f8b15a054916860c078318b1560569458c0c0780c700c49a320c07e1160c0781801150269 (by decide +kernel)

private def split27 := drop split24
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1 : Closed start0 :=
  divide start0 16 (by decide +kernel)
    (step split2 branch4
    (step split5 branch7
    (step split18 branch20
    (step split21 branch23
    (step split24 branch26
    (endFork split27 (by decide +kernel)))))))

private def start1 := initial [1,3,15]
private def split29 := fork start1 188
private def state30 := pick split29
private def split32 := fork state30 32
private def state33 := pick split32
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch34 : Closed state33 :=
  part state33 0x30930603e5130603e3130603c7130603c07254930603d2930603f0930603e8a30603e4a30603e2a30603f1130603e9230603e5230603e3230603d9430603d5430603d3430603cd430603cb430603c7430603c012418028 (by decide +kernel)

private def split35 := drop split32
private def state36 := pick split35
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch37 : Closed state36 :=
  part state36 0x12a53816a654aac0ad28b14e05a9952b30274b1610603d2a53816a654ae409152a58180f04205a602d654aac0ad201d3026b2a56604e919340c07952c0c0782106004e803140c005aca955815aa0a005d00a28140135952b30275b1610603f1610603c09b4a95c8122c54ae409152a58180f04206a601d72a48301f2a48301ec988301e04d6346b40a952a56604eb152b30274e5490603c10a64a0c079932d02a565490603ca95b012ec54ad80973948c180f0538b08301e052a54ad8097302cbc584180f0423868301f4689c0b532a578045a8164ca920c07ca920c07814a952b30274c09af1610603cd190603c09b62c53816a654ae4091502692b0c180f06001db870d409969326a04cb2a860c07830a348180f02ca050051454acc09d62a56604e9016500b701a5152b902458a95c8122454b0301e0855290603d5290603c05aca955815aa54aac0ad32a58180f0420c40d4e4ca0603c03b80d259310603d5290603d3250603e4a30603c14152c0c078145152c0c078d1c0c0781a4b2620c07aa520c0780b580b600b48d460c078282a56604e9831c388180f029500ee2a58180f062039c54af008b4034a03538b18180f4b0c180f062a948301e01dc54aac0ad32a54d05b2254aa82b8c0a922c59413c60348024a00b402dc54ae40915026c019600e9 (by decide +kernel)

private def split38 := drop split35
private def state39 := pick split38
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch40 : Closed state39 :=
  part state39 0x12a53816a464cac0ad28b14e05a91933302748c9a0603f1610603d4a93816a464ce808f50420c0062818014a00b59932b02b541401450280194026b3266604eb19340c07e2c20c07e2c20c0781469933a023d8c99d011ea0840d48042a3450603d9310603c0a2868d7014eb1a28301e64ccc09d63266604e9468a0c07993350264a3230603c14e2c20c07d1a2702d4a4c93816a51a28301e6618301e0c00b558b20603cc9a0603c03d4108303265a05490d1c0c0780e5e2c20c07a9540c078d1c0c078164814501468144c68a0c07a9860c078301a35c053a81a90086e1c36025da2c5b012ec9a18301e0c28d20603c0b2c1401359933302758c999813a664d0301e059664d0301e031c069664ce808f63267404798214c94180f018a4c94180f32656056a9932b02b48c9a0603c1083103528b18180f010e05064cd409943268180f026b3268180f1a38180f034964c4180f018a018c01894c94180f1a8c180f05064ccc09d20638710301e04ea021c64d0301e0c40738c99e01168069606a52650301ea618301e0c53250603c0438c995815a400b600b6054800b60348024a00b4031c64ce808f5028c01760109 (by decide +kernel)

private def split41 := drop split38
private def state42 := pick split41
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch43 : Closed state42 :=
  part state42 0x346b40a9262c56056931640c07c58ad02a498b1c812252a48301ea54b40a9262c74047982162c4e05aa31640c07816531635026518b1a813249530301f2918301e0a40a48072868d7014e6c58ac0ad362c8180f8d14180f4a95c0539b16390244a4c97014e6c58e808f3043870ca09e6a346504f34a920c07c68a0c07b1860c078304a95c0539814900e5b162702d518b20603d4aa0603c0b2d8b1b012e8c58d809738c8c180f052c589c0b5462c8180f52a8180f4a98180f948c180f052a54b40a9201cb027362c4e05aa029a544180f4a978045b3162b02b4c70d0603d8b15815a43a18301e0c470d0603d8b15815a4c590301f162b40a9262c7204894a920c07a952d02a498b1d011e60870e20603d8b20603d8b1a813289530301f2918301e0a40d518b20603e8a30603c14813631635026492a60603c0b352a5e0116c05243868301ec58ac0ad362c8180f8d14180f4a95c0539b16390244a4c97014e6c58e808f30438710301ec590301ea550301ec58d809748c8c180f05206a8c590301f4518301e0a54aa0603c0a318b1b012e6059aa54f008b6027301ce01c9 (by decide +kernel)

private def split44 := drop split41
private def state45 := pick split44
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch46 : Closed state45 :=
  part state45 0x61c2a82b955290603d2a5a813254518301e0a01881a5031a3474047981a4aa520c07d1a40c07d1a2d02a5018d1a40c07814a00b700b4c5460c07828019202cac38530582a952982c153250603e8a30603c1461c2982c155290603d3250603e8a30603c140165808901a50310112034b0349a348180fa345c053a031a348180f0274018e01894c94180f928c180f0518710301f4690301f2650301f1630301eaa18301e0c55290603d3250603e2a30603c1449935026480b2c05ce8d13816a80c62c5e0116b468cc09d31c34180fa346604e90e460c07829c38550572aa520c07a54b5026487230603c1461c40c07d1a40c07d1a2d02a522c60603d5430603c18c58bc022d4064b0e14c160aa54a60b054c94180f1c8c180f0518710301f4690301f2650301f468b80a744d0c180f063264f008b5017302cd02c9 (by decide +kernel)

private def split47 := drop split44
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch31 : Closed state30 :=
  divide state30 32 (by decide +kernel)
    (step split32 branch34
    (step split35 branch37
    (step split38 branch40
    (step split41 branch43
    (step split44 branch46
    (endFork split47 (by decide +kernel)))))))

private def split48 := drop split29
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch28 : Closed start1 :=
  divide start1 188 (by decide +kernel)
    (step split29 branch31
    (endFork split48 (by decide +kernel)))

private def start2 := initial [1,3,29]
private def split50 := fork start2 297
private def state51 := pick split50
private def split53 := fork state51 40
private def state54 := pick split53
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch55 : Closed state54 :=
  part state54 0x31610603e8a30603e4a30603e2a30603e3230603d3430603cb430603c7430603f1070603c08830 (by decide +kernel)

private def split56 := drop split53
private def state57 := pick split56
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch58 : Closed state57 :=
  part state57 0x52a20c07d2a20c07c58c0c07a54c0c07952c0c07aa0e0c078114a96a04cb254b5026531610603e9510603d2a5e0116d4858301e06405ae5490603e5490603e2c60603d2a60603c68e0603d9070603c08a54b3027592a59813a78b08301f2a48301e952e808f6944c180f0438b08301f4a88301f2a48301f2a48301e0528952cc09d3026ba544180f54a4180f023162ac0ad34a96a04ca0134a5860c07830016ca3472048b4993902458d430603c1862c20c07c58c0c07a54c0c07e2c20c07e2c20c07813680c7254c0c078146a54ba023d92a5d011eb8b08301f8b08301e04da039c9530301e059a952f008b64a978045a9a0e0c0781101160169 (by decide +kernel)

private def split59 := drop split56
private def state60 := pick split59
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch61 : Closed state60 :=
  part state60 0x14a88301e64cac0ad252a6c04ba62c20c07d2a20c07a953c022da9070603c08d2a20c07d2a20c0781952a6c04bb29536025d068e0603e9070603c08816900c5468a0c07c9940c07a9540c078d1c0c07b2160c078198d14180f52a6604eb295330274a3450603d4a9c812251898301e0871610603e9510603e4c95815a51a28301ea618301e0c31610603e9510603c09d00a2a9510603c0ca9536025d00a263450603c6c30603c18016900c651a3a023da2c5d011ec5a18301e0c31610603e4ca0603d4aa0603f1610603d4a9c8122b8b08301f8b08301e051aa550301e039c059aa54f008b652a78045a96160c0781900f60189 (by decide +kernel)

private def split62 := drop split59
private def state63 := pick split62
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch64 : Closed state63 :=
  part state63 0x25490603cc99681524c58d809739524180f62c740479ca0e0c078119524180f0432a48301ec58d8097662c6c04b9952c0c07ca0e0c07811029201ca8d14180f2a55c0539b16350264a3450603d8b1c812251858301e0671610603e8d19413cd2a48301f1a28301ec618301e0c0a957014e6052403971a28301e0863450603d8b1a8132cc58d409923268180f8c2c180f0338b08301f4690301ec590301e64d0301e54b0301f2898301e0865490603e3450603cac30603c181932d02a48072c09ce4c9e0116d162f008b61d0c180f0618b08301f4690301ec590301f8b08301ec58e40915c584180f62c74047a8e260c0782100b601c9 (by decide +kernel)

private def split65 := drop split62
private def state66 := pick split65
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch67 : Closed state66 :=
  part state66 0xc584180f (by decide +kernel)

private def split68 := drop split65
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch52 : Closed state51 :=
  divide state51 40 (by decide +kernel)
    (step split53 branch55
    (step split56 branch58
    (step split59 branch61
    (step split62 branch64
    (step split65 branch67
    (endFork split68 (by decide +kernel)))))))

private def split69 := drop split50
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch49 : Closed start2 :=
  divide start2 297 (by decide +kernel)
    (step split50 branch52
    (endFork split69 (by decide +kernel)))

private def start3 := initial [1,3,30]
private def split71 := fork start3 309
private def state72 := pick split71
private def split74 := fork state72 16
private def state75 := pick split74
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch76 : Closed state75 :=
  part state75 0xc21c180f (by decide +kernel)

private def split77 := drop split74
private def state78 := pick split77
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch79 : Closed state78 :=
  part state78 0xc388180f52a8180fa544180fa544180f028cc386c04bb61c36025d29230603c14d2a20c07d2a20c07813661c350265b0e1a813289530301f4918301e0a70e15815ab8710301e015b2650301ec988301ec988301e0319870b80a75c385c053a32860c07831c388180fa544180f64c4180fc388180f010d010e0109c388180f9328180f52a8180f00e9524c180f0400812a60603c10014549940c07d2a20c07b2620c079a320c078074a5260c07820016bc3856056a805732620c07b2620c0780b661c2d02a570e16815291630301eca18301e0c70e20603c1029540c07820026b8b18180fa544180f64c4180f01092c54180f524c180f04003154a88301ec988301f8710301f1630301e9530301e02138710301e01da01dc01d29498301e0830e15815aa015d870cc09d600a9 (by decide +kernel)

private def split80 := drop split77
private def state81 := pick split80
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch82 : Closed state81 :=
  part state81 0xc388180f62c8180f9524180f02cb9524180fc386c04bb61c36025ce5230603c14ca920c07e1c330274d2a60603e5230603c14e1c2d02a570e20603c03b68d20603d5290603c072d5290603f0e17014eb870b80a73550c180f0638710301f2a48301ea948301f8710301e021a021c021202134690301e64d0301e02d9870b40a95a22c180f03001dca948301f870ac0ad38b18180f550c180f0638710301f2a48301ea948301f8710301f1630301e052b2a48301f870d8097601098a2c180f03001dd870d4099600e9 (by decide +kernel)

private def split83 := drop split80
private def state84 := pick split83
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch85 : Closed state84 :=
  part state84 0xc388180f01d3026bc386604e929540c07a54c0c07d2460c07829c3856056980b5e1c40c07b1640c07813661c35026530e1a813249530301f2918301e0a70e20603d8b20603d4aa0603d2a60603e9230603c14e1c2b02b4c05b30e16815280c59310603e2930603c1061c33027480a292a60603f0e20603c06530e1a813245918301e0a418b2620c07c5260c07820c386604e9254c0c0781468144e1c40c078164b2620c07c9260c07820c386604e9e1c33027494aa0603d2a60603cd230603c149a320c07a5160c078180169 (by decide +kernel)

private def split86 := drop split83
private def state87 := pick split86
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch88 : Closed state87 :=
  part state87 0x61c40c07e1c2b02b4a4ca0603e2c60603d9430603c18e1c330274c09af0e20603e8d20603f0e16815251630301eaa18301e0c70e20603e8d20603e4ca0603e2c60603d9430603c18e1c330274c09b30e1a813298710301f870ac0ad29328180f8b18180f350c180f063870ac0ad28b18180fc388180fc385a054916860c07831c38560569458c0c0780c700c49a320c07c5160c078180269 (by decide +kernel)

private def split89 := drop split86
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch73 : Closed state72 :=
  divide state72 16 (by decide +kernel)
    (step split74 branch76
    (step split77 branch79
    (step split80 branch82
    (step split83 branch85
    (step split86 branch88
    (endFork split89 (by decide +kernel)))))))

private def split90 := drop split71
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch70 : Closed start3 :=
  divide start3 309 (by decide +kernel)
    (step split71 branch73
    (endFork split90 (by decide +kernel)))

private def start4 := initial [1,3,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch91 : Closed start4 :=
  part start4 0x650c180f550c180f350c180f02694b0c180f2b0c180f1b0c180f921c180f521c180f321c180f1b0c180fa22c180f622c180f321c180f2a2c180fc24c180f622c180f524c180f4a4c180fc44c180fa48c180f948c180f8c8c180f642c180f544c180f4c4c180f348c180f2c8c180f1c8c180f00490500800c0100226 (by decide +kernel)

private def start5 := initial [1,3,31]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch92 : Closed start5 :=
  part start5 0x13d (by decide +kernel)

private def start6 := initial [1,3,61]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch93 : Closed start6 :=
  part start6 0x229 (by decide +kernel)

private def start7 := initial [1,3,62]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch94 : Closed start7 :=
  part start7 0x236 (by decide +kernel)

private def start8 := initial [1,3,124]
private def split96 := fork start8 16
private def state97 := pick split96
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch98 : Closed state97 :=
  part state97 0x921c180f521c180f321c180fc41c180fa41c180f641c180f00a9a22c180f622c180f321c180f2a2c180fc24c180f622c180f524c180f4a4c180fc24c180fa28c180f928c180f8a8c180fc44c180fa48c180f948c180f8c8c180f650c180f550c180f4d0c180f350c180f2d0c180f1d0c180f00490600a010018 (by decide +kernel)

private def split99 := drop split96
private def state100 := pick split99
private def split102 := fork state100 169
private def state103 := pick split102
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch104 : Closed state103 :=
  part state103 0xc386604eb51a33027599430603c1849940c078112a58180f028a034964c4180f54a4180f4c94180fa28c180f0500594346d409961a36a04c90114a98180f028a02c964c4180f3464180f2c54180fc24c180f0400694346e409161a37204890d1c0c07b2160c078198b18180f9328180f0115a22c180f0320692c988301ea948301e9928301f4518301e0a00b2c68db012e8064c9a0603c09ac0d259310603d5290603d3250603e8a30603c140165c9940c0781a4b2620c07aa520c07a64a0c07c9460c078283268180f4c2c180f032346d809761a36c04b9c9940c0780ca61160c07819062c988301e68c8301e58a8301f8498301e0800d2c68dd011ea0654aa0603c09ac0b259310603cd190603cb150603f0930603c1001a5c9940c07a9540c078164b2620c079a320c07962a0c07c9260c078202c2c180f032346e808f61a37404798d1c0c0781101d6 (by decide +kernel)

private def split105 := drop split102
private def state106 := pick split105
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch107 : Closed state106 :=
  part state106 0x14a88301f4a88301f1630301e54b0301e3470301e04468da8132c346d40994a544180fa544180f9328180f52a8180f3268180f1a38180f4c2c180f0329928301e64cac0ad51a36c04bb0d1b6025d29230603c14e2c20c07d2a20c07d2a20c078194c94180f93256056a8d1b6025d00a331610603e4ca0603d4aa0603cc9a0603c68e0603cb0b0603c0c962a0c07c992702d5068dd011ea05134a88301ea948301e0462c55815aa346d40994026cc584180f3464180f8b18180f4a98180f2a58180f1a38180f0231629c0b541a372048a81348d860c0783000ad (by decide +kernel)

private def split108 := drop split105
private def state109 := pick split108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch110 : Closed state109 :=
  part state109 0x31610603f1610603e2c60603d2a60603c68e0603c088d1b90245868dc8122b8b08301f8b08301f2650301ea550301e64d0301e3470301e5858301e064b150603d4a93816a8346e808f61a374047ae2260c0782100ac (by decide +kernel)

private def split111 := drop split108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch101 : Closed state100 :=
  divide state100 169 (by decide +kernel)
    (step split102 branch104
    (step split105 branch107
    (step split108 branch110
    (endFork split111 (by decide +kernel)))))

private def split112 := drop split99
private def state113 := pick split112
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch114 : Closed state113 :=
  part state113 0x12649c0b5352a4e05a9e2160c078183268180fc584180fc584180fa348180f62c8180f3268180f2a58180f1c4c180f04254af008b62a578045ae2160c07819035300eb9524180f2a56604e9ca920c07d1a40c07b1640c0799340c07952c0c07a6260c078214c94180f3265a054aca920c07952b6025d8a95b012e72918301e0a65490603d4a93816a78858301e060a955815a4c590301e64d0301e54b0301f8898301e0865490603ca959813a654b0301e9498301e0871610603e9510603e5490603c09a54c30603c18152ab02b4cc9a0603c05b0c9968152a06a601da54acc09d2a348180f4c94180f2a572048926260c078212a56604e90146152c0c078144c58c0c07805ab2620c07952bc022d008814551a40c07808aa6260c07821062c988301e9928301f4518301e0a00a30a95b012e854b0301e0513264d4099654a4180fa348180f2a56604e919340c07952c0c07aa260c0782154a4180f2a5560569952c0c07c5260c07821010a8b18180f0109034964c4180f54a4180f4c94180f928c180f05054b0301e051454acc09d33268180f026c3266a04cb15160c0781800e9 (by decide +kernel)

private def split115 := drop split112
private def state116 := pick split115
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch117 : Closed state116 :=
  part state116 0x4992b02b4cc995815a74858301e0614aa0603e9510603f0e20603d8b20603d4aa0603d2a60603c7230603c14d2a20c07a54bc022d92a5e011694858301e0640b4c05ae8d168152864cb40a94944c180f0414a88301e64cb40a94944c180f04002d8c590301f2a48301f8710301ec590301ea550301e9530301e5918301e0a65490603d2a5d011ec952e808f3944c180f0429529c0b5262c8180f52a8180f4a98180fa48c180f052c58ac0ad3016c02944a96604e9254c0c07e1c40c07a54b502648b230603c14a54b3027492a60603c0a340a262c60603c02d59310603d2a5e011680440a292a60603f0e20603e4c95815a72650301f1630301e5a18301e0c52a5d011ea0513264e40916c388180f4a96604e929540c07a54c0c079a460c078294a94e05a9254c0c07c5460c078294a98180f00b502c964c4180f924c180f040952cc09d352a8180f026d52a72048b1a320c07a5160c078180169 (by decide +kernel)

private def split118 := drop split115
private def state119 := pick split118
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch120 : Closed state119 :=
  part state119 0x295330274cc999813a6c858301e0624ca0603f0e20603e8d20603e4ca0603e2c60603c7430603c18c58bc022d59310603e2c5e01168c858301e064074c09ad8b1a8132864cd40994544c180f040c988301e64cd40994544c180f04004d94690301f8710301f4690301f2650301f1630301e5a18301e0c62c5d011eaa948301f162e808f3544c180f0438710301f4690301f2650301f1630301eca18301e0c59310603d5290603e4a30603c1451a330274c09b006518b1c8122aa54e40915348c180f0518710301f162ac0ad29328180f8b18180f350c180f063162ac0ad28b18180fc388180f8b15a054916860c078318b1560569458c0c0780c700c49a320c07e1160c0781801150269 (by decide +kernel)

private def split121 := drop split118
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch95 : Closed start8 :=
  divide start8 16 (by decide +kernel)
    (step split96 branch98
    (step split99 branch101
    (step split112 branch114
    (step split115 branch117
    (step split118 branch120
    (endFork split121 (by decide +kernel)))))))

private def start9 := initial [1,3,15,15]
private def split123 := fork start9 188
private def state124 := pick split123
private def split126 := fork state124 32
private def state127 := pick split126
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch128 : Closed state127 :=
  part state127 0x30930603e5130603e3130603c7130603c07254930603d2930603f0930603e8a30603e4a30603e2a30603f1130603e9230603e5230603e3230603d9430603d5430603d3430603cd430603cb430603c7430603c012418028 (by decide +kernel)

private def split129 := drop split126
private def state130 := pick split129
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch131 : Closed state130 :=
  part state130 0x9529c0b532a5560569458a702d4ca959813a58b08301e9529c0b532a572048a952c0c07821016b2a55605690135952b302748c9a0603ca960603c1080c500b5952ab02b540a2809aca959813ad8b08301e022c54ae409152a58180f04206a601d72a48301f2a48301e052a54acc09d62a56604e9ca920c07814aca920c07952b6025d8a95b012e72918301e0a71610603c05cc0b2f1610603c0d4ca95e0116a05932a48301e03a604d78b08301e06a654ae4091502692b0c180f06001db870d409969326a04cb2a860c07830a348180f028a2a56604eb152b3027480d28a95c8122c54ae409122a58180f042a948301e05aa54aac0ad32a58180f04201dc02e854b0301e05140692c988301ea948301e02d23518301e0a0a959813a601dc54b0301e54af008b4034a06205a600b402dc54ae40915026c019600e9 (by decide +kernel)

private def split132 := drop split129
private def state133 := pick split132
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch134 : Closed state133 :=
  part state133 0x12a53816a464cac0ad28b14e05a91933302748c9a0603f1610603d4a93816a464ce808f5042031402d664cac0ad5028a026b3266604eb19340c07e2c20c07807b1933a023d41081a90085468a0c07813ac68a0c079933302758c999813a51a28301e64cd409928c8c180f0538b08301f4689c0b529324e05a9468a0c0799860c0783004205243470301e03978b08301e059205131a28301ea618301e0c068d7014ea06a4021b870d809768b16c04bb26860c07830a348180f026b3266604eb193330274cc9a0603c0d2cc99d011ec64ce808f30429928301e05aa64cac0ad23268180f042021c032864d0301e04d60692c988301e03129928301e3518301e0a0c999813a4021c64d0301e64cf008b4034b06205a400b4031c64ce808f5028c01760109 (by decide +kernel)

private def split135 := drop split132
private def state136 := pick split135
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch137 : Closed state136 :=
  part state136 0xd1ad02a498b15815a4c590301f162b40a9262c7204894a920c07a952d02a498b1d011e60858b13816a8c590301e0328c58d409924a98180f948c180f05205240394346b80a7362c560569b1640c07c68a0c07a54ae029cd8b1c81225264b80a7362c740479821c386504f351a328279a5490603e3450603d8c30603c18254ae029cc0a48072d8b13816a8c590301ea550301e02e8c58d809738c8c180f05206a8c590301ea550301e9530301f2918301e0a54a9681524039604e6c589c0b544a978045b3162b02b4c70d0603d8b15815a43a18301e0c470d0603d8b15815a4c590301f162b40a9262c7204894a920c07a952d02a498b1d011e60870e20603d8b20603c06512a60603e5230603c1482901924a98180f02cd4a978045b01490e1a0c07b162b02b4d8b20603e3450603d2a57014e6c58e409129325c0539b163a023cc10e1c40c07b1640c07a9540c0780ba46460c07829052a550301e02e6059aa54f008b6027301ce01c9 (by decide +kernel)

private def split138 := drop split135
private def state139 := pick split138
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch140 : Closed state139 :=
  part state139 0xc38550572aa520c07a54b50264a8a30603c1401a5007981a4aa520c07d1a40c07814a00b700b4c5460c07828019202cac38530582a952982c153250603e8a30603c1461c2982c155290603d3250603e8a30603c140165808901a581a4d1a40c07813a00c700c4a64a0c07c9460c07828062a948301e9928301f1518301e0a24c9a81324059602e74689c0b548b178045ad1a330274c70d0603e8d19813a43918301e0a70e15415caa948301e952d409921c8c180f0518710301f4690301e05291630301eaa18301e0c62c5e0116a0325870a60b0552a530582a64a0c078e460c07828c388180fa348180f9328180f02744d0c180f063264f008b5017302cd02c9 (by decide +kernel)

private def split141 := drop split138
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch125 : Closed state124 :=
  divide state124 32 (by decide +kernel)
    (step split126 branch128
    (step split129 branch131
    (step split132 branch134
    (step split135 branch137
    (step split138 branch140
    (endFork split141 (by decide +kernel)))))))

private def split142 := drop split123
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch122 : Closed start9 :=
  divide start9 188 (by decide +kernel)
    (step split123 branch125
    (endFork split142 (by decide +kernel)))

private def start10 := initial [1,3,15,23]
private def split144 := fork start10 188
private def state145 := pick split144
private def split147 := fork state145 251
private def state148 := pick split147
private def split150 := fork state148 40
private def state151 := pick split150
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch152 : Closed state151 :=
  part state151 0x1a460c0796460c078e460c0781a4d1460c07c9460c07c5460c07c5460c0780f1a347182808096e8a30603c0808078c09711a3a413491518301e0a91a38c14052518301e00928d1ca09e3a28c180f0049468e904d2012e812d030 (by decide +kernel)

private def split153 := drop split150
private def state154 := pick split153
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch155 : Closed state154 :=
  part state154 0x6a403a403289530301e0a40d4807494aa0603d2a60603c1481aa00eb00ca254c0c0782902d3016b035201d301924a98180f05206a4c590301e03249530301e0a40d4c074c06592a60603c14814a01a5a54bc022d00d269510603e5490603c09ac065009a52c30603c1800b651a390245a4c9c8122c6a18301e0c30e20603c07592a59813a4032c952d409924a98180f05206a69530301e0a40a2805b92a59813a6059402dc952d40994026d01160169 (by decide +kernel)

private def split156 := drop split153
private def state157 := pick split156
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch158 : Closed state157 :=
  part state157 0x6a403a4a550301e02e80a40d5007594aa0603c05d014816900c501a980e929540c0780b9829035362c8180f52a8180f01730520a40d4805d8043409d30e1a4134d4a88301f264ac0ad28d14180f530c180f06003960c068d7014e805a4031858a8301e06a8a549c0b522c54180f52a5a054916860c07831035201d252a8180f01740520696051a346e808f602d2035401d252a8180f01730520a40a358b1d011ec0696051a64ce808f60274018e0189 (by decide +kernel)

private def split159 := drop split156
private def state160 := pick split159
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch161 : Closed state160 :=
  part state160 0x6a4c590301e032402e60a40d4d8b20603c065805cc14814900e501a9b1640c0780c900b982906054ab80a73029201cb05206a402ec021a0c0c99681524039604e606a63868301ec589c0b5262c56056a8e860c07831035262c8180f019201730520698059a54af008b60292035362c8180f019201730520698059a64cf008b6027301ce01c9 (by decide +kernel)

private def split162 := drop split159
private def state163 := pick split162
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch164 : Closed state163 :=
  part state163 0x61c40c0780e900c900b9829c388180f02d502958b18180f350c180f062022406958710301e04d6346e808f3c386604e900ca162a0c07e1c350264805d0c99d011e7870d809730538710301e03a4032402e60a418c58ba023cc04480d2f0e20603c09ac70d0603f0e19813a4032854af008b4c386a04c900ba1933c022d30e1b012e60a70e20603c0748064805cc148318b178045a008961c40c0780e98e1a0c07e1c33027480650b150603f0e1a8132402e864ce808f3c386c04b9829034c0349 (by decide +kernel)

private def split165 := drop split162
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch149 : Closed state148 :=
  divide state148 40 (by decide +kernel)
    (step split150 branch152
    (step split153 branch155
    (step split156 branch158
    (step split159 branch161
    (step split162 branch164
    (endFork split165 (by decide +kernel)))))))

private def split166 := drop split147
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch146 : Closed state145 :=
  divide state145 251 (by decide +kernel)
    (step split147 branch149
    (endFork split166 (by decide +kernel)))

private def split167 := drop split144
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch143 : Closed start10 :=
  divide start10 188 (by decide +kernel)
    (step split144 branch146
    (endFork split167 (by decide +kernel)))

private def start11 := initial [1,3,15,29]
private def split169 := fork start11 188
private def state170 := pick split169
private def split172 := fork state170 297
private def state173 := pick split172
private def split175 := fork state173 40
private def state176 := pick split175
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch177 : Closed state176 :=
  part state176 0x31610603e8a30603e4a30603e2a30603e9230603d9430603cd430603cb430603f1130603c10830 (by decide +kernel)

private def split178 := drop split175
private def state179 := pick split178
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch180 : Closed state179 :=
  part state179 0x62c20c07d2a20c0781448144c992b02b4c09ac065009a52c30603c1800b5ca920c0780eb254b30274f1610603e5490603d2a5d011ed2898301e0871610603e9510603e5490603c09ac065009a52c30603c1800b651a390245a4c9c8122c6a18301e0c31610603c01680b4c0a5005b80a2805b92a59813a6059402dc952d40994026d01160169 (by decide +kernel)

private def split181 := drop split178
private def state182 := pick split181
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch183 : Closed state182 :=
  part state182 0x62c20c07d2a20c07c992b02b4a2c55815a4a618301e0c31610603e9510603c0a2409a46c30603c18016900c5468a0c0780eb295330274a3450603d4a9c812251898301e0871610603e9510603e4c95815a51a28301ea618301e0c31610603e9510603c0a263450603c6c30603c18016900c651a3a023da2c5d011ec5a18301e0c31610603c016c0b4809d0063809ac06394a99813a40596031ca54d80974028d00f60189 (by decide +kernel)

private def split184 := drop split181
private def state185 := pick split184
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch186 : Closed state185 :=
  part state185 0x31610603e8d19413cd2a48301f162b40a92630c180f0618b08301e05932a48301e04d25618301e0c00a48072b1610603e8d18c140d264c60a068d14180f630c180f0600c0a957014e6052403978b08301e059205131a28301e6618301e0c0181932d02a48072c09cf1610603e8d20603d8b20603c044803cc7130603c10e2c20c078144c993c022db1610603c09a62c5e0116c3a18301e0c31610603e8d19413cd2a48301f162b40a921d0c180f0618b08301e084a95e0116c05258b08301f468c60a06932630503468a0c078e860c07830c584180f04264cf008b6027301ce01c9 (by decide +kernel)

private def split187 := drop split184
private def state188 := pick split187
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch189 : Closed state188 :=
  part state188 0xc584180f (by decide +kernel)

private def split190 := drop split187
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch174 : Closed state173 :=
  divide state173 40 (by decide +kernel)
    (step split175 branch177
    (step split178 branch180
    (step split181 branch183
    (step split184 branch186
    (step split187 branch189
    (endFork split190 (by decide +kernel)))))))

private def split191 := drop split172
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch171 : Closed state170 :=
  divide state170 297 (by decide +kernel)
    (step split172 branch174
    (endFork split191 (by decide +kernel)))

private def split192 := drop split169
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch168 : Closed start11 :=
  divide start11 188 (by decide +kernel)
    (step split169 branch171
    (endFork split192 (by decide +kernel)))

private def start12 := initial [1,3,15,30]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch193 : Closed start12 :=
  part start12 0x18710301f4690301e05291630301eaa18301e0c70e1a8132405958710301f4690301f2650301e04e89a18301e0c418e1c35026480b2f0e1b012e78710301f4690301f870b40a94c385c053a0e860c0783102c9c388180f62c8180f01924a98180f948c180f053870b40a9201cac388180f62c8180f52a8180f01738c8c180f0520a70e16815240397870b80a73c388180f62c8180f063870d40994c386a04c9031c386c04ba61c36025cc7230603c1480e4e1c40c07b1640c0780c946460c0782901d252a8180f8c8c180f053870b80a75c388180f010da348180f02924d0c180f0638710301e03960319870b80a75010e02d29328180f4d0c180f0638710301e03960319870b80a75010ec386c04bb0084e1c40c07b1640c0780b9ca460c0782901d34a98180f948c180f053870b40a95c388180f00eda348180f0273550c180f0638710301e039402d9870b40a9500ee02d38b18180f550c180f0638710301e039402d9870b40a9500eec386a04cb0074e1260c07820013500bc (by decide +kernel)

private def start13 := initial [1,3,15,51]
private def split195 := fork start13 188
private def state196 := pick split195
private def split198 := fork state196 474
private def state199 := pick split198
private def split201 := fork state199 48
private def state202 := pick split201
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch203 : Closed state202 :=
  part state202 0x40bc99318280a30b0603c078d9430603d5430603cd430603c09a64870603c01243879413c6040404b6a618301e05cb0e1aa0ae32d0c180f2b0c180f0449618301e060b0e1a60b0201e3026901e30202350c180f330c180f04604b806c69a18301e9618301e0a815c99388249710b0603c078c000bd1a38824971130603c06900974d430603cb430603c7430603c0d262a30603c15234718280a4a30603c01251a39413c74518301e00928d1d209a4025d0125025a (by decide +kernel)

private def split204 := drop split201
private def state205 := pick split204
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch206 : Closed state205 :=
  part state205 0xeb03548b14e05a900b5816ac58ab02b499310603c0a562c56815291630301e0c409ac0d480b4c0a4a2c60603c1881a951a40c078149458c0c0783106206a6052a01dc032806a405a605291630301e0c418816551a330274c0a2803b8a959813a6032804d806a605a405251630301e0c40d4c0b480a562c60603c18831a3472048a952b902454065009b70e20603c0b562c55815a4052b162b40a928b18180f06206a71630301e0c4062809b62c55815a604da01db162b40a94016e01150269 (by decide +kernel)

private def split207 := drop split204
private def state208 := pick split207
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch209 : Closed state208 :=
  part state208 0x2a56604e901aa4992702d492a59813a405ab264ac0ad29328180f64c4180f3266604e94992e029d018814501a9816949940c0781398310353a348180f9328180f02730620c40d4809d4043805d00d4c0b4a4ca0603c09d0188165d1a33027480438c999813a402e8051806a405a72650301e04e60c40d480b4e4ca0603c09d418831a3474047a9933a023d405d00a370e20603c0b564c95815a72650301e04eb264b80a7306206a52650301e0c405ac0a364c95815a4051a021b264b80a74018e00f50289 (by decide +kernel)

private def split210 := drop split207
private def state211 := pick split210
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch212 : Closed state211 :=
  part state211 0x1a951a40c078149013983106206a6052a01dc0324059406a74690301e052404e60c418952b6025cc06480b2c1881a9013a8087007719335026480b2c05cc03ac70d0603e8d13816a54690301e052801db468b40a920274010da345c05398310352a348180f02920273062069801dc54af008b501920353a348180f029202730620698021c64cf008b5017302cd02c9 (by decide +kernel)

private def split213 := drop split210
private def state214 := pick split213
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch215 : Closed state214 :=
  part state214 0x18710301e05a4052404e60c4188169814a00b7008901a561c40c07816981490139831062952e808f30112034b06205a404e8031c02dca54e40912034b00f3c388180f016b1c34180fc38560569014a152bc022d30e168152404e864cf008b4c385c0539831c388180f02d20292027306202dc952f008b40112c388180f02d302920273062031ca54f008b400f3034c0349 (by decide +kernel)

private def split216 := drop split213
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch200 : Closed state199 :=
  divide state199 48 (by decide +kernel)
    (step split201 branch203
    (step split204 branch206
    (step split207 branch209
    (step split210 branch212
    (step split213 branch215
    (endFork split216 (by decide +kernel)))))))

private def split217 := drop split198
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch197 : Closed state196 :=
  divide state196 474 (by decide +kernel)
    (step split198 branch200
    (endFork split217 (by decide +kernel)))

private def split218 := drop split195
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch194 : Closed start13 :=
  divide start13 188 (by decide +kernel)
    (step split195 branch197
    (endFork split218 (by decide +kernel)))

private def start14 := initial [1,3,15,53]
private def split220 := fork start14 188
private def state221 := pick split220
private def split223 := fork state221 489
private def state224 := pick split223
private def split226 := fork state224 48
private def state227 := pick split226
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch228 : Closed state227 :=
  part state227 0xc8ac30603c0d495430603d3430603e9230603c14a5860c078d860c07816932860c079a860c0796860c07ca260c07821 (by decide +kernel)

private def split229 := drop split226
private def state230 := pick split229
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch231 : Closed state230 :=
  part state230 0x40170382036303520349030202e302d202c90702e0c05e2c60603c140b820178b16504f18181764c4180f01a452a6604e980b9a54b30274e2a30603c0498c999813a601e654acc09d38a4c180f8b178045a32160c07b20e0c078079524180f036302e30202f162ca09e601a60126005a01d3026b54a4180f02d58b1560569ca920c07aa520c07c58ba023cd5130603c10823a346604e9952b30274c06525490603c0b28118d1b502650074c09b00d4c05ccd230603c1482b9524180f1a372048a80e9802dd1a3902454a95c8122a032804da0a4074c065009b65490603c063a2c5d011e6059a04db162f008b4034a03534a98180f348c180f0532a48301e0ad2a59813a6059400b4952d40994026d01150269 (by decide +kernel)

private def split232 := drop split229
private def state233 := pick split232
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch234 : Closed state233 :=
  part state233 0x9524180f (by decide +kernel)

private def split235 := drop split232
private def state236 := pick split235
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch237 : Closed state236 :=
  part state236 0x51a40c0780eb00890079aa260c07821a348180f01d601122a58180f544c180f042032405954690301e03ac022401e69898301e08410952b6025cc06480b2e8d20603c0758c9a0603c03cd3130603c108213266a04c9016580b981a98e1a0c07d1a2702d4a8d19813ac3918301e0a68d20603c0758044803cd5130603c1081a60212a578045a80c951a40c0780eb00890079a6260c07821034c04264cf008b5017302cd02c9 (by decide +kernel)

private def split238 := drop split235
private def state239 := pick split238
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch240 : Closed state239 :=
  part state239 0x61c40c0780eb00cb00bb1a460c07829c388180f01d601964a98180f348c180f052022406958710301e03ac032c02ec5918301e0a414a54ba023cc04480d2f0e20603c07594aa0603c05d8b230603c1482952a72048901a5807981698e1a0c07e1c2b02b4b0e19813ac3898301e0870e20603c0758065805d8d230603c148294a978045a008961c40c0780eb00cb00bb16460c07829052a54f008b400f3034c0349 (by decide +kernel)

private def split241 := drop split238
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch225 : Closed state224 :=
  divide state224 48 (by decide +kernel)
    (step split226 branch228
    (step split229 branch231
    (step split232 branch234
    (step split235 branch237
    (step split238 branch240
    (endFork split241 (by decide +kernel)))))))

private def split242 := drop split223
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch222 : Closed state221 :=
  divide state221 489 (by decide +kernel)
    (step split223 branch225
    (endFork split242 (by decide +kernel)))

private def split243 := drop split220
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch219 : Closed start14 :=
  divide start14 188 (by decide +kernel)
    (step split220 branch222
    (endFork split243 (by decide +kernel)))

private def start15 := initial [1,3,15,54]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch244 : Closed start15 :=
  part start15 0x1aa51a40c07c9940c07c58c0c07aa860c078319326a04c90165008901a581a4d1a40c07813a00c700c4a64a0c07d1460c07828062a948301e9928301f1518301e0a24c9a8132405978710301f4690301f2650301f264b80a741d0c180f063264f008b502c99328180f04605a408c06324ca0603c072e4c97014e78710301e05a43a18301e0c64ca0603c06324c97014e6039c06a94690301e3a18301e0c64ca0603c06324c97014e6039d264f008b601c9c584180f01c9018901691a8c180f0512649c0b52010a0572650301f264f008b601cb005b02d2005b018c9325c053a80e580c64992e029d64c93816a4021a9928301e05ab264ac0ad29328180f4d0c180f0638b08301e039203129928301e3518301e0a24c93816a40ae4ca0603e4c9e0116c039600b605a400b40319264b80a75010e010905004ea0a0042b1610603c0724062405a46a30603c144992702d4c03ae4ca0603e8d20603c09cd5430603c1882802ca9324e05a9c9940c0780770169c58c0c07aa860c07831010a0512649c0b539328180f00ee9326a04cb0074c9260c0782001f300bc (by decide +kernel)

private def start16 := initial [1,3,15,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch245 : Closed start16 :=
  part start16 0x15430603d3430603c7430603c0b258c30603ccc30603cac30603f0930603d8c30603d4930603d2930603f1130603e9230603e5230603e3230603d9430603d5130603d3130603cd230603cb230603c7230603c012414020022600bc (by decide +kernel)

private def start17 := initial [1,3,15,113]
private def split247 := fork start17 188
private def state248 := pick split247
private def split250 := fork state248 969
private def state251 := pick split250
private def split253 := fork state251 33
private def state254 := pick split253
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch255 : Closed state254 :=
  part state254 0x1c4c180f (by decide +kernel)

private def split256 := drop split253
private def state257 := pick split256
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch258 : Closed state257 :=
  part state257 0x6c803c603489529c0b5205458a8301e3868301e06a406c803c60348952cc09d30543868301e03a606c803c60348952aa0ae5055162960b842c54180f0192035302d3029202734d0c180f06264ce808f301732c8c180f05206a403252518301e0a418c58ba023d470d0603c074818d1a3a023d4c99d011ea02e8051b8710301e3868301f264ac0ad39328180f02759325c053996860c0783100f52c54180f1c34180f52a4e05a9014a162a0c07a952d02a494c30603c18829c385605694992b02b4803d8148146a54ba023d870d0603c0b4814e1c2e029d24c97014e801ec0a40a358b1d011ec021a051a64ce808f60274018e00f3 (by decide +kernel)

private def split259 := drop split256
private def state260 := pick split259
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch261 : Closed state260 :=
  part state260 0x35202d502920273550c180f062a54e40912348c180f02e5035201d601920173948c180f053264e40912350c180f01e60384020201a4019252a71049282bc388180f01d2019201730526918301e024a54ae4091204406a602e71518301e0a418c99390245470d0603c074c18d1a3902454a95c8122a032804db8710301e3868301f162ac0ad202958b15a0549458c0c079a860c0783101153464180f1c34180f4a94e05a980c61a320c07a54ae029cd2c30603c18829c38560569c58ab02b4c0458045809d0062870d0603c0b4c14e1c2d02a522c5681528022c0a409b58b1c8122c01da04da54ae409160294016e0112 (by decide +kernel)

private def split262 := drop split259
private def state263 := pick split262
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch264 : Closed state263 :=
  part state263 0x604040464cd40992046a54cc09d2642c180f02e3030202023266504f1823030202023266604e9023642c180f01e3036401e301a401734a94e05a902ac386604e90e460c078092952b3027481101a90169014a458c0c07b2860c0783106202e8051403a60c68d19813a654acc09d3019401940174028a01d3026b1c34180f01d2 (by decide +kernel)

private def split265 := drop split262
private def state266 := pick split265
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch267 : Closed state266 :=
  part state266 0x6c805ca054804e604d20c8a955815a406a4060a0404024a64cd409940474a88301e54aac0ad2019402e501e301252a5530582822a544180f32656056900ba52460c07829035201944a98180fa48c180f05206a4a550301e9530301f4918301e0a40b4c0d4806512a60603e5230603c1481a929540c07a54c0c07ca460c0782902d3016b1c34180f02d2 (by decide +kernel)

private def split268 := drop split265
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch252 : Closed state251 :=
  divide state251 33 (by decide +kernel)
    (step split253 branch255
    (step split256 branch258
    (step split259 branch261
    (step split262 branch264
    (step split265 branch267
    (endFork split268 (by decide +kernel)))))))

private def split269 := drop split250
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch249 : Closed state248 :=
  divide state248 969 (by decide +kernel)
    (step split250 branch252
    (endFork split269 (by decide +kernel)))

private def split270 := drop split247
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch246 : Closed start17 :=
  divide start17 188 (by decide +kernel)
    (step split247 branch249
    (endFork split270 (by decide +kernel)))

private def start18 := initial [1,3,15,114]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch271 : Closed start18 :=
  part start18 0x34954a4180f01698a8c180f050346d4099202ca034901894c94180f928c180f0500a068da813240596346d809731a38180f02c90600c0045805b068d68152403940c018007b00c60301a35a054900e58d1ae029cc68e0603c07271610603c0a4868e0603c0724062803d8062405ac0a50c9a0603c05a4ca30603c14008503002921a38180f01cb0600c003d8063068d7014ea0c00a4868e0603c072f1610603c0b240a263450603d4c30603c180d1ae029d40434140280275010e026c1a36a04c90d1c0c07816582805004ea021c0692c988301e03129928301f2518301e0a00d2c063868dd011ea0518346d809760109c584180f02731a38180f01c9018a02742a58180f0189016b011601692a8c180f05001d60c009cc68e0603c0728180300116016c1a35a054a83002731a38180f01cac584180f02c99524180f02694b0c180f060346b40a9500ed0500a00a5403b80a30140d1b6025cc68e0603c0b2814028029500ee034964c4180f54a4180f01698a8c180f050069402dc346e40915026c1a36a04cb00748d260c0782003d200bc (by decide +kernel)

private def start19 := initial [1,3,15,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch272 : Closed start19 :=
  part start19 0x14458301ec458301f8858301f1858301e9858301e02125458301f8498301ec458301ea498301e9498301f8498301f4518301f2518301f1518301f8898301f4918301f2918301f1918301eca18301eaa18301e9a18301e6a18301e5a18301e3a18301e00920c01402003e300bc (by decide +kernel)

private def start20 := initial [1,3,29,29]
private def split274 := fork start20 297
private def state275 := pick split274
private def split277 := fork state275 40
private def state278 := pick split277
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch279 : Closed state278 :=
  part state278 0x31610603e8a30603e4a30603e2a30603e3230603d3430603cb430603c7430603f1070603c08830 (by decide +kernel)

private def split280 := drop split277
private def state281 := pick split280
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch282 : Closed state281 :=
  part state281 0x29510603e9510603c08a54b5026592a5a813298b08301f4a88301e952f008b6a42c180f03202d72a48301f2a48301e0452a59813ac952cc09d3c584180f9524180f4a974047b4a260c07821c584180fa544180f9524180f01d3026ba544180f02d34a96a04ca0134a5860c07830016ca3472048b4993902458d430603c1862c20c07c58c0c07a54c0c07e2c20c07e2c20c078146a54ba023d92a5d011eb8b08301f8b08301e059a952f008b64a978045a9a0e0c0781101160169 (by decide +kernel)

private def split283 := drop split280
private def state284 := pick split283
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch285 : Closed state284 :=
  part state284 0x14a88301e64cac0ad252a6c04ba62c20c07d2a20c07a953c022da9070603c08d2a20c0780bb29536025d068e0603e9070603c08816900c5468a0c078198d14180f52a6604eb295330274a3450603d4a9c812251898301e0871610603e9510603e4c95815a51a28301ea618301e0c31610603e9510603c0a2805d00a263450603c6c30603c18016900c651a3a023da2c5d011ec5a18301e0c31610603e4ca0603d4aa0603f1610603d4a9c8122b8b08301f8b08301e059aa54f008b652a78045a96160c0781900f60189 (by decide +kernel)

private def split286 := drop split283
private def state287 := pick split286
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch288 : Closed state287 :=
  part state287 0x25490603cc99681524c58d809739524180f62c740479ca0e0c078119524180f017662c6c04b9952c0c07ca0e0c07811029201ca8d14180f2a55c0539b16350264a3450603d8b1c812251858301e0671610603e8d19413cd2a48301f1a28301ec618301e0c0a957014e6052403971a28301e032cc58d409923268180f8c2c180f0338b08301e0865490603e3450603cac30603c181932d02a48072c09ce4c9e0116d162f008b61d0c180f0618b08301f4690301ec590301f8b08301ec58e40915c584180f62c74047a8e260c0782100b601c9 (by decide +kernel)

private def split289 := drop split286
private def state290 := pick split289
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch291 : Closed state290 :=
  part state290 0xc584180f (by decide +kernel)

private def split292 := drop split289
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch276 : Closed state275 :=
  divide state275 40 (by decide +kernel)
    (step split277 branch279
    (step split280 branch282
    (step split283 branch285
    (step split286 branch288
    (step split289 branch291
    (endFork split292 (by decide +kernel)))))))

private def split293 := drop split274
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch273 : Closed start20 :=
  divide start20 297 (by decide +kernel)
    (step split274 branch276
    (endFork split293 (by decide +kernel)))

private def start21 := initial [1,3,29,30]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch294 : Closed start21 :=
  part start21 0xc584180f01350129 (by decide +kernel)

private def start22 := initial [1,3,29,45]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch295 : Closed start22 :=
  part start22 0x31610603e9510603c09d002d19070603c08813a0d1c0c07b20e0c0781101d2028a9328180f0196011200b64c2c180f0334a88301f2650301e032c64d0301e016c9858301e06405d00cd2a20c07993330274805d29510603c0c8d1b6025d007480a324ca0603c0648045802d8b0b0603c0c8191a374047a80e9019a544180f32674047a80ba0146e2c20c07c9940c07a9540c07e2c20c07c99390245b1610603e9510603e4c9e0116c5858301e06403d40a259310603c0a562c56815294a88301ec988301f162f008b4642c180f03204d71630301e02e801ea016ca838301e0469510603e2c60603c05d0a960603c02d95070603c0880ca0119326a04ca0d1b502650074e9510603c0a2808952b30274c065009b22c60603c05d003d402d8d070603c0881193272048a8d1b902454074c08d2a20c07952b902454065009b71610603e2c60603d2a60603f1610603c03da2c5d011eb8b08301f4a88301f162f008b6341c180f022022a04d200bc9618301e5618301e0524aa18301e6a18301f1858301e0654c30603ccc30603c09cd3430603cb430603c7430603e9070603c0883001a90129 (by decide +kernel)

private def start23 := initial [1,3,29,46]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch296 : Closed start23 :=
  part start23 0xc584180fa348180f62c8180fc584180fa3472048ae2c20c07d1a3a023d71130603c10d1a40c07b1640c07808946260c0782101d23268180f8c4c180f043468b80a74a348180f018cc584180f005b01d2058051b4690301e0396051b468b80a74018ea3474047b00c4d1a40c07b1640c07807b4a260c0782101d32a58180f944c180f043468b40a94a348180f016cc584180f005a01d305804db4690301e039404db468b40a94016ea3472048b00b4d1460c0782801b40129 (by decide +kernel)

private def start24 := initial [1,3,29,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch297 : Closed start24 :=
  part start24 0x31610603d8c30603d4c30603d2c30603e3230603d3430603cb230603c7230603f1070603c0882802260129 (by decide +kernel)

private def start25 := initial [1,3,29,101]
private def split299 := fork start25 297
private def state300 := pick split299
private def split302 := fork state300 873
private def state303 := pick split302
private def split305 := fork state303 17
private def state306 := pick split305
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch307 : Closed state306 :=
  part state306 0x341c180f (by decide +kernel)

private def split308 := drop split305
private def state309 := pick split308
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch310 : Closed state309 :=
  part state309 0x501702e302a401e30902e00b454af008b4038206605c6054803c60cc016a2c5e0116804040704060405480529264d209a40663898301e03480704060405480529264d4099406654af008b4019452a78045a02b0382030202a4029493278045a833067162f008b52a578045a80c902b93278045a9a320c0780b98166e2c20c07805a81c1010100d200ca2953c022d81582b4a978045b152bc022d80a4819a953c022d8d190603c09cc073b1610603c01700a4809cc0738073807398b1a81324051868c8301ec58d8097302cd00b600b4 (by decide +kernel)

private def split311 := drop split308
private def state312 := pick split311
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch313 : Closed state312 :=
  part state312 0x346e808f503c206805c6054803480d0016a2c5d011ea04040784060405c605a7468ca09e30680784060405c605a7468e808f50685858301e03c60784060405c605a7468cc09d2069162e808f51a374047a80e93163a023d41662c20c0781e1010100f180e9b163a023d81602c4a974047b0d1ba023d80b481a3163a023d8d190603c09d0063b1610603c016c0b4809d00638063806394a99813a4059668c8301ea54d80974028d00f600f5 (by decide +kernel)

private def split314 := drop split311
private def state315 := pick split314
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch316 : Closed state315 :=
  part state315 0x152b6025cc0e08300b8171815200f185817005a8b16c04b9810101e1010100f180e9b1634826901601e1010100f180e9b1636025cc1626260c0780d201e1010100f180eb316350264816458b6025cca95b012e60324a54d809730560704040403480328a54d8097405600bc0324059602e80ae2c5b012e8346d8097401d201d2019202cb0174028c3464180f0173 (by decide +kernel)

private def split317 := drop split314
private def state318 := pick split317
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch319 : Closed state318 :=
  part state318 0x54ab80a7303824a95c0539818101e1018101718169d1a2c82a901a01e1018101718169d1a2e029cc1a46260c07815201e101810171816ad1a2d02a481a254ae029cca957014e60525264b80a730660704060405480529264b80a7406600ba0524039604e80cd2a57014e8346b80a7402d202d2029201cb0274018c3464180f0273 (by decide +kernel)

private def split320 := drop split317
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch304 : Closed state303 :=
  divide state303 17 (by decide +kernel)
    (step split305 branch307
    (step split308 branch310
    (step split311 branch313
    (step split314 branch316
    (step split317 branch319
    (endFork split320 (by decide +kernel)))))))

private def split321 := drop split302
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch301 : Closed state300 :=
  divide state300 873 (by decide +kernel)
    (step split302 branch304
    (endFork split321 (by decide +kernel)))

private def split322 := drop split299
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch298 : Closed start25 :=
  divide start25 297 (by decide +kernel)
    (step split299 branch301
    (endFork split322 (by decide +kernel)))

private def start26 := initial [1,3,29,102]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch323 : Closed start26 :=
  part start26 0x31610603cc995815aac590301e64d0301f8b08301e64ce808f5c44c180f04205a4c590301e54b0301f2898301e084c9968152a64cb40a9252a8180f3268180fc584180fc584180fa348180f62c8180f3268180f00f61c4c180f04264cf008b632678045ae2160c0781952a8180f00b6a42c180f03203283470301f4858301e064c995815a602d6c590301e01ed2898301e084074ca960603e5130603c109932d02a531610603e9510603e5490603c09ac065009a52c30603c1800b619340c0780b499460c0782803730129 (by decide +kernel)

private def start27 := initial [1,3,29,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch324 : Closed start27 :=
  part start27 0xc44c180f03a40129 (by decide +kernel)

private def start28 := initial [1,3,30,30]
private def split326 := fork start28 309
private def state327 := pick split326
private def split329 := fork state327 16
private def state330 := pick split329
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch331 : Closed state330 :=
  part state330 0xc21c180f (by decide +kernel)

private def split332 := drop split329
private def state333 := pick split332
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch334 : Closed state333 :=
  part state333 0xc388180f52a8180fa544180f0176c386c04ba52460c07829a544180f0196c386a04ca254c0c07d2460c07829c3856056ae1c40c078056c9940c07b2620c07813ae1c2e029d19430603c18e1c40c07d2a20c07b2620c0780848074a9260c07820028a9328180f04002d7870ac0ad500ae64c4180f0295c385a054a458c0c07b2860c07831c388180f026b8b18180f04003154a88301ec988301e021201d29498301e0830e15815aa015d870cc09d600a9 (by decide +kernel)

private def split335 := drop split332
private def state336 := pick split335
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch337 : Closed state336 :=
  part state336 0x18710301ec590301f2a48301e02ed870d80973948c180f0532a48301f870cc09d34a98180f948c180f053870b40a95c388180f00eda348180f54a4180f0275c385c0539aa860c07831c388180f9524180f54a4180f0109016cc385a054ad1160c0781800ee54a4180fc38560569c58c0c07aa860c07831c388180f9524180f54a4180fc388180f8b18180f017601098a2c180f03001dd870d4099600e9 (by decide +kernel)

private def split338 := drop split335
private def state339 := pick split338
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch340 : Closed state339 :=
  part state339 0xc388180f026bc386604e929540c07a54c0c07d2460c07829c3856056980b5e1c40c07b1640c0780ca61c35026492a60603e5230603c14e1c40c07b1640c07a9540c07a54c0c07d2460c07829c3856056980b661c2d02a501061c33027480a292a60603f0e20603c0648b230603c14820c386604e9254c0c0781468144e1c40c07820c386604e9e1c33027494aa0603d2a60603cd230603c149a320c07a5160c078180169 (by decide +kernel)

private def split341 := drop split338
private def state342 := pick split341
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch343 : Closed state342 :=
  part state342 0x30e20603f0e15815a52650301f1630301eca18301e0c70e19813a604d78710301f4690301f870b40a928b18180f550c180f0638710301f4690301f2650301f1630301eca18301e0c70e19813a604d9870d40994c388180fc3856056949940c07c58c0c079a860c07831c38560569458c0c07e1c40c07814916860c07831c38560569458c0c0780c700c49a320c07c5160c078180269 (by decide +kernel)

private def split344 := drop split341
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch328 : Closed state327 :=
  divide state327 16 (by decide +kernel)
    (step split329 branch331
    (step split332 branch334
    (step split335 branch337
    (step split338 branch340
    (step split341 branch343
    (endFork split344 (by decide +kernel)))))))

private def split345 := drop split326
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch325 : Closed start28 :=
  divide start28 309 (by decide +kernel)
    (step split326 branch328
    (endFork split345 (by decide +kernel)))

private def start29 := initial [1,3,30,46]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch346 : Closed start29 :=
  part start29 0x30e20603e8d20603c0c51a40c07818016c0314690301e06005b0072b0e16815280630e20603c0c0076818c388180f03001da03940630e20603c0c0076d1a40c07818c388180f03001da02d9870b40a95c385a0549010029202003974690301f1a28301e02d258a8301e0152c438301e04006330e17014e80400a480800e5e1c40c07c68a0c07a64a0c0780748054b10e0c07810010d0218710301e04004368d20603c0861c40c07810010d018cc385c053ae1c2e029cd9430603d5430603cd430603c09a52c30603cac30603c6c30603e8870603c0803101b40135 (by decide +kernel)

private def start30 := initial [1,3,30,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch347 : Closed start30 :=
  part start30 0x32860c07aa860c079a860c078134a5860c0795860c078d860c07e10e0c0781002260135 (by decide +kernel)

private def start31 := initial [1,3,30,102]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch348 : Closed start31 :=
  part start31 0xd01a034028ac386604e981358330660cc0b280a2b0e19813a604d9870d409943268180f02690580b01600c561c2b02b4c05ac1582b05603940315870ac0ad3016cc385a054a19340c0780b4e1c40c078340680d0072816016999340c0780b661c2d02a570e20603c03b41602c05805958710301e039402d9870b40a9500ee0698710301e052a01dc01dd870cc09d33268180f026cc386a04cb0074e1c40c078330660cc062815814a19340c0780b5e1c2b02b570e20603c02b41582b05605158710301e031402d7870ac0ad500ae0678710301e05aa015c015c01dd870d409943268180f026bc386604eb0054990e0c0781003730135 (by decide +kernel)

private def start32 := initial [1,3,30,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch349 : Closed start32 :=
  part start32 0xc24c180f03a40135 (by decide +kernel)

private def start33 := initial [1,3,60,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch350 : Closed start33 :=
  part start33 0x650c180f550c180f350c180f02694b0c180f2b0c180f1b0c180f921c180f521c180f321c180f1b0c180fa22c180f622c180f321c180f2a2c180fc24c180f622c180f524c180f4a4c180fc44c180fa48c180f948c180f8c8c180f642c180f544c180f4c4c180f348c180f2c8c180f1c8c180f00490500800c0100226 (by decide +kernel)

private def start34 := initial [1,3,60,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch351 : Closed start34 :=
  part start34 0x11518301e9618301e5518301e3518301f2438301ea438301e6438301e3518301f4458301ec458301e6438301e5458301f8898301f4858301f2898301f1898301ec858301ea898301e9898301e6838301e5858301e3898301e00920800c01003250226 (by decide +kernel)

private def start35 := initial [1,6]
private def split353 := fork start35 8
private def state354 := pick split353
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch355 : Closed state354 :=
  part state354 0x25070c03d5070c03cd070c03e90e0c03d90e0c03cd070c03f1160c03d90e0c03d5160c03f1160c03e9260c03e5260c03e4c97014e63630601e06011a9536025d24c97014e8a54d8097305664ce808f59325c053a83332674047b005a805b1933c022d14a9b012ec64ce808f302738698300f0628cb0601e0a498e0c03c10e40e1807d40e1807b40e1807804d019 (by decide +kernel)

private def split356 := drop split353
private def state357 := pick split356
private def split359 := fork state357 154
private def state360 := pick split359
private def split362 := fork state360 486
private def state363 := pick split362
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch364 : Closed state363 :=
  part state363 0x10e28601e2c59c0b5264d0300f8714300f870ea04c9434c1807a34a18078290353019600e90364a550300f9530300f4b18300f8714300f06402d62c5ac0ad3162d6056932681807c38a18078150a51c180781a0522c5d209a43470300f025b8714300f870f2048b438790244a1960c03c9950c03c108b1a1807810 (by decide +kernel)

private def split365 := drop split362
private def state366 := pick split365
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch367 : Closed state366 :=
  part state366 0x8d28601e01d2024c02b82c68601e04058b64154802d2034c01ba8d28601e2c5b20aa52654300f1634300f0202c5b20aa16918300f64d0300f02d25458300f00da04205a4a8b0601e4ca8601e08406519340c03c09b00d48d260c03c056814b268180781a034032804da06a46930601e8d28601e0a59340c03c0d01a0194026d011502690658b20601e03254930601e8d28601e0a458b5815a62c68601e2c5ac0ad264d0300f052c9a0601e032804db264e40915c590300f64d0300f0194019601923498300f4694300f053264e40912c858300f042c9a0601e01b6c9a0601e04d803280a59340c03c065009b64c9c8122a04d38b20601ec9a0601e04d8032803244d30601e8d28601e0a49950c03c58d0c03c084992682d929540c03c044b1160c03c9950c03c108b16702d4c58d0c03c58b3816a4c9a0601e0859340c03c045409b24c9a813294aa0601ec9a0601e0542a960601e68e0601e5470601e2c68601e0695160c03c9950c03c10c99350264aa260c03c14b268180782164d0300f026c9326a04ca00adb2681807c99350265009b64c9c8122a04d28d28601f4aa0601ec9a0601e04db264e409154694300f932720489232c1807932a18078211634300f021264aa0ae5009e (by decide +kernel)

private def split368 := drop split365
private def state369 := pick split368
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch370 : Closed state369 :=
  part state369 0x4a981807932728279858ba413428d1ca09e6162f10490b41c18078b1a180781a (by decide +kernel)

private def split371 := drop split368
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch361 : Closed state360 :=
  divide state360 486 (by decide +kernel)
    (step split362 branch364
    (step split365 branch367
    (step split368 branch370
    (endFork split371 (by decide +kernel)))))

private def split372 := drop split359
private def state373 := pick split372
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch374 : Closed state373 :=
  part state373 0x21c50c03c03a4056e1c35415cb4aa0601e03a468e0601f0cb0601e084097058d0c03c080b1748269009a4056c9935415ca06a54aa0601f2a60601e4e30601e0c4037a1c50c03c58ba4134c4ca8601e2c68601e04058ba413435130601f4aa0601e03a528b0601e01b4084074a5160c03c9950c03c10814a52a8180780b601a91a8c1807812d031a550300f0340680a5005b80d48d460c03e1c50c03c18d2a8180781a034052802dc022c02d28d28601e952aa0ae50558b20601f4aa0601e0869540c03c0d00b601a9530300f01a600db62c4d05b2234a1807a54aa82b940a5014e2c8180781a00ed0352a60601e024c02b664caa0ae50434aa0601e06805b11a50c03cc995415ca052a4ca8601e54a9a0b6402921718300f0520421c35415cb0e19a0b648714300f0528d28601f0e1aa0ae52654300f1634300f0202c5d209a4025c0420421c33416c90e1aa0ae58714300f4694300f0424ca8601f0e19a0b641634300f0202c5e20925a550300f01d23470300f5858300f0430e19a0b648714300f02e54694300f162f10492932a18078b1a1807810162e904d2012e812d031009d (by decide +kernel)

private def split375 := drop split372
private def state376 := pick split375
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch377 : Closed state376 :=
  part state376 0x10e28601e02d201b70e19a0b64c590300f01d254b0300f8698300f05204ba2c68601e04058bc4124a04d201b68d19a0b64c590300f02d29530300f4718300f06202bd0e28601e2c5e209264694300f1634300f0202c5e20921c858300fc590300f01d29498300f015a05203a52930601e8d28601e0a40a571640c03c03b40b495460c03c096818e2c8180781a034052a01dc05a4aa30601f0e28601e0c71640c03c0d01a029500ee019600e92654300f2a54d05b2022009c (by decide +kernel)

private def split378 := drop split375
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch358 : Closed state357 :=
  divide state357 154 (by decide +kernel)
    (step split359 branch361
    (step split372 branch374
    (step split375 branch377
    (endFork split378 (by decide +kernel)))))

private def split379 := drop split356
private def state380 := pick split379
private def split382 := fork state380 218
private def state383 := pick split382
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch384 : Closed state383 :=
  part state383 0x170a58c1807813483205206c72a60601e01bc05c29630601f0e28601e0c81481b1ca981807806f00d303203639530300f00de0363a550300f9530300f4b18300f8714300f064c58d209a606406c72a60601e01bc06c74aa0601f2a60601e3630601f0e28601e0c98b1a4134cc58ac0ad3016c264da054a132a18079326d02a4952c0c03c056e1c50c03d1a3a4134c8d1e409154694300f468f204891326a82b8c9935415c30e28601e06a4c9a0601ea960601f0d30601e8d28601e0a61c50c03e1c3c8122d0e1e40912264e504f19327282784d1c0c03d6160c03c9950c03c11131c1807819 (by decide +kernel)

private def split385 := drop split382
private def state386 := pick split385
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch387 : Closed state386 :=
  part state386 0x21c50c03c9950c03c02a405721c364154b2a60601e032468e0601f0c70601e064096c08132728278c9939413c33130601e03284ca8601e4c9d40992a438300f03202d72a60601e06a46a30601e04b40c41102202d39530300f016e03523518300f8714300f062088110169ca98180780b7008b00b4a34a1807a54ac82a941562c81807a952682d8c0b4c68d3416c605a52a60601e6a30601f0e19a0b630632a60601e0c418813613275026509950c03c993a813258b20601e05a52a60601e6a30601f0e28601e0c58b1c8122a0c40b4e54c0c03c05bb1640c03c0b4e54c0c03d2c60c03e1c50c03c18b1639024598b1c812259070601e0671640c03c0b4a54c0c03d1c60c03e1c50c03c18a34a1807932a1807e2c8180780ae62c818078056a34a1807816a831c590300f02d500aec590300f02d59530300f6518300f8714300f06264ccc09d600a902064cb20aa5036300dd (by decide +kernel)

private def split388 := drop split385
private def state389 := pick split388
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch390 : Closed state389 :=
  part state389 0x3470300fc838300f1a34d05b181a8714300f016901e3025d2654300f0204c9e20925026902e3015e8714300f264f10493234a1807932a1807810264f10490e41c1807e2c8180780c9524c180780ad0290192a498300f4694300f05205ab8b20601e015a0524ca30601e04b40c71640c03c1102202d500ae02926518300f8714300f0638b20601e08811016a805700eb005481a036300db (by decide +kernel)

private def split391 := drop split388
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch381 : Closed state380 :=
  divide state380 218 (by decide +kernel)
    (step split382 branch384
    (step split385 branch387
    (step split388 branch390
    (endFork split391 (by decide +kernel)))))

private def split392 := drop split379
private def state393 := pick split392
private def split395 := fork state393 346
private def state396 := pick split395
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch397 : Closed state396 :=
  part state396 0x11a50c03c0b48074a5160c03c1082102e39530300f015e03612b18300f8714300f0640840b8e54c0c03c05780498190171ca98180780af62c818078171ca981807958c1807c38a180783262c71049303202e39530300f015ec590300f02e39530300f1b18300f8714300f064c58e2092662c4e05a98076a34a1807a346d02a551a36815248d28601e04d801dc346d409928714300f01961a36a04c9009362c8180780f1a34728278552c0c03c6a60c03c150056a34a1807a346b02b551a35815a406c2c9a0601ea960601e7130601e8d28601e0a95160c03c109a381807a31c1807819 (by decide +kernel)

private def split398 := drop split395
private def state399 := pick split398
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch400 : Closed state399 :=
  part state399 0x19340c03e6160c03ca956415480891a33416c2c9a0601ea960601f5130601e8d28601e0a94a964154805c602b90e28601e8d28601e0152034804b60411a39413c68d1ca09e19858300f01154694300f468f20489621c180781900eb9530300f02d25518300f025a0620a81501a9ca981807807701692a8c1807c38a18078310540a80d4e54c0c03c03b8065803a4114a981807d2a8180781b0b2681807aa581807d44c1807a34a180782a5458300f04206a54aa0601f2a60601e6a30601f0e28601e0c51a3c8122a8d28601e8d1e40912a838300f032c58aa0ae3015c02a4 (by decide +kernel)

private def split401 := drop split398
private def state402 := pick split401
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch403 : Closed state402 :=
  part state402 0x152c0c03ea0e0c03c68d5415c606a1c50c03d1a50c03c03a4078c09700823474826911a3a413435070601e022a8d28601e8d1e40912c458300f04201594aa0601e0524ca30601e04b40c41502a0354a550300f00ae02926518300f8714300f0620a81501aa52a81807805700eb005481a02e3015b (by decide +kernel)

private def split404 := drop split401
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch394 : Closed state393 :=
  divide state393 346 (by decide +kernel)
    (step split395 branch397
    (step split398 branch400
    (step split401 branch403
    (endFork split404 (by decide +kernel)))))

private def split405 := drop split392
private def state406 := pick split405
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch407 : Closed state406 :=
  part state406 0x12a60601ed070601e346ca09e30350e1b20aa16838300f8714300f0116870f20489622c180782100ac0192a498300f0520c81901aa005680c9524c18078290640c80d5002b40b559340c03c02a40d00f1812dd2a81807ac2c1807952b48269011152b4826924c9a41348346ca09e3035264d0300f54b0300fa498300f05204b90e1aa0ae15858300f8714300f0116870f20489621c180781900eb01d29498300f0520c81901a9807680e94a4c18078290640c80d4c03b40a5552c0c03c03a41101906401d606a6022434b0601e08419007581aa005601a932681807aa581807c34c1807829a346504f1812e00d262c818078170ca9818079c8c1807c38a18078328714300fa34710492c38a1807c38750265a1c3a8132468e0601f8870601e0661c50c03c075a1c39813a494b0601e0840d869540c03e54c0c03d2c60c03e1c50c03c1900b661c2d02a521c50c03c02ba1c50c03e1c39813ad0e1cc09d22a98300f0538b20601e05c32a60601e5630601f0e28601e0c803b70e16815250e28601e05a6015a05a403ad0e1cc09d25458300f04205a4c9a0601ea8b0601e0870e19413c6a960601e04bb0e28601f0e1d40996870ea04c91a381807c31c18078190125025a (by decide +kernel)

private def split408 := drop split405
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch352 : Closed start35 :=
  divide start35 8 (by decide +kernel)
    (step split353 branch355
    (step split356 branch358
    (step split379 branch381
    (step split392 branch394
    (step split405 branch407
    (endFork split408 (by decide +kernel)))))))

private def start36 := initial [1,6,15]
private def split410 := fork start36 188
private def state411 := pick split410
private def split413 := fork state411 32
private def state414 := pick split413
private def split416 := fork state414 218
private def state417 := pick split416
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch418 : Closed state417 :=
  part state417 0x52a818078b174826989939413c28d1d209a6264f10490ac2c1807932a1807822015b264d50571831015b264d505729326a82b856460c03c074c09ad52c0c03c09b409b4045409a41962c818079932b02b4cc995815aa64cac0ad202942654300f264da05492c8c1807831c590300f162d605698b1a18078b16b02b480a509950c03c9936815242e30601e0c68d13416c64ca8601e06a84c99c0b52a346604e9d1a330275a8d19813a4a960601f3130601e0a49950c03c0d509933816a48d28601e8d1ac0ad5468d605694a981807a38c1807831a34590552806f00ad9326a82b8c1480ad9326a82b949935415c30cb0601e4ca8601e0889950c03c0d500d499340c03d52c0c03e1a60c03c0b8c0570056814932a18078b1a180781a932681807aa5818078b4c180780ad80ae00ad029264e504f1932a18079326702d509933816a50e28601e03ad0e1cc09d254b0300f3898300f05206c68e30601f0e28601e0c80b8c0d8c03783c0b87017028c0d02e0318021a00e602bc4c9e20925025c01a6 (by decide +kernel)

private def split419 := drop split416
private def state420 := pick split419
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch421 : Closed state420 :=
  part state420 0xa940494096c9939413c60a4188b16c82a940a940494096c9939413cc4c9ca09e19898300f02d3016b9530300f016e016e011601694694300f4a959055282ac590300f016b4694300f4a9590552816981528152816a8b1a18078d1a682d8c0b4a54c0c03c9c60c03c0d8c0a949939413c604b6054a06c64c9e2092503630125264e504f1812e812d03100dd (by decide +kernel)

private def split422 := drop split419
private def state423 := pick split422
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch424 : Closed state423 :=
  part state423 0x8d19a0b63264d50570c386682d8c9939413c268e0601f90b0601e4ca8601e08b1640c03c09ac074c11013580eb00e9031264ea04ca132a180793275026489a60c03c0b8c056c04980b8c0578056814e2c81807813580e98b1a180780e9031264ea04ca132a180793275026485a60c03c1880ad8093009300af00ad029036300db (by decide +kernel)

private def split425 := drop split422
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch415 : Closed state414 :=
  divide state414 218 (by decide +kernel)
    (step split416 branch418
    (step split419 branch421
    (step split422 branch424
    (endFork split425 (by decide +kernel)))))

private def split426 := drop split413
private def state427 := pick split426
private def split429 := fork state427 233
private def state430 := pick split429
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch431 : Closed state430 :=
  part state430 0x52a818078d1b502658a959813a4952d409962a57204892a2c1807821016b2a5560569832016b2a556056a952ab02b495460c03c078c096d52c0c03c097409740494096818e2c818079932a82b8cc995415ca64caa0ae102a42a5590550aa8c1807832c590300f1a35505718b1a18078d1aa82b840a90a956415423630601e0ca8d13816a606c854a9a0b61a346504f1d1a328279a8d19413c2a960601f2930601e0a80d90a953416c28d28601e952aa0ae54a9550570ca981807a58c1807832a345a054a807700b5952ab02b4c1500b5952ab02b54a955815a514b0601e0840d900d859340c03d52c0c03e2a60c03c0b4c05b005a4150b1a180781b0b2681807aa5818078d4c180780b580b600b482a2a56604e9952a682d90a953416c30e28601e03cd162ca09e154b0300f3498300f05406a69630601f0e28601e0c40b4c0d4c03b8480b88817028c1002e0318021a00e602dc54ae40915026c0196 (by decide +kernel)

private def split432 := drop split429
private def state433 := pick split432
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch434 : Closed state433 :=
  part state433 0xa54045409aca959813a60a8190d1ad02a540a54045409aca959813ac54acc09d29498300f02e3015b9530300f015e015e0126015a4694300f468da054a829c590300f015b4694300f468da054a8171814a814a81728b1a18078b16702d4c0b8654c0c03cac60c03c0d4c0a54a959813a604d6052a06a654ae40915035301152a56604e98136813483200ed (by decide +kernel)

private def split435 := drop split432
private def state436 := pick split435
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch437 : Closed state436 :=
  part state436 0x254a702d4ca955815a51629c0b532a56604e91a381807e22c180782102d3016b2a556056900e98135952b30274809b4a95c8122a022c05a602dc54ae40912c458300f0438b20601e03c254ad209a1a498300f0540c805aca955815ab8b20601e05c254ab20aa16518300f0640a809aca959813ac04da54ae4091501160116016e2a57204890d2c1807821035300eb (by decide +kernel)

private def split438 := drop split435
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch428 : Closed state427 :=
  divide state427 233 (by decide +kernel)
    (step split429 branch431
    (step split432 branch434
    (step split435 branch437
    (endFork split438 (by decide +kernel)))))

private def split439 := drop split426
private def state440 := pick split439
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch441 : Closed state440 :=
  part state440 0x8d19a0b61326550570c386682d84c999413c268e0601f90b0601e08818822026b3266604e98b1a180799333027480b480a495460c03e1c50c03c189933502650c99a813254aa0601e03a48d1e409124658300f04202b60881880ae1932c82a900b480a48e460c03c18816900e91a381807c32c18078210126015a05206c29529c0b52326560569458a702d48c999813a468e0601f88b0601e0869540c03c078c58d0c03cc999413c2a54e2092552a71049329538824841152a8180780f0a54b882484110323265a054a00b59932b02b540b8c58d0c03cc995415c2c9a0601f264e20925055264e2092104405c2c9a0601f162e209210440a8c99a8132804d664ccc09d602e101e13470300f044346e4091502e101e13470300f04405c203c268e0601e08868dc8122c346e409121a58300f04206a54930601f1530601e3530601e64ccc09d23498300fc858300fc458300f034b32674047ac992e029d40b2d4a9b012ec64c960b8452a530582cc2c1807ca2c1807c9931828196460c03d5460c03ce460c03cd460c03cc99e01168009664ce808f63267404798087021010d (by decide +kernel)

private def split442 := drop split439
private def state443 := pick split442
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch444 : Closed state443 :=
  part state443 0xb16c82a858b15415c2c9a0601f0e1b20aa162c710490cc2c1807822025b01e304204b603cc03c28cb0601e08a9540c03d4a99813a4040c08c04551a50c03d8b1c812248cb0601e0869540c03c58b9813a62c68601e2c5cc09d201154694300f62c7204890b2c180782162c550571b162702d511a50c03c0b558b15815a47230601e0c51a50c03c0b558b15815a50e28601f0e1cc09d6870e604e91a381807c32c180782162c71049300ae01508d1ad02a498b15815a4c9a0601f162b40a9262c7204894a2c1807821026b4a96604e9822026b4a96604eb254b3027492960c03c10d2a81807a9532827840818118092a34a1807b1638824852960c03c1152a818078d1b28278c58d0c03c68d9413c2024a8d28601ec58e209211a58300f044c58ac0ad34694300f02e562c550570e1c328278f0e19413cd870ca09e13470300f4a58300f0448d28601e05cac58aa0ae18714300f8b16504f3458b282784d1c0c03e2960c03c11316390245805b00a4a90e0c03d90e0c03e28e0c03d28e0c03d8b1c8122530b0601f28b0601f264b80a7362c740479e22c1807b28c1807aa8c180780ba31636025cd1c60c03c14813980e702101cb (by decide +kernel)

private def split445 := drop split442
private def state446 := pick split445
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch447 : Closed state446 :=
  part state446 0x52a818078b174826868d19413c28d1d209a1a34710490ac2c1807822015b02e304202b605ca05c30cb0601e0880c164c95815a408d9340c03e1c50c03c045a8d1c812250cb0601e08458b5815a62c68601e2c5ac0ad264d0300f8714300f0116a347204890b2c1807821a346504f1d1a2702d521c50c03c075a8d19813a47130601e0a51a50c03d1a35815aa8d1ac0ad28714300f01d6a346604e91a381807a32c1807821a34710492812e00d0d2a818078d1b50264a8d19813a4952d40992a347204892a2c1807821016b8b1560569822016b8b156056ac58ab02b4a2960c03c108182c992a82b8411b2681807c38a1807809351a38824862960c03c110d1aa82b8c58d0c03c68d5415c2c9a0601f0e28601e024d468e209211a58300f045468cc09d3a344d05b22a581807d44c180782a8714300f01e6a346504f09a381807c52c18078224694300f4a9550572a54aa82b861c50c03c079a8d19413c268e0601e94b0601e08a8d1c8122a04d803254870601ec870601f1470601f468e409126838300f6438300fc458300fa498300f9498300f02738698300f062051b468e808f30435070601f4870601f5070601f4870601f468b80a74018e018c52a78045aa51c1807a31c180782802cb (by decide +kernel)

private def split448 := drop split445
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch412 : Closed state411 :=
  divide state411 32 (by decide +kernel)
    (step split413 branch415
    (step split426 branch428
    (step split439 branch441
    (step split442 branch444
    (step split445 branch447
    (endFork split448 (by decide +kernel)))))))

private def split449 := drop split410
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch409 : Closed start36 :=
  divide start36 188 (by decide +kernel)
    (step split410 branch412
    (endFork split449 (by decide +kernel)))

private def start37 := initial [1,6,27]
private def split451 := fork start37 282
private def state452 := pick split451
private def split454 := fork state452 16
private def state455 := pick split454
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch456 : Closed state455 :=
  part state455 0xc81c300f (by decide +kernel)

private def split457 := drop split454
private def state458 := pick split457
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch459 : Closed state458 :=
  part state458 0x62c81807816a822026c1a36a04ca016a81360d1b5026580b54065868d68152a01dc346d40992a498300fa550300f02a4a550300f015c015e015e0126015a4694300f468d6056a829c590300f00ad01d604402d8346b40a9401d6016c1a35a054a80eb014a8d1b50265803b468d681524ca30601ec9a0601e0348c9a0601e04b804ba04ba024a04b50e28601f0e1cc09d60638b20601f4aa0601ec9a0601f8b20601f8b20601e05ab0e28601f0e1cc09d6012501d601d652a710493234a1807a346b02b5404846960c03f1640c03c0a54065803a71640c03c0a5403b803a4a959813ad8b20601e01da032c01d38b20601e01da01dc01d254acc09d62a556056a82200ae00a9 (by decide +kernel)

private def split460 := drop split457
private def state461 := pick split460
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch462 : Closed state461 :=
  part state461 0x31640c03c0a540d0135952b30274ca959813a52930601e068056e54c0c03c05780578049805691a50c03d1a368152a0a71640c03c03b406580d00b5952ab02b4ca955815a4aa30601e068096d52c0c03c097409740494096a1c50c03e1c3a8132c0c71640c03e54c0c03d52c0c03f1640c03f1640c03c0a561c50c03e1c3a8132c024a032c032cc58e209264694300f468da054a8090951c180781a00ee00e9 (by decide +kernel)

private def split463 := drop split460
private def state464 := pick split463
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch465 : Closed state464 :=
  part state464 0x18b20601f162ac0ad34a96604e92a581807d24c1807a34a1807829a550300f025b01e305204b603cc03c20a52a5c4124a8d28601e952e209214a58300f04405a602d78b20601ec9a0601f162b40a944a96a04c94a4c1807a34a1807829c590300f64d0300f54b0300fa498300f4694300f052a54b40a9402d3016c9530300f025c01a405204b8034c03420a52a5c4124a8d28601e952e209214a38300f0352a60601f4aa0601e0a56160c03c110092a34a1807a54b88248690e0c03c0d3162b02b4c05b00a511a50c03c188169ca98180780b762c818078169ca981807938c1807c38a180783162c72048b234a1807a54ac82a952a56415438b20601f0e28601e034d162d209a14a96604e9a54b30274952c0c03cd260c03d1a50c03c149a381807a51c180781a0169 (by decide +kernel)

private def split466 := drop split463
private def state467 := pick split466
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch468 : Closed state467 :=
  part state467 0x18b20601f162ac0ad29530300f6518300f8714300f06202b605c60c4056c0b940b859340c03e1c50c03c18c38a1807c58b88249a2c5c4124314b0601e088074c09af1640c03e9540c03e2c5681524aa30601f0e28601e0c71640c03e9540c03e54c0c03d9460c03e1c50c03c18c993502650074c09b005700a901880ae01528150aa581807c38a18078318714300f8b1710493458b88248628e0c03c0d03164d0300f9858300f044a960601f0e28601e024d162e209216438300f035468cc09d3026c0194c590300f02d29530300f3518300f8714300f0630e28601e0a4074d52c0c03c09b68d1c8122b0e28601f162d209a68b16904d09a381807c51c180781a0269 (by decide +kernel)

private def split469 := drop split466
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch453 : Closed state452 :=
  divide state452 16 (by decide +kernel)
    (step split454 branch456
    (step split457 branch459
    (step split460 branch462
    (step split463 branch465
    (step split466 branch468
    (endFork split469 (by decide +kernel)))))))

private def split470 := drop split451
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch450 : Closed start37 :=
  divide start37 282 (by decide +kernel)
    (step split451 branch453
    (endFork split470 (by decide +kernel)))

private def start38 := initial [1,6,30]
private def split472 := fork start38 309
private def state473 := pick split472
private def split475 := fork state473 8
private def state476 := pick split475
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch477 : Closed state476 :=
  part state476 0xc41c300f641c300f541c300fc41c300fa498300f9498300f02cbc386c04ba61c36025cf0e17014e93130601f2930601e0ac0a330e1b012ec03975130601f4930601e059600f7870d80976018cc385c053ae1c2e029ce1a60c03c18d40e1807cc0e18079c0e180780ad029 (by decide +kernel)

private def split478 := drop split475
private def state479 := pick split478
private def split481 := fork state479 154
private def state482 := pick split481
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch483 : Closed state482 :=
  part state482 0x10c385905520152932a18078b1a1807810c38590550b48c1807b268180780ca32681807813602964d0300f0194026d02690658b20601e05a62c68601f870ac0ad2c385a054a61c2d02a570e1681524d230601e0c59340c03c065009b409a71640c03d9340c03c06489a60c03d1a50c03c14932a18078b1a18078109324d05b201a98b1a18078b16702d499340c03f0e1a81329870d40996c386a04c9544c180782964d0300fc386a04ca01368134a34a180781a9d2a81807e1c2d02a54ac60c03c188b1a1807810c38550572804f438a18078b16702d499340c03e1c50c03f0e1a813250d30601e8d28601e0a4027858b3816a601d6c9a0601f2930601f870b40a950520c858b3816a601da01dca960601e01dc04b70e28601f870d4099600e91634300f021870ca09e6 (by decide +kernel)

private def split484 := drop split481
private def state485 := pick split484
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch486 : Closed state485 :=
  part state485 0x10c386904d200d3132a18078b1a1807810c386904d0d44c1807d2a81807814a52a8180780b6031a550300f0294016e01690540430e1a41348034c4ca8601e2c68601e0430e1a413435130601e8d28601e0ab0e15415cb8b20601e03a62c68601f870cc09d2c386a04ca61c350265b0e1a813255130601e0a71640c03e9540c03c0a489c60c03e1c50c03c18d2a81807814a00b700b4932a18078b1a180781052a4d05b262c81807d2a818078149238c1807c38a18078314694300fc590300f0295c386a04cb00748b1a1807810c590300fa550300f02922718300f8714300f0628d28601e4ca8601e2c68601e0411a33416c9870aa0ae5009d (by decide +kernel)

private def split487 := drop split484
private def state488 := pick split487
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch489 : Closed state488 :=
  part state488 0xa344d05b23162682d90a953416c80831640c03f0e15815a405242e30601f0e28601e0c71640c03c074f0e19813a4032803242d30601e8d28601e0a71640c03c0a571640c03c03b403b803b8065803a458d0c03c0862c81807e1c2b02b480a489c60c03e1c50c03c18e2c8180780e9e1c3302748065006489a60c03d1a50c03c14932a18078b1a18078100364009c (by decide +kernel)

private def split490 := drop split487
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch480 : Closed state479 :=
  divide state479 154 (by decide +kernel)
    (step split481 branch483
    (step split484 branch486
    (step split487 branch489
    (endFork split490 (by decide +kernel)))))

private def split491 := drop split478
private def state492 := pick split491
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch493 : Closed state492 :=
  part state492 0x9324d05b1a952682d8c68d3416c60631640c03c0b4b0e16815244e30601f0e28601e0c71640c03c074c074806530e1a813244d30601e8d28601e0a49950c03f1640c03c0b571640c03c02b402b802b8075802a40801b1806d810c386504f1e1c32827866260c03c0b4c05ae54c0c03c188169ca98180780b700b482a021870ca09e3c386504f0cc4c1807a34a180782ac38590552b162682d8d1a33416c7870b20aa5c590300fc386604e9e1c330275b0e19813a403284ca8601f870d409929898300f0538b20601e05a52a60601e8e30601f0e28601e0c51a50c03c9950c03f1640c03c0b570e19813ac01520430e164154a06c601ba0430e15415c7870aa0ae15918300f01d3026b54b0300f05203a6a960601e04da04d20cb1640c03f0e15815a7870ac0ad5c38560569014a132a1807e1c2d02a496460c03c18d1a2682d8c9950c03c0d509933816a5870cc09d3c386604eb61c330274952c0c03e6260c03c148135aa58180781368134a34a1807932a180781aa61c2b02b5654c0c03c6c60c03c18810c38590552806f438a18079326702d4a1c50c03f0e19813a4a960601f0d30601e8d28601e0a49950c03c03789950c03c9933816a80158a960601f4930601f870ac0ad50520c89950c03c9933816a8015a015cc9a0601e015c04b90e28601f870cc09d600a9021870d209a600da (by decide +kernel)

private def split494 := drop split491
private def state495 := pick split494
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch496 : Closed state495 :=
  part state495 0xd4a9540c03f0e16815248e30601f0e28601e0c51a50c03c03ac0d4c03b51a50c03f0e168152a0a818e1c350265803a40d5002b29540c03c02b802b8075802a40861c2a82b8c056c0d4b0e15815a52a60601e8e30601f0e28601e0c51a50c03c03ac0d4e54c0c03c03b803b8065803a40d5002b002b51a50c03f0e15815aa0a818e1c330275802a40801a9805601a952a81807ca981807a38c180780f180d2012d031c3855057180ae61c2c82a911a33416c27230601e0a81500e9813582a01d3026c05403a604d8032868e0601e04d20c809ac074c09b30e1a8132868e0601e04d28d28601ea549c0b5300eb00ed4694300fc385a054a82a026cc386a04cb0074a952702d5002b29540c03c02b809ac075802a40861c2a82b8f0e19813a604d604d9870d409943470300f02694694300f62c4e05a98075ca9818078077013661c350265803a58b13816a80158015a8d28601f870ac0ad505404d7870cc09d600a9021870b20aa4015e015a (by decide +kernel)

private def split497 := drop split494
private def state498 := pick split497
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch499 : Closed state498 :=
  part state498 0x1d606a606a805aa015806a4c9a0601f0e28601e01dd0e28601f870d40996c386a04c9434c1807829c386504f1812d807581a981aa01aa005601a9438a18078057438a1807e1c330275b0e19813a4a960601f0d30601e0a40d4c02b00d499340c03d52c0c03e1a60c03c14e1c328278c09730e1a413490e19a0b613898300f0640c80b4c05ac19016980b603202d3016c02943470300f016905401d72649c0b539324e05aa016a80564992702d499340c03e1c50c03c03ba1c50c03f0e1a8132d870d409923898300f053870ca09e300eba344e05a9d1a2702d5019005651a2702d4a1c50c03c02ba1c50c03f0e19813ad870cc09d254b0300f3898300f053870d209a4025d025a (by decide +kernel)

private def split500 := drop split497
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch474 : Closed state473 :=
  divide state473 8 (by decide +kernel)
    (step split475 branch477
    (step split478 branch480
    (step split491 branch493
    (step split494 branch496
    (step split497 branch499
    (endFork split500 (by decide +kernel)))))))

private def split501 := drop split472
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch471 : Closed start38 :=
  divide start38 309 (by decide +kernel)
    (step split472 branch474
    (endFork split501 (by decide +kernel)))

private def start39 := initial [1,6,57]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch502 : Closed start39 :=
  part start39 0x6918300f5918300f3918300f025a4718300f2718300f1718300f941c300f541c300f341c300fa438300f6438300f341c300fc458300f6438300f5458300fc386c04b9d1a3a023ce2a60c03e1a60c03c1829536025cc03cd8b1b012e9264f008b4007b00b5a3474047a80ba005a1933a023d403d802d14a9b012ec64ce808f301734658300f0524c70601e0845c60c03c0c808020e (by decide +kernel)

private def start40 := initial [1,6,58]
private def split504 := fork start40 530
private def state505 := pick split504
private def split507 := fork state505 8
private def state508 := pick split507
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch509 : Closed state508 :=
  part state508 0x31070c03e9070c03e5070c03e6070c03d6460c03ce460c03e28e0c03c6c60c03c0d438a1807831 (by decide +kernel)

private def split510 := drop split507
private def state511 := pick split510
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch512 : Closed state511 :=
  part state511 0x10e28601e06c80c4057a1c50c03e2c5c4124d162e20921c858300fc590300f0295c590300f00ed0638b20601e052a01dc01d24ca8601e54a9a0b6404401390e28601e05ca0c4037a1c50c03e2c5a4134d162d209a1a898300fa550300f0294a550300f016c0634aa0601e052802dc02d28d28601e952aa0ae50558b20601f4aa0601e06c88d28601e952aa0ae5029402e502e502952654300f2a54d05b201490b8c1807c38a1807831009d00eb8b14e05a98b1a1807c58a702d4805ae2c55815a62c68601f162ac0ad2035162b40a9403406a2c568152b162b40a926918300f0638b20601e05a62c68601f162ac0ad28b15a054a458ad02a562c5681524d230601e0c71640c03c0b4c58d0c03e2c55815a5162b40a942654300f8b15a0549138c18078319324d05b201a98b1a1807c58a702d4a9540c03e2c5681529162b40a958b15a0549348c180783103531634300f8b14e05a952a81807a34a1807c58ad02a562c56815248e30601e0c64c95415ca013d0e28601f162ca09e6009a (by decide +kernel)

private def split513 := drop split510
private def state514 := pick split513
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch515 : Closed state514 :=
  part state514 0x3470300fc838300f1a34d05b181a8714300f015e8714300f8b1710493458b88248720e0c03f1640c03c0b571640c03c02b418e2c81807816a8057005481a036300db8714300f8b16504f0cc4c1807816980b5ca98180783102d39530300f016e01694694300f4a959055282ac590300f52a4d05b181698d1a682d8c0b4a54c0c03cd460c03e1c50c03c18e2c818078152816981528152816a81694a981807938c1807c38a1807831036300dd2654300f00ac2654300f8b14e05aa458a702d4805ae2c55815a608805ae2c55815ab162ac0ad2016c8b15a054a132a1807c58ad02a496460c03c18e2c81807c58ab02b4e2c55815ab162ac0ad202942654300f8b15a05492c8c1807831a344d05b1932a180781aa458a702d4a2c55815a7162ac0ad58b15605694a981807ac8c18078312654300f03548b14e05a9234a1807c58ab02b562c55815a52a60601e8e30601e0c68d164154a01bd0e28601f162d209a600da (by decide +kernel)

private def split516 := drop split513
private def state517 := pick split516
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch518 : Closed state517 :=
  part state517 0xa960601f5070601e346aa0ae30350e28601f162d209a1a838300f035400aca550300f06206a94aa0601e015c01520680b8c056d9340c03e6160c03ca9564154808b1640c03d9340c03d52c0c03ea260c03d1a50c03c1552a81807ca981807aa8c1807c38a180783152a590552017180ae438a1807c58b2827866160c03c0d4c03ae54c0c03c1881a9ca98180780770074822035300ac0352a550300f9530300f4718300f8714300f062c58aa0ae3015c02a400eb8b14e05a9c58a702d50150056458a702d491a50c03c02b51a50c03e2c55815ab162ac0ad24694300f00ed4694300f8b15a054ac58ad02a48e460c03c18c58a702d4c02b22c53816a54aa0601e8d28601e052b162b40a923918300f063870aa0ae38b14e05a98056458a702d491a50c03c0b562c55815a52a60601e7230601e0c70e164154802bd0e28601f162e20926015a (by decide +kernel)

private def split519 := drop split516
private def state520 := pick split519
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch521 : Closed state520 :=
  part state520 0x8714300f (by decide +kernel)

private def split522 := drop split519
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch506 : Closed state505 :=
  divide state505 8 (by decide +kernel)
    (step split507 branch509
    (step split510 branch512
    (step split513 branch515
    (step split516 branch518
    (step split519 branch521
    (endFork split522 (by decide +kernel)))))))

private def split523 := drop split504
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch503 : Closed start40 :=
  divide start40 530 (by decide +kernel)
    (step split504 branch506
    (endFork split523 (by decide +kernel)))

private def start41 := initial [1,6,120]
private def split525 := fork start41 8
private def state526 := pick split525
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch527 : Closed state526 :=
  part state526 0x12838601ea838601e6838601f4870601ec870601e6838601f88b0601ec870601ea8b0601f88b0601f4930601f2930601f264b80a731b18300f03002e9264b80a7452a6c04b9807ac992e029d403d802d14a9b012ec64ce808f302738698300f0628cb0601e0a498e0c03c10e40e1807d40e1807b40e1807804d019 (by decide +kernel)

private def split528 := drop split525
private def state529 := pick split528
private def split531 := fork state529 154
private def state532 := pick split531
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch533 : Closed state532 :=
  part state532 0x9530300f264e504f30b174826851a39413cc2c5e209216838300f1634300f0348d28601e02b82c68601e04058b64154801ba8d28601e2c5b20aa52654300f1634300f0202c5b20aa16918300f64d0300f04208406519340c03c09b014b268180780ca013682964d0300f0194026d011502690640a458b5815a62c68601e2c5ac0ad264d0300f026d93272048ae2c81807b268180780c91a4c1807a34a1807829932720489642c180782164d0300f026c0194026d93272048a8134e2c81807b268180780ca00c9134c1807a34a18078292654300f1634300f0212649a0b640422c59c0b531634300f162ce05a932681807813649935026529540c03d9340c03c04495160c03c9950c03c10c99350264aa260c03c14b26818078136499350265009b64c9c8122a04d28d28601f4aa0601ec9a0601e022a8d28601f264e409124658300f2654300f0422c68601e0424c95415ca013d0e28601e2c59c0b5264d0300f8714300f870ea04c9434c1807a34a180782900e906402d62c5ac0ad3162d6056932681807c38a180781a01a43470300f025b8714300f870f2048b438790244a1960c03c9950c03c108b1a180781001e6 (by decide +kernel)

private def split534 := drop split531
private def state535 := pick split534
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch536 : Closed state535 :=
  part state535 0x10e28601e05ca084097058d0c03c080b174826900b9418806f438a18078b174826989950c03c58d0c03c080b17482686a260c03e9540c03c108210294a550300f016c0634aa0601e052802dc0c69540c03c0a5005b8045805a51a50c03d2a55415ca0ab1640c03e9540c03c05b0036d8b13416c88d28601e952aa0ae5029400ed015b32655057280b6234a18079932a82b940a549950c03ca953416c805242e30601e05cb0e19a0b648714300f02e52654300f1634300f0202c5d209a4025c0364870d50572c38a1807a34a180781b20b1a1807810162f10492821870cd05b2438a18078092932a18078b1a1807810162e904d2012e812d031009d (by decide +kernel)

private def split537 := drop split534
private def state538 := pick split537
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch539 : Closed state538 :=
  part state538 0x438a180781b2029025d1634300f0202c5e20925036406202bd0e28601e2c5e209264694300f1634300f0202c5e20921c858300fc590300f0520a40a571640c03c03b418e2c81807814a8077031c590300f029500ee019600e92654300f2a54d05b2022009c (by decide +kernel)

private def split540 := drop split537
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch530 : Closed state529 :=
  divide state529 154 (by decide +kernel)
    (step split531 branch533
    (step split534 branch536
    (step split537 branch539
    (endFork split540 (by decide +kernel)))))

private def split541 := drop split528
private def state542 := pick split541
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch543 : Closed state542 :=
  part state542 0xd1c0c03f20e0c03c68d3416c606a1c50c03c09749950c03c081327882494057a1c50c03c993c4124c8d28601e4ca8601e040993c412439070601f8b20601e0a414816ae2c818078056831c590300f02d500ae0638b20601e05aa015c03ac01520680d8c036e1c50c03c9950c03c0a940c812d810264e504f193272827866260c03c064a90e0c03c0c80b5ca98180783102d39530300f016e06205a72a60601e02dc022c02d28d28601e952b20aa50558b20601ea549a0b6302d31a34d05b181694a9818079a8c1807c386682d8c18ca981807813613275026509950c03c993a813240c58b1c8122a02dc0c58b1c8122cc58e40912c838300f0338b20601e05a52a60601e8e30601f0e28601e0c51a50c03c9950c03f1640c03c02b51a50c03c0b5402b818993330275802a4081932c82a940d8c03741901b1ca981807806f03203639530300f00de01a600de064c58d209a600de064c58d209a662c56056980b61326d02a509950c03c993681524a960601e034c8d1e409154694300f468f204891326a82b8c9935415c30e28601e0a61c50c03e1c3c8122d0e1e40912264e504f19327282784d1c0c03d6160c03c9950c03c11131c180781900da (by decide +kernel)

private def split544 := drop split541
private def state545 := pick split544
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch546 : Closed state545 :=
  part state545 0xa960601f5070601e346aa0ae30350e28601e8d28601e04b80411a3a413488d1d209a1a838300f0112c458300f04201594aa0601e0c40d529540c03c02b81881aa52a81807805700eb005481a02e3015b64d0300f9858300f2a5590552022468cd05b0b2681807aa581807d44c1807a34a180782a52a590552017180ae438a1807a34a1807812d810468e504f1a3472827866160c03c044b10e0c03c0c8075ca98180783103539530300f00ee06206a72a60601e01dc032c01d208a54c0c03e9540c03c0d859340c03d52c0c03ea260c03d1a50c03c152a2c18078210628d1e409154694300f468f20489541c180781962c55057180ae0152234a180782102e39530300f015e06405c72a60601e02bc024c02bc0c98b1c4124c02bc0c98b1c4124cc589c0b5300ed4694300f468da054aa346d02a491a50c03c06480648049b1640c03c078552c0c03c6a60c03c150056a34a1807a346b02b551a35815a406c2c9a0601ea960601e7130601e8d28601e0a95160c03c109a381807a31c1807819015a (by decide +kernel)

private def split547 := drop split544
private def state548 := pick split547
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch549 : Closed state548 :=
  part state548 0x4a981807b41c18078d1b28278c0d4386c82a85a0e0c03c044b1160c03c108056029035400ad05206a8015a05aac9a0601e0152068078c096e9540c03d6160c03ca95a41348088a95a41349264d209a41a36504f181a932681807aa581807d24c1807829025c870d50570ac2c18078089621c180781900eb05206a601da0a40d4c03b40a5552c0c03c03a411007581a9821035400ac035264d0300f54b0300f8698300f053468ca09e3025c01a4c590300f02e19530300f3918300f8714300f0650e28601f468e209258714300f870ea04cb4387502648d1c0c03f10e0c03c0c80e9252c18078210361a550300f9530300f4b18300f8714300f06402d9870b40a948714300f01d6870e604e9154c1807829c590300f02e19530300f2b18300f8714300f06401db870b40a928714300f02d201d25458300f0420870e19413c6a960601e04bb0e28601f0e1d40996870ea04c91a381807c31c18078190125025a (by decide +kernel)

private def split550 := drop split547
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch524 : Closed start41 :=
  divide start41 8 (by decide +kernel)
    (step split525 branch527
    (step split528 branch530
    (step split541 branch543
    (step split544 branch546
    (step split547 branch549
    (endFork split550 (by decide +kernel)))))))

private def start42 := initial [1,6,31]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch551 : Closed start42 :=
  part start42 0x13d (by decide +kernel)

private def start43 := initial [1,6,59]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch552 : Closed start43 :=
  part start43 0x21a (by decide +kernel)

private def start44 := initial [1,6,62]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch553 : Closed start44 :=
  part start44 0x236 (by decide +kernel)

private def start45 := initial [1,6,121]
private def split555 := fork start45 8
private def state556 := pick split555
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch557 : Closed state556 :=
  part state556 0x25070c03d5070c03cd070c03e90e0c03d90e0c03cd070c03f1160c03d90e0c03d5160c03f1160c03e9260c03e5260c03c02d003ce4c97014e602e602e9264b80a7452a6c04b9807ac992e029d403d802d14a9b012ec64ce808f302738698300f0628cb0601e0a498e0c03c10e40e1807d40e1807b40e1807804d019 (by decide +kernel)

private def split558 := drop split555
private def state559 := pick split558
private def split561 := fork state559 154
private def state562 := pick split561
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch563 : Closed state562 :=
  part state562 0x9530300f264e504f30b174826851a39413cc2c5e209216838300f1634300f0348d28601e02b82c68601e04058b64154801ba8d28601e2c5b20aa52654300f1634300f0202c5b20aa16918300f64d0300f04208406519340c03c09b014b268180780ca013682964d0300f0194026d011502690640a458b5815a62c68601e2c5ac0ad264d0300f026d93272048ae2c81807b268180780c91a4c1807a34a1807829932720489642c180782164d0300f026c0194026d93272048a8134e2c81807b268180780ca00c9134c1807a34a18078292654300f1634300f0212649a0b640422c59c0b531634300f162ce05a932681807813649935026529540c03d9340c03c04495160c03c9950c03c10c99350264aa260c03c14b26818078136499350265009b64c9c8122a04d28d28601f4aa0601ec9a0601e022a8d28601f264e409124658300f2654300f0422c68601e0424c95415ca013d0e28601e2c59c0b5264d0300f8714300f870ea04c9434c1807a34a180782900e906402d62c5ac0ad3162d6056932681807c38a180781a01a43470300f025b8714300f870f2048b438790244a1960c03c9950c03c108b1a180781001e6 (by decide +kernel)

private def split564 := drop split561
private def state565 := pick split564
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch566 : Closed state565 :=
  part state565 0x10e28601e05ca084097058d0c03c080b174826900b9418806f438a18078b174826989950c03c58d0c03c080b17482686a260c03e9540c03c108210294a550300f016c0634aa0601e052802dc0c69540c03c0a5005b8045805a51a50c03d2a55415ca0ab1640c03e9540c03c05b0036d8b13416c88d28601e952aa0ae5029400ed015b32655057280b6234a18079932a82b940a549950c03ca953416c805242e30601e05cb0e19a0b648714300f02e52654300f1634300f0202c5d209a4025c0364870d50572c38a1807a34a180781b20b1a1807810162f10492821870cd05b2438a18078092932a18078b1a1807810162e904d2012e812d031009d (by decide +kernel)

private def split567 := drop split564
private def state568 := pick split567
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch569 : Closed state568 :=
  part state568 0x438a180781b2029025d1634300f0202c5e20925036406202bd0e28601e2c5e209264694300f1634300f0202c5e20921c858300fc590300f0520a40a571640c03c03b418e2c81807814a8077031c590300f029500ee019600e92654300f2a54d05b2022009c (by decide +kernel)

private def split570 := drop split567
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch560 : Closed state559 :=
  divide state559 154 (by decide +kernel)
    (step split561 branch563
    (step split564 branch566
    (step split567 branch569
    (endFork split570 (by decide +kernel)))))

private def split571 := drop split558
private def state572 := pick split571
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch573 : Closed state572 :=
  part state572 0xd1c0c03f20e0c03c68d3416c606a1c50c03c09749950c03c081327882494057a1c50c03c993c4124c8d28601e4ca8601e040993c412439070601f8b20601e0a414816ae2c818078056831c590300f02d500ae0638b20601e05aa015c03ac01520680d8c036e1c50c03c9950c03c0a940c812d810264e504f193272827866260c03c064a90e0c03c0c80b5ca98180783102d39530300f016e06205a72a60601e02dc022c02d28d28601e952b20aa50558b20601ea549a0b6302d31a34d05b181694a9818079a8c1807c386682d8c18ca981807813613275026509950c03c993a813240c58b1c8122a02dc0c58b1c8122cc58e40912c838300f0338b20601e05a52a60601e8e30601f0e28601e0c51a50c03c9950c03f1640c03c02b51a50c03c0b5402b818993330275802a4081932c82a940d8c03741901b1ca981807806f03203639530300f00de01a600de064c58d209a600de064c58d209a662c56056980b61326d02a509950c03c993681524a960601e034c8d1e409154694300f468f204891326a82b8c9935415c30e28601e0a61c50c03e1c3c8122d0e1e40912264e504f19327282784d1c0c03d6160c03c9950c03c11131c180781900da (by decide +kernel)

private def split574 := drop split571
private def state575 := pick split574
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch576 : Closed state575 :=
  part state575 0xa960601f5070601e346aa0ae30350e28601e8d28601e04b80411a3a413488d1d209a1a838300f0112c458300f04201594aa0601e0c40d529540c03c02b81881aa52a81807805700eb005481a02e3015b64d0300f9858300f2a5590552022468cd05b0b2681807aa581807d44c1807a34a180782a52a590552017180ae438a1807a34a1807812d810468e504f1a3472827866160c03c044b10e0c03c0c8075ca98180783103539530300f00ee06206a72a60601e01dc032c01d208a54c0c03e9540c03c0d859340c03d52c0c03ea260c03d1a50c03c152a2c18078210628d1e409154694300f468f20489541c180781962c55057180ae0152234a180782102e39530300f015e06405c72a60601e02bc024c02bc0c98b1c4124c02bc0c98b1c4124cc589c0b5300ed4694300f468da054aa346d02a491a50c03c06480648049b1640c03c078552c0c03c6a60c03c150056a34a1807a346b02b551a35815a406c2c9a0601ea960601e7130601e8d28601e0a95160c03c109a381807a31c1807819015a (by decide +kernel)

private def split577 := drop split574
private def state578 := pick split577
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch579 : Closed state578 :=
  part state578 0x4a981807b41c18078d1b28278c0d4386c82a85a0e0c03c044b1160c03c108056029035400ad05206a8015a05aac9a0601e0152068078c096e9540c03d6160c03ca95a41348088a95a41349264d209a41a36504f181a932681807aa581807d24c1807829025c870d50570ac2c18078089621c180781900eb05206a601da0a40d4c03b40a5552c0c03c03a411007581a9821035400ac035264d0300f54b0300f8698300f053468ca09e3025c01a4c590300f02e19530300f3918300f8714300f0650e28601f468e209258714300f870ea04cb4387502648d1c0c03f10e0c03c0c80e9252c18078210361a550300f9530300f4b18300f8714300f06402d9870b40a948714300f01d6870e604e9154c1807829c590300f02e19530300f2b18300f8714300f06401db870b40a928714300f02d201d25458300f0420870e19413c6a960601e04bb0e28601f0e1d40996870ea04c91a381807c31c18078190125025a (by decide +kernel)

private def split580 := drop split577
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch554 : Closed start45 :=
  divide start45 8 (by decide +kernel)
    (step split555 branch557
    (step split558 branch560
    (step split571 branch573
    (step split574 branch576
    (step split577 branch579
    (endFork split580 (by decide +kernel)))))))

private def start46 := initial [1,6,122]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch581 : Closed start46 :=
  part start46 0x412 (by decide +kernel)

private def start47 := initial [1,6,15,15]
private def split583 := fork start47 188
private def state584 := pick split583
private def split586 := fork state584 32
private def state587 := pick split586
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch588 : Closed state587 :=
  part state587 0x11a33416c64c9aa0ae1870cd05b19327282784d1c0c03f2160c03c9950c03c1162c8180780e980eb00e900ca132a180793275026489a60c03c0b8c0498056814e2c8180780e98b1a180780e900ca132a180793275026485a60c03c056c049805681481b1806d812d932728278c0a94096c9939413cc4c9ca09e19898300f016b9530300f011601694694300f4a959055282ac590300f02a502d302d51634300f1a34d05b181694a981807938c180780f1812d809280f1812e812d03100dda550300f162e904d313272827851a3a4134c4c9e209215858300f2654300f04405c605ca4c9aa0ae15918300f026b54b0300f011502690658b20601e64cac0ad202925918300f0638b20601e2c5ac0ad202921718300f0634689a0b630352a346604e92a581807cc4c18078290352468d605694a981807a38c1807831a34590552806f017181729326a82b861960c03c9950c03c1101a932681807aa581807c34c180780ad029035264d0300f54b0300f1698300f015a0524c9ca09e3264ce05a900e92a5818079c4c180782906405c600e602bc4c9e20925025c01a600da (by decide +kernel)

private def split589 := drop split586
private def state590 := pick split589
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch591 : Closed state590 :=
  part state590 0x4a94e05a9952ab02b4a2c53816a654acc09d23470300fc458300f04202d654aac0ad2026b2a56604e9008a80b7152b90244b1160c03c1082a016b2a556056a832026b2a56604eb008a80b7152b9024486960c03c1081a980758135952b30274c0a5409aca959813ac54acc09d29498300f015b9530300f0126015a4694300f468da054a829c590300f029502e302e51634300f162ce05a98170ca981807958c180780e98135808a80e98136813483200eda550300f1a36a04cb152b3027492a5a8132c54ae409125458300f04205a605aa54aac0ad25518300f025b54b0300f0125025a0638b20601e64caa0ae102a15518300f0658b20601e346aa0ae102a11b18300f0654689c0b530361a346504f0aa581807ca4c180782a03614a9550570ca981807a58c1807832a345a054a80770169816a952ab02b4a2960c03c1081b0b2681807aa581807c54c180780b482a036164d0300f54b0300f1a98300f016905454acc09d32a54d05b080f0aa5818079a4c180782a06205a600e602dc54ae40915026c019600e9 (by decide +kernel)

private def split592 := drop split589
private def state593 := pick split592
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch594 : Closed state593 :=
  part state593 0x468cd05b09932a82b861c33416c264cca09e13470300fc858300f04404d664ccc09d31634300f3266604e90313266a04ca19335026481080ad80ae1932c82a90188210126015a05206c29529c0b52326560569458a702d48c999813a468e0601f88b0601e0869540c03c07854a9c4124208811014a00b59932b02b540b859340c03e4c9c412420881100ca01359933302758110d1b902454110221a372048b0d1b9024486960c03c1081a9524c1807c54c18078d4c18079933302748d260c03f2160c03f1160c03c03d64c97014ea02ec009664ce808f63267404798087021010d (by decide +kernel)

private def split595 := drop split592
private def state596 := pick split595
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch597 : Closed state596 :=
  part state596 0x58b641542c58aa0ae164d0300f870d90550b1638824866160c03c1100f180f300f0a32c1807822a550300f04602248cb0601e0869540c03c58b9813a402242cb0601e0858b15415c6c589c0b5402d23918300f06205a50e1cc09d23470300f8658300f042c58e20926015c02a11a35a05493162b02b499340c03e2c5681524c58e409129458300f04203a603ac952cc09d24a58300f0434aa0601e08c04852960c03c1152a818078d1b28278404846960c03c113162b02b4c0b870e19413c268e0601e94b0601e0880b862c59413c268e0601f14b0601e0898b1c8122c02d805254870601ec870601f1470601e9470601ec58e409129858300f9458300f9325c0539b163a023cf1160c03d9460c03d5460c03c05cd1c60c03c14813980e702101cb (by decide +kernel)

private def split598 := drop split595
private def state599 := pick split598
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch600 : Closed state599 :=
  part state599 0x52a818078b174826868d19413c28d1d209a1a34710490ac2c180782202e302e502e18658300f04408d9340c03c044a1960c03c108b16b02b499340c03c04485960c03c10d1a328278e8d13816a803a47130601e0a51a35815a403a468e0601e8cb0601e0868d1c4124a04b803434aa0601e346d40992a346604e9254b50264a8d1c81224a8b0601e0840b4c0b562c55815a514b0601e08411b26818078090c52c18078221a3550570b268180780908d2c1807822a346604e982a01e13470300f8a58300f044952aa0ae101e13470300f4a58300f045468e40915026c0192a438300f6438300f8a38300fa34720489341c1807b21c1807831028da34740479821a838300fa438300fa838300fa438300f0274018e018c52a78045aa51c1807a31c180782802cb (by decide +kernel)

private def split601 := drop split598
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch585 : Closed state584 :=
  divide state584 32 (by decide +kernel)
    (step split586 branch588
    (step split589 branch591
    (step split592 branch594
    (step split595 branch597
    (step split598 branch600
    (endFork split601 (by decide +kernel)))))))

private def split602 := drop split583
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch582 : Closed start47 :=
  divide start47 188 (by decide +kernel)
    (step split583 branch585
    (endFork split602 (by decide +kernel)))

private def start48 := initial [1,6,15,23]
private def split604 := fork start48 188
private def state605 := pick split604
private def split607 := fork state605 251
private def state608 := pick split607
private def split610 := fork state608 40
private def state611 := pick split610
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch612 : Closed state611 :=
  part state611 0xd84078552c0c03ea260c03d1a50c03c1501a952a818078149238c1807812d0310352a550300f02921718300f025a06205c602b606c2c9a0601e03433130601e8d28601e0a80d480b4a54c0c03d1c60c03c09681881a901694a981807938c1807812d03102a4035302e30352a550300f9530300f4718300f025b01a4025a06202b98b20601e2c5e20926468e504f093278824991a3a413427130601e8d28601e0a80d84e460c03c09a419031063870aa0ae30620c70e164154802bc06c30d30601e8d28601e0a8057805791a39413c602bc02bc8d1d209a4025d0126015a (by decide +kernel)

private def split613 := drop split610
private def state614 := pick split613
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch615 : Closed state614 :=
  part state614 0xd48074952c0c03e9260c03c1481a900e900c9524c1807829035401d601921a98300f05205a602d606a4c9a0601e03252930601e0a40d480748064a5260c03c1481a980e900cb154c18078290294036302d30361a550300f9530300f4b18300f026b0194026906402d98b20601e346e409164a96604e9152b9024592a5a813246930601e0a40d48d460c03c096818832065870ac0ad30640cb0e168152802dc06a51530601e0a405b805b92a59813a602dc02dc952d40994026d01160169 (by decide +kernel)

private def split616 := drop split613
private def state617 := pick split616
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch618 : Closed state617 :=
  part state617 0x9935415c2a549a0b61870d50570a95328278552c0c03ea260c03c1501a98b1a1807a952702d48074c58d0c03d4a99813a406c803cca960601e0a85a60c03c148170952ab02b494a93816a5162ac0ad252a6604e92a581807d24c18078290540a94a93816a80a809ad4a99813ac0328032c346d409921a98300f05205a588b0601f14b0601e34b0601ea54cc09d25458300fa898300fa498300f0274017652a6c04b980c7029018c (by decide +kernel)

private def split619 := drop split616
private def state620 := pick split619
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch621 : Closed state620 :=
  part state620 0x162d90550b162682d859340c03e1c3641542c58d209a19898300f0544ca8601e06a8c589c0b52036364d0300f01a605403284ca8601ec58d409922698300f0520542346b40a9262c4e05a932681807c58ad02a498b1a813252930601e0a41502a62c4e05a980e980eb152b3027481502a62c6a04cb154c18078290292c438300f6438300f8a38300f2a38300f62c6a04c94c4c1807ca4c180780b980bb013980e702901cb (by decide +kernel)

private def split622 := drop split619
private def state623 := pick split622
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch624 : Closed state623 :=
  part state623 0x62c818078b178824870e19413c24c9e20921c386904d09c4c180782a03618698300f0540a414e1c328278c14829c386904d2012e8090e2c818078d1b90244b0e19813a454ae40912c386a04c91a4c180782903528a98300f0520a81561c330274c1502ac386a04ca01368089621c1807b21c1807c51c1807951c1807e1c3502648e260c03cd260c03f1160c03e9260c03e5160c03c09d61960c03c1881a6029034b (by decide +kernel)

private def split625 := drop split622
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch609 : Closed state608 :=
  divide state608 40 (by decide +kernel)
    (step split610 branch612
    (step split613 branch615
    (step split616 branch618
    (step split619 branch621
    (step split622 branch624
    (endFork split625 (by decide +kernel)))))))

private def split626 := drop split607
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch606 : Closed state605 :=
  divide state605 251 (by decide +kernel)
    (step split607 branch609
    (endFork split626 (by decide +kernel)))

private def split627 := drop split604
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch603 : Closed start48 :=
  divide start48 188 (by decide +kernel)
    (step split604 branch606
    (endFork split627 (by decide +kernel)))

private def start49 := initial [1,6,15,27]
private def split629 := fork start49 188
private def state630 := pick split629
private def split632 := fork state630 282
private def state633 := pick split632
private def split635 := fork state633 40
private def state636 := pick split635
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch637 : Closed state636 :=
  part state636 0x31640c03e9540c03d1a50c03c0a551a36815248e30601e04b6034804b40c4056c078c07991a39413c330b0601e01d24ca8601e54ab20aa40458b20601f4aa0601f2a60601e8e30601e04b6034804b40c405731640c03f1640c03d1a50c03c0b551a35815a48d28601e052a8d1b40a923918300f0622605c0b8c0a900578057805791a39413c602bc02bc8d1d209a4025d0126015a (by decide +kernel)

private def split638 := drop split635
private def state639 := pick split638
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch640 : Closed state639 :=
  part state639 0x62c81807813580eb254b302748065003b92a5a813254930601e0a405af1640c03c09ac07592a59813a40328032c952d409929498300f0538b20601e04d603ac952cc09d2019401964a96a04c9524c1807829016cc590300f062952cc09d31a372048b0314a96604eb254b30274811254b502650a95c8122c01dc952d409964a96a04c91a4c18078290169 (by decide +kernel)

private def split641 := drop split638
private def state642 := pick split641
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch643 : Closed state642 :=
  part state642 0x31640c03c0a554a9681524aa30601f0e1aa0ae10638b20601e03a62c68601ea54cc09d2c590300f02925518300f870ea04c90311698300f05205c38b20601f162ac0ad252a6604e92a581807d24c1807829c590300f04404d6a54cc09d6019401961a36a04c90d4c180782902d2c858300f018c (by decide +kernel)

private def split644 := drop split641
private def state645 := pick split644
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch646 : Closed state645 :=
  part state645 0x31640c03d8b15815aaca30601f0e1b20aa10638b20601f8b20601e05aaca30601f0e1cc09d206203284ca8601ec58d409922698300f05205438b20601ec9a0601f162b40a9262c6a04c94a4c180782901d22a98300f0538b20601e00e604d8c58d4099600ed0292c838300f01cb (by decide +kernel)

private def split647 := drop split644
private def state648 := pick split647
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch649 : Closed state648 :=
  part state648 0x62c81807e2c81807c38a180780eb61c330274a1c50c03c065b0e1a813250d30601e0a404871640c03c18e1c330274c188d1b90244b0e19813a408b0e1a8132801dc54ae40912c386a04c91a4c1807829c838300f034b (by decide +kernel)

private def split650 := drop split647
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch634 : Closed state633 :=
  divide state633 40 (by decide +kernel)
    (step split635 branch637
    (step split638 branch640
    (step split641 branch643
    (step split644 branch646
    (step split647 branch649
    (endFork split650 (by decide +kernel)))))))

private def split651 := drop split632
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch631 : Closed state630 :=
  divide state630 282 (by decide +kernel)
    (step split632 branch634
    (endFork split651 (by decide +kernel)))

private def split652 := drop split629
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch628 : Closed start49 :=
  divide start49 188 (by decide +kernel)
    (step split629 branch631
    (endFork split652 (by decide +kernel)))

private def start50 := initial [1,6,15,30]
private def split654 := fork start50 188
private def state655 := pick split654
private def split657 := fork state655 309
private def state658 := pick split657
private def split660 := fork state658 32
private def state661 := pick split660
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch662 : Closed state661 :=
  part state661 0x62c8180780e900c91a4c1807a346682d8c14e2c8180780e900c9134c180780ad029c590300f01d201921698300f015a05206c601b603c33130601e02d20a807866260c03d1a50c03c1561c2c82a941482962c4d05b18310628d19a0b63c38590552806e8170ac8c180781348320620c68d13416c60a418e1c2c82a9403781901b18152806f029053870ca09e306406c6054a01bc04b9870d209a600da (by decide +kernel)

private def split663 := drop split660
private def state664 := pick split663
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch665 : Closed state664 :=
  part state664 0x62c8180780f080d09c4c1807a54a702d4c1562c8180780f080d0954c180780b482ac590300f01e101a11a98300f016905406a601d603a52930601e02b40a4074a5260c03d1a50c03c14e1c2d02a541502a62c4e05a98320649529c0b53c385a054a807681692a8c1807812d0310640ca8d13816a60a81961c2d02a5403b81881a9814a807702a055870cc09d306206a6052a01dc04d9870d4099600e9 (by decide +kernel)

private def split666 := drop split663
private def state667 := pick split666
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch668 : Closed state667 :=
  part state667 0x74c68d3416c3870cc09d20194c386a04c92346682d841480e98b1a1807e1c330274806530e1a8132402b6054802bc02b40a40d871640c03c078c58b3816a5870ca09e101a4c386904d0a54a702d481562c8180780f18b1a1807e1c328278406930e1a4134202d6052802dc02d20a80d48c992c170802d202b5870a60b059898300f9498300f0663530601f2649c0b52a498300f9498300f6918300f6518300f0275028c8698300f063870d80976010d (by decide +kernel)

private def split669 := drop split666
private def state670 := pick split669
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch671 : Closed state670 :=
  part state670 0x1aa0169238c1807812d0310620c70e15415c6c589c0b5402d23918300f025d06202b9870b20aa1035401d201929498300f4694300f0520c81961c2b02b4c0d5007480648d260c03d1a50c03c1480b661c2d02a4b10e0c03d90e0c03e28e0c03f0e1a813240519870d80974c386c04b9a31c180782901cb (by decide +kernel)

private def split672 := drop split669
private def state673 := pick split672
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch674 : Closed state673 :=
  part state673 0x6a803a50d30601e02b40a414829c386504f1d1a2702d500748e260c03c057814812e61c34826840d500b480a515460c03e1c50c03c1882a055870cc09d3035402d202943518300f8714300f06204d9870d40992c438300f6438300f8a38300fc386a04c9341c1807b21c1807831028cc386c04b9a31c180782902cb (by decide +kernel)

private def split675 := drop split672
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch659 : Closed state658 :=
  divide state658 32 (by decide +kernel)
    (step split660 branch662
    (step split663 branch665
    (step split666 branch668
    (step split669 branch671
    (step split672 branch674
    (endFork split675 (by decide +kernel)))))))

private def split676 := drop split657
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch656 : Closed state655 :=
  divide state655 309 (by decide +kernel)
    (step split657 branch659
    (endFork split676 (by decide +kernel)))

private def split677 := drop split654
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch653 : Closed start50 :=
  divide start50 188 (by decide +kernel)
    (step split654 branch656
    (endFork split677 (by decide +kernel)))

private def start51 := initial [1,6,15,51]
private def split679 := fork start51 188
private def state680 := pick split679
private def split682 := fork state680 474
private def state683 := pick split682
private def split685 := fork state683 48
private def state686 := pick split685
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch687 : Closed state686 :=
  part state686 0x9530300f2202e070806c206a40696060a05c205a405964205e54c0c03c800bb48c1807c38a18078f8171e02e3a05d9340c03c700b80c900c6434c180780b480ae00890086c32c18078074806eb41c18078054b40e18078071b02e070806c806a40696060a05ca05a405963405e54c0c03c640b8b8c1807c38a18078c0171702e2c05d9340c03c540b80c900c60b4c180780b480ae008900868b2c18078074806eb41c18078b1a18078a017681c300f00e03c604b605c605cb0e1aa0ae15858300f00e92654300f2a56904d20229530300f04608e4c9a4134808c118b17482690078c09731640c03ce260c03d2a5c4124a0aa54c0c03e4c9c4124a2c5e2092501e30073a347104929327882494069009740d84e260c03c05a41502b057870ca09e300730073c386904d2012e81b09c4c1807a34a180782a0560ad1a39413c600e600e68d1d209a4025d0125025a (by decide +kernel)

private def split688 := drop split685
private def state689 := pick split688
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch690 : Closed state689 :=
  part state689 0xeb03548b14e05a900b5816ac58ab02b4a54c0c03d9460c03c18813581a981aa458a702d4805ac0b562c55815a52a60601eaa30601e0c71640c03d9340c03d52c0c03e2a60c03c05a41500b5816ac58ab02b4a54c0c03d9460c03c1881360075c58a702d4c045403ae2c53816a91629c0b52045162ac0ad30115045162ac0ad58b15605694a9818079a8c18078310269 (by decide +kernel)

private def split691 := drop split688
private def state692 := pick split691
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch693 : Closed state692 :=
  part state692 0x9530300f03531634300f9324e05a901698b1a1807c992b02b4a54c0c03c5c60c03c1880f0952b302748110075c992702d524c93816a4952cc09d204402d7264ac0ad59325605694a981807b28c18078319858300f028c (by decide +kernel)

private def split694 := drop split691
private def state695 := pick split694
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch696 : Closed state695 :=
  part state695 0x14aa0601f468ca09e6468e904d0d1a38824856160c03ca95a413420889950c03c0d528d13816a54aa0601e03cc0242b0b0601e4ca8601e08a54c0c03c9c60c03c1880d08d1b50264a8d13816a54aa0601f2a60601eaa30601e0c40b48ac60c03c1882a0554689c0b539530300f00ee01929898300f02cd (by decide +kernel)

private def split697 := drop split694
private def state698 := pick split697
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch699 : Closed state698 :=
  part state698 0xc590300fc386504f361c3482698e260c03d2a5c412420ab1640c03c07980698e260c03d1a50c03c15234a1807816ae1c2b02b4a54c0c03d1c60c03c188090e2c818078d1b90244b0e15815a52a60601e6a30601e0c40d492c60c03c18822045870ac0ad39530300f016e01129858300f034c (by decide +kernel)

private def split700 := drop split697
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch684 : Closed state683 :=
  divide state683 48 (by decide +kernel)
    (step split685 branch687
    (step split688 branch690
    (step split691 branch693
    (step split694 branch696
    (step split697 branch699
    (endFork split700 (by decide +kernel)))))))

private def split701 := drop split682
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch681 : Closed state680 :=
  divide state680 474 (by decide +kernel)
    (step split682 branch684
    (endFork split701 (by decide +kernel)))

private def split702 := drop split679
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch678 : Closed start51 :=
  divide start51 188 (by decide +kernel)
    (step split679 branch681
    (endFork split702 (by decide +kernel)))

private def start52 := initial [1,6,15,54]
private def split704 := fork start52 188
private def state705 := pick split704
private def split707 := fork state705 499
private def state708 := pick split707
private def split710 := fork state708 32
private def state711 := pick split710
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch712 : Closed state711 :=
  part state711 0x62c8180781690149138c1807812d031c590300f02d202921718300f025a0632649a0b6300dbc38590552a952c82a952a564154a0a00d480b4a54c0c03c9c60c03c09681883102e30126015c02a50620c4c9964154a0c4188b16c82a964c93416c601ba05c2b230601e04d20c8188319324d05b1831063468b20aa500de06406c6054a01bc0c80d8c0a9403780378057a4c9c4124a04b9264d209a600da (by decide +kernel)

private def split713 := drop split710
private def state714 := pick split713
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch715 : Closed state714 :=
  part state714 0x62c8180781708150958c18078134832c590300f02e102a11b18300f02690652649c0b5300ebc385a054aa952d02a551a368152a0a00d840b8654c0c03cac60c03c09a41903202d30116016c02950640c8c9968152a0c8190d1ad02a564c93816a601da05a4aa30601e04b40c4190329324e05a9832065468b40a9500ee06206a6052a01dc0c40d4c0a5403b803b805ba4c9c8122a04d9264d4099600e9 (by decide +kernel)

private def split716 := drop split713
private def state717 := pick split716
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch718 : Closed state717 :=
  part state717 0xb4c58d0c03e4c95815a4052864cb40a921718300f025b01a40125025a0632649a0b61c590300f02e31634300f93255057081521932c82a846c60c03c09ac0650045409a4194992702d486a60c03e4c93816a54930601f2930601f3130601f2930601f264f008b601cba898300fa498300f004b018c9325c053ac34c1807831010d (by decide +kernel)

private def split719 := drop split716
private def state720 := pick split719
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch721 : Closed state720 :=
  part state720 0x12649c0b544a9590550816ac992b02b499460c03e1c36415420c40d500b491c60c03c096818831063264aa0ae306204bb264e20926015c02a19324d05b22346d02a480b964c95415c32a60601ed230601f162b40a9206406c805c32a60601e9630601e04d20c819032932560569832026d93272048b00b60149621c1807d21c1807a51c1807e1c2d02a4806324c97014e70c70601e0c710e0c03e90e0c03d28e0c03e8d16815240319264b80a738638300f063264f008b601cb (by decide +kernel)

private def split722 := drop split719
private def state723 := pick split722
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch724 : Closed state723 :=
  part state723 0xd900b840a916460c03e1c50c03c19018283201120460c8057a4c9c4124a04b9264d209a1035402d202945518300f8714300f062060a0c4048411831016e93272048a8136499350264b10e0c03e90e0c03e8d1681529264b80a748638300f063264f008b502cb (by decide +kernel)

private def split725 := drop split722
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch709 : Closed state708 :=
  divide state708 32 (by decide +kernel)
    (step split710 branch712
    (step split713 branch715
    (step split716 branch718
    (step split719 branch721
    (step split722 branch724
    (endFork split725 (by decide +kernel)))))))

private def split726 := drop split707
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch706 : Closed state705 :=
  divide state705 499 (by decide +kernel)
    (step split707 branch709
    (endFork split726 (by decide +kernel)))

private def split727 := drop split704
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch703 : Closed start52 :=
  divide start52 188 (by decide +kernel)
    (step split704 branch706
    (endFork split727 (by decide +kernel)))

private def start53 := initial [1,6,15,57]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch728 : Closed start53 :=
  part start53 0xe460c03cd460c03ce460c03cd460c03f1160c03d90e0c03d5160c03c05d91960c03c1482952a78045a007981a601a5ac8c1807aa8c1807ac8c1807aa8c1807d24c1807b21c18079a4c18078079934c1807821a498300f6438300f3498300f00f32698300f04202e6059a0596d230601eca30601ed230601eca30601e4605e8d1d011ea64ce808f50174028d3918300f3518300f6838300f6438300f0174028d034b6918300f6518300f02cb004b52a6c04ba0146807a8146328c1807aa8c18079a8c18078134b48c1807ac8c18079c8c1807812d030020e00bc (by decide +kernel)

private def start54 := initial [1,6,15,58]
private def split730 := fork start54 188
private def state731 := pick split730
private def split733 := fork state731 530
private def state734 := pick split733
private def split736 := fork state734 32
private def state737 := pick split736
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch738 : Closed state737 :=
  part state737 0x62c81807816981b18169014a132a1807c58ad02a489c60c03e1c50c03c18806dc38a180780f3458b2827866260c03c05a51a50c03d2a564154a0ab1640c03c0b4c0d8c0b4a54c0c03c9c60c03e1c50c03c18806e81a9458ab02b480a496460c03c188310634689a0b630620c68d164154a01bd0e28601f162d209a600da (by decide +kernel)

private def split739 := drop split736
private def state740 := pick split739
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch741 : Closed state740 :=
  part state740 0x18b20601e03c203425530601e02d20ab1640c03c078406846a60c03c05a415458a702d4c03ac0d862c59413c203432930601e0a81502a8b14e05a980769301702d32502e02d802d802d91629c0b5300ed8b15a054a8169816ac58ab02b495460c03e1c50c03c18e2c8180780f0aa581807954c180780b482ac590300f01e154b0300f1a98300f01690551629c0b5303618b16504f0aa581807ca4c180782a2402e05a600e602d9162b40a9500ee00e9 (by decide +kernel)

private def split742 := drop split739
private def state743 := pick split742
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch744 : Closed state743 :=
  part state743 0xa550300f01e13470300fc858300f0440529162b40a923518300f8714300f06205a62c68601f162ac0ad202948b15a05490b8c1807c38a1807831036102e31634300f326550570c38a18078b1a1807c58b2827861c50c03e2c5c4124d162e209211a58300f0451629c0b528a98300f010d (by decide +kernel)

private def split745 := drop split742
private def state746 := pick split745
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch747 : Closed state746 :=
  part state746 0x8b14e05aa52a81807b26818078090cc2c18078226518300f8714300f0631629c0b544694300f02d58b1560569238c1807c38a180783102a102e18b16504f08090a52c180782204408a2c55815a605c3162ca09e13470300f4a58300f04402d9162b40a928a38300f01cb (by decide +kernel)

private def split748 := drop split745
private def state749 := pick split748
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch750 : Closed state749 :=
  part state749 0x8714300f8b16904d0d1a2682d9152c0c03ea260c03d1a50c03d2a55415ca952aa0ae10550e28601e0c61c50c03e2c59413cd162ca09e18714300f0550e28601f162e209268b1710490aa2c18078228a38300f02cb (by decide +kernel)

private def split751 := drop split748
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch735 : Closed state734 :=
  divide state734 32 (by decide +kernel)
    (step split736 branch738
    (step split739 branch741
    (step split742 branch744
    (step split745 branch747
    (step split748 branch750
    (endFork split751 (by decide +kernel)))))))

private def split752 := drop split733
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch732 : Closed state731 :=
  divide state731 530 (by decide +kernel)
    (step split733 branch735
    (endFork split752 (by decide +kernel)))

private def split753 := drop split730
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch729 : Closed start54 :=
  divide start54 188 (by decide +kernel)
    (step split730 branch732
    (endFork split753 (by decide +kernel)))

private def start55 := initial [1,6,15,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch754 : Closed start55 :=
  part start55 0xa438300f6438300fc838300f8a38300f4a38300f0112c458300f6438300f5458300fc458300fa498300f9498300f00f39325c053980b9813a29536025cc09d405d8c99d011e604e70d30601e0c51960c03c14931c180782103cb00bc (by decide +kernel)

private def start56 := initial [1,6,15,114]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch755 : Closed start56 :=
  part start56 0x1b080d0d44c1807a34a180782a0540a94a964154802b6346aa0ae31634300f1a355057081b081708150b48c1807c38a180783206401bd264d209a4025b1a36504f18b1a18078d1b2827871640c03c58d0c03c68d9413c38b20601f4aa0601e0542b230601f162d209a10644c9e2092101a13898300f4a971049082ac590300f1634300f1a355057093278824961c36415427230601f0e28601e0c80d861a60c03c05a4150321634300f1a36504f183200dec386904d2012e809281b18b1a18078d1a682d851c60c03c09a61c50c03e2c5c4124c0c815012ea95388249858d0c03c68d5415c7468b20aa432659055202005404bac58e2092600dd025d264f10493015200af00908d2c1807e2c8180780f18b1a180780f080d2132a1807952b482684aa60c03c05ac045805a415007581b08d1b28278406865260c03c15032064022c02d8346b40a95c590300f1a36504f080d0ca4c180782ac590300f02e19530300f4b18300f0269064346b40a9500ed03611a35505708150aa8c1807832c590300f1a35505708150aa8c18078320540c868d68152a01dc0a815014a807701b0b2681807aa581807c54c180780b482a05402dc346e40915026c1a36a04cb007482203d200bc (by decide +kernel)

private def start57 := initial [1,6,15,120]
private def split757 := fork start57 188
private def state758 := pick split757
private def split760 := fork state758 32
private def state761 := pick split760
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch762 : Closed state761 :=
  part state761 0x8d19a0b63264d50570c386682d8c9939413c268e0601f90b0601e4ca8601e08b1640c03c074c0758074806509950c03c993a813244d30601e05c6024c02b40a71640c03c074c58d0c03c074806509950c03c993a813242d30601e02b6024c02b40a40d8c036c096c9939413c6054a04b64c9ca09e6264e504f0cc4c180780b5ca981807808b00b4a34a1807a54ac82a941562c8180781528169816a8b1a18078d1a682d8c0b4a54c0c03c9c60c03c078c096c0494078c0974096818806ed2a818078b174826989939413c28d1d209a6264f10490ac2c1807932a180782202e302e5264d50570ac8c18078135aa581807808a8134832c590300f32656056901492c8c1807831c590300f162d6056901490b8c1807831a344d05b181a951a330274952c0c03e6260c03c1481a92346b02b4a54c0c03d1c60c03c18d1a2c82a9403780b8c0b949935415c30cb0601e4ca8601e0880d499340c03d52c0c03e1a60c03c05681481a932681807aa5818078b4c180780ad029264e504f19326702d48074952c0c03ce260c03c1483202e32702e02bc4c9e20925025c01a600da (by decide +kernel)

private def split763 := drop split760
private def state764 := pick split763
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch765 : Closed state764 :=
  part state764 0x254a702d4ca955815a51629c0b532a56604e91a381807e22c1807821016b2a55605690135952b302748045405b8a95c8122588b0601e0841500b5952ab02b54190135952b302758045405b8a95c8122434b0601e0840d4c03ac09aca959813a6052a04d654acc09d62a56604e94a4c180780adca981807809300ad234a1807a346d02a5414e2c81807814a817181728b1a18078b16702d4c0b8654c0c03cac60c03c074c09ac0454074c09b409a4190076d2a818078d1b502658a959813a4952d409962a57204892a2c180782102d302d52a55605692a8c1807812daa5818078092812d031c590300f3265505708150aa8c1807832c590300f1a355057081508d8c1807832a344e05a981b0d1a328278552c0c03e5260c03c1501b0a54aa82b8654c0c03d2c60c03c1951a2d02a5403b80b4c0b54a955815a514b0601e0840d859340c03d52c0c03e2a60c03c05a41501b0b2681807aa5818078d4c180780b482a2a56604e9952a682d84078552c0c03cd260c03c1503102d32802e02dc54ae40915026c019600e9 (by decide +kernel)

private def split766 := drop split763
private def state767 := pick split766
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch768 : Closed state767 :=
  part state767 0x2346682d84c995415c30e19a0b613266504f09a381807e42c1807822026b3266604e98b1a18079933302748189933502650c99a81324084056c0570c996415480c410809300ad02903614a94e05a91932b02b4a2c53816a464ccc09d23470300fc458300f0434aa0601e03c2a54e209210440880a5005acc995815aa05c2c9a0601f264e20921044088065009acc999813ac08868dc8122a088110d1b90245868dc8122434b0601e0840d4b0e1b012ed1530601f0d30601e0c29260c03c6a60c03cc999813a66930601e069664ce808f6326740479821a498300f3498300f0431530601e3530601e64ccc09d23898300f3498300f010e034ba898300fa498300f2902e031c64ce808f5028c0176010d (by decide +kernel)

private def split769 := drop split766
private def state770 := pick split769
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch771 : Closed state770 :=
  part state770 0x58b641542c58aa0ae164d0300f870d90550b1638824866160c03c1100f180f300f0a32c1807822a550300f52a6604e90089232c1807821a550300f162e604e900890b2c180782162c550571b162702d500b48e460c03c1881694387302748d1c0c03e1960c03c10b16388249805700a8468d681524c58ac0ad264d0300f8b15a0549316390244a5160c03c1080e980eb254b3027492960c03c10d2a81807a95328278404852960c03c1152a818078d1b28278404846960c03c113162b02b4c0b870e19413c268e0601e94b0601e0880b862c59413c268e0601f14b0601e0898b1c8122c02d805254870601ec870601f1470601e9470601ec58e409129858300f9458300f9325c0539b163a023cf1160c03d9460c03d5460c03c05cd1c60c03c14813980e702101cb (by decide +kernel)

private def split772 := drop split769
private def state773 := pick split772
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch774 : Closed state773 :=
  part state773 0x52a818078b174826868d19413c28d1d209a1a34710490ac2c180782202e302e502e18658300f045264ac0ad264d0300f01128658300f0422c5ac0ad264d0300f01121658300f043468ca09e3a344e05aa00e91c4c1807829468d6056900e91a381807a32c1807821a34710492812e00d0d2a818078d1b50264a8d19813a4952d40992a347204892a2c180782102d302d58b1560569452c1807821932550570b26818078090c52c18078221a3550570b268180780908d2c1807822a346604e982a01e13470300f8a58300f044952aa0ae101e13470300f4a58300f045468e40915026c0192a438300f6438300f8a38300fa34720489341c1807b21c1807831028da34740479821a838300fa438300fa838300fa438300f0274018e018c52a78045aa51c1807a31c180782802cb (by decide +kernel)

private def split775 := drop split772
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch759 : Closed state758 :=
  divide state758 32 (by decide +kernel)
    (step split760 branch762
    (step split763 branch765
    (step split766 branch768
    (step split769 branch771
    (step split772 branch774
    (endFork split775 (by decide +kernel)))))))

private def split776 := drop split757
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch756 : Closed start57 :=
  divide start57 188 (by decide +kernel)
    (step split757 branch759
    (endFork split776 (by decide +kernel)))

private def start58 := initial [1,6,27,27]
private def split778 := fork start58 282
private def state779 := pick split778
private def split781 := fork state779 16
private def state782 := pick split781
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch783 : Closed state782 :=
  part state782 0xc81c300f (by decide +kernel)

private def split784 := drop split781
private def state785 := pick split784
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch786 : Closed state785 :=
  part state785 0x62c8180781360d1b50265006580a5403b868da813254930601f4aa0601e02b8024c02b48d28601e8d1ac0ad50538b20601e015a02d8346b40a940295019600ed1a35a0549328c1807b2681807812e0092812d438a1807c38730275818e2c81807d2a81807b2681807e2c81807e2c8180780eb00928093234a1807a346b02b5404846960c03c03a403a4a959813ac01d201d254acc09d62a556056a82200ae00a9 (by decide +kernel)

private def split787 := drop split784
private def state788 := pick split787
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch789 : Closed state788 :=
  part state788 0xc590300f026b2a56604e9952b30274a5260c03c056e54c0c03c049805691a50c03d1a368152a0a71640c03c03b405aca955815a654aac0ad25518300f025b54b0300f0125025a8714300f870ea04cb031c590300f9530300f54b0300fc590300fc590300f0196012501264694300f468da054a8090951c180781a00ee00e9 (by decide +kernel)

private def split790 := drop split787
private def state791 := pick split790
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch792 : Closed state791 :=
  part state791 0x62c81807c58ab02b4d2a59813a4a960601f4930601e8d28601e0a69540c03c078c0798078404951a50c03d2a5c4124294b0601e0880b4c05af1640c03d9340c03e2c5681528952d409929498300f4694300f0538b20601ec9a0601ea960601f4930601e8d28601e0a54a968152805a602d92a60601e0348034c0342024a8d28601e952e209214a38300f0352a60601e088048690e0c03c0d3162b02b4c05b00a511a50c03c05b818b1639024591a50c03d2a564154a952b20aa1c590300f01a14a96604e9a54b30274952c0c03cd260c03d1a50c03c149a381807a51c180781a0169 (by decide +kernel)

private def split793 := drop split790
private def state794 := pick split793
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch795 : Closed state794 :=
  part state794 0xc590300f8b15605694a981807b28c1807c38a180783102e302e502e164d0300f8714300f01268b1710490c52c180782201d3026bc590300fa550300f8b15a05492a8c1807c38a1807831c590300fa550300f9530300f6518300f8714300f063264d4099401d3026c02a402a502a154b0300f8714300f01268b1710490c51c180781a044a960601e0242c870601e06a8d19813a604d803298b20601e05a52a60601e6a30601f0e28601e0c61c50c03c09b68d1c8122b0e28601f162d209a68b16904d09a381807c51c180781a0269 (by decide +kernel)

private def split796 := drop split793
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch780 : Closed state779 :=
  divide state779 16 (by decide +kernel)
    (step split781 branch783
    (step split784 branch786
    (step split787 branch789
    (step split790 branch792
    (step split793 branch795
    (endFork split796 (by decide +kernel)))))))

private def split797 := drop split778
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch777 : Closed start58 :=
  divide start58 282 (by decide +kernel)
    (step split778 branch780
    (endFork split797 (by decide +kernel)))

private def start59 := initial [1,6,27,29]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch798 : Closed start59 :=
  part start59 0xc590300f0129011a (by decide +kernel)

private def start60 := initial [1,6,27,30]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch799 : Closed start60 :=
  part start60 0x18b20601e05a40524ca30601f0e28601e0c70e19813a604d78b20601e05a40524aa30601f0e28601e0c418e1c330274c09b30e1a813298b20601f870ac0ad2c385a05491a8c1807c38a18078310269c590300f01d20192a498300f4694300f053870ac0ad3016bc590300f01d201929498300f4694300f0520a70e15815a602d9870b40a94c590300f063870cc09d3c386604e9031c386a04ca61c3502648d260c03d1a50c03c1480b4e2c8180780e94a4c180780ad02901d29498300f4694300f053870b40a95c590300f00ed02d25518300f025a0638b20601e00e602d9870b40a9500ee02d25518300f8714300f0638b20601e04d802d9870b40a9500eec386a04cb0074e2c8180780c9524c180780ad0290192a498300f4694300f053870ac0ad5c590300f00ad02926518300f025a0638b20601e00e802d7870ac0ad500ae02926518300f8714300f0638b20601e04d602d7870ac0ad500aec386604eb0054e40e18078100135011a (by decide +kernel)

private def start61 := initial [1,6,27,43]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch800 : Closed start61 :=
  part start61 0x62c81807d2a81807c58ad02a4868d681524d038601e04254c0c03c06840485a0e0c03c68d68152806a9540c03e54c0c03c0684d1c0c03da0e0c03c68d68152806805b254c0c03c0684048528e0c03c02a40d52a8180781a034c58e40916016c02949530300f01a101216838300f1a35a054a81a9530300f01a101212a38300f00a903406a9540c03ca95c8122c02d8052b8b20601f2a60601ea960601f8b20601e024c02425470601f8b20601f4aa0601e015c015206803b40a499460c03d5460c03cd460c03c09a52c60c03cac60c03c6c60c03ea070c03c080152010870d90550b41c1807e2c81807d2a81807b2681807805481a025ba550300f8714300f016900e900a9581c300f0210e28601e02d24ca8601e0152b038601e04006929540c03c08010a346504f18100204c9ca09e301a4025cc590300f8714300f016900e900a9381c300f0200400861c328278c08010c386904d2012ec38a1807a34a1807e2c81807814ac38750265803a71640c03e9540c03c075802a4e070c03c080092812d031019a011a (by decide +kernel)

private def start62 := initial [1,6,27,45]
private def split802 := fork start62 282
private def state803 := pick split802
private def split805 := fork state803 425
private def state806 := pick split805
private def split808 := fork state806 48
private def state809 := pick split808
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch810 : Closed state809 :=
  part state809 0x18b20601ec9a0601f0e28601e032d0e1d409928698300fa550300f015c015a05204b74aa0601eb0b0601e01d24ca8601e54ad209a40458b20601ec9a0601ea960601f0d30601f4aa0601e02b802b40a409731640c03f1640c03e1c50c03c075a1c39813a50e28601e032d0e1d409923898300f0525405c078d1a3a4134804bb4aa0601e04ba04bb0e1b20aa4015e0125025a (by decide +kernel)

private def split811 := drop split808
private def state812 := pick split811
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch813 : Closed state812 :=
  part state812 0x14aa0601ec9a0601e024d162e209218a58300fc590300f00ed00e904404d74aa0601f4aa0601e03c20242a8b0601e088ac0be2c81807814a807700ca52a81807d2a81807b26818078090aa2c180782200ee00ee2a56604e980ca013652a81807c9939024562c59413cd162ca09e13470300f8a58300fc590300f029500ee00e9c590300f00ed00ee00e92a572048a8220269 (by decide +kernel)

private def split814 := drop split811
private def state815 := pick split814
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch816 : Closed state815 :=
  part state815 0x31640c03c065a4c9a813252930601e8d1ca09e10538b20601e032d264d409921698300fa550300f015c0126015a05203c34aa0601ec9a0601e024d264e209212a56604e9022a550300f64d0300f0126932710490e2c81807807680cb007482201d2c858300f028c (by decide +kernel)

private def split817 := drop split814
private def state818 := pick split817
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch819 : Closed state818 :=
  part state818 0x18b20601f468cc09d6a498300fa550300f015c0126015a468e904d0829a550300f03c3020601e601d601cb0598b20601e00e600e7468b40a9500ee0192a438300f02cb (by decide +kernel)

private def split820 := drop split817
private def state821 := pick split820
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch822 : Closed state821 :=
  part state821 0x18b20601e0786040c03cc03ac03960b29540c03c01cc01cf0e164154802bc02434aa0601f870ca09e63470300fc858300fc590300f00ed019600e92a5720489022a438300f034b (by decide +kernel)

private def split823 := drop split820
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch807 : Closed state806 :=
  divide state806 48 (by decide +kernel)
    (step split808 branch810
    (step split811 branch813
    (step split814 branch816
    (step split817 branch819
    (step split820 branch822
    (endFork split823 (by decide +kernel)))))))

private def split824 := drop split805
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch804 : Closed state803 :=
  divide state803 425 (by decide +kernel)
    (step split805 branch807
    (endFork split824 (by decide +kernel)))

private def split825 := drop split802
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch801 : Closed start62 :=
  divide start62 282 (by decide +kernel)
    (step split802 branch804
    (endFork split825 (by decide +kernel)))

private def start63 := initial [1,6,27,46]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch826 : Closed start63 :=
  part start63 0x170b26818078090c52c1807822a346604e98135e2c81807c58ab02b4a8d1681524aa30601f0e28601e0c418b26818078090aa2c1807822a346604e9813662c81807d2a8180781491a8c1807c38a18078318714300f01e6a346504f09a381807c52c1807822a3472048a8134d2a8180780f08090ac2c1807822a550300f01e101214a58300f04405a602d605c3468ca09e101219458300f0440898b15815a602d9468b40a944694300f02e54a955057080f180f351a3282784d1c0c03d2960c03c11234a18078172a54aa82b861c50c03c079a8d19413c268e0601f14b0601e08a8d1c8122c02d38b20601e0786060a05c205a4040d468ca09e101d20121a347204894a2c1807802602c02d3a3472048b00b651a2d02a571640c03c03b40b4ca955815a4aa30601e04b6a960601e024a04b40c71640c03c01300c140a3008180630013001cc160169d1a390245805b28d168152a01dc01d38b20601f870ac0ad562c56056aa346b02b541452a8180780f080908d2c180780748220440529468e40916016b02d5c590300f00ad02926518300f025a0638b20601e088114992b02b5402b80a499460c03e1c50c03c18e2c81807822045162ac0ad500aea346604eb0054e40e180781001b4011a (by decide +kernel)

private def start64 := initial [1,6,27,57]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch827 : Closed start64 :=
  part start64 0x328c1807aa8c18079a8c18078134a58c1807958c18078d8c1807e40e1807810020e011a (by decide +kernel)

private def start65 := initial [1,6,27,58]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch828 : Closed start65 :=
  part start65 0x18b20601e0543162d209a101214a38300f0340543162d209a13470300f4a38300f03402d7162ac0ad3a550300f01e101211a58300f00e90458b20601f4aa0601ec9a0601e024234b0601e01d208802b41162c8180782200ad0458b20601e08802b405ae2c55815ab162ac0ad202e18b16504f08090a52c1807822034015b162ac0ad302e18b16504f09a381807a52c1807822016c8b15a054a4a98180780d08090951c1807805481ac590300f9530300f54b0300f01212a38300f00a903401da0680b4c0d00b662c81807ca981807aa5818078090a51c1807805481a00ed8b15a054ac58ad02a499460c03d1c60c03c9c60c03c0a856460c03ce460c03e28e0c03c6c60c03c0d438a18078310212011a (by decide +kernel)

private def start66 := initial [1,6,27,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch829 : Closed start66 :=
  part start66 0x8714300fc590300f8714300f870e604e9438a1807c38750264a1a60c03d1a50c03c14e2c81807c38a1807c38730274a5260c03c05691a50c03d1a368152a0a71640c03c03b40d2c072c063005a405681462c81807803980b651a2d02a5403ba1c50c03e1c3a8132c01d38b20601f0e28601e032d0e1d40992a498300f015a4694300f468d6056a829c590300f00ad034b01cb018c0169015a0518b20601e00e802d7264ac0ad500ae8714300f870e604eb0054e40e18078100221011a (by decide +kernel)

private def start67 := initial [1,6,27,99]
private def split831 := fork start67 282
private def state832 := pick split831
private def split834 := fork state832 858
private def state835 := pick split834
private def split837 := fork state835 16
private def state838 := pick split837
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch839 : Closed state838 :=
  part state838 0x381c300f (by decide +kernel)

private def split840 := drop split837
private def state841 := pick split840
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch842 : Closed state841 :=
  part state841 0xc590300f0384030593256056a81031932b02b5401cc0e100c140a840a480a301982b02943470300f016b02d5c590300f00ad03840305020652a6604eb193330275801cc0e1008180684064806301583301943470300f026b01d6c590300f007393256056ac58ab02b54075801d009ad4a99813ac02d604d6952cc09d602d500ae00a9 (by decide +kernel)

private def split843 := drop split840
private def state844 := pick split843
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch845 : Closed state844 :=
  part state844 0xc590300f03c30305a345a054a81031932d02a5401d00f0c0c140b840b480b2c1a02c02d33470300f016c0295c590300f00ed03c30305020662c6a04cb193350265801d00f0c081807840748072c1603401d33470300f026c0196c590300f0074a345a054ac58ad02a54065801cc09b18b1a8132c02d804d8952d40996029500ee00e9 (by decide +kernel)

private def split846 := drop split843
private def state847 := pick split846
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch848 : Closed state847 :=
  part state847 0x3c30384c3856056981033162b02b4c01d40f0c081807840748072c16016980b581e181c261c2d02a5008194a968152800ea00eaa54b40a9402d3016c0384020601a10192018c05600ecc58ac0ad3016c02943470300f0169 (by decide +kernel)

private def split849 := drop split846
private def state850 := pick split849
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch851 : Closed state850 :=
  part state850 0x3c30384c386604e98182d1a330274c01d80f0c0c140b840b480b2c1a00e9813581e181c261c35026500c164c9a8132800ec00ed264d4099401d3026c0384030502a10292028c06600eb468cc09d3026c01943470300f0269 (by decide +kernel)

private def split852 := drop split849
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch836 : Closed state835 :=
  divide state835 16 (by decide +kernel)
    (step split837 branch839
    (step split840 branch842
    (step split843 branch845
    (step split846 branch848
    (step split849 branch851
    (endFork split852 (by decide +kernel)))))))

private def split853 := drop split834
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch833 : Closed state832 :=
  divide state832 858 (by decide +kernel)
    (step split834 branch836
    (endFork split853 (by decide +kernel)))

private def split854 := drop split831
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch830 : Closed start67 :=
  divide start67 282 (by decide +kernel)
    (step split831 branch833
    (endFork split854 (by decide +kernel)))

private def start68 := initial [1,6,27,101]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch855 : Closed start68 :=
  part start68 0x31640c03c074c58d0c03c58b9813a405ca05c2c9a0601e68e0601f90b0601f8b20601e03a6015c54acc09d2c590300f00ed00e90458b20601f4aa0601f2a60601eca30601e04b40c59340c03e6160c03ca956415420880a94993a813284ca8601e4c9d4099202a154b0300f3470300fc838300fc590300f00ad0440152346d4099400a9c590300f029500ee0638b20601e052a01dc346d409961a36a04c901a3498300f01a401a6468e904d0d41c180780548b1a18078d1aa82b8c0d00ad80f180f323472827866160c03c03a49950c03ca9564154808b1640c03e9540c03e54c0c03d1c60c03c096c069009681880ae1a38180780ad0290369011a (by decide +kernel)

private def start69 := initial [1,6,27,102]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch856 : Closed start69 :=
  part start69 0x5c2c9a0601e024314b0601e088c999813a604d60542a960601e02431470601e0680d193330274c09b0c99a813288d1e4091532659055231639024551a3c8122a64cb20aa5326590550c38a1807d1a39024561c50c03cc99a4134c64cd209a13470300f8a38300f03404d34aa0601e03c2024294b0601e088c995815a602d72a60601e034202429470601e0680d1932b02b4c05b0c996815288d28601ec58e409164694300f3265905529932c82a861c3c8122c64cd209a4a3472048b4387902458c99a4134c64cd209a13470300f4a38300f03402d38b20601f2a60601e034202425470601e06a54c0c03c0684048528e0c03c0d1932d02a571640c03c03b40a8552c0c03c0484a8e0c03c0d62c81807ca981807aa5818078090951c180781a00ee02a154b0300f01218a38300f0358b20601f2a60601ea960601e02431470601e06803b8c99a8132c01d38b20601f4aa0601e03c2024234b0601e01d208811014a0d1b90245805acc995815ab8b20601e015a05c2c9a0601e024234b0601e01d208b1640c03c1102232656056a805702201941a372048a8135e2c8180782204464cac0ad500ae3266604eb0054e40e18078100373011a (by decide +kernel)

private def start70 := initial [1,6,27,105]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch857 : Closed start70 :=
  part start70 0xc858300f038c011a (by decide +kernel)

private def start71 := initial [1,6,27,106]
private def split859 := fork start71 282
private def state860 := pick split859
private def split862 := fork state860 914
private def state863 := pick split862
private def split865 := fork state863 40
private def state866 := pick split865
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch867 : Closed state866 :=
  part state866 0xd2132a1807952b482686a0e0c03c02a458d0c03c68d5415c6068056c0d2c0b2c0a3009a4096818030060c58aa0ae3015c2654300f2a559055262c8180781e1810300f080e900e582c0580b30e15415c60d09950c03ca9564154802bc5805c0b8c0a900578057805791a39413c602bc4ca8601e54ad209a4025d0126015a (by decide +kernel)

private def split868 := drop split865
private def state869 := pick split868
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch870 : Closed state869 :=
  part state869 0x2a12a56904d08090d21c180781a0618b20601e03ac015a54aac0ad3016b9530300f01a42654300f01a101254a9710490a51c1807e2c818078057005481a9530300f2a56904d08090d21c180781a0618b20601e03ac015a54aac0ad3016c02a101a13470300f4a38300f00a903406802b4a955815a72a60601e034268e0601e9470601e015206805b80d016981a016e034015c54acc09d302a154b0300f3470300f8a38300f00a903404da54ae409160169 (by decide +kernel)

private def split871 := drop split868
private def state872 := pick split871
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch873 : Closed state872 :=
  part state872 0x4ca8601e54ab20aa154b0300f870d50570a953882486a0e0c03c68d5415c20689950c03ca9564154203484ca8601e0342024aa54e20921a838300f1634300f03405c206980596051804d204b40c31640c03c01d009aca959813ac015a54aac0ad2c858300f018c (by decide +kernel)

private def split874 := drop split871
private def state875 := pick split874
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch876 : Closed state875 :=
  part state875 0x9950c03ca956415432a60601e04b854ad209a42654300f2a56904d0812eb1638824958b1c412438b20601e54aac0ad500ae00ae2a56604eb005481a2a38300f01cb (by decide +kernel)

private def split877 := drop split874
private def state878 := pick split877
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch879 : Closed state878 :=
  part state878 0x62c8180781e181828172816a816583400740073c386504f182c2654300f2a56904d2012e8090815280d09a381807805481a034015c54acc09d302a554b0300f3470300f00a903404da54ae409122a38300f034b (by decide +kernel)

private def split880 := drop split877
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch864 : Closed state863 :=
  divide state863 40 (by decide +kernel)
    (step split865 branch867
    (step split868 branch870
    (step split871 branch873
    (step split874 branch876
    (step split877 branch879
    (endFork split880 (by decide +kernel)))))))

private def split881 := drop split862
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch861 : Closed state860 :=
  divide state860 914 (by decide +kernel)
    (step split862 branch864
    (endFork split881 (by decide +kernel)))

private def split882 := drop split859
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch858 : Closed start71 :=
  divide start71 282 (by decide +kernel)
    (step split859 branch861
    (endFork split882 (by decide +kernel)))

private def start72 := initial [1,6,27,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch883 : Closed start72 :=
  part start72 0x62c81807c58ab02b489936815244e30601f0e28601e0c71640c03c05a4110135a54b30274d2a59813a58b20601e05a60528aa30601f0e28601e0c4993a813284c9d409922698300f4694300f0524ca8601f8b20601e03284ca8601e4c9d40992a498300f015a4694300f468d6056a829c590300f00ad02942654300f264da0549328c1807812d438a1807c38730275818e2c81807d2a81807b26818078092816a93278824846960c03c9950c03c1100570054e40e180781003a1011a (by decide +kernel)

private def start73 := initial [1,6,27,120]
private def split885 := fork start73 282
private def state886 := pick split885
private def split888 := fork state886 16
private def state889 := pick split888
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch890 : Closed state889 :=
  part state889 0xc81c300f (by decide +kernel)

private def split891 := drop split888
private def state892 := pick split891
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch893 : Closed state892 :=
  part state892 0x62c8180781360d1b50265006580a5403b868da813254930601f4aa0601e02b8024c02b48d28601e8d1ac0ad50538b20601e015a02d8346b40a940295019600ed1a35a0549328c1807b2681807812e0092812d438a1807c38730275818e2c81807d2a81807b2681807e2c81807e2c8180780eb00928093234a1807a346b02b5404846960c03c03a403a4a959813ac01d201d254acc09d62a556056a82200ae00a9 (by decide +kernel)

private def split894 := drop split891
private def state895 := pick split894
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch896 : Closed state895 :=
  part state895 0xc590300f026b2a56604e9952b30274a5260c03c056e54c0c03c049805691a50c03d1a368152a0a71640c03c03b405aca955815a654aac0ad25518300f025b54b0300f0125025a8714300f870ea04cb031c590300f9530300f54b0300fc590300fc590300f0196012501264694300f468da054a8090951c180781a00ee00e9 (by decide +kernel)

private def split897 := drop split894
private def state898 := pick split897
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch899 : Closed state898 :=
  part state898 0x62c81807c58ab02b4d2a59813a4a960601f4930601e8d28601e0a69540c03c078c0798078404951a50c03d2a5c4124294b0601e0880b4c05af1640c03d9340c03e2c5681528952d409929498300f4694300f0538b20601ec9a0601ea960601f4930601e8d28601e0a54a968152805a602d92a60601e0348034c0342024a8d28601e952e209214a38300f0352a60601e088048690e0c03c0d3162b02b4c05b00a511a50c03c05b818b1639024591a50c03d2a564154a952b20aa1c590300f01a14a96604e9a54b30274952c0c03cd260c03d1a50c03c149a381807a51c180781a0169 (by decide +kernel)

private def split900 := drop split897
private def state901 := pick split900
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch902 : Closed state901 :=
  part state901 0xc590300f8b15605694a981807b28c1807c38a180783102e302e502e164d0300f8714300f01268b1710490c52c180782201d3026bc590300fa550300f8b15a05492a8c1807c38a1807831c590300fa550300f9530300f6518300f8714300f063264d4099401d3026c02a402a502a154b0300f8714300f01268b1710490c51c180781a044a960601e0242c870601e06a8d19813a604d803298b20601e05a52a60601e6a30601f0e28601e0c61c50c03c09b68d1c8122b0e28601f162d209a68b16904d09a381807c51c180781a0269 (by decide +kernel)

private def split903 := drop split900
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch887 : Closed state886 :=
  divide state886 16 (by decide +kernel)
    (step split888 branch890
    (step split891 branch893
    (step split894 branch896
    (step split897 branch899
    (step split900 branch902
    (endFork split903 (by decide +kernel)))))))

private def split904 := drop split885
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch884 : Closed start73 :=
  divide start73 282 (by decide +kernel)
    (step split885 branch887
    (endFork split904 (by decide +kernel)))

private def start74 := initial [1,6,30,30]
private def split906 := fork start74 309
private def state907 := pick split906
private def split909 := fork state907 8
private def state910 := pick split909
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch911 : Closed state910 :=
  part state910 0x31070c03d9070c03d5070c03f1070c03e9260c03e5260c03c05d30e1b012e7870b80a749898300f9498300f017601cba898300fa498300f0176018cc385c053ae1c2e029ce1a60c03c18d40e1807cc0e18079c0e180780ad029 (by decide +kernel)

private def split912 := drop split909
private def state913 := pick split912
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch914 : Closed state913 :=
  part state913 0x28d13416c8c589a0b642a54d05b2020c590300f02d202921718300f8714300f0638b20601e03a403242d30601e8d28601e0a71640c03c03b4065803a458d0c03c0862c8180781690149138c1807c38a1807831c590300f01d201922698300f4694300f0524ca8601e2c68601e0400d90027006900861c3482686a260c03e9540c03c05b005b805a41500d2010c386904d0d44c1807a34a180782ac38550572e2c8180780e961c350264aa260c03c1483101692654300f1634300f020a549a0b640628d28601e01d22c68601e04018a34a1807932a18078b1a1807810468cd05b261c2a82b9402740a900861c2c82a85a460c03d9340c03c09b009b409a41962c81807816961c2d02a49a460c03c1881348292654300f1634300f0212649a0b64035264d0300fc386a04c9544c180782902694694300f0622c68601e0430e15415ca013d0e28601e2c59c0b5264d0300f8714300fc386a04c9434c1807a34a1807829035300eb05206a601da04b70e28601f870d4099600e91634300f021870ca09e6009a (by decide +kernel)

private def split915 := drop split912
private def state916 := pick split915
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch917 : Closed state916 :=
  part state916 0x4992682d8d4a93416c63469a0b630318b20601e05a405244e30601f0e28601e0c71640c03c074806489a60c03d1a50c03c14932a1807e2c81807805680eb0054810036300db01e3c386504f0cc4c180780b5ca98180780b700b482a01e3c386504f0cc4c1807a34a180782ac38590552b162682d8d1a33416c7870b20aa5c590300fc386604e900c94c4c18078290628d28601e4ca8601e01520430e164154a06c601ba05c7870aa0ae15918300f026b54b0300f026d02690658b20601f870ac0ad202925918300f0634689a0b630352c386604e92a581807cc4c180782902694694300f2654300f0620430e164154a01bd0e28601e4c99c0b528714300fc386604e92a581807c34c1807a34a18078292654300f035400ac05206a8015a04b90e28601f870cc09d600a9021870d209a600da (by decide +kernel)

private def split918 := drop split915
private def state919 := pick split918
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch920 : Closed state919 :=
  part state919 0x1a952a818078149238c1807c38a18078314694300f03530295c386a04cb0074805652a8180780eb0054810c3855057180ad81a901694a981807a38c1807c38a18078314694300f03539530300f019600e900ac02d5c386604eb00548100352a550300f9530300f4718300f025a063870aa0ae3015cc385905522346682d84e460c03c074c09ac09b009b00650d1c0c03c09a41900e9e1c3502650d1c0c03c09a51a50c03c03ac0a570e1a8132c01d201594aa0601e03ac01520430e15415c604d6032868e0601e04d28d28601e01d72a60601e032c01d2015805ab870cc09d600a9021870b20aa4015e015a (by decide +kernel)

private def split921 := drop split918
private def state922 := pick split921
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch923 : Closed state922 :=
  part state922 0x35300ac035264d0300f8714300f0196c386a04c9434c1807829c386504f1812d81a9805601a9438a180780eb61c330274952c0c03e1a60c03c1481a932681807aa581807c34c1807829c386504f1812e61c34826921c33416c27130601e05a602d602d802d8052868e0601e02d20aa4c93816a601592649c0b5264d0300f8714300f0196c386a04c91c4c1807829c386504f1d1a2702d4c02b28d13816a50e28601e03ad870cc09d254b0300f3898300f053870d209a4025d025a (by decide +kernel)

private def split924 := drop split921
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch908 : Closed state907 :=
  divide state907 8 (by decide +kernel)
    (step split909 branch911
    (step split912 branch914
    (step split915 branch917
    (step split918 branch920
    (step split921 branch923
    (endFork split924 (by decide +kernel)))))))

private def split925 := drop split906
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch905 : Closed start74 :=
  divide start74 309 (by decide +kernel)
    (step split906 branch908
    (endFork split925 (by decide +kernel)))

private def start75 := initial [1,6,30,46]
private def split927 := fork start75 309
private def state928 := pick split927
private def split930 := fork state928 436
private def state931 := pick split930
private def split933 := fork state931 8
private def state934 := pick split933
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch935 : Closed state934 :=
  part state934 0x31070c03e9070c03e5070c03e6070c03e5070c03c0630072f0e17014e99038601f8838601e03960319870b80a75010dc385c0539b40e1807ac0e18079c0e1807812d031 (by decide +kernel)

private def split936 := drop split933
private def state937 := pick split936
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch938 : Closed state937 :=
  part state937 0x31016900e91634300f0200c405a49950c03c58d0c03c0851a2682d9002701880b480748b1a18078100628d28601e01d22c68601e0430e15415ca0c40861c2a82b9408010c38550572d1a2682d9002740a85a460c03c09a4190310214689a0b640620430e15415ca013d0e28601e05a7870b40a94025b0169035300ed025b00e91634300f021870ca09e6009a (by decide +kernel)

private def split939 := drop split936
private def state940 := pick split939
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch941 : Closed state940 :=
  part state940 0x3101692654300f00a90214689a0b6300db06202d24ca8601e015204018a34a1807932a18078054810c38590552831021870b20aa5a344d05b1806e8171e1c2a82b856460c03c09ad52c0c03c09b409a419013480b4932a18078054810a344d05b1813480b4932a1807805481002694694300f2654300f00a9021870b20aa500de00da (by decide +kernel)

private def split942 := drop split939
private def state943 := pick split942
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch944 : Closed state943 :=
  part state943 0x18a34a180780748054810c3855057180ad8314694300f00e900a90200c70e15415c602b9870b20aa4a344d05b09c8c1807813581361a381807813483202694694300f00e900a9021870aa0ae302694694300f00e900a9021870b20aa4015e015a (by decide +kernel)

private def split945 := drop split942
private def state946 := pick split945
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch947 : Closed state946 :=
  part state946 0x10e28601e02d201d201520430e19413c604b70e28601e02d6052802dc02d206a6052aa960601e01d20158015a03ac01520421c50c03c05a403a402a40861c328278c09721c50c03c0b4c0a50d1c0c03c05a403ac0a5403b803a402b00b54075802a408438a180780b480748054810c386504f1c38a180780b5814a1a38180780b48075814aaa58180780748056005680eb0054810025d025a (by decide +kernel)

private def split948 := drop split945
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch932 : Closed state931 :=
  divide state931 8 (by decide +kernel)
    (step split933 branch935
    (step split936 branch938
    (step split939 branch941
    (step split942 branch944
    (step split945 branch947
    (endFork split948 (by decide +kernel)))))))

private def split949 := drop split930
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch929 : Closed state928 :=
  divide state928 436 (by decide +kernel)
    (step split930 branch932
    (endFork split949 (by decide +kernel)))

private def split950 := drop split927
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch926 : Closed start75 :=
  divide start75 309 (by decide +kernel)
    (step split927 branch929
    (endFork split950 (by decide +kernel)))

private def start76 := initial [1,6,30,57]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch951 : Closed start76 :=
  part start76 0x6918300f5918300f3918300f025a4718300f2718300f1718300fc41c300f641c300f541c300f581c300f541c300f028c02cbc386c04ba2c0e1807aa0e180783302cb681c300f641c300f007b028cc386c04bb61c36025cd1c60c03c14808020e0135 (by decide +kernel)

private def start77 := initial [1,6,30,58]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch952 : Closed start77 :=
  part start77 0x21c50c03c0d4a9540c03c0a491c60c03e1c50c03c18e1c2a82b8c056c0d480b4a54c0c03d1c60c03e1c50c03c18831c3855057180ae61c2c82a922c53816a601591629c0b524694300f02d5c38560569234a1807814ae1c2d02a48e460c03e1c50c03c18c58a702d4a9540c03c0a48e460c03e1c50c03c18e1c2a82b8e2c53816a405a52a60601e7230601f0e28601e0c70e164154802bc02b58b20601e05a405246a30601f0e28601e0c71640c03c0b480a489c60c03e1c50c03c1881b1806d80f0cc4c180780b482a01e19898300f4694300f055870b20aa5c590300f02d29530300f3518300f8714300f0638b20601e05a52a60601e4e30601f0e28601e0c40d8c03740d4b0e15815a40524b230601e0c418d1a2682d8c18831c38590552806f438a1807e1c3482698036b1640c03c0b4c58d0c03f0e15815a4052806c805242e30601f0e28601e0c402700686a260c03c05a41500d0d44c1807a34a180782ac38550572e2c81807d2a81807814a01b201490b8c1807c38a1807831009d035202d2c385a0549348c18078310620c64c93416c80c418e1c2a82b94027a1c50c03f0e19413cc01358838601f4838601f2838601f9038601ed230601eb230601f1530601e9630601e0aa1c50c03c1880802120135 (by decide +kernel)

private def start78 := initial [1,6,30,102]
private def split954 := fork start78 309
private def state955 := pick split954
private def split957 := fork state955 883
private def state958 := pick split957
private def split960 := fork state958 8
private def state961 := pick split960
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch962 : Closed state961 :=
  part state961 0x31070c03e9070c03d9070c03c02a72070c03ea070c03da070c03c0268c991c178600f8b038601ea838601f5038601f4838601e078603180af1070c03e5070c03d5070c03c03a72070c03e6070c03d6070c03c0368c992c170800fac838601ea838601e6838601e04d2d038601eb038601e7038601e04b5870c60a06007b (by decide +kernel)

private def split963 := drop split960
private def state964 := pick split963
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch965 : Closed state964 :=
  part state964 0xe980ca013681348169814a00b700b4e2c81807807680cb00748b1a1807810009c0269016900e91634300f02004d28d28601e01d22c68601e0430e15415ca04d202d201d22c68601e04009a51a50c03c03a458d0c03c0861c2a82b94027409a405a403a458d0c03c08013480b480748b1a18078100200430e15415ca013d0e28601e05a7870b40a94025b016900eb00ed019600e91634300f021870ca09e6009a (by decide +kernel)

private def split966 := drop split963
private def state967 := pick split966
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch968 : Closed state967 :=
  part state967 0x74c065009b409a40b4c0a5005b805a49950c03f1640c03c02b4075802a408006d813480b4932a1807805481002694694300f2654300f00a9021870b20aa5026901692654300f00a902004d28d28601e4ca8601e01520430e164154a01ba04d202d24ca8601e015204009a405a49950c03c02a408010021870b20aa500de8714300f016b0294025c01692654300f00ac00ad01d600a9021870d209a600da (by decide +kernel)

private def split969 := drop split966
private def state970 := pick split969
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch971 : Closed state970 :=
  part state970 0x134a34a180780748054810c3855057180ad8134a34a180780748054810021870aa0ae3015cc3859055200e980ca1a3818078134a34a18078075814a80cb00748056016a80eb005481002694694300f00e900a9021870aa0ae302694694300f00e900a9021870b20aa4015e015a (by decide +kernel)

private def split972 := drop split969
private def state973 := pick split972
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch974 : Closed state973 :=
  part state973 0x438a180780b480748054810c386504f1812dc38a180780b480748054810021870ca09e3025cc386904d2438a18078169814a1a38180780b48075814a80cb00748056016a80eb00548108714300f016900e900a9021870ca09e38714300f016900e900a9021870d209a4025d025a (by decide +kernel)

private def split975 := drop split972
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch959 : Closed state958 :=
  divide state958 8 (by decide +kernel)
    (step split960 branch962
    (step split963 branch965
    (step split966 branch968
    (step split969 branch971
    (step split972 branch974
    (endFork split975 (by decide +kernel)))))))

private def split976 := drop split957
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch956 : Closed state955 :=
  divide state955 883 (by decide +kernel)
    (step split957 branch959
    (endFork split976 (by decide +kernel)))

private def split977 := drop split954
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch953 : Closed start78 :=
  divide start78 309 (by decide +kernel)
    (step split954 branch956
    (endFork split977 (by decide +kernel)))

private def start79 := initial [1,6,30,105]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch978 : Closed start79 :=
  part start79 0x8658300f4658300fc858300f9858300f5858300f00da1658300fc41c300f641c300f541c300fc41c300fa498300f9498300f0173c385c053a00e580bb61c2e029d70e17014e70d30601e0c51960c03c14808038c0135 (by decide +kernel)

private def start80 := initial [1,6,30,106]
private def split980 := fork start80 309
private def state981 := pick split980
private def split983 := fork state981 914
private def state984 := pick split983
private def split986 := fork state984 8
private def state987 := pick split986
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch988 : Closed state987 :=
  part state987 0x640e1807b40e1807ac0e1807954c1807d20e1807ca0e18079a0e180780b482a (by decide +kernel)

private def split989 := drop split986
private def state990 := pick split989
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch991 : Closed state990 :=
  part state990 0xcc0b990173102f8b20601e6005c0c140b480b2c0a840a540a305c60c03c09a4096808180748072c0684065806305a60c03c05a405680484a95c812245e05f2160c03cb80be41c18078b1a18079681700e4ca8601e54a9a0b64009c01a1a898300f016905403435130601e8d28601e0ab0e15415ca0b0056f0e15415ca4ca8601e54a9a0b64009d02a16918300f02690640d09950c03ca953416c800e802b7870aa0ae5009e06406c805ca013c013c4ca8601f870d209a406406c805ca013c04b7870ca09e6009a (by decide +kernel)

private def split992 := drop split989
private def state993 := pick split992
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch994 : Closed state993 :=
  part state993 0x2654300f (by decide +kernel)

private def split995 := drop split992
private def state996 := pick split995
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch997 : Closed state996 :=
  part state996 0x36101e101a1a898300f4694300f055870aa0ae3015b036101e101a19898300f4694300f0540ab0e15415c602b9870b20aa42a54d05b09c8c1807813581361a3818078134832036101e101a1a898300f4694300f055870aa0ae3036101e101a19898300f4694300f055870b20aa4015e015a (by decide +kernel)

private def split998 := drop split995
private def state999 := pick split998
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1000 : Closed state999 :=
  part state999 0x36102e102a16918300f8714300f065870ca09e3025b036102e102a15918300f8714300f0640cb0e19413c604b9870d209a42a54d05b09c4c180780b580b61a38180780b482a036102e102a16918300f8714300f065870ca09e3036102e102a15918300f8714300f065870d209a4025d025a (by decide +kernel)

private def split1001 := drop split998
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch985 : Closed state984 :=
  divide state984 8 (by decide +kernel)
    (step split986 branch988
    (step split989 branch991
    (step split992 branch994
    (step split995 branch997
    (step split998 branch1000
    (endFork split1001 (by decide +kernel)))))))

private def split1002 := drop split983
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch982 : Closed state981 :=
  divide state981 914 (by decide +kernel)
    (step split983 branch985
    (endFork split1002 (by decide +kernel)))

private def split1003 := drop split980
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch979 : Closed start80 :=
  divide start80 309 (by decide +kernel)
    (step split980 branch982
    (endFork split1003 (by decide +kernel)))

private def start81 := initial [1,6,30,120]
private def split1005 := fork start81 309
private def state1006 := pick split1005
private def split1008 := fork state1006 8
private def state1009 := pick split1008
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1010 : Closed state1009 :=
  part state1009 0x31070c03d9070c03d5070c03f1070c03e9260c03e5260c03c05d30e1b012e7870b80a749898300f9498300f017601cba898300fa498300f0176018cc385c053ae1c2e029ce1a60c03c18d40e1807cc0e18079c0e180780ad029 (by decide +kernel)

private def split1011 := drop split1008
private def state1012 := pick split1011
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1013 : Closed state1012 :=
  part state1012 0x28d13416c8c589a0b642a54d05b2020c590300f02d202921718300f8714300f0638b20601e03a403242d30601e8d28601e0a71640c03c03b4065803a458d0c03c0862c8180781690149138c1807c38a1807831c590300f01d201922698300f4694300f0524ca8601e2c68601e0400d90027006900861c3482686a260c03e9540c03c05b005b805a41500d2010c386904d0d44c1807a34a180782ac38550572e2c8180780e961c350264aa260c03c1483101692654300f1634300f020a549a0b640628d28601e01d22c68601e04018a34a1807932a18078b1a1807810468cd05b261c2a82b9402740a900861c2c82a85a460c03d9340c03c09b009b409a41962c81807816961c2d02a49a460c03c1881348292654300f1634300f0212649a0b64035264d0300fc386a04c9544c180782902694694300f0622c68601e0430e15415ca013d0e28601e2c59c0b5264d0300f8714300fc386a04c9434c1807a34a1807829035300eb05206a601da04b70e28601f870d4099600e91634300f021870ca09e6009a (by decide +kernel)

private def split1014 := drop split1011
private def state1015 := pick split1014
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1016 : Closed state1015 :=
  part state1015 0x4992682d8d4a93416c63469a0b630318b20601e05a405244e30601f0e28601e0c71640c03c074806489a60c03d1a50c03c14932a1807e2c81807805680eb0054810036300db01e3c386504f0cc4c180780b5ca98180780b700b482a01e3c386504f0cc4c1807a34a180782ac38590552b162682d8d1a33416c7870b20aa5c590300fc386604e900c94c4c18078290628d28601e4ca8601e01520430e164154a06c601ba05c7870aa0ae15918300f026b54b0300f026d02690658b20601f870ac0ad202925918300f0634689a0b630352c386604e92a581807cc4c180782902694694300f2654300f0620430e164154a01bd0e28601e4c99c0b528714300fc386604e92a581807c34c1807a34a18078292654300f035400ac05206a8015a04b90e28601f870cc09d600a9021870d209a600da (by decide +kernel)

private def split1017 := drop split1014
private def state1018 := pick split1017
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1019 : Closed state1018 :=
  part state1018 0x1a952a818078149238c1807c38a18078314694300f03530295c386a04cb0074805652a8180780eb0054810c3855057180ad81a901694a981807a38c1807c38a18078314694300f03539530300f019600e900ac02d5c386604eb00548100352a550300f9530300f4718300f025a063870aa0ae3015cc385905522346682d84e460c03c074c09ac09b009b00650d1c0c03c09a41900e9e1c3502650d1c0c03c09a51a50c03c03ac0a570e1a8132c01d201594aa0601e03ac01520430e15415c604d6032868e0601e04d28d28601e01d72a60601e032c01d2015805ab870cc09d600a9021870b20aa4015e015a (by decide +kernel)

private def split1020 := drop split1017
private def state1021 := pick split1020
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1022 : Closed state1021 :=
  part state1021 0x35300ac035264d0300f8714300f0196c386a04c9434c1807829c386504f1812d81a9805601a9438a180780eb61c330274952c0c03e1a60c03c1481a932681807aa581807c34c1807829c386504f1812e61c34826921c33416c27130601e05a602d602d802d8052868e0601e02d20aa4c93816a601592649c0b5264d0300f8714300f0196c386a04c91c4c1807829c386504f1d1a2702d4c02b28d13816a50e28601e03ad870cc09d254b0300f3898300f053870d209a4025d025a (by decide +kernel)

private def split1023 := drop split1020
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1007 : Closed state1006 :=
  divide state1006 8 (by decide +kernel)
    (step split1008 branch1010
    (step split1011 branch1013
    (step split1014 branch1016
    (step split1017 branch1019
    (step split1020 branch1022
    (endFork split1023 (by decide +kernel)))))))

private def split1024 := drop split1005
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1004 : Closed start81 :=
  divide start81 309 (by decide +kernel)
    (step split1005 branch1007
    (endFork split1024 (by decide +kernel)))

private def start82 := initial [1,6,57,57]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1025 : Closed start82 :=
  part start82 0xd230601eb230601e7230601e04b48e30601e4e30601e2e30601f2838601ea838601e6838601f4870601ec870601e6838601f88b0601ec870601ea8b0601e0c14a9b012e601e6016801ea02e801ea02ec64ce808f301734658300f0524c70601e0845c60c03c0c808020e (by decide +kernel)

private def start83 := initial [1,6,57,58]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1026 : Closed start83 :=
  part start83 0x21c50c03d1c60c03c9c60c03c5c60c03e6070c03d6070c03ce070c03e28e0c03c6c60c03c0d0080212020e (by decide +kernel)

private def start84 := initial [1,6,57,89]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1027 : Closed start84 :=
  part start84 0x434c1807a38c1807934c18078b4c18079a0172a38300f2638300f03841a98300f1698300f03c3007ca438300f6438300f341c300f00f32638300f0423530601e2d30601e078728b0601ea8b0601e6838601e01682cb0601e064aa60c03c9a60c03c0e1001f65070c03d5070c03cd070c03e90e0c03d90e0c03cd070c03c02d24c98c140c016801e64c70601e0845a60c03c0c803d808030d020e (by decide +kernel)

private def start85 := initial [1,6,57,90]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1028 : Closed start85 :=
  part start85 0x4b18300f0312020e (by decide +kernel)

private def start86 := initial [1,6,57,120]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1029 : Closed start86 :=
  part start86 0xd230601eb230601e7230601e04b48e30601e4e30601e2e30601f2838601ea838601e6838601f4870601ec870601e6838601f88b0601ec870601ea8b0601e0c14a9b012e601e6016801ea02e801ea02ec64ce808f301734658300f0524c70601e0845c60c03c0c808020e (by decide +kernel)

private def start87 := initial [1,6,58,58]
private def split1031 := fork start87 530
private def state1032 := pick split1031
private def split1034 := fork state1032 8
private def state1035 := pick split1034
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1036 : Closed state1035 :=
  part state1035 0x31070c03e9070c03e5070c03e6070c03d6460c03ce460c03e28e0c03c6c60c03c0d438a1807831 (by decide +kernel)

private def split1037 := drop split1034
private def state1038 := pick split1037
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1039 : Closed state1038 :=
  part state1038 0x438a180780af438a1807c58b88249a2c5c4124390b0601f8b20601e01da01dc01d24ca8601e54a9a0b6404401390e28601e01bd0e28601f162d209a68b16904d0d44c1807d2a8180780b600b700b4a34a1807a54aa82b941562c81807d2a818078172814a014a932a1807952a682d900a485c60c03e1c50c03c18804e81a98b1a1807c58a702d480b4c58d0c03e2c55815a5162b40a948b15a054ac58ad02a49a460c03c18e2c818078169458ad02a49a460c03c18e2c818078169458ad02a489c60c03c18c992682d900d4a9540c03e2c5681524d230601e0c40d4a9540c03e2c56815248e30601e0c64c95415ca013d0e28601f162ca09e6009a (by decide +kernel)

private def split1040 := drop split1037
private def state1041 := pick split1040
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1042 : Closed state1041 :=
  part state1041 0x1a381807e41c18078d1a682d8c0d438a18078093458b88248720e0c03f1640c03c02b402b802a40d01b1806dc38a1807c58b2827866260c03c05ae54c0c03c05b805a51a50c03d2a564154a0ab1640c03c0b4c68d3416c605a52a60601e6a30601f0e28601e0c71640c03c0b4c0b540b4a54c0c03c9c60c03e1c50c03c1881b1806e932a180781aa458a702d4a2c55815a7162ac0ad58b1560569014a132a1807c58ad02a496460c03c18e2c81807c58ab02b480a496460c03c18d1a2682d8c0d4a2c55815a52a60601eb230601e0c40d4a2c55815a52a60601e8e30601e0c68d164154a01bd0e28601f162d209a600da (by decide +kernel)

private def split1043 := drop split1040
private def state1044 := pick split1043
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1045 : Closed state1044 :=
  part state1044 0xa960601f5070601e346aa0ae30350e28601f162d209a1a838300f00aca550300f00ae00a903405c602b6c9a0601f30b0601e54ab20aa40440aa9540c03e54c0c03d5460c03e1c50c03c18a952c82a900b8c05721c50c03e2c59413c330b0601e01d72a60601e01dc01d20880d4a9540c03e54c0c03d1c60c03e1c50c03c18b162a82b8c05700a922c53816a601591629c0b524694300f02d58b1560569234a1807814ac58ad02a48e460c03c18c58a702d4a9540c03c0a48e460c03c18e1c2a82b8e2c53816a405a52a60601e7230601e0c70e164154802bd0e28601f162e20926015a (by decide +kernel)

private def split1046 := drop split1043
private def state1047 := pick split1046
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1048 : Closed state1047 :=
  part state1047 0x8714300f (by decide +kernel)

private def split1049 := drop split1046
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1033 : Closed state1032 :=
  divide state1032 8 (by decide +kernel)
    (step split1034 branch1036
    (step split1037 branch1039
    (step split1040 branch1042
    (step split1043 branch1045
    (step split1046 branch1048
    (endFork split1049 (by decide +kernel)))))))

private def split1050 := drop split1031
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1030 : Closed start87 :=
  divide start87 530 (by decide +kernel)
    (step split1031 branch1033
    (endFork split1050 (by decide +kernel)))

private def start88 := initial [1,6,58,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1051 : Closed start88 :=
  part start88 0x8714300f02210212 (by decide +kernel)

private def start89 := initial [1,6,58,90]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1052 : Closed start89 :=
  part start89 0x21c50c03d1a50c03cd1c0c03f20e0c03c68d3416c6068048720e0c03c02a40d01b1806d817080f08090cc2c1807932a1807822044c589a0b6300dd4694300f4a9590552817080f08090ac2c1807932a18078220454689a0b630448d28601e952b20aa500de8714300f8b16904d3006d438a1807a34a1807c58b8824872160c03c03a49950c03ca953416c808802700a8406840486a0e0c03c58d0c03c0d01a00db52a4d05b2004ea34a1807a54aa82b940a8406840485a0e0c03c58d0c03c0d01a00db9324d05b201a4694300f4a9550572804f438a1807c58b282798026a6070c03d6070c03ce070c03d28e0c03f1070c03e9070c03d9070c03c02a40d00803120212 (by decide +kernel)

private def start90 := initial [1,6,58,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1053 : Closed start90 :=
  part start90 0x62c8180780f080d0954c1807a34a180782ac590300f01e154b0300f2a98300f4694300f05401d71629c0b53c590300f01e101a11a98300f4694300f0540a8150075c58a702d531640c03d9340c03c069806846a60c03d1a50c03c150056458a702d491a50c03c0d8407862c5a413423530601e0a8150075c58a702d500d859340c03e2c5a413423530601e0a802b51a50c03e2c55815ab162ac0ad24694300f03618b16504f080d0954c180782a0540aa2c53816a606c3162ca09e154b0300f2a98300f05401da8d28601f162b40a958b15a0549238c1807c38a180783103210212 (by decide +kernel)

private def start91 := initial [1,6,58,120]
private def split1055 := fork start91 530
private def state1056 := pick split1055
private def split1058 := fork state1056 8
private def state1059 := pick split1058
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1060 : Closed state1059 :=
  part state1059 0x31070c03e9070c03e5070c03e6070c03d6460c03ce460c03e28e0c03c6c60c03c0d438a1807831 (by decide +kernel)

private def split1061 := drop split1058
private def state1062 := pick split1061
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1063 : Closed state1062 :=
  part state1062 0x438a180780af438a1807c58b88249a2c5c4124390b0601f8b20601e01da01dc01d24ca8601e54a9a0b6404401390e28601e01bd0e28601f162d209a68b16904d0d44c1807d2a8180780b600b700b4a34a1807a54aa82b941562c81807d2a818078172814a014a932a1807952a682d900a485c60c03e1c50c03c18804e81a98b1a1807c58a702d480b4c58d0c03e2c55815a5162b40a948b15a054ac58ad02a49a460c03c18e2c818078169458ad02a49a460c03c18e2c818078169458ad02a489c60c03c18c992682d900d4a9540c03e2c5681524d230601e0c40d4a9540c03e2c56815248e30601e0c64c95415ca013d0e28601f162ca09e6009a (by decide +kernel)

private def split1064 := drop split1061
private def state1065 := pick split1064
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1066 : Closed state1065 :=
  part state1065 0x1a381807e41c18078d1a682d8c0d438a18078093458b88248720e0c03f1640c03c02b402b802a40d01b1806dc38a1807c58b2827866260c03c05ae54c0c03c05b805a51a50c03d2a564154a0ab1640c03c0b4c68d3416c605a52a60601e6a30601f0e28601e0c71640c03c0b4c0b540b4a54c0c03c9c60c03e1c50c03c1881b1806e932a180781aa458a702d4a2c55815a7162ac0ad58b1560569014a132a1807c58ad02a496460c03c18e2c81807c58ab02b480a496460c03c18d1a2682d8c0d4a2c55815a52a60601eb230601e0c40d4a2c55815a52a60601e8e30601e0c68d164154a01bd0e28601f162d209a600da (by decide +kernel)

private def split1067 := drop split1064
private def state1068 := pick split1067
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1069 : Closed state1068 :=
  part state1068 0xa960601f5070601e346aa0ae30350e28601f162d209a1a838300f00aca550300f00ae00a903405c602b6c9a0601f30b0601e54ab20aa40440aa9540c03e54c0c03d5460c03e1c50c03c18a952c82a900b8c05721c50c03e2c59413c330b0601e01d72a60601e01dc01d20880d4a9540c03e54c0c03d1c60c03e1c50c03c18b162a82b8c05700a922c53816a601591629c0b524694300f02d58b1560569234a1807814ac58ad02a48e460c03c18c58a702d4a9540c03c0a48e460c03c18e1c2a82b8e2c53816a405a52a60601e7230601e0c70e164154802bd0e28601f162e20926015a (by decide +kernel)

private def split1070 := drop split1067
private def state1071 := pick split1070
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1072 : Closed state1071 :=
  part state1071 0x8714300f (by decide +kernel)

private def split1073 := drop split1070
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1057 : Closed state1056 :=
  divide state1056 8 (by decide +kernel)
    (step split1058 branch1060
    (step split1061 branch1063
    (step split1064 branch1066
    (step split1067 branch1069
    (step split1070 branch1072
    (endFork split1073 (by decide +kernel)))))))

private def split1074 := drop split1055
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1054 : Closed start91 :=
  divide start91 530 (by decide +kernel)
    (step split1055 branch1057
    (endFork split1074 (by decide +kernel)))

private def start92 := initial [1,6,120,120]
private def split1076 := fork start92 8
private def state1077 := pick split1076
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1078 : Closed state1077 :=
  part state1077 0x25070c03d5070c03cd070c03e90e0c03d90e0c03cd070c03f1160c03d90e0c03d5160c03f1160c03e9260c03e5260c03e4c97014e63630601e06009d14a9b012e604ea02ec64ce808f302738698300f0628cb0601e0a498e0c03c10e40e1807d40e1807b40e1807804d019 (by decide +kernel)

private def split1079 := drop split1076
private def state1080 := pick split1079
private def split1082 := fork state1080 154
private def state1083 := pick split1082
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1084 : Closed state1083 :=
  part state1083 0x4a981807932728279858ba413428d1ca09e6162f10490b41c18078b1a180781a0202c5b20aa402a52654300f1634300f0202c5b20aa16918300f64d0300f019464d0300f026c026d026d0115026906405a62c68601e2c5ac0ad264d0300f93272048a829932720489642c180782164d0300f019493272048a8134e2c81807b268180780c9134c1807a34a18078292654300f1634300f0212649a0b6403531634300f162ce05a932681807c99350265010c99350264aa260c03c14b2681807c993502650045409a51a50c03e9540c03d9340c03c04491960c03c9950c03c108b1a1807810932550572804f438a18078b16702d499340c03e1c50c03e1c3a813250d30601e8d28601e0a405ac58b5815a62c5ac0ad264d0300f8714300f025b8714300f870f2048b438790244a1960c03c9950c03c108b1a180781001e6 (by decide +kernel)

private def split1085 := drop split1082
private def state1086 := pick split1085
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1087 : Closed state1086 :=
  part state1086 0x21c50c03c097058d0c03c080b17482690037a1c50c03c58ba4134c4ca8601e2c68601e04058ba413435130601f4aa0601e05294aa0601e02d802dc02dc022c02d28d28601e952aa0ae50558b20601f4aa0601e06c88d28601e952aa0ae5029402e502e502952654300f2a54d05b201490b8c180781b2010162e904d2012e0172810162f1049281b2010162e904d2012e812d031009d (by decide +kernel)

private def split1088 := drop split1085
private def state1089 := pick split1088
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1090 : Closed state1089 :=
  part state1089 0x10e28601e04ba2c68601e04058bc4124a02bd0e28601e2c5e209264694300f1634300f0202c5e20921c858300fc590300f0295c590300f00ed00ee00ee019600e92654300f2a54d05b2022009c (by decide +kernel)

private def split1091 := drop split1088
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1081 : Closed state1080 :=
  divide state1080 154 (by decide +kernel)
    (step split1082 branch1084
    (step split1085 branch1087
    (step split1088 branch1090
    (endFork split1091 (by decide +kernel)))))

private def split1092 := drop split1079
private def state1093 := pick split1092
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1094 : Closed state1093 :=
  part state1093 0x68e0601f9070601e3469a0b63034040993c4124a024c8d28601e4ca8601e040993c412439070601f8b20601e05ab8b20601e015a015c015c03ac01520680d8c036e1c50c03c9950c03c096c08132728278c9939413c33130601e06405ae54c0c03c05b805b8045805a51a50c03d2a564154a0ab1640c03d4a93416c605a63469a0b6302d29530300f3518300f870cd05b18319530300f01942654300f264ea04c931639024558b1c8122cc58e40912c838300f0338b20601e05a52a60601e8e30601f0e28601e0c51a50c03c9950c03f1640c03c0b54c999813ac0152040c9964154a06c601ba01bc01bc034cc58d209a662c6904d33162b02b4c05b09936815284ca8601e4c9b40a9254b0300f01154694300f468f204891326a82b8c9935415c30e28601e022d0e1e40912264e504f19327282784d1c0c03d6160c03c9950c03c11131c180781900da (by decide +kernel)

private def split1095 := drop split1092
private def state1096 := pick split1095
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1097 : Closed state1096 :=
  part state1096 0xa960601f5070601e346aa0ae30340411a3a413488d1d209a1a838300f04201594aa0601e015c015c03ac01520680b8c056d9340c03e6160c03ca956415480891a33416c2c9a0601ea960601f5130601e8d28601e0a94a964154805c602b80411a39413c68d1ca09e19858300f03201d72a60601e01dc01dc032c01d208a54c0c03e9540c03c152a2c180782101154694300f468f20489541c180781962c55057180ae0152234a180780af00af009331638824998b1c4124cc589c0b5300ed4694300f468da054aa346d02a491a50c03c0648150056a34a1807a346b02b551a35815a406c2c9a0601ea960601e7130601e8d28601e0a95160c03c109a381807a31c1807819015a (by decide +kernel)

private def split1098 := drop split1095
private def state1099 := pick split1098
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1100 : Closed state1099 :=
  part state1099 0x9530300f6838300f1a36504f181a870d90550b41c180782100ac00ad00ad02d564d0300f00a903403c604b74aa0601eb0b0601e54ad209a404454ad209a49326904d20d1b28278c0d499340c03d52c0c03e9260c03c14812e4386a82b856160c03c0c807580768076814aaa5818078074822035300ac035264d0300f54b0300f8698300f053468ca09e3025c01a4c590300f02e19530300f3918300f8714300f0650e28601f468e209258714300f870ea04cb4387502648d1c0c03f10e0c03c0c82102d3016cc385a054a00e9154c1807829c590300f02e19530300f2b18300f8714300f06401db870b40a928714300f04203c6a960601e04bb0e28601f0e1d40996870ea04c91a381807c31c18078190125025a (by decide +kernel)

private def split1101 := drop split1098
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1075 : Closed start92 :=
  divide start92 8 (by decide +kernel)
    (step split1076 branch1078
    (step split1079 branch1081
    (step split1092 branch1094
    (step split1095 branch1097
    (step split1098 branch1100
    (endFork split1101 (by decide +kernel)))))))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
lemma starts_done : ClosedList starts :=
  (insert_start (xs := [1,3]) branch1
    (insert_start (xs := [1,3,15]) branch28
    (insert_start (xs := [1,3,29]) branch49
    (insert_start (xs := [1,3,30]) branch70
    (insert_start (xs := [1,3,60]) branch91
    (insert_start (xs := [1,3,31]) branch92
    (insert_start (xs := [1,3,61]) branch93
    (insert_start (xs := [1,3,62]) branch94
    (insert_start (xs := [1,3,124]) branch95
    (insert_start (xs := [1,3,15,15]) branch122
    (insert_start (xs := [1,3,15,23]) branch143
    (insert_start (xs := [1,3,15,29]) branch168
    (insert_start (xs := [1,3,15,30]) branch193
    (insert_start (xs := [1,3,15,51]) branch194
    (insert_start (xs := [1,3,15,53]) branch219
    (insert_start (xs := [1,3,15,54]) branch244
    (insert_start (xs := [1,3,15,60]) branch245
    (insert_start (xs := [1,3,15,113]) branch246
    (insert_start (xs := [1,3,15,114]) branch271
    (insert_start (xs := [1,3,15,116]) branch272
    (insert_start (xs := [1,3,29,29]) branch273
    (insert_start (xs := [1,3,29,30]) branch294
    (insert_start (xs := [1,3,29,45]) branch295
    (insert_start (xs := [1,3,29,46]) branch296
    (insert_start (xs := [1,3,29,60]) branch297
    (insert_start (xs := [1,3,29,101]) branch298
    (insert_start (xs := [1,3,29,102]) branch323
    (insert_start (xs := [1,3,29,108]) branch324
    (insert_start (xs := [1,3,30,30]) branch325
    (insert_start (xs := [1,3,30,46]) branch346
    (insert_start (xs := [1,3,30,60]) branch347
    (insert_start (xs := [1,3,30,102]) branch348
    (insert_start (xs := [1,3,30,108]) branch349
    (insert_start (xs := [1,3,60,60]) branch350
    (insert_start (xs := [1,3,60,92]) branch351
    (insert_start (xs := [1,6]) branch352
    (insert_start (xs := [1,6,15]) branch409
    (insert_start (xs := [1,6,27]) branch450
    (insert_start (xs := [1,6,30]) branch471
    (insert_start (xs := [1,6,57]) branch502
    (insert_start (xs := [1,6,58]) branch503
    (insert_start (xs := [1,6,120]) branch524
    (insert_start (xs := [1,6,31]) branch551
    (insert_start (xs := [1,6,59]) branch552
    (insert_start (xs := [1,6,62]) branch553
    (insert_start (xs := [1,6,121]) branch554
    (insert_start (xs := [1,6,122]) branch581
    (insert_start (xs := [1,6,15,15]) branch582
    (insert_start (xs := [1,6,15,23]) branch603
    (insert_start (xs := [1,6,15,27]) branch628
    (insert_start (xs := [1,6,15,30]) branch653
    (insert_start (xs := [1,6,15,51]) branch678
    (insert_start (xs := [1,6,15,54]) branch703
    (insert_start (xs := [1,6,15,57]) branch728
    (insert_start (xs := [1,6,15,58]) branch729
    (insert_start (xs := [1,6,15,113]) branch754
    (insert_start (xs := [1,6,15,114]) branch755
    (insert_start (xs := [1,6,15,120]) branch756
    (insert_start (xs := [1,6,27,27]) branch777
    (insert_start (xs := [1,6,27,29]) branch798
    (insert_start (xs := [1,6,27,30]) branch799
    (insert_start (xs := [1,6,27,43]) branch800
    (insert_start (xs := [1,6,27,45]) branch801
    (insert_start (xs := [1,6,27,46]) branch826
    (insert_start (xs := [1,6,27,57]) branch827
    (insert_start (xs := [1,6,27,58]) branch828
    (insert_start (xs := [1,6,27,60]) branch829
    (insert_start (xs := [1,6,27,99]) branch830
    (insert_start (xs := [1,6,27,101]) branch855
    (insert_start (xs := [1,6,27,102]) branch856
    (insert_start (xs := [1,6,27,105]) branch857
    (insert_start (xs := [1,6,27,106]) branch858
    (insert_start (xs := [1,6,27,108]) branch883
    (insert_start (xs := [1,6,27,120]) branch884
    (insert_start (xs := [1,6,30,30]) branch905
    (insert_start (xs := [1,6,30,46]) branch926
    (insert_start (xs := [1,6,30,57]) branch951
    (insert_start (xs := [1,6,30,58]) branch952
    (insert_start (xs := [1,6,30,102]) branch953
    (insert_start (xs := [1,6,30,105]) branch978
    (insert_start (xs := [1,6,30,106]) branch979
    (insert_start (xs := [1,6,30,120]) branch1004
    (insert_start (xs := [1,6,57,57]) branch1025
    (insert_start (xs := [1,6,57,58]) branch1026
    (insert_start (xs := [1,6,57,89]) branch1027
    (insert_start (xs := [1,6,57,90]) branch1028
    (insert_start (xs := [1,6,57,120]) branch1029
    (insert_start (xs := [1,6,58,58]) branch1030
    (insert_start (xs := [1,6,58,60]) branch1051
    (insert_start (xs := [1,6,58,90]) branch1052
    (insert_start (xs := [1,6,58,92]) branch1053
    (insert_start (xs := [1,6,58,120]) branch1054
    (insert_start (xs := [1,6,120,120]) branch1075
    no_starts)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Seven.Search
end

section
namespace Seven

open Finset SimpleGraph
open scoped Classical

-- Shared with our companion H1 argument for this reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377434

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

/-- In a counterexample both cardinality patterns force an edge. In the
pair case the intersection of the supports will then rule out that edge. -/
private lemma forced_edge (G : SimpleGraph V) (S : Fin 11 → Finset (Fin 7))
    (p : Equiv.Perm (Fin 7))
    (hmiss : ¬ ∃ x y z, (S y).card = 3 ∧ (S z).card = 3 ∧
      (S x).card ≤ 2 ∧ ¬G.Adj (Z z) (Z x) ∧ S x ⊆ S z ∪ S y ∧
      (S x ∩ S z).card + 1 = (S x).card ∧
      (S z ∩ S y).card + (S x ∩ S y).card = (S x).card + 1)
    (i j k : Fin 11)
    (pat : Token (code S p i) (code S p j) (code S p k) ∨
      Profile (cols (code S p i)) (cols (code S p j)) (cols (code S p k))) :
    G.Adj (Z k) (Z i) := by
  by_contra hn
  apply hmiss
  refine ⟨i,j,k,?_⟩
  rw [code_map S p i, code_map S p j, code_map S p k]
  simp only [card_map, ← map_union, map_subset_map, ← map_inter]
  rcases pat with tok|pr
  · obtain ⟨cy,cz,cx,sub,dis,one⟩ := tok
    refine ⟨cy,cz,by omega,hn,sub.trans subset_union_right,?_,?_⟩
    · rw [disjoint_iff_inter_eq_empty.mp dis.symm, card_empty, cx]
    · rw [one, inter_eq_left.mpr sub, cx]
  · obtain ⟨cy,cz,cx,sub,one,three⟩ := pr
    exact ⟨cy,cz,cx.le,hn,sub,by rw [one,cx],by rw [three,cx]⟩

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
    (¬ ∃ x y z, (S y).card = 3 ∧ (S z).card = 3 ∧
      (S x).card ≤ 2 ∧ ¬G.Adj (Z z) (Z x) ∧ S x ⊆ S z ∪ S y ∧
      (S x ∩ S z).card + 1 = (S x).card ∧
      (S z ∩ S y).card + (S x ∩ S y).card = (S x).card + 1) →
    ∀ (p : Equiv.Perm (Fin 7)) (xs : List ℕ),
      ((List.finRange 11).map (code S p)).Perm xs →
      ∃ X : SimpleGraph (Fin 11), Realized xs X := by
  intro S hL htri hcommon h46 havoid h14 h15 hmiss p xs hperm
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
  refine ⟨X, ?_, ?_, ?_, ?_, h14.trans_eq edges.symm, edges.trans_le h15, ?_, ?_, ?_⟩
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
  · intro i j k tok
    rw [hq i, hq j, hq k] at tok
    exact forced_edge G S p hmiss (q i) (q j) (q k) (.inl tok)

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

/-- As in our companion H1 and H2 arguments we use common neighbors to
cover all missing incidences. In the mixed case the same equation has
two consequences. For a singleton x, a third row meeting a triple through
x once must be adjacent to x if it misses x. For a pair x the matching
profile is impossible because the other row already meets x. -/
lemma covering (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ a b, ¬G.Adj (L a) (L b)) (htri : G.CliqueFree 3)
    (hcommon : ∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) :
    let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
    (¬ ∃ x y z, (S y).card = 3 ∧ (S z).card = 3 ∧
      (S x).card ≤ 2 ∧ ¬G.Adj (Z z) (Z x) ∧ S x ⊆ S z ∪ S y ∧
      (S x ∩ S z).card + 1 = (S x).card ∧
      (S z ∩ S y).card + (S x ∩ S y).card = (S x).card + 1) →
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
  have single (i j k : Fin 11) (tok : Token (c i) (c j) (c k)) :
      G.Adj (Z k) (Z i) := forced_edge G S p hmiss i j k (.inl tok)
  have safe (i j : Fin 11) (e : G.Adj (Z i) (Z j)) : Safe l (c i) (c j) := by
    intro x hx y hy w hw tok₁ tok₂
    obtain ⟨a,rfl⟩ := index _ hx
    obtain ⟨b,rfl⟩ := index _ hy
    obtain ⟨d,rfl⟩ := index _ hw
    exact G.isIndepSet_neighborSet_of_triangleFree htri (Z a)
      (single a b i tok₁).symm (single a d j tok₂).symm e.ne e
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
  · intro x hx y hy z hz hp
    obtain ⟨i,rfl⟩ := index _ hx
    obtain ⟨j,rfl⟩ := index _ hy
    obtain ⟨k,rfl⟩ := index _ hz
    have e := forced_edge G S p hmiss i j k (.inr hp)
    obtain ⟨_,_,_,_,one,_⟩ := hp
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.zero_lt_one.trans_eq one.symm)
    obtain ⟨hi,hk⟩ := mem_inter.mp ha
    exact G.isIndepSet_neighborSet_of_triangleFree htri (L (p a))
      ((inc k a).mp hk) ((inc i a).mp hi) e.ne e

end Seven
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

private lemma pair_code {S : Fin 11 → Finset (Fin 7)} {p : Equiv.Perm (Fin 7)}
    {j : Fin 11} (a b : Fin 7) {n : ℕ} (h : S j = {p a, p b})
    (hn : Nat.ofBits (fun t : Fin 7 => decide (t = a ∨ t = b)) = n) :
    code S p j = n := by
  unfold code
  rw [← hn]
  apply congrArg Nat.ofBits
  funext t
  exact decide_eq_decide.mpr (by simp [h])

private lemma other_end (A : Finset (Fin 7)) {a : Fin 7}
    (h : A.card = 2) (ha : a ∈ A) : ∃ b, a ≠ b ∧ A = {a,b} := by
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (A.erase a).card = 1 by rw [card_erase_of_mem ha, h])
  have ne := notMem_erase a A
  rw [hb, mem_singleton] at ne
  exact ⟨b, ne, (insert_erase ha).symm.trans (by rw [hb])⟩

/-- A singleton is either on the pair, or occupies a third column. -/
private lemma place_mixed (S : Fin 11 → Finset (Fin 7)) (i j : Fin 11)
    (hi : (S i).card = 1) (hj : (S j).card = 2) :
    ∃ p : Equiv.Perm (Fin 7), [code S p i, code S p j] ∈ seeds := by
  obtain ⟨a,ei⟩ := card_eq_one.mp hi
  by_cases ha : a ∈ S j
  · obtain ⟨b,ab,ej⟩ := other_end _ hj ha
    obtain ⟨p,hp⟩ := place [a,b] (by simp [ab]) (by simp)
    have pa : p 0 = a := hp ⟨0, by simp⟩
    have pb : p 1 = b := hp ⟨1, by simp⟩
    have u : code S p i = 1 := singleton_code 0 (by rw [ei,pa]) (by decide)
    have v : code S p j = 3 := pair_code 0 1 (by rw [ej,pa,pb]) (by decide)
    exact ⟨p, by rw [u,v]; decide⟩
  obtain ⟨b,c,bc,ej⟩ := card_eq_two.mp hj
  have ab : a ≠ b := fun e => ha (by simp [ej,e])
  have ac : a ≠ c := fun e => ha (by simp [ej,e])
  obtain ⟨p,hp⟩ := place [a,b,c] (by simp [ab,ac,bc]) (by simp)
  have pa : p 0 = a := hp ⟨0, by simp⟩
  have pb : p 1 = b := hp ⟨1, by simp⟩
  have pc : p 2 = c := hp ⟨2, by simp⟩
  have u : code S p i = 1 := singleton_code 0 (by rw [ei,pa]) (by decide)
  have v : code S p j = 6 := pair_code 1 2 (by rw [ej,pb,pc]) (by decide)
  exact ⟨p, by rw [u,v]; decide⟩

lemma normalize (S : Fin 11 → Finset (Fin 7)) (hpos : ∀ j, (S j).Nonempty)
    (ha : (univ.filter fun j => (S j).card = 1).card = 1)
    (hb : (univ.filter fun j => (S j).card = 2).card = 1) :
    ∃ (p : Equiv.Perm (Fin 7)) (B R : List ℕ), B ∈ seeds ∧
      ((List.finRange 11).map (code S p)).Perm (B ++ R) ∧ ∀ r ∈ R, 3 ≤ (cols r).card := by
  obtain ⟨i,ei⟩ := card_eq_one.mp ha
  obtain ⟨j,ej⟩ := card_eq_one.mp hb
  have one (k) : (S k).card = 1 ↔ k = i := by
    have h := Finset.ext_iff.mp ei k
    simpa only [mem_filter, mem_univ, true_and, mem_singleton] using h
  have two (k) : (S k).card = 2 ↔ k = j := by
    have h := Finset.ext_iff.mp ej k
    simpa only [mem_filter, mem_univ, true_and, mem_singleton] using h
  have hi := (one i).mpr rfl
  have hj := (two j).mpr rfl
  have ij : i ≠ j := by
    intro e
    rw [e] at hi
    omega
  obtain ⟨p,hseed⟩ := place_mixed S i j hi hj
  let D := [i,j]
  have hd : D.Nodup := by simp [D,ij]
  let T := D.toFinsetᶜ
  have nd : (D ++ T.toList).Nodup := by
    refine hd.append (nodup_toList T) ?_
    intro x hx hy
    exact (mem_compl.mp (mem_toList.mp hy)) (List.mem_toFinset.mpr hx)
  have hp : (List.finRange 11).Perm (D ++ T.toList) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange 11) nd).mpr
    intro x
    simp only [T, List.mem_finRange, List.mem_append, mem_toList, mem_compl,
      List.mem_toFinset, true_iff]
    exact Classical.em _
  refine ⟨p, D.map (code S p), T.toList.map (code S p), hseed, ?_, ?_⟩
  · simpa only [List.map_append] using hp.map (code S p)
  · intro r hr
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
    have hk' : k ∉ D.toFinset := mem_compl.mp (mem_toList.mp hk)
    have h1 : (S k).card ≠ 1 := fun e => hk' (by simp [D,(one k).mp e])
    have h2 : (S k).card ≠ 2 := fun e => hk' (by simp [D,(two k).mp e])
    rw [code_card]
    have := Finset.card_pos.mpr (hpos k)
    omega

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
private lemma slot0 : extensible [1,3] :=
  slot_sound [1,3] 5 0x11ac688000000003ad6320196b19008b58c8000000003bd622019eb11008f5888056b58401b5ac2009ad6100000000000000003cd5a201a6ad100935688058b56401c5ab200a2d5900000000058f54401c7aa200a3d5100000000018d6a40000000000000000000000000000003dd1a201ae8d10097468805ab46401d5a3200aad190000000005af44401d7a2200abd110000000001ad684000000000000000000000005b334401d99a200accd10000000001b1664000000000000000000000001b1e44000000000000000000000000000000000000000000000000000000000003eb1a201b58d1009ac68805cac6401e563200b2b190000000005cec4401e762200b3b110000000001cd584000000000000000000000005d2b4401e95a200b4ad10000000001d1564000000000000000000000001d1d4400000000000000000000000000000000000000000000000000005d634401eb1a200b58d10000000001d5464000000000000000000000001d5c4400000000000000000000000000000000000000000000000000001d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot1 : extensible [1,3,15] :=
  slot_sound [1,3,15] 4 0x27ac4c8000000000000000000000027ac6880000000096b1a204758d10000000000000000000000000000002135688000000007cd53203a6a9900000000000000007cd5a203a6ad1000000000d9ab44000000000000000000000000000000000000000000002174688000000007dd13203ae89900000000000000007dd1a203ae8d1000000000dba3440000000000000000000000000000006599a202eccd1000000000ab326400000000000000000000000ab3344000000000000000000000000000000000000000000000000000000000000000000000000021ac688000000007eb13203b589900000000000000007eb1a203b58d1000000000dd63440000000000000000000000000000006695a202f4ad1000000000ad2a6400000000000000000000000ad2b440000000000000000000000000000000000000000000000000000000000066b1a202f58d1000000000ad626400000000000000000000000ad634400000000000000000000000000000000000000000000000000009d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot2 : extensible [1,3,29] :=
  slot_sound [1,3,29] 4 0x37aa8c8000000000000000000000037ab88800000000d6ad4206756a100000000000000000000000000000037ac68800000000d6b13206758990000000000000000d6b1a206758d100000000118d6a400000000000000000000000000000000000000000000317468800000000bdca3205ae5190000000000000000bdce2205ae711000000000ead684000000000000000000000000000000bdd1a205ae8d1000000000eb166400000000000000000000000eb1e44000000000000000000000000000000000000000000000000000000000000000000000000031ac68800000000beaa3205b55190000000000000000beae2205b5711000000000ecd584000000000000000000000000000000beb1a205b58d1000000000ed156400000000000000000000000ed1d4400000000000000000000000000000000000000000000000000000000000aeb1a205358d1000000000bd546400000000000000000000000bd5c440000000000000000000000000000000000000000000000000000bd63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot3 : extensible [1,3,30] :=
  slot_sound [1,3,30] 4 0x41aa8c8000000000000000000000041ab88800000000fead42069ad6100000000000000000000000000000041ac68800000000feb13206a2d590000000000000000feb1a206a3d5100000000128d6a4000000000000000000000000000000000000000000003d7468800000000edca3205ead190000000000000000edce2205ebd11000000000fad684000000000000000000000000000000edd1a205eccd1000000000fb166400000000000000000000000fb1e4400000000000000000000000000000000000000000000000000000000000000000000000003dac68800000000eeaa3205f2b190000000000000000eeae2205f3b11000000000fcd584000000000000000000000000000000eeb1a205f4ad1000000000fd156400000000000000000000000fd1d4400000000000000000000000000000000000000000000000000000000000e6b1a205758d1000000000cd546400000000000000000000000cd5c440000000000000000000000000000000000000000000000000000cd63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot4 : extensible [1,3,60] :=
  slot_sound [1,3,60] 4 0x45958c80000000000000000000000459d88800000001035ac206dad6100000000000000000000000000000045a568800000001045ab206e2d590000000000000001047aa206e3d5100000000138d6a40000000000000000000000000000000000000000000045ac68800000001055a3206ead190000000000000001057a2206ebd110000000013ad6840000000000000000000000000000010599a206eccd10000000013b1664000000000000000000000013b1e44000000000000000000000000000000000000000000000000000000000000000000000000043ac68800000000f656320632b190000000000000000f676220633b110000000010cd584000000000000000000000000000000f695a20634ad10000000010d1564000000000000000000000010d1d4400000000000000000000000000000000000000000000000000000000000f6b1a206358d10000000010d5464000000000000000000000010d5c4400000000000000000000000000000000000000000000000000010d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot5 : extensible [1,6] :=
  slot_sound [1,6] 5 0x5dac6500000000176b1a20b758d1053ac6880000000163d6220adeb0a050f58502b7ac44143d62209deb11000000000000000164d5a20ae6aca051356502b9ab44144d5a209e6ad1000000002a8f5441347aa20963d4a00000000258f54400000000000000000000000000000165d1a20aee8ca051746502bba344145d1a209ee8d1000000002aaf4441357a22096bd0a0000000025af44400000000000000000000002ab334413599a2096ccca0000000025b3344000000000000000000000024b1e440000000000000000000000000000000000000000000000000000000000166b1a20af58ca051ac6502bd6344146b1a209f58d1000000002acec4413676220973b0a0000000025cec4400000000000000000000002ad2b4413695a20974aca0000000025d2b44000000000000000000000024d1d440000000000000000000000000000000000000000000000000002ad6344136b1a209758ca0000000025d6344000000000000000000000024d5c4400000000000000000000000000000000000000000000000000024d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot6 : extensible [1,6,15] :=
  slot_sound [1,6,15] 4 0x73ac688000000000000000000000071ac65000000001c6b1a20df58d10000000000000000000000000000006d3565000000001b4d5a20d66ad10000000000000001a4d5a20ce6aca00000000339ab44000000000000000000000000000000000000000000006d7465000000001b5d1a20d6e8d10000000000000001a5d1a20cee8ca0000000033ba3440000000000000000000000000000019599a20c6ccca0000000031b3344000000000000000000000030b334400000000000000000000000000000000000000000000000000000000000000000000000006dac65000000001b6b1a20d758d10000000000000001a6b1a20cf58ca0000000033d63440000000000000000000000000000019695a20c74aca0000000031d2b44000000000000000000000030d2b440000000000000000000000000000000000000000000000000000000000196b1a20c758ca0000000031d6344000000000000000000000030d63440000000000000000000000000000000000000000000000000002fd63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot7 : extensible [1,6,27] :=
  slot_sound [1,6,27] 4 0x93ac688000000000000000000000091ab888000000023eae2211b571100000000000000000000000000000091ac688000000023eb1a211b58d100000000000000022eb1a211358d10000000043d6344000000000000000000000000000000000000000000008574688000000020dd1a2102e8d10000000000000001fdce220fae711000000003db9c44000000000000000000000000000001fdd1a20fae8d1000000003dba344000000000000000000000033b1e44000000000000000000000000000000000000000000000000000000000000000000000000085ac688000000020eb1a210358d10000000000000001feae220fb5711000000003dd5c44000000000000000000000000000001feb1a20fb58d1000000003dd6344000000000000000000000033d1d4400000000000000000000000000000000000000000000000000000000001e6b1a20ef58d1000000003ad6344000000000000000000000031d5c4400000000000000000000000000000000000000000000000000031d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot8 : extensible [1,6,30] :=
  slot_sound [1,6,30] 4 0xa3ac6880000000000000000000000a1ab8500000000286ae2213f5711000000000000000000000000000000a1ac6500000000286b1a213f58d1000000000000000276b1a21163d4a00000000458f544000000000000000000000000000000000000000000009b74650000000026dd1a2132e8d100000000000000025dce220febd0a000000003faf4440000000000000000000000000000025dd1a20feccca000000003fb3344000000000000000000000034b1e4400000000000000000000000000000000000000000000000000000000000000000000000009bac650000000026eb1a213358d100000000000000025eae220ff3b0a000000003fcec440000000000000000000000000000025eb1a20ff4aca000000003fd2b44000000000000000000000034d1d440000000000000000000000000000000000000000000000000000000000256b1a20f358ca000000003cd6344000000000000000000000032d5c4400000000000000000000000000000000000000000000000000032d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot9 : extensible [1,6,57] :=
  slot_sound [1,6,57] 4 0xadac6880000000000000000000000ab9d85000000002ae76221533b11000000000000000000000000000000aba565000000002ae95a21534ad100000000000000027c7aa211a3d4a00000000468f54400000000000000000000000000000000000000000000abac65000000002aeb1a215358d100000000000000027d7a2211abd0a0000000046af4440000000000000000000000000000027d99a211accca0000000046b3344000000000000000000000037b1e440000000000000000000000000000000000000000000000000000000000000000000000000a7ac650000000029eb1a214b58d100000000000000026676221033b0a0000000040cec440000000000000000000000000000026695a21034aca0000000040d2b44000000000000000000000035d1d440000000000000000000000000000000000000000000000000000000000266b1a210358ca0000000040d6344000000000000000000000035d5c4400000000000000000000000000000000000000000000000000035d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot10 : extensible [1,6,58] :=
  slot_sound [1,6,58] 4 0xb7ac6880000000000000000000000b59d88800000002ce7622155eb11000000000000000000000000000000b5a568800000002ce95a21566ad10000000000000002847aa21223d4a00000000478f54400000000000000000000000000000000000000000000b5ac68800000002ceb1a2156e8d10000000000000002857a22122bd0a0000000047af4440000000000000000000000000000028599a2122ccca0000000047b3344000000000000000000000038b1e440000000000000000000000000000000000000000000000000000000000000000000000000b1ac68800000002beb1a214f58d100000000000000026e762210b3b0a0000000041cec440000000000000000000000000000026e95a210b4aca0000000041d2b44000000000000000000000036d1d44000000000000000000000000000000000000000000000000000000000026eb1a210b58ca0000000041d6344000000000000000000000036d5c4400000000000000000000000000000000000000000000000000036d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot11 : extensible [1,6,120] :=
  slot_sound [1,6,120] 4 0xb9ac6880000000000000000000000b6f585000000002dbd622159eb11000000000000000000000000000000b73565000000002dcd5a215a6ad100000000000000028c7aa21263d4a00000000498f54400000000000000000000000000000000000000000000b77465000000002ddd1a215ae8d100000000000000028d7a22126bd0a0000000049af4440000000000000000000000000000028d99a2126ccca0000000049b3344000000000000000000000039b1e440000000000000000000000000000000000000000000000000000000000000000000000000b7ac65000000002deb1a215b58d100000000000000028e76221273b0a0000000049cec440000000000000000000000000000028e95a21274aca0000000049d2b44000000000000000000000039d1d44000000000000000000000000000000000000000000000000000000000028eb1a212758ca0000000049d6344000000000000000000000039d5c4400000000000000000000000000000000000000000000000000039d63440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) (by decide +kernel)

/- These 12 prefixes have room for at least one further row of size
four or more. The checks cover all 462 affordable extensions. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma room : ∀ B ∈ starts, 32 ≤ baseCost B ∨
    B = [1,3] ∨
    B = [1,3,15] ∨
    B = [1,3,29] ∨
    B = [1,3,30] ∨
    B = [1,3,60] ∨
    B = [1,6] ∨
    B = [1,6,15] ∨
    B = [1,6,27] ∨
    B = [1,6,30] ∨
    B = [1,6,57] ∨
    B = [1,6,58] ∨
    B = [1,6,120] := by
  decide +kernel

set_option maxHeartbeats 1200000 in
private lemma move_extra {B : List ℕ} (hb : B ∈ starts) {u : ℕ}
    (hu : u < 128) (hc : 3 < (cols u).card) (ht : baseCost B + (cols u).card ≤ 35) :
    moveExtra B u := by
  have h : extensible B := by
    rcases room B hb with h|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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

end Seven
end

section
namespace Seven

open Finset SimpleGraph
open scoped Classical

private abbrev rows35 : List ℕ := [88,38,104,22,73,70,112,1,6,15,57]

private def upper35 : Finset (Fin 11 × Fin 11) :=
  {(0,1),(0,7),(1,4),(2,3),(2,7),(3,4),(4,8),(5,7),(5,10),(6,7),(6,9),(7,8),(8,10)}

private def lower35 : Finset (Fin 11 × Fin 11) :=
  {(0,1),(0,7),(0,8),(1,4),(2,3),(2,7),(2,8),(3,4),(4,8),
   (5,7),(5,10),(6,7),(6,8),(6,9),(8,10)}

/- In list 35, vertices 0, 2 and 6 are all adjacent to 7. Their
adjacencies to 8 are determined by the single edge between 7 and 8.
Either choice violates an edge bound. -/
set_option maxHeartbeats 4200000 in
lemma ruleOut35 {X : SimpleGraph (Fin 11)}
    (hx : Realized [88,38,104,22,73,70,112,1,6,15,57] X) : False := by
  have h10 := unique_cover hx 1 0 4 (by decide +kernel) (by decide +kernel)
  have h07 := unique_cover hx 0 7 0 (by decide +kernel) (by decide +kernel)
  have h32 := unique_cover hx 3 2 5 (by decide +kernel) (by decide +kernel)
  have h27 := unique_cover hx 2 7 0 (by decide +kernel) (by decide +kernel)
  have h67 := hx.required 7 4 6 (by unfold Token; decide +kernel)
  have no {a b c : Fin 11} (hab : X.Adj a b) (hac : X.Adj a c) : ¬X.Adj b c := by
    intro e
    exact X.isIndepSet_neighborSet_of_triangleFree hx.tri a hab hac e.ne e
  by_cases h78 : X.Adj 7 8
  · have test : ∀ u v : Fin 11, u < v → fits rows35 u v →
        (u,v) ∈ upper35 ∨ (u,v) = (1,7) ∨ (u,v) = (3,7) ∨
        (u,v) = (0,8) ∨ (u,v) = (2,8) ∨ (u,v) = (6,8) := by decide +kernel
    have sub : (univ.filter fun p : Fin 11 × Fin 11 =>
        p.1 < p.2 ∧ X.Adj p.1 p.2) ⊆ upper35 := by
      rintro ⟨u,v⟩ hp
      obtain ⟨_,lt,e⟩ := mem_filter.mp hp
      rcases test u v lt (fits_iff.mpr (hx.disj _ _ e)) with h|h|h|h|h|h
      · exact h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact (no h10.symm h07 e).elim
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact (no h32.symm h27 e).elim
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact (no h07.symm h78 e).elim
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact (no h27.symm h78 e).elim
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
        exact (no h67.symm h78 e).elim
    have low := hx.low
    rw [edgeCard] at low
    have bad := low.trans (card_le_card sub)
    rw [show upper35.card = 13 by decide +kernel] at bad
    omega
  · have test : ∀ p ∈ lower35, p.1 < p.2 ∧
        (p = (0,1) ∨ p = (0,7) ∨ p = (2,3) ∨ p = (2,7) ∨ p = (6,7) ∨
          (fits rows35 p.1 p.2 ∧ ∀ k, fits rows35 p.1 k → fits rows35 p.2 k →
            p.2 = 8 ∧ k = 7)) := by decide +kernel
    have sub : lower35 ⊆ univ.filter (fun p : Fin 11 × Fin 11 =>
        p.1 < p.2 ∧ X.Adj p.1 p.2) := by
      intro p hp
      obtain ⟨lt,h⟩ := test p hp
      refine mem_filter.mpr ⟨mem_univ _,lt,?_⟩
      rcases h with rfl|rfl|rfl|rfl|rfl|⟨fit,only⟩
      · exact h10.symm
      · exact h07
      · exact h32.symm
      · exact h27
      · exact h67
      · rcases hx.common _ _ lt.ne (fits_iff.mp fit) with e|⟨k,hk,hk'⟩
        · exact e
        obtain ⟨he,rfl⟩ := only k (fits_iff.mpr (hx.disj _ _ hk))
          (fits_iff.mpr (hx.disj _ _ hk'))
        rw [he] at hk'
        exact (h78 hk'.symm).elim
    have high := hx.total
    have mass35 : (∑ i, (row rows35 i).card) = 32 := by decide +kernel
    change Nat.card X.edgeSet + (∑ i, (row rows35 i).card) ≤ 46 at high
    rw [mass35,edgeCard] at high
    have low := card_le_card sub
    rw [show lower35.card = 15 by decide +kernel] at low
    omega

end Seven
end

section
namespace Seven

open Finset SimpleGraph
open scoped Classical

-- The thirteen disjoint pairs with no common disjoint row are mandatory.
-- Rows 7 and 8 must each supply a missing column to row 10. Finally
-- the singleton 7, together with triples 5 and 6, forces edge (6,7).
private def required41 : Finset (Fin 11 × Fin 11) :=
  {(0,1),(0,5),(0,7),(1,2),(1,8),(2,3),(2,7),(3,4),(3,8),
   (4,5),(4,7),(5,8),(6,9),(7,10),(8,10),(6,7)}

set_option maxHeartbeats 2400000 in
lemma ruleOut41 {X : SimpleGraph (Fin 11)}
    (hx : Realized [70,41,22,73,38,25,112,1,6,15,120] X) : False := by
  have e67 : X.Adj 6 7 := hx.required 7 5 6 (by unfold Token; decide +kernel)
  have e710 : X.Adj 7 10 :=
    (unique_cover hx 10 7 0 (by decide +kernel) (by decide +kernel)).symm
  have e810 : X.Adj 8 10 :=
    (unique_cover hx 10 8 2 (by decide +kernel) (by decide +kernel)).symm
  have cert :
      let xs : List ℕ := [70,41,22,73,38,25,112,1,6,15,120]
      ∀ p ∈ required41, p.1 < p.2 ∧
        (p = (6,7) ∨ p = (7,10) ∨ p = (8,10) ∨
          (fits xs p.1 p.2 ∧ ∀ k, fits xs p.1 k → ¬fits xs p.2 k)) := by
    decide +kernel
  have sub : required41 ⊆ univ.filter (fun ij : Fin 11 × Fin 11 =>
      ij.1 < ij.2 ∧ X.Adj ij.1 ij.2) := by
    intro p hp
    obtain ⟨lt,h⟩ := cert p hp
    refine mem_filter.mpr ⟨mem_univ _,lt,?_⟩
    rcases h with rfl|rfl|rfl|⟨fit,no⟩
    · exact e67
    · exact e710
    · exact e810
    · rcases hx.common _ _ lt.ne (fits_iff.mp fit) with e|⟨k,hk,hk'⟩
      · exact e
      · exact (no k (fits_iff.mpr (hx.disj _ _ hk))
          (fits_iff.mpr (hx.disj _ _ hk'))).elim
  have low := card_le_card sub
  rw [← edgeCard X, show required41.card = 16 by decide +kernel] at low
  exact (show ¬ (16 : ℕ) ≤ 15 by decide) (low.trans hx.high)

end Seven
end

section
namespace Seven

open Finset SimpleGraph
open scoped Classical

/- In both lists there are fifteen pairs of disjoint rows. Coverage
forces the paths 2–1–7 and 3–4–7, ruling out 2–7 and 3–7 by triangle
freeness. Only thirteen possible exterior edges remain. -/
private def sparsePairs (xs : List ℕ) : Finset (Fin 11 × Fin 11) :=
  univ.filter fun p : Fin 11 × Fin 11 => p.1 < p.2 ∧ fits xs p.1 p.2 ∧
    (p.1 = 2 → p.2 ≠ 7) ∧ (p.1 = 3 → p.2 ≠ 7)

private lemma sparseBound {xs : List ℕ} {X : SimpleGraph (Fin 11)} (hx : Realized xs X)
    (h21 : X.Adj 2 1) (h17 : X.Adj 1 7) (h43 : X.Adj 4 3) (h47 : X.Adj 4 7)
    (small : (sparsePairs xs).card = 13) : False := by
  have n27 : ¬ X.Adj 2 7 :=
    X.isIndepSet_neighborSet_of_triangleFree hx.tri 1 h21.symm h17 (by decide)
  have n37 : ¬ X.Adj 3 7 :=
    X.isIndepSet_neighborSet_of_triangleFree hx.tri 4 h43 h47 (by decide)
  have sub : (univ.filter fun p : Fin 11 × Fin 11 => p.1 < p.2 ∧ X.Adj p.1 p.2) ⊆
      sparsePairs xs := by
    rintro ⟨i,j⟩ h
    obtain ⟨_,lt,e⟩ := mem_filter.mp h
    change X.Adj i j at e
    refine mem_filter.mpr ⟨mem_univ _,lt,fits_iff.mpr (hx.disj i j e),?_,?_⟩
    · change i = 2 → j ≠ 7
      rintro rfl rfl
      exact n27 e
    · change i = 3 → j ≠ 7
      rintro rfl rfl
      exact n37 e
  have low := hx.low
  rw [edgeCard] at low
  have bound := low.trans (card_le_card sub)
  omega

set_option maxHeartbeats 2400000 in
lemma ruleOut9 {X : SimpleGraph (Fin 11)}
    (hx : Realized [28,22,104,112,14,26,98,1,3,29,101] X) : False := by
  apply sparseBound hx
  · exact unique_cover hx 2 1 4 (by decide +kernel) (by decide +kernel)
  · exact unique_cover hx 1 7 0 (by decide +kernel) (by decide +kernel)
  · exact unique_cover hx 4 3 6 (by decide +kernel) (by decide +kernel)
  · exact unique_cover hx 4 7 0 (by decide +kernel) (by decide +kernel)
  · decide +kernel

set_option maxHeartbeats 2400000 in
lemma ruleOut12 {X : SimpleGraph (Fin 11)}
    (hx : Realized [100,70,56,88,38,26,98,1,3,29,101] X) : False := by
  apply sparseBound hx
  · exact unique_cover hx 2 1 6 (by decide +kernel) (by decide +kernel)
  · exact unique_cover hx 1 7 0 (by decide +kernel) (by decide +kernel)
  · exact unique_cover hx 4 3 6 (by decide +kernel) (by decide +kernel)
  · exact unique_cover hx 4 7 0 (by decide +kernel) (by decide +kernel)
  · decide +kernel

end Seven
end

section
namespace Seven

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 2400000 in
private lemma ruleOut0 {X : SimpleGraph (Fin 11)}
    (hx : Realized [82,44,98,28,67,76,112,1,3,15,51] X) : False := by
  exact embeds hx 2 3 ![L 2,Z 5,Z 8,L 3,Z 4,Z 9,Z 6,Z 10,Z 0,Z 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut1 {X : SimpleGraph (Fin 11)}
    (hx : Realized [74,70,56,52,67,76,112,1,3,15,51] X) : False := by
  exact embeds hx 2 3 ![Z 1,Z 6,Z 7,Z 9,L 2,L 3,Z 0,Z 8,Z 4,Z 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut2 {X : SimpleGraph (Fin 11)}
    (hx : Realized [76,13,56,50,69,74,112,1,3,15,53] X) : False := by
  exact embeds hx 4 1 ![Z 7,Z 2,L 4,Z 8,Z 0,Z 5,Z 10,Z 4,Z 1,Z 9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut3 {X : SimpleGraph (Fin 11)}
    (hx : Realized [50,76,56,50,69,74,112,1,3,15,53] X) : False := by
  exact embeds hx 6 0 ![Z 6,Z 8,L 6,L 0,Z 9,Z 10,Z 5,Z 2,Z 0,Z 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut4 {X : SimpleGraph (Fin 11)}
    (hx : Realized [56,76,56,50,69,74,112,1,3,15,53] X) : False := by
  exact embeds hx 0 1 ![Z 10,Z 9,L 0,L 1,Z 5,Z 3,Z 1,Z 6,Z 0,Z 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut5 {X : SimpleGraph (Fin 11)}
    (hx : Realized [69,76,56,50,69,74,112,1,3,15,53] X) : False := by
  exact embeds hx 1 1 ![Z 6,Z 5,Z 7,L 1,Z 9,Z 8,Z 1,Z 10,Z 0,Z 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut6 {X : SimpleGraph (Fin 11)}
    (hx : Realized [74,76,56,50,69,74,112,1,3,15,53] X) : False := by
  exact embeds hx 0 4 ![Z 4,Z 3,L 0,L 4,Z 2,Z 6,Z 9,Z 1,Z 0,Z 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut7 {X : SimpleGraph (Fin 11)}
    (hx : Realized [76,76,56,50,69,74,112,1,3,15,53] X) : False := by
  exact embeds hx 1 0 ![Z 5,Z 9,L 1,L 0,Z 10,Z 4,Z 2,Z 6,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut8 {X : SimpleGraph (Fin 11)}
    (hx : Realized [112,76,56,50,69,74,112,1,3,15,53] X) : False := by
  exact embeds hx 0 1 ![Z 4,Z 3,L 0,L 1,Z 2,Z 5,Z 10,Z 1,Z 0,Z 6]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut10 {X : SimpleGraph (Fin 11)}
    (hx : Realized [100,22,104,112,14,26,98,1,3,29,101] X) : False := by
  exact embeds hx 1 3 ![Z 6,Z 4,L 1,L 3,Z 9,Z 2,Z 1,Z 3,Z 0,Z 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut11 {X : SimpleGraph (Fin 11)}
    (hx : Realized [28,70,56,88,38,26,98,1,3,29,101] X) : False := by
  exact embeds hx 1 5 ![Z 5,Z 4,L 1,L 5,Z 10,Z 2,Z 1,Z 3,Z 0,Z 9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut13 {X : SimpleGraph (Fin 11)}
    (hx : Realized [56,76,35,28,67,44,19,112,1,6,15] X) : False := by
  have tri : X.IsNClique 3 {0,8,9} := is3Clique_triple_iff.mpr
    ⟨hx.required 8 6 0 (by unfold Token; decide +kernel),
     (unique_cover hx 9 0 3 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 9 8 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut14 {X : SimpleGraph (Fin 11)}
    (hx : Realized [88,76,35,28,67,44,19,112,1,6,15] X) : False := by
  have tri : X.IsNClique 3 {0,8,9} := is3Clique_triple_iff.mpr
    ⟨hx.required 8 6 0 (by unfold Token; decide +kernel),
     (unique_cover hx 9 0 3 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 9 8 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut15 {X : SimpleGraph (Fin 11)}
    (hx : Realized [104,76,35,28,67,44,19,112,1,6,15] X) : False := by
  have tri : X.IsNClique 3 {0,8,9} := is3Clique_triple_iff.mpr
    ⟨hx.required 8 4 0 (by unfold Token; decide +kernel),
     (unique_cover hx 9 0 3 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 9 8 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut16 {X : SimpleGraph (Fin 11)}
    (hx : Realized [56,74,37,26,69,42,21,112,1,6,15] X) : False := by
  have tri : X.IsNClique 3 {0,8,9} := is3Clique_triple_iff.mpr
    ⟨hx.required 8 6 0 (by unfold Token; decide +kernel),
     (unique_cover hx 9 0 3 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 9 8 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut17 {X : SimpleGraph (Fin 11)}
    (hx : Realized [88,74,37,26,69,42,21,112,1,6,15] X) : False := by
  have tri : X.IsNClique 3 {0,8,9} := is3Clique_triple_iff.mpr
    ⟨hx.required 8 6 0 (by unfold Token; decide +kernel),
     (unique_cover hx 9 0 3 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 9 8 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut18 {X : SimpleGraph (Fin 11)}
    (hx : Realized [104,74,37,26,69,42,21,112,1,6,15] X) : False := by
  have tri : X.IsNClique 3 {0,8,9} := is3Clique_triple_iff.mpr
    ⟨hx.required 8 4 0 (by unfold Token; decide +kernel),
     (unique_cover hx 9 0 3 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 9 8 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut19 {X : SimpleGraph (Fin 11)}
    (hx : Realized [88,56,67,28,35,100,112,1,6,15,27] X) : False := by
  have tri : X.IsNClique 3 {0,7,8} := is3Clique_triple_iff.mpr
    ⟨hx.required 7 2 0 (by unfold Token; decide +kernel),
     unique_cover hx 0 8 2 (by decide +kernel) (by decide +kernel),
     (unique_cover hx 8 7 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut20 {X : SimpleGraph (Fin 11)}
    (hx : Realized [11,11,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 2 1 ![Z 5,Z 2,Z 7,Z 8,Z 10,L 2,Z 9,Z 4,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut21 {X : SimpleGraph (Fin 11)}
    (hx : Realized [49,11,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 6 1 ![Z 4,Z 8,Z 2,Z 7,L 6,Z 3,Z 1,Z 0,Z 9,Z 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut22 {X : SimpleGraph (Fin 11)}
    (hx : Realized [52,11,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 6 0 ![Z 6,Z 8,L 6,L 0,Z 9,Z 10,Z 5,Z 2,Z 0,Z 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut23 {X : SimpleGraph (Fin 11)}
    (hx : Realized [56,11,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 6 0 ![Z 6,Z 1,L 6,L 0,Z 9,Z 10,Z 5,Z 3,Z 0,Z 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut24 {X : SimpleGraph (Fin 11)}
    (hx : Realized [67,11,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 3 2 ![Z 5,L 3,L 2,Z 9,Z 10,Z 7,Z 8,Z 1,Z 0,Z 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut25 {X : SimpleGraph (Fin 11)}
    (hx : Realized [73,11,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 4 1 ![Z 8,Z 2,Z 7,L 4,Z 0,Z 10,Z 5,Z 4,Z 1,Z 9]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut26 {X : SimpleGraph (Fin 11)}
    (hx : Realized [76,11,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 5 4 ![Z 0,Z 10,L 5,Z 5,Z 9,Z 7,Z 8,L 4,Z 1,Z 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut27 {X : SimpleGraph (Fin 11)}
    (hx : Realized [112,11,56,52,67,76,112,1,6,15,51] X) : False := by
  have tri : X.IsNClique 3 {2,7,8} := is3Clique_triple_iff.mpr
    ⟨hx.required 7 1 2 (by unfold Token; decide +kernel),
     (unique_cover hx 8 2 3 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 8 7 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut28 {X : SimpleGraph (Fin 11)}
    (hx : Realized [49,73,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 2 1 ![Z 4,Z 3,L 2,Z 7,Z 2,Z 6,Z 9,Z 1,Z 0,Z 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut29 {X : SimpleGraph (Fin 11)}
    (hx : Realized [52,73,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 6 0 ![Z 6,Z 8,L 6,L 0,Z 9,Z 10,Z 5,Z 2,Z 0,Z 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut30 {X : SimpleGraph (Fin 11)}
    (hx : Realized [56,73,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 0 2 ![Z 10,Z 9,L 0,L 2,Z 5,Z 3,Z 1,Z 6,Z 0,Z 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut31 {X : SimpleGraph (Fin 11)}
    (hx : Realized [67,73,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 4 1 ![Z 8,Z 6,Z 7,L 4,Z 1,Z 10,Z 5,Z 9,Z 0,Z 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut32 {X : SimpleGraph (Fin 11)}
    (hx : Realized [73,73,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 2 1 ![Z 6,Z 5,Z 7,L 2,Z 9,Z 4,Z 2,Z 10,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut33 {X : SimpleGraph (Fin 11)}
    (hx : Realized [76,73,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 1 4 ![Z 4,Z 3,L 1,L 4,Z 2,Z 6,Z 9,Z 1,Z 0,Z 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut34 {X : SimpleGraph (Fin 11)}
    (hx : Realized [112,73,56,52,67,76,112,1,6,15,51] X) : False := by
  exact embeds hx 2 0 ![Z 3,Z 4,L 2,L 0,Z 1,Z 10,Z 5,Z 2,Z 0,Z 6]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut36 {X : SimpleGraph (Fin 11)}
    (hx : Realized [88,37,74,42,21,69,112,1,6,15,58] X) : False := by
  have tri : X.IsNClique 3 {0,7,8} := is3Clique_triple_iff.mpr
    ⟨hx.required 7 5 0 (by unfold Token; decide +kernel),
     (unique_cover hx 8 0 3 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 8 7 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut37 {X : SimpleGraph (Fin 11)}
    (hx : Realized [26,104,37,74,21,69,112,1,6,15,58] X) : False := by
  have tri : X.IsNClique 3 {1,7,8} := is3Clique_triple_iff.mpr
    ⟨hx.required 7 5 1 (by unfold Token; decide +kernel),
     (unique_cover hx 8 1 3 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 8 7 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut38 {X : SimpleGraph (Fin 11)}
    (hx : Realized [88,104,37,74,21,69,112,1,6,15,58] X) : False := by
  have tri : X.IsNClique 3 {0,7,8} := is3Clique_triple_iff.mpr
    ⟨hx.required 7 5 0 (by unfold Token; decide +kernel),
     unique_cover hx 0 8 1 (by decide +kernel) (by decide +kernel),
     (unique_cover hx 8 7 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut39 {X : SimpleGraph (Fin 11)}
    (hx : Realized [76,35,28,67,44,19,112,1,6,15,120] X) : False := by
  have tri : X.IsNClique 3 {7,8,10} := is3Clique_triple_iff.mpr
    ⟨(unique_cover hx 8 7 0 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 10 7 0 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 10 8 2 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut40 {X : SimpleGraph (Fin 11)}
    (hx : Realized [74,37,26,69,42,21,112,1,6,15,120] X) : False := by
  have tri : X.IsNClique 3 {7,8,10} := is3Clique_triple_iff.mpr
    ⟨(unique_cover hx 8 7 0 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 10 7 0 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 10 8 2 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut42 {X : SimpleGraph (Fin 11)}
    (hx : Realized [56,88,35,28,67,82,100,1,6,27,45] X) : False := by
  have tri : X.IsNClique 3 {0,7,8} := is3Clique_triple_iff.mpr
    ⟨hx.required 7 2 0 (by unfold Token; decide +kernel),
     (unique_cover hx 8 0 5 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 8 7 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut43 {X : SimpleGraph (Fin 11)}
    (hx : Realized [104,21,56,42,69,82,100,1,6,27,45] X) : False := by
  have tri : X.IsNClique 3 {0,7,8} := is3Clique_triple_iff.mpr
    ⟨hx.required 7 4 0 (by unfold Token; decide +kernel),
     (unique_cover hx 8 0 6 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 8 7 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut44 {X : SimpleGraph (Fin 11)}
    (hx : Realized [88,56,67,28,35,21,100,1,6,27,106] X) : False := by
  have tri : X.IsNClique 3 {0,7,8} := is3Clique_triple_iff.mpr
    ⟨hx.required 7 5 0 (by unfold Token; decide +kernel),
     (unique_cover hx 8 0 6 (by decide +kernel) (by decide +kernel)).symm,
     (unique_cover hx 8 7 0 (by decide +kernel) (by decide +kernel)).symm⟩
  exact tri.not_cliqueFree hx.tri

set_option maxHeartbeats 2400000 in
private lemma ruleOut45 {X : SimpleGraph (Fin 11)}
    (hx : Realized [11,25,112,100,11,21,97,1,6,30,106] X) : False := by
  exact embeds hx 5 1 ![Z 6,Z 10,L 5,Z 7,Z 9,Z 8,Z 1,Z 5,Z 0,Z 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut46 {X : SimpleGraph (Fin 11)}
    (hx : Realized [21,25,112,100,11,21,97,1,6,30,106] X) : False := by
  exact embeds hx 1 1 ![Z 4,Z 9,L 1,Z 7,Z 2,Z 3,Z 1,Z 6,Z 0,Z 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut47 {X : SimpleGraph (Fin 11)}
    (hx : Realized [25,25,112,100,11,21,97,1,6,30,106] X) : False := by
  exact embeds hx 2 1 ![Z 10,Z 9,Z 7,L 2,Z 5,Z 4,Z 2,Z 6,Z 0,Z 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut48 {X : SimpleGraph (Fin 11)}
    (hx : Realized [97,25,112,100,11,21,97,1,6,30,106] X) : False := by
  exact embeds hx 1 1 ![Z 4,Z 10,L 1,Z 7,Z 2,Z 3,Z 1,Z 5,Z 0,Z 6]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut49 {X : SimpleGraph (Fin 11)}
    (hx : Realized [100,25,112,100,11,21,97,1,6,30,106] X) : False := by
  exact embeds hx 0 1 ![Z 6,Z 8,L 0,L 1,Z 9,Z 10,Z 5,Z 2,Z 0,Z 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut50 {X : SimpleGraph (Fin 11)}
    (hx : Realized [104,25,112,100,11,21,97,1,6,30,106] X) : False := by
  exact embeds hx 2 0 ![Z 3,Z 4,L 2,L 0,Z 1,Z 6,Z 9,Z 2,Z 0,Z 10]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut51 {X : SimpleGraph (Fin 11)}
    (hx : Realized [112,25,112,100,11,21,97,1,6,30,106] X) : False := by
  exact embeds hx 0 1 ![Z 6,Z 1,L 0,L 1,Z 9,Z 10,Z 5,Z 3,Z 0,Z 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
private lemma ruleOut52 {X : SimpleGraph (Fin 11)}
    (hx : Realized [22,14,112,104,7,38,70,1,6,57,89] X) : False := by
  exact embeds hx 3 0 ![Z 4,Z 3,L 3,Z 8,L 0,Z 2,Z 1,Z 0,Z 5,Z 6]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 2400000 in
lemma excluded {xs : List ℕ} (h : xs ∈ leaves) (X : SimpleGraph (Fin 11))
    (hx : Realized xs X) : False := by
  simp only [leaves, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact ruleOut34 hx
  · exact ruleOut35 hx
  · exact ruleOut36 hx
  · exact ruleOut37 hx
  · exact ruleOut38 hx
  · exact ruleOut39 hx
  · exact ruleOut40 hx
  · exact ruleOut41 hx
  · exact ruleOut42 hx
  · exact ruleOut43 hx
  · exact ruleOut44 hx
  · exact ruleOut45 hx
  · exact ruleOut46 hx
  · exact ruleOut47 hx
  · exact ruleOut48 hx
  · exact ruleOut49 hx
  · exact ruleOut50 hx
  · exact ruleOut51 hx
  · exact ruleOut52 hx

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

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
  unfold OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3
  intro V L Z G inst S hL htri hcommon h46 _small havoid X m A B T
    h14 h15 nonempty _degree _single hA hB _cut
  have hmass : (∑ j, (S j).card) + m ≤ 46 := Seven.mass G h46
  have h32 : (∑ j, (S j).card) ≤ 32 := by omega
  obtain ⟨p,b,r,hb,hp,hr⟩ := Seven.normalize S nonempty hA hB
  obtain ⟨q,d,t,hd,hq,ht⟩ := Seven.expand S p b r hb hp hr h32
  by_contra hmiss
  exact Seven.impossible (Seven.covering G hL htri hcommon hmiss q) (by simp)
    (Seven.realize G hL htri hcommon h46 havoid h14 h15 hmiss q) hd hq ht
end
