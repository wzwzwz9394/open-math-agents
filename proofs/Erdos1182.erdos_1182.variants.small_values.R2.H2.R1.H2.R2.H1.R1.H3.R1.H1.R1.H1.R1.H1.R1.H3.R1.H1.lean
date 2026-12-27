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
-- For 14 or 15 exterior edges and no singleton rows, keep row multiplicities.
-- Normalize the pairs first. Coverage and avoidance of the specified profile
-- reduce 60 starts to 124 terminal lists. Counts of possible and forced edges
-- eliminate 118 lists. The remaining six use coverage, triangle-freeness,
-- an edge budget and two explicit embeddings of the ten-vertex graph.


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

def seeds : List (List ℕ) := [[3],[3,3],[3,5],[3,12],[3,12,48]]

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

def exceptions : List (List ℕ) :=
  [[3,12,15,112,19,35,67,28,44,76,112],
   [3,12,48,15,53,112,74,50,56,69,50],
   [3,12,48,15,53,112,74,50,56,69,56],
   [3,12,48,15,53,112,74,50,56,69,69],
   [3,12,48,15,53,112,74,50,56,69,74],
   [3,12,48,15,53,112,74,50,56,69,112]]

end Seven
end

section
namespace Seven

open Finset SimpleGraph
open scoped Classical

def Profile (x y z : Finset (Fin 7)) : Prop :=
  y.card = 3 ∧ z.card = 3 ∧ x.card = 2 ∧ x ⊆ z ∪ y ∧
    (x ∩ z).card = 1 ∧ (z ∩ y).card + (x ∩ y).card = 3

/-- Every pair of columns is covered, and any missing column is covered
by a disjoint row. The last condition records the profile being sought. -/
structure Cover (l : List ℕ) : Prop where
  bound : ∀ t ∈ l, t < 128
  pair : ∀ i j : Fin 7, i ≠ j → ∃ t ∈ l, i ∈ cols t ∧ j ∈ cols t
  other : ∀ t ∈ l, ∀ i : Fin 7, i ∉ cols t →
    ∃ r ∈ l, i ∈ cols r ∧ Disjoint (cols t) (cols r)
  miss : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, ¬Profile (cols x) (cols y) (cols z)

lemma covering (G : SimpleGraph V) [DecidableRel G.Adj]
    (hL : ∀ a b, ¬G.Adj (L a) (L b)) (htri : G.CliqueFree 3)
    (hcommon : ∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) :
    let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
    (¬ ∃ x y z, Profile (S x) (S y) (S z)) →
    ∀ p : Equiv.Perm (Fin 7), Cover ((List.finRange 11).map (code S p)) := by
  intro S hmiss p
  have inc (j : Fin 11) (i : Fin 7) :
      i ∈ cols (code S p j) ↔ G.Adj (L (p i)) (Z j) := by
    rw [code_mem]
    simp only [S, mem_filter, mem_univ, true_and]
  have mem (j : Fin 11) : code S p j ∈ (List.finRange 11).map (code S p) :=
    List.mem_map.mpr ⟨j, by simp, rfl⟩
  constructor
  · intro t ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact code_lt S p j
  · intro i j hne
    have hne' : L (p i) ≠ L (p j) := fun h => hne (p.injective (Sum.inl.inj h))
    obtain ⟨a,h₁,h₂⟩ := hcommon (L (p i)) (L (p j)) hne' (hL _ _)
    cases a with
    | inl a => exact (hL _ a h₁).elim
    | inr a => exact ⟨_,mem a,(inc a i).mpr h₁,(inc a j).mpr h₂⟩
  · intro t ht i hnot
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    obtain ⟨a,h₁,h₂⟩ := hcommon (L (p i)) (Z j) (by simp [L,Z])
      (fun h => hnot ((inc j i).mpr h))
    cases a with
    | inl a => exact (hL _ a h₁).elim
    | inr a =>
      refine ⟨_,mem a,(inc a i).mpr h₁,disjoint_left.mpr ?_⟩
      intro k hk hk'
      exact G.isIndepSet_neighborSet_of_triangleFree htri (L (p k))
        ((inc j k).mp hk) ((inc a k).mp hk') h₂.ne h₂
  · intro x hx y hy z hz hp
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hz
    apply hmiss
    refine ⟨a,b,c,?_⟩
    unfold Profile
    rw [code_map S p a, code_map S p b, code_map S p c]
    simp only [← map_union, ← map_inter, map_subset_map, card_map]
    exact hp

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

end Seven.Search
end

section
namespace Seven.Search

def leaves : List (List ℕ) :=
  [[28,44,84,112,104,67,35,19,11,7,3],
   [28,76,52,112,104,67,35,19,11,7,3],
   [44,52,84,88,104,67,35,19,11,7,3],
   [28,100,52,88,104,67,35,19,11,7,3],
   [28,100,84,56,104,67,35,19,11,7,3],
   [76,52,84,56,104,67,35,19,11,7,3],
   [52,44,76,112,88,67,35,19,11,7,3],
   [28,100,44,112,88,67,35,19,11,7,3],
   [44,84,100,56,88,67,35,19,11,7,3],
   [76,52,100,56,88,67,35,19,11,7,3],
   [28,100,76,112,56,67,35,19,11,7,3],
   [84,44,76,112,56,67,35,19,11,7,3],
   [112,28,44,76,67,35,19,112,3,3,15],
   [76,28,44,76,67,35,19,112,3,3,15],
   [67,28,44,76,67,35,19,112,3,3,15],
   [44,28,44,76,67,35,19,112,3,3,15],
   [35,28,44,76,67,35,19,112,3,3,15],
   [28,28,44,76,67,35,19,112,3,3,15],
   [19,28,44,76,67,35,19,112,3,3,15],
   [42,84,56,88,70,38,25,97,3,5,30],
   [50,76,56,88,70,38,25,97,3,5,30],
   [74,52,56,88,70,38,25,97,3,5,30],
   [82,44,56,88,70,38,25,97,3,5,30],
   [82,44,76,50,28,26,97,70,3,5,57],
   [74,52,84,42,28,26,97,70,3,5,57],
   [98,28,76,50,44,42,81,70,3,5,57],
   [74,52,100,26,44,42,81,70,3,5,57],
   [98,28,84,42,52,50,73,70,3,5,57],
   [82,44,100,26,52,50,73,70,3,5,57],
   [37,52,26,74,69,42,81,112,3,12,15],
   [37,21,26,74,69,42,81,112,3,12,15],
   [74,37,26,100,21,42,81,112,3,12,15],
   [56,22,41,70,73,38,81,112,3,12,15],
   [25,22,41,70,73,38,81,112,3,12,15],
   [70,41,22,104,25,38,81,112,3,12,15],
   [37,26,84,42,69,74,49,112,3,12,15],
   [100,26,21,42,69,74,49,112,3,12,15],
   [37,26,21,42,69,74,49,112,3,12,15],
   [41,22,88,38,73,70,49,112,3,12,15],
   [104,22,25,38,73,70,49,112,3,12,15],
   [41,22,25,38,73,70,49,112,3,12,15],
   [22,52,70,73,41,98,25,112,3,12,15],
   [22,38,70,73,41,98,25,112,3,12,15],
   [22,84,38,73,41,98,25,112,3,12,15],
   [22,73,50,41,100,70,25,112,3,12,15],
   [22,73,38,41,100,70,25,112,3,12,15],
   [97,22,41,88,38,70,25,112,3,12,15],
   [73,22,41,88,38,70,25,112,3,12,15],
   [97,22,56,73,38,70,25,112,3,12,15],
   [41,22,56,73,38,70,25,112,3,12,15],
   [50,84,41,73,38,70,25,112,3,12,15],
   [22,84,41,73,38,70,25,112,3,12,15],
   [52,82,41,73,38,70,25,112,3,12,15],
   [22,82,41,73,38,70,25,112,3,12,15],
   [112,22,41,73,38,70,25,112,3,12,15],
   [104,22,41,73,38,70,25,112,3,12,15],
   [97,22,41,73,38,70,25,112,3,12,15],
   [73,22,41,73,38,70,25,112,3,12,15],
   [70,22,41,73,38,70,25,112,3,12,15],
   [52,22,41,73,38,70,25,112,3,12,15],
   [50,22,41,73,38,70,25,112,3,12,15],
   [41,22,41,73,38,70,25,112,3,12,15],
   [38,22,41,73,38,70,25,112,3,12,15],
   [25,22,41,73,38,70,25,112,3,12,15],
   [22,22,41,73,38,70,25,112,3,12,15],
   [22,41,82,73,100,38,25,112,3,12,15],
   [26,56,74,69,37,98,21,112,3,12,15],
   [26,42,74,69,37,98,21,112,3,12,15],
   [26,88,42,69,37,98,21,112,3,12,15],
   [26,69,50,37,104,74,21,112,3,12,15],
   [26,69,42,37,104,74,21,112,3,12,15],
   [97,26,37,84,42,74,21,112,3,12,15],
   [69,26,37,84,42,74,21,112,3,12,15],
   [97,26,52,69,42,74,21,112,3,12,15],
   [37,26,52,69,42,74,21,112,3,12,15],
   [50,88,37,69,42,74,21,112,3,12,15],
   [26,88,37,69,42,74,21,112,3,12,15],
   [56,82,37,69,42,74,21,112,3,12,15],
   [26,82,37,69,42,74,21,112,3,12,15],
   [112,26,37,69,42,74,21,112,3,12,15],
   [100,26,37,69,42,74,21,112,3,12,15],
   [97,26,37,69,42,74,21,112,3,12,15],
   [74,26,37,69,42,74,21,112,3,12,15],
   [69,26,37,69,42,74,21,112,3,12,15],
   [56,26,37,69,42,74,21,112,3,12,15],
   [50,26,37,69,42,74,21,112,3,12,15],
   [42,26,37,69,42,74,21,112,3,12,15],
   [37,26,37,69,42,74,21,112,3,12,15],
   [26,26,37,69,42,74,21,112,3,12,15],
   [21,26,37,69,42,74,21,112,3,12,15],
   [26,37,82,69,104,42,21,112,3,12,15],
   [112,28,76,44,67,35,19,112,3,12,15],
   [76,28,76,44,67,35,19,112,3,12,15],
   [67,28,76,44,67,35,19,112,3,12,15],
   [44,28,76,44,67,35,19,112,3,12,15],
   [35,28,76,44,67,35,19,112,3,12,15],
   [28,28,76,44,67,35,19,112,3,12,15],
   [19,28,76,44,67,35,19,112,3,12,15],
   [56,69,50,100,25,81,38,74,3,12,53],
   [56,50,69,98,88,25,38,74,3,12,53],
   [84,56,69,50,41,97,22,74,3,12,53],
   [56,50,69,82,104,41,22,74,3,12,53],
   [73,22,100,97,25,70,42,3,12,48,85],
   [88,100,82,37,25,70,42,3,12,48,85],
   [88,37,82,73,97,22,42,3,12,48,85],
   [112,56,69,50,74,112,3,12,48,15,53],
   [74,56,69,50,74,112,3,12,48,15,53],
   [69,56,69,50,74,112,3,12,48,15,53],
   [56,56,69,50,74,112,3,12,48,15,53],
   [50,56,69,50,74,112,3,12,48,15,53],
   [82,37,69,26,84,104,3,12,48,23,43],
   [74,97,37,26,84,104,3,12,48,23,43],
   [81,38,70,25,84,104,3,12,48,23,43],
   [73,98,38,25,84,104,3,12,48,23,43],
   [98,100,25,70,37,42,3,12,48,85,90],
   [82,100,25,70,37,42,3,12,48,85,90],
   [81,100,25,70,37,42,3,12,48,85,90],
   [88,98,25,70,37,42,3,12,48,85,90],
   [84,98,25,70,37,42,3,12,48,85,90],
   [73,104,97,22,37,42,3,12,48,85,90],
   [88,73,97,22,37,42,3,12,48,85,90],
   [84,73,97,22,37,42,3,12,48,85,90],
   [82,104,73,22,37,42,3,12,48,85,90],
   [81,104,73,22,37,42,3,12,48,85,90]]

end Seven.Search
end

section
namespace Seven.Search

/- The branching scheme is adapted from
https://github.com/lefttosolve2/open-math-agents/pull/377949.
Here the state records lists, including repeated supports. If a column
requirement is already satisfied we may still need another copy of a
row to reach length eleven. Complete lists use a separate edge test. -/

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
    if n == 0 && leaves[t % 1024]? == some P then some (0,t >>> 10) else none
  else if i < 7 then
    if j < 8 then
      let q := column i &&& column j
      if j < 7 && i != j && (A &&& q) == 0 then some (R &&& q,t) else none
    else
      let u := j - 8
      let q := column i &&& away u
      if A.testBit u && !u.testBit i && (A &&& q) == 0 then some (R &&& q,t) else none
  else none

/-- In the branch containing v, a second copy of v is still allowed.
In all later branches we know v is absent from the remaining rows. -/
def branches (run : ℕ → ℕ → ℕ → Option ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | k+1, R, Q, z =>
    if Q = 0 then some z else
    let v := Q.log2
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
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at test
        let x := z % 2048 / 8 - 8
        have hx : x ∈ l := from_bit h test.1.1
        have hi' : x.testBit i.val = false := test.1.2
        have ix : i ∉ cols x := by simp [cols,hi']
        obtain ⟨w,hw,hwi,dis⟩ := h.cover.other x hx i ix
        have wb := h.cover.bound w hw
        refine demand h _ test.2 ⟨w,hw,?_⟩
        rw [Nat.testBit_and, Bool.and_eq_true, column_bit i w wb,
          away_bit x w (h.cover.bound x hx) wb]
        exact ⟨hwi,dis⟩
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
        by_cases hv : Q.log2 ∈ T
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
  let v := f.opts.log2
  ⟨f.c.fuel - 1, v :: f.c.chosen, f.c.seen ||| 2^v, f.c.pool⟩
def drop (f : Fork) : Fork :=
  let b := 2^f.opts.log2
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
  by_cases yes : f.opts.log2 ∈ T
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
  [[3],
   [3,3],
   [3,3,15],
   [3,3,29],
   [3,3,60],
   [3,5],
   [3,5,15],
   [3,5,27],
   [3,5,30],
   [3,5,57],
   [3,5,58],
   [3,5,120],
   [3,12],
   [3,12,15],
   [3,12,23],
   [3,12,51],
   [3,12,53],
   [3,12,113],
   [3,12,48],
   [3,12,48,15],
   [3,12,48,23],
   [3,12,48,71],
   [3,12,48,85],
   [3,12,48,31],
   [3,12,48,79],
   [3,12,48,87],
   [3,12,48,15,15],
   [3,12,48,15,23],
   [3,12,48,15,51],
   [3,12,48,15,53],
   [3,12,48,15,71],
   [3,12,48,15,83],
   [3,12,48,15,85],
   [3,12,48,15,113],
   [3,12,48,23,23],
   [3,12,48,23,27],
   [3,12,48,23,29],
   [3,12,48,23,43],
   [3,12,48,23,45],
   [3,12,48,23,71],
   [3,12,48,23,75],
   [3,12,48,23,77],
   [3,12,48,23,85],
   [3,12,48,23,89],
   [3,12,48,23,92],
   [3,12,48,23,105],
   [3,12,48,23,108],
   [3,12,48,71,71],
   [3,12,48,71,75],
   [3,12,48,71,77],
   [3,12,48,71,83],
   [3,12,48,71,85],
   [3,12,48,71,89],
   [3,12,48,71,92],
   [3,12,48,71,116],
   [3,12,48,71,120],
   [3,12,48,85,85],
   [3,12,48,85,86],
   [3,12,48,85,90],
   [3,12,48,85,106]]

end Seven
end

section
namespace Seven.Search

private def start0 := initial [3]
private def split2 := fork start0 16
private def state3 := pick split2
private def split5 := fork state3 617
private def state6 := pick split5
private def split8 := fork state6 467
private def state9 := pick split8
private def split11 := fork state9 619
private def state12 := pick split11
private def split14 := fork state12 17
private def state15 := pick split14
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch16 : Closed state15 :=
  part state15 0x8b18180f (by decide +kernel)

private def split17 := drop split14
private def state18 := pick split17
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch19 : Closed state18 :=
  part state18 0x8a8c180f4c94180f2d0c180f9328180f6a00c4b430603d483500623d8c729260c07962a0c0781921c3da9510603c1010e2ec06410174a544180f2e0628c4b2620c07a6860c079702e03b54aa64a0c07b2620c07a905a05d8872d021cb553250603cc52d02e94a88301e5c30e20603c18828 (by decide +kernel)

private def split20 := drop split17
private def state21 := pick split20
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch22 : Closed state21 :=
  part state21 0x45260c07962a0c0798e1ec064140f5c584180f1e042884b2620c07b2620c078e860c07a90a348180fc388180f0623a18301ea428d20603da803116ab359310603c7430603c79d1a40c07e1c40c0783154a4180f1ea0c4780b554a4180f54a4180f0503d55430603c79d1a40c07e1c40c078311e0b2964820 (by decide +kernel)

private def split23 := drop split20
private def state24 := pick split23
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch25 : Closed state24 :=
  part state24 0x19310603d9310603e8a30603cb7018a348180f2d2a948301ec988301e0a28a30603cb7018a348180f2d34690301e6259310603c142cd16ac988301e6a18301f4458301e3868301e68c8301e6265490603c0c51a40c07e1c40c07831350c180fc22c180f1c34180f3464180f3132a48301e0630930603c749a320c07b2620c07d2a20c07820c388180f0622d19310603c7430603c0c29059b4690301f8710301e0c47430603d4a96c64c4180f5203868301eb4cc52d0c388180f0622d1a60b0 (by decide +kernel)

private def split26 := drop split23
private def state27 := pick split26
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch28 : Closed state27 :=
  part state27 0x641c180f (by decide +kernel)

private def split29 := drop split26
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch13 : Closed state12 :=
  divide state12 17 (by decide +kernel)
    (step split14 branch16
    (step split17 branch19
    (step split20 branch22
    (step split23 branch25
    (step split26 branch28
    (endFork split29 (by decide +kernel)))))))

private def split30 := drop split11
private def state31 := pick split30
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch32 : Closed state31 :=
  part state31 0x22a30603d5070603c1896ea22c180f1c34180f2132a48301e0628d20603cb48b51600c4b749940c07962a0c07d2a20c078203285a47a8f04a98180f8b18180f022a948301ec988301eaa18301f1630301e061a6152c0c0795160c078ae3464180f54a4180f9524180f030d254aa5160c0781115c68c8301ea948301f2a48301e0625070603c0c152c0c07a54c0c07c58c0c07811941c180f0303cd2a60603e2c60603c08a942d8c988301ea425070603c5a152c0c07a54c0c07c58c0c0781164c4180f5aa0455290603d68295692b569070603c5a152c0c07a54c0c07c58c0c0781154a4180f5a03ba9510603c68e0603da5820692b569070603c68e0603c10254c0c07c58c0c07811a41c180f1680812a60603e2c60603c08ad354a4180f5a06530e20603c18828 (by decide +kernel)

private def split33 := drop split30
private def state34 := pick split33
private def split36 := fork state34 32
private def state37 := pick split36
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch38 : Closed state37 :=
  part state37 0x64c4180f1d0c180f8b18180fc22c180f1c34180f3464180f3132a48301e0628d20603f0e20603c18d1160c078e1a0c079a320c0798e8b18180fa348180f3123a18301f1630301f2650301f4690301ed401881816ab347b18e8b18180fa348180f312c988301e3a18301f1630301e5ce8d20603f0e20603c18a64a0c078312e64545a82b4c94180f4d0c180f8b18180f3464180f9524180f5205ce8d20603f0e20603c189a320c07a6860c07c58c0c07c9940c07d1a40c078280634518301e9928301e6259310603c188282e645565ac9 (by decide +kernel)

private def split39 := drop split36
private def state40 := pick split39
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch41 : Closed state40 :=
  part state40 0x64c4180f (by decide +kernel)

private def split42 := drop split39
private def state43 := pick split42
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch44 : Closed state43 :=
  part state43 0x3464180f (by decide +kernel)

private def split45 := drop split42
private def state46 := pick split45
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch47 : Closed state46 :=
  part state46 0x25070603c5a0b02a58180f4a98180f8b18180f0225458301f2838301e3470301e54b0301e5c22c60603c08952c0c07c58c0c0798a3132a48301e0614a8ed2a58180f8b18180f2a58180f8b18180f52a628c4ca260c078116a6a54d202bc41c180f1a38180f2a58180f2e85c22c60603c08e20e0c078b02a58180f4a98180f8b18180f0238b08301e5518301e044c4e2c20c0782822ad4c758e9 (by decide +kernel)

private def split48 := drop split45
private def state49 := pick split48
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch50 : Closed state49 :=
  part state49 0x8a4c180f (by decide +kernel)

private def split51 := drop split48
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch35 : Closed state34 :=
  divide state34 32 (by decide +kernel)
    (step split36 branch38
    (step split39 branch41
    (step split42 branch44
    (step split45 branch47
    (step split48 branch50
    (endFork split51 (by decide +kernel)))))))

private def split52 := drop split33
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch10 : Closed state9 :=
  divide state9 619 (by decide +kernel)
    (step split11 branch13
    (step split30 branch32
    (step split33 branch35
    (endFork split52 (by decide +kernel)))))

private def split53 := drop split8
private def state54 := pick split53
private def split56 := fork state54 49
private def state57 := pick split56
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch58 : Closed state57 :=
  part state57 0x928c180f6a858a8301e68c8301ed407aa54c0c078206a86838301e2c0a960603d2a60603e2c60603c089a320c07b505145ba4ca0603e9070603c68e0603c6930603cb150603c8552a20c078201ea9530301f1630301e0452930603ca960603d2a60603c08a8a3464180fa544180f0412650301e0807aa54c0c07a5260c078112154a88301e0814516b5a65a4103542c54180f3464180f6a0a550301e081aa162a0c0796160c078b03268180f52a8180f9328180f032d413598e8b18180f524c180f2c54180f3268180f52a8180f2c2c180f16064d0301ea550301f2650301e06535d2a20c078208b18180f524c180f9328180f22a3acd190603e9510603c1029540c07a9260c07a9540c07c9940c07b531d74858301e2c0c9a0603d4aa0603e4ca0603c0cd2a20c078204d6628c4b2620c07e2c20c07828 (by decide +kernel)

private def split59 := drop split56
private def state60 := pick split59
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch61 : Closed state60 :=
  part state60 0x12498301e54b0301eb553250603d5290603d68174050b555070603c58152c0c07a54c0c07c58c0c0781154a4180f5a0a287749940c078e93268180f050b553250603d5290603d680285aa9928301e9858301e2c0c9a0603d4aa0603e4ca0603c0cad04d643a2c60603c84b2620c07d2a20c07820 (by decide +kernel)

private def split62 := drop split59
private def state63 := pick split62
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch64 : Closed state63 :=
  part state63 0x9328180f (by decide +kernel)

private def split65 := drop split62
private def state66 := pick split65
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch67 : Closed state66 :=
  part state66 0x8b18180f (by decide +kernel)

private def split68 := drop split65
private def state69 := pick split68
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch70 : Closed state69 :=
  part state69 0x650c180f (by decide +kernel)

private def split71 := drop split68
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch55 : Closed state54 :=
  divide state54 49 (by decide +kernel)
    (step split56 branch58
    (step split59 branch61
    (step split62 branch64
    (step split65 branch67
    (step split68 branch70
    (endFork split71 (by decide +kernel)))))))

private def split72 := drop split53
private def state73 := pick split72
private def split75 := fork state73 17
private def state76 := pick split75
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch77 : Closed state76 :=
  part state76 0x8b18180f (by decide +kernel)

private def split78 := drop split75
private def state79 := pick split78
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch80 : Closed state79 :=
  part state79 0x6518301e9928301e64d0301ea550301f8858301e3470301e64d0301ea550301ea400ca6b64c4180fc584180f05064d0301e6518301e9928301ea948301ec988301e3470301e3ccc9a0603da48284c2c180f1a38180f3268180f328c180f4c94180f54a4180f64c4180f0620a14aa64a0c07b2620c07a900329ac8717621c0a076a954c94180f64c4180f5206518301e9928301e63a8d20603cc4b2620c07e2c20c07828a348180f328c180f4c94180f312c988301f8b08301e0a0c9a0603c142cb4d62b887033a348180fa28c180f4c94180f31c3da8d20603cc4b2620c07e2c20c078281a38180fa28c180f4c94180f54a4180f64c4180f550c180f5214690301f8710301e0c41426860c07a954c94180f64c4180f5214690301f4518301e9928301e6259310603f1610603c140315962b8b9970 (by decide +kernel)

private def split81 := drop split78
private def state82 := pick split81
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch83 : Closed state82 :=
  part state82 0x29260c07962a0c07a6b2144259310603e9510603c1029260c07962a0c079a320c07b2620c078d1c0c07ac9040a550301e5858301e3470301ea498301e58a8301e68c8301ec988301eb241029540c07962a0c07a9464c4180f5200653598e1ec58a8301e58a8301e6381016c528c988301ea414870603d2930603cb150603c84b2620c07d2a20c078200418710301e9ac5718e6040cf0930603cb150603c84b2620c07d2a20c07820c388180f1a38180fc24c180f2c54180f3464180f64c4180f1a38180f594b241016860c07962a0c07a9464c4180f5218498301e58a8301e4259310603e9510603c1061c40c078316962b8798f0 (by decide +kernel)

private def split84 := drop split81
private def state85 := pick split84
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch86 : Closed state85 :=
  part state85 0x1a38180f (by decide +kernel)

private def split87 := drop split84
private def state88 := pick split87
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch89 : Closed state88 :=
  part state88 0x641c180f (by decide +kernel)

private def split90 := drop split87
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch74 : Closed state73 :=
  divide state73 17 (by decide +kernel)
    (step split75 branch77
    (step split78 branch80
    (step split81 branch83
    (step split84 branch86
    (step split87 branch89
    (endFork split90 (by decide +kernel)))))))

private def split91 := drop split72
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch7 : Closed state6 :=
  divide state6 467 (by decide +kernel)
    (step split8 branch10
    (step split53 branch55
    (step split72 branch74
    (endFork split91 (by decide +kernel)))))

private def split92 := drop split5
private def state93 := pick split92
private def split95 := fork state93 620
private def state96 := pick split95
private def split98 := fork state96 404
private def state99 := pick split98
private def split101 := fork state99 33
private def state102 := pick split101
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch103 : Closed state102 :=
  part state102 0xd460c078d1c0c07c58c0c079ca3938b08301e0a06a30603c68e0603e2c60603ce51c91a38180f696d29a482815ab569070603c68e0603c7ae2c20c078f01ea3cc780ad4a98180f8b18180f0234838301e7385b52a20c07818168d305828d1eaa34100f31e09530301f1630301e04569aa520c07ad0 (by decide +kernel)

private def split104 := drop split101
private def state105 := pick split104
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch106 : Closed state105 :=
  part state105 0x6a18301f1630301f1458301e2a4d190603d5290603e5490603c0c25160c0781115868c8301ea948301f2a48301e061aa0acc41c180f6a654b0301e9530301f1630301e044d190603da816ec584180f040d50560111585458301e2b15290603d448186a668c8301ed408a831 (by decide +kernel)

private def split107 := drop split104
private def state108 := pick split107
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch109 : Closed state108 :=
  part state108 0x2a520c07aa520c0796860c07c58c0c07c9940c07c9460c07a64a0c07aa520c079c90502b0b150603c8535051a0c47a96860c07c58c0c07aa520c07ca920c07e1160c078e1a0c0790954a4180f9524180f03058a8301e5b0e52906963cf0e20603c188f0 (by decide +kernel)

private def split110 := drop split107
private def state111 := pick split110
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch112 : Closed state111 :=
  part state111 0x544c180f (by decide +kernel)

private def split113 := drop split110
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch100 : Closed state99 :=
  divide state99 33 (by decide +kernel)
    (step split101 branch103
    (step split104 branch106
    (step split107 branch109
    (step split110 branch112
    (endFork split113 (by decide +kernel))))))

private def split114 := drop split98
private def state115 := pick split114
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch116 : Closed state115 :=
  part state115 0x15130603d5290603d5290603cb430603e2c60603e4ca0603e4a30603d3250603d5290603ce482815858a8301e429a828d0623d4b430603e2c60603d5290603e5490603f08b0603c70d0603c84aa520c07ca920c078182c54180f2d87294834b1e78710301e0c4781a860c07c58c0c07d1160c078a93464180f54a4180f9524180f0309458301eb28561a320c07aa520c07ca920c078181c34180f6a668c8301ed412a60603c560113464180f6a0b28b762c20c07aca6a82b0088ac2a2c180f158a948301ea240c3533464180f6a045418d1a40c07821 (by decide +kernel)

private def split117 := drop split114
private def state118 := pick split117
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch119 : Closed state118 :=
  part state118 0x2a260c07952c0c079a0e0c079a0e0c0783116c2d0a960603e2c60603c089a320c07952c0c07a6860c07c58c0c07c9940c07915062a30b8302341c180fc41c180f2a58180f3464180f2e85c22c60603c088a92a2c180f1c34180f3464180f54a4180f2a58180f3464180f5185d1448187840d29070603c68e0603ca960603c6a30603ce4e2c20c078282eca30b80ad8b18180f022b569070603c70d0603ce70b639cd305a0b05a654b0301e9530301f1630301e0455290603d68021 (by decide +kernel)

private def split120 := drop split117
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch97 : Closed state96 :=
  divide state96 404 (by decide +kernel)
    (step split98 branch100
    (step split114 branch116
    (step split117 branch119
    (endFork split120 (by decide +kernel)))))

private def split121 := drop split95
private def state122 := pick split121
private def split124 := fork state122 24
private def state125 := pick split124
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch126 : Closed state125 :=
  part state125 0xa948301e5a18301f1630301f2650301e58a8301f4a88301f8498301e58a8301e68c8301e7269510603c10194c388180f06258a8301e5a18301f1630301f2650301f4690301ed50b150603cd190603da8031924c180f2c54180f3464180f39d1630301f2650301e724b430603e2c60603e4ca0603e8d20603da80310406507aa8d1ea0c45b1ce8b18180f9328180f392a948301e5a18301f1630301f2650301e68c8301f4a88301e650ba61c40c078314c94180f2d0c180f8b18180f9328180f2e98710301e0c4d190603c189942e84547a82c4c94180f4d0c180f8b18180f9328180f3464180fa544180f15a9928301ea948301eb40ba61c40c078313464180f4d0c180f8b18180f9328180fa348180fa28c180f4c94180f54a4180f3938b08301e0a018c9460c07a64a0c07aa520c079ce8b18180f9328180f3929a18301f1630301f2650301eb430e20603c188282e845546289 (by decide +kernel)

private def split127 := drop split124
private def state128 := pick split127
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch129 : Closed state128 :=
  part state128 0x54a4180f (by decide +kernel)

private def split130 := drop split127
private def state131 := pick split130
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch132 : Closed state131 :=
  part state131 0x3464180f (by decide +kernel)

private def split133 := drop split130
private def state134 := pick split133
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch135 : Closed state134 :=
  part state134 0x29070603c68e0603cca0f31e09530301f1630301e0469070603c68e0603ca960603cb8458c0c07811a544180f1a4c180fa41c180f1a38180f2a58180f2e11630301e04468e0603e2c60603ce51c9a544180f0406516a8ad1a38180f8b18180f1a38180f8b18180f5aa045491ca3934858301f2838301e3470301e3c12a60603e2c60603c0881122ad516a9e30598838301e3470301e54b0301e454b99708b18180f0238838301e3470301e3c12a60603e2c60603c08e2c20c078d460c07e20e0c078d1c0c078f04a98180f8b18180f0223470301f1630301e728e4e2c20c0782822ad50560a9 (by decide +kernel)

private def split136 := drop split133
private def state137 := pick split136
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch138 : Closed state137 :=
  part state137 0x8a2c180f (by decide +kernel)

private def split139 := drop split136
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch123 : Closed state122 :=
  divide state122 24 (by decide +kernel)
    (step split124 branch126
    (step split127 branch129
    (step split130 branch132
    (step split133 branch135
    (step split136 branch138
    (endFork split139 (by decide +kernel)))))))

private def split140 := drop split121
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch94 : Closed state93 :=
  divide state93 620 (by decide +kernel)
    (step split95 branch97
    (step split121 branch123
    (endFork split140 (by decide +kernel))))

private def split141 := drop split92
private def state142 := pick split141
private def split144 := fork state142 621
private def state145 := pick split144
private def split147 := fork state145 41
private def state148 := pick split147
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch149 : Closed state148 :=
  part state148 0x31070603c68e0603c6930603ce4d2a20c078201eca34780ac4a98180f8b18180f022d531070603c70d0603c758b616ab34583532a58180f4a98180f8b18180f02268c8301ed431610603c6930603c68e0603e2c60603ce51c9a544180f0403498301e3470301f1630301e728e48d1c0c07acb59208056354941c180f1a38180f2a58180f9524180f1585c22c60603c0895160c07ca0e0c078d1c0c07952c0c079708b18180f02254b0301f1630301e628c4ca920c078186a78838301e3470301e54b0301e5c0b80ac8b18180f0238838301e2d966e2c20c078b02a58180f2e85ccb8458c0c078116a63acd190603da8115 (by decide +kernel)

private def split150 := drop split147
private def state151 := pick split150
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch152 : Closed state151 :=
  part state151 0x9928301e68c8301e68c8301e9a18301f1630301f2650301f2498301e58a8301e68c8301e724100ad4c94180f314b41460312e89a18301f1630301e68c8301f2a48301f4458301e3868301e68c8301e6265490603c0c0ed4c94180f394a4165973a348180f0625c0d190603cd190603d3430603e2c60603e4ca0603e4930603cb150603cd190603ce482015a9928301e6296828c0625d13430603e2c60603cd190603e5490603e88b0603c70d0603cd190603cc4ca920c078181da9928301e729482cb2e74690301e0c4b8115 (by decide +kernel)

private def split153 := drop split150
private def state154 := pick split153
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch155 : Closed state154 :=
  part state154 0x348c180f (by decide +kernel)

private def split156 := drop split153
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch146 : Closed state145 :=
  divide state145 41 (by decide +kernel)
    (step split147 branch149
    (step split150 branch152
    (step split153 branch155
    (endFork split156 (by decide +kernel)))))

private def split157 := drop split144
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch143 : Closed state142 :=
  divide state142 621 (by decide +kernel)
    (step split144 branch146
    (endFork split157 (by decide +kernel)))

private def split158 := drop split141
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch4 : Closed state3 :=
  divide state3 617 (by decide +kernel)
    (step split5 branch7
    (step split92 branch94
    (step split141 branch143
    (endFork split158 (by decide +kernel)))))

private def split159 := drop split2
private def state160 := pick split159
private def split162 := fork state160 361
private def state163 := pick split162
private def split165 := fork state163 48
private def state166 := pick split165
private def split168 := fork state166 41
private def state169 := pick split168
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch170 : Closed state169 :=
  part state169 0xc388180f (by decide +kernel)

private def split171 := drop split168
private def state172 := pick split171
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch173 : Closed state172 :=
  part state172 0x1a38180f1a38180f1a4c180f2c54180f4a98180f21a4259310603e9510603c1034b1a4c180f1a38180f2a58180f341c180f1a38180f2a58180f4a98180f4e0045a51a320c07b2620c07d2a20c078206927586930603ccb0ee1d268c8301ec988301f4a88301e0824ca0603c6930603cb150603c8690964c4180fa544180f0409530301e3470301e3470301e065a58d260c078e93464180f64c4180fa544180f040d254516b924c180f32c3b8749a320c07b2620c07d2a20c078209328180f924c180f2c54180f21a4259310603e9510603c10254c0c07c9260c078ee9328180f1d29530301e43484b2620c07d2a20c078205145ace91d0 (by decide +kernel)

private def split174 := drop split171
private def state175 := pick split174
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch176 : Closed state175 :=
  part state175 0x68e0603ca960603da534915aa948301e061a6152c0c0795160c078ad3464180f54a4180f9524180f030d25698d1c0c07952c0c07b4a6922b55290603c5a34c2a58180f03054b0301e045a53495a63b8cb52a20c07990 (by decide +kernel)

private def split177 := drop split174
private def state178 := pick split177
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch179 : Closed state178 :=
  part state178 0x4a98180f (by decide +kernel)

private def split180 := drop split177
private def state181 := pick split180
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch182 : Closed state181 :=
  part state181 0xa48c180f (by decide +kernel)

private def split183 := drop split180
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch167 : Closed state166 :=
  divide state166 41 (by decide +kernel)
    (step split168 branch170
    (step split171 branch173
    (step split174 branch176
    (step split177 branch179
    (step split180 branch182
    (endFork split183 (by decide +kernel)))))))

private def split184 := drop split165
private def state185 := pick split184
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch186 : Closed state185 :=
  part state185 0xa544180f (by decide +kernel)

private def split187 := drop split184
private def state188 := pick split187
private def split190 := fork state188 363
private def state191 := pick split190
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch192 : Closed state191 :=
  part state191 0xb230603d4aa0603c103542c54180fc42c180f16064d0301ea550301f2650301e065a80292c8c180f2c54180f320081aa162a0c07b526a4429a80291eaa352a60603c6930603cb150603cb0b0603c68e0603cc9a0603cb150603cc849940c0781964c4180f0409530301e3498301ec838301e3470301e54b0301e9530301e9d138011642c180f1a38180f3268180f32c6424ca0603c0cb2620c078205152498301e58a8301e5858301e2c0c9a0603d4aa0603e4ca0603c0c90d2144247ab2620c078204a98180f924c180f32c3ba4ca0603c088eb6a63a52a60603d2a60603d3a90d4a98180f4ea0648510964c4180f040a28e9289 (by decide +kernel)

private def split193 := drop split190
private def state194 := pick split193
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch195 : Closed state194 :=
  part state194 0x9328180f (by decide +kernel)

private def split196 := drop split193
private def state197 := pick split196
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch198 : Closed state197 :=
  part state197 0x24930603cb150603cd190603cb230603d4aa0603da802916c72ce48f5040a352a60603e4930603ca960603d2a60603ccb0ee32c748758e951468c8301ec988301e08144916 (by decide +kernel)

private def split199 := drop split196
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch189 : Closed state188 :=
  divide state188 363 (by decide +kernel)
    (step split190 branch192
    (step split193 branch195
    (step split196 branch198
    (endFork split199 (by decide +kernel)))))

private def split200 := drop split187
private def state201 := pick split200
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch202 : Closed state201 :=
  part state201 0x4b0c180f (by decide +kernel)

private def split203 := drop split200
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch164 : Closed state163 :=
  divide state163 48 (by decide +kernel)
    (step split165 branch167
    (step split184 branch186
    (step split187 branch189
    (step split200 branch202
    (endFork split203 (by decide +kernel))))))

private def split204 := drop split162
private def state205 := pick split204
private def split207 := fork state205 364
private def state208 := pick split207
private def split210 := fork state208 48
private def state211 := pick split210
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch212 : Closed state211 :=
  part state211 0x25230603d2a60603d5130603ca960603ca8b0603c549a320c07aa520c07ca920c078180426595130603ca960603ca8b0603c549a320c07aa520c07ca920c07818042a898301ea948301f2a48301e0614a34b1e74458301e2a4d190603d5290603e5490603c0c02132464068e0603ca960603da534964c4180f1a38180f696d29a4a943ac2ba5490603ce861c40c07829 (by decide +kernel)

private def split213 := drop split210
private def state214 := pick split213
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch215 : Closed state214 :=
  part state214 0x7230603d8b20603c70d0603c70d0603c0c353c44c180f1e064d0301ec590301e085a80291c8c180f1c34180f9524180f3a03868301e3868301e061a9b526a4429a802916ab352a60603ca8b0603c70d0603c7130603ca960603cc9a0603c70d0603ce802154a4180f9524180f0309530301ea898301e54b0301e5458301e2a4d190603d5290603e5490603c0c11602275a5490603ce80215954458301e3868301e3898301e3c0c9a0603d8b20603c1090d2144245aaa520c07ca920c078184a98180fa22c180f3ac2b8eb3541582a52a60603d2a60603d3a90d4a98180f4ea0848510954a4180f9524180f030b28c92c9 (by decide +kernel)

private def split216 := drop split213
private def state217 := pick split216
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch218 : Closed state217 :=
  part state217 0x9524180f (by decide +kernel)

private def split219 := drop split216
private def state220 := pick split219
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch221 : Closed state220 :=
  part state220 0x4b0c180f (by decide +kernel)

private def split222 := drop split219
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch209 : Closed state208 :=
  divide state208 48 (by decide +kernel)
    (step split210 branch212
    (step split213 branch215
    (step split216 branch218
    (step split219 branch221
    (endFork split222 (by decide +kernel))))))

private def split223 := drop split207
private def state224 := pick split223
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch225 : Closed state224 :=
  part state224 0xc22c180f1a38180f2a58180f022d299310603c68e0603c79820694a50eb0aec388180f15268c8301e6918301e9530301ea550301e6393a1893ac2b8e861c40c078299524180f0306a18301f2a48301f4458301e3868301e68c8301e3918301ec590301ed40148f63186245aca920c0781859a9530301f4458301e3470301e9530301e758571d63242b054aca3464180f54a4180f9524180f030b2708b0603da532620c07b4a5287585761c40c078a93464180f348c180f4a98180f52a8180f312758571d0c388180f0532a48301e06018116 (by decide +kernel)

private def split226 := drop split223
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch206 : Closed state205 :=
  divide state205 364 (by decide +kernel)
    (step split207 branch209
    (step split223 branch225
    (endFork split226 (by decide +kernel))))

private def split227 := drop split204
private def state228 := pick split227
private def split230 := fork state228 366
private def state231 := pick split230
private def split233 := fork state231 278
private def state234 := pick split233
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch235 : Closed state234 :=
  part state234 0xd430603cd190603cd190603e3230603d2a60603d4aa0603d4930603cb150603cd190603d6482015c748e818c0529d23230603d2a60603cd190603d5290603ccb0ee1dc72cc91904e6c590301e0a5380d260c07b2620c078d1c0c07a54c0c079925920806930603c68e0603ce59c91a38180f4a98180f324b24100ac6a83470301e9530301e045650184a98180f030b29a9aa0e0c078d1c0c07952c0c07a54c0c07a700225458301e0c15290603d448186a665b1070603c68e0603ca960603d2a60603d38270158044ac30603ca960603d2a60603d4528959a9530301eb2964e2c20c078306a63acd190603da8031 (by decide +kernel)

private def split236 := drop split233
private def state237 := pick split236
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch238 : Closed state237 :=
  part state237 0xd430603cd190603cd190603e3230603d2a60603d4aa0603d4930603cb150603cd190603d6482015c748e818c0529d23230603d2a60603cd190603d5290603ccb0ee1dc72cc91904e6c590301e0a53861c40c07831 (by decide +kernel)

private def split239 := drop split236
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch232 : Closed state231 :=
  divide state231 278 (by decide +kernel)
    (step split233 branch235
    (step split236 branch238
    (endFork split239 (by decide +kernel))))

private def split240 := drop split230
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch229 : Closed state228 :=
  divide state228 366 (by decide +kernel)
    (step split230 branch232
    (endFork split240 (by decide +kernel)))

private def split241 := drop split227
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch161 : Closed state160 :=
  divide state160 361 (by decide +kernel)
    (step split162 branch164
    (step split204 branch206
    (step split227 branch229
    (endFork split241 (by decide +kernel)))))

private def split242 := drop split159
private def state243 := pick split242
private def split245 := fork state243 233
private def state246 := pick split245
private def split248 := fork state246 40
private def state249 := pick split248
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch250 : Closed state249 :=
  part state249 0xc584180f (by decide +kernel)

private def split251 := drop split248
private def state252 := pick split251
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch253 : Closed state252 :=
  part state252 0xc618301e54b0301e54b0301e9898301e54b0301e64d0301e7256aa9540c07c9940c078191d6b40108b6396724cb49940c079ce16c2d8109cb9328180f3923acba28c62c8180f5138898301e54b0301e4418b20603e8d20603c10830 (by decide +kernel)

private def split254 := drop split251
private def state255 := pick split254
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch256 : Closed state255 :=
  part state255 0x14c30603d4aa0603e4ca0603ca960603ca960603e3130603ca960603cc9a0603d90b0603c5819340c07a9540c07c9940c0781904254b0301e54b0301e0854601951474944a743194858301e3470301e4414aa0603e4ca0603c0c952c0c07c6160c078b03268180f52a8180f9328180f03254b0301ea30e92894e854b0301e54b0301e5d1460195147494498a5a462475952c0c07952c0c07c6260c07952c0c0799340c07ac93aca550301f2650301e064759d0042a550301e2d565a9540c07ac952ab345a8b5042b2d4aa0603d648eb4e86328d20603cc4830 (by decide +kernel)

private def split257 := drop split254
private def state258 := pick split257
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch259 : Closed state258 :=
  part state258 0x2a8c180f (by decide +kernel)

private def split260 := drop split257
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch247 : Closed state246 :=
  divide state246 40 (by decide +kernel)
    (step split248 branch250
    (step split251 branch253
    (step split254 branch256
    (step split257 branch259
    (endFork split260 (by decide +kernel))))))

private def split261 := drop split245
private def state262 := pick split261
private def split264 := fork state262 237
private def state265 := pick split264
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch266 : Closed state265 :=
  part state265 0x948c180f330c180f042d30a960603cc9a0603da48302ed2a48301e9898301e54b0301e68c8301f2a48301eb2cb99122214690301e084b82a260c07952c0c07e1160c078a93464180f54a4180f9524180f0304488851a40c07821544c180f2a58180fc22c180f15268c8301ea948301f2a48301e06089110060b5456aa520c07ad00426598b20603c1495860c07ca920c07d1460c07952c0c07952c0c07c6260c07952c0c0799340c079d00422d565a9540c07ac94e86328d20603cc4ca260c07952c0c0791062c8180fa348180f0420a07130603c70d0603e5490603ce80e1a0c078e1a0c0798a5a4b4010b4c2a58180fc22c180f1c34180f3464180f318b48c4ca920c078182a58180fc22c180f15cb54549a320c07952c0c0798c5a46265490603c0c34a224d2418295 (by decide +kernel)

private def split267 := drop split264
private def state268 := pick split267
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch269 : Closed state268 :=
  part state268 0x544c180f2a58180fc22c180f15268c8301ea948301f2a48301e0608911062c8180fa348180f0434518301ea948301ea898301e54b0301e4418b20603e8d20603c108e260c078e1a0c07ca920c079d0a348180f042d30a960603f08b0603c5751a40c078a93464180f54a4180f9524180f030449a482852ac618301f2a48301ea898301e54b0301e4418b20603e8d20603c108e260c07b1640c078e1a0c07aa520c07ad0042d30a960603f08b0603d8b20603d6a8a93464180f54a4180f9524180f030449a4830948c180f54a4180f630c180f9524180f544c180f2a58180f220c590301f4690301e0841861160c078e1a0c0790e21a4255290603e5490603c0c34c2a58180fc22c180f1a38180f2a58180f152d28d190603d5290603e5490603c0c1126920a14a996 (by decide +kernel)

private def split270 := drop split267
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch263 : Closed state262 :=
  divide state262 237 (by decide +kernel)
    (step split264 branch266
    (step split267 branch269
    (endFork split270 (by decide +kernel))))

private def split271 := drop split261
private def state272 := pick split271
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch273 : Closed state272 :=
  part state272 0x2a860c0799460c0782169854b0301e64d0301ed241427554a4180f8c4c180f2a58180f3464180f54a4180f3969cc8911062c8180f0429c28d20603c18aa860c0799460c0782169854b0301e64d0301ed241427554a4180f8c4c180f2a58180f3464180f54a4180f3969cc8911062c8180f0429c06a30603d9310603c68e0603ca960603c893490503518301e3470301e72ce48d1c0c07952c0c079126920a056ad554a4180f5a00c4cb0ee (by decide +kernel)

private def split274 := drop split271
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch244 : Closed state243 :=
  divide state243 233 (by decide +kernel)
    (step split245 branch247
    (step split261 branch263
    (step split271 branch273
    (endFork split274 (by decide +kernel)))))

private def split275 := drop split242
private def state276 := pick split275
private def split278 := fork state276 169
private def state279 := pick split278
private def split281 := fork state279 852
private def state282 := pick split281
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch283 : Closed state282 :=
  part state282 0x3518301ea498301e6618301f8858301e3470301e64d0301ea550301f2650301e064180d1c0c078d1c0c078f631c3d8eb18c3134690301e3d8c70f64e86328d20603cc48ac596a550301eb241031860c078d1c0c078d1c0c07b1640c07d2160c078d1c0c0791052a8180f032a34ba31640c07a895aa3d5468195185d18b20603d448ac3972650301e7258b20603e8d20603c68e0603c68e0603c68e0603c68e0603c0cacb4e6649649cb1a38180f1a38180f596649648d1c0c07acb324b24e52923922b01862c20c07828 (by decide +kernel)

private def split284 := drop split281
private def state285 := pick split284
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch286 : Closed state285 :=
  part state285 0x19460c07e2160c078d1c0c0799340c07a9540c07a90032c618301e3470301e3470301f1858301e3470301e64d0301e6400c9cb9328180f392c590301f4690301f8898301e3470301eb2d4aa0603d648f61a38180f1a38180f03272e4ca0603ce48f03268180f62c8180fa348180f0422b01862c20c07828 (by decide +kernel)

private def split287 := drop split284
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch280 : Closed state279 :=
  divide state279 852 (by decide +kernel)
    (step split281 branch283
    (step split284 branch286
    (endFork split287 (by decide +kernel))))

private def split288 := drop split278
private def state289 := pick split288
private def split291 := fork state289 173
private def state292 := pick split291
private def split294 := fork state292 725
private def state295 := pick split294
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch296 : Closed state295 :=
  part state295 0xd260c07a6160c078d1c0c0799340c079909328180f0326518301ea618301e064180d1c0c07b4b3268180f6920a0bb10e4c2c180f1a38180f3268180f3212650301e06530b0603c68e0603cc9a0603d4aa0603d480198c8c180f060d24142752ed1858301e3470301e64d0301ea550301ea400cc6460c07a9860c078190603470301ed2cc9a0603da48284ea43484b1860c078d1c0c078d1c0c0782951a0654617462c8180f51272e4ca0603ce48d1c0c078d1c0c078d1c0c078d1c0c078196969cc893493963470301e3470301ed2c893491a38180f696449a49ca5247241852a20c07820 (by decide +kernel)

private def split297 := drop split294
private def state298 := pick split297
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch299 : Closed state298 :=
  part state298 0x29260c07d2160c078d1c0c0799340c07a9540c07a900334918301e6618301e3470301ed2cc9a0603da48302ec3470301e3470301f1858301e3470301e4400c9cb9328180f3925c14aa0603d8b20603c14d2a20c07820 (by decide +kernel)

private def split300 := drop split297
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch293 : Closed state292 :=
  divide state292 725 (by decide +kernel)
    (step split294 branch296
    (step split297 branch299
    (endFork split300 (by decide +kernel))))

private def split301 := drop split291
private def state302 := pick split301
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch303 : Closed state302 :=
  part state302 0xd260c07a6160c078d1c0c0799340c079909328180f0329858301e3470301e64d0301e6424ca0603c0ca6160c078d1c0c0799340c07a9540c07a900326518301e0c1a48285aa758bb10e1a38180f1a38180f2ec06479b4b3268180f6926438301e5858301e3470301e64d0301e6424ca0603c0c8194ea758bb38206b1858301e3470301e64d0301e6424ca0603c0cc6160c078d1c0c0799340c07a9540c07a900331858301e3470301e64d0301ea550301ea400cc6460c078306920a16aa753ac43484b2620c07d2a20c07820 (by decide +kernel)

private def split304 := drop split301
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch290 : Closed state289 :=
  divide state289 173 (by decide +kernel)
    (step split291 branch293
    (step split301 branch303
    (endFork split304 (by decide +kernel))))

private def split305 := drop split288
private def state306 := pick split305
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch307 : Closed state306 :=
  part state306 0xca18301e6518301e3470301e3470301e065a599340c07b490509d630b0603c68e0603cd190603c102742244414aa0603c0cb2620c07a709328180f062ca18301e6518301e3470301e3470301e065a599340c07b490509d630b0603c68e0603cd190603c102742244414aa0603c0cb2620c07a7064c4180f5200c4eb0ae (by decide +kernel)

private def split308 := drop split305
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch277 : Closed state276 :=
  divide state276 169 (by decide +kernel)
    (step split278 branch280
    (step split288 branch290
    (step split305 branch307
    (endFork split308 (by decide +kernel)))))

private def split309 := drop split275
private def state310 := pick split309
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch311 : Closed state310 :=
  part state310 0x25230603cae01605c4d01405d2d15c1ba0cc3f62260c0795a0240b8db0200ba5a1b62701a80e05d2e15a1bc030174b82695430603d2e25a0563746d87da48c180f2b6028171b4020174b456c4e83400c0ba5b2b42780202e96c6d32860c07a5b4b40b04e89c8c8c180f0040ba5b2b80c80002e970ada6860c07a5c4b60a86d25d2bc9741115c4ba08d2d15b2b42683e07b0618498301e0a188b0603e88b0603c10190e0c07a90e0c07c90e0c07818 (by decide +kernel)

private def split312 := drop split309
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1 : Closed start0 :=
  divide start0 16 (by decide +kernel)
    (step split2 branch4
    (step split159 branch161
    (step split242 branch244
    (step split275 branch277
    (step split309 branch311
    (endFork split312 (by decide +kernel)))))))

private def start1 := initial [3,3]
private def split314 := fork start1 16
private def state315 := pick split314
private def split317 := fork state315 617
private def state318 := pick split317
private def split320 := fork state318 467
private def state321 := pick split320
private def split323 := fork state321 619
private def state324 := pick split323
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch325 : Closed state324 :=
  part state324 0x19070603d9310603d9310603e8a30603cb4aa520c07b2620c07828a28c180f2d26259310603c142cd16ac988301e6a18301e0628d20603f0e20603c189a860c078180418710301e0c45a32620c078e860c07acda348180fc388180f0623a18301ea416861c40c07831168d305845260c07962a0c078f61eb8b08301e3c08510964c4180f64c4180f0620c45aacd64c4180f0623c05aaa520c078f50623c1652c90411518301e9928301e0c4188f631ca498301e58a8301e3da9510603c101762e94a88301e5c0c518964c4180f4d0c180f1daa553250603d9310603d4817621c43968174a544180f2e18710301e0c414458c0c07811 (by decide +kernel)

private def split326 := drop split323
private def state327 := pick split326
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch328 : Closed state327 :=
  part state327 0x22a30603d5070603cb7018a348180f2d22d45816e9328180f3285a47a8f04a98180f8b18180f022a948301ec988301eaa18301f1630301ed30a960603c0c34952a9458301e2b8d190603d5290603e5490603c0c011022a50b632620c07a90022c988301eb414aad5022a948301eb407752a20c07b495aa04408ad354a4180f5a06530e20603c18828 (by decide +kernel)

private def split329 := drop split326
private def state330 := pick split329
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch331 : Closed state330 :=
  part state330 0x22930603e5070603c58152c0c07a54c0c07c58c0c078112a2c180f0226265490603c0c2951da54b0301f1630301e628c4ca260c07a953480af1070603c68e0603ca960603cb8458c0c078110238b08301e0a08ab531d63a4d190603d9310603d9310603c7430603e2c60603c0c51a40c07e1c40c07831a22c180f1c34180f3464180f3120c40c0b559a63a2c60603e8d20603cc4b2620c0783122a2d415a64a0c07a6860c07c58c0c07973a348180fc388180f06268c8301e0c41417322ab2d64820 (by decide +kernel)

private def split332 := drop split329
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch322 : Closed state321 :=
  divide state321 619 (by decide +kernel)
    (step split323 branch325
    (step split326 branch328
    (step split329 branch331
    (endFork split332 (by decide +kernel)))))

private def split333 := drop split320
private def state334 := pick split333
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch335 : Closed state334 :=
  part state334 0xca18301f1630301f2650301f2498301e54b0301eb40ba2d5022a948301eb41450ee9328180f1d264d0301eb553250603d5290603d682d54c94180f032b413590e8b18180f212c988301f4a88301e0824a30603da80f54a98180f6a8044d190603da828a2dd2650301f4838301e3470301e0807aa54c0c07c58c0c078114a4c180f51468c8301f4a88301e0824ca0603c7aa54c0c078205145ad699696a858a8301e68c8301ed414aa0603daa162a0c078196a09acc7458c0c07a9260c07962a0c0799340c07a9540c078194d74a88301e0822c60603d4930603c759a320c07d2a20c0782052a8180f524c180f1d60669510603c1026b3146259310603f1610603c14031 (by decide +kernel)

private def split336 := drop split333
private def state337 := pick split336
private def split339 := fork state337 17
private def state340 := pick split339
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch341 : Closed state340 :=
  part state340 0x8b18180f (by decide +kernel)

private def split342 := drop split339
private def state343 := pick split342
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch344 : Closed state343 :=
  part state343 0x19460c07a64a0c0799340c07a9540c078194d6c988301f8b08301e0a0c9a0603cca30603d3250603d5290603d9310603da48284c2c180f1a38180f3268180f050a400ca6b21c5d876a954c94180f64c4180f5206518301e9928301e6259310603f1610603c1451a40c078284d62b887033a348180fa28c180f4c94180f1ed4690301e6259310603f1610603c140d1c0c07d1460c07a64a0c07aa520c07b2620c078310509a18301ea428d20603c140315962b8b9970 (by decide +kernel)

private def split345 := drop split342
private def state346 := pick split345
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch347 : Closed state346 :=
  part state346 0x14930603cb150603c8510964c4180fa544180f040a498301e58a8301e68c8301ec988301eb241029540c0796160c078d1c0c0782052a8180f5200653598e1ec58a8301e58a8301e5b14a32620c07a90521c180f0402b8c73020678498301e58a8301e4259310603e9510603c1061c40c078d1c0c07e1260c07962a0c079a320c07b2620c07ac90405a18301ea401061c40c078316962b8798f0 (by decide +kernel)

private def split348 := drop split345
private def state349 := pick split348
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch350 : Closed state349 :=
  part state349 0x1a38180f (by decide +kernel)

private def split351 := drop split348
private def state352 := pick split351
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch353 : Closed state352 :=
  part state352 0x641c180f (by decide +kernel)

private def split354 := drop split351
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch338 : Closed state337 :=
  divide state337 17 (by decide +kernel)
    (step split339 branch341
    (step split342 branch344
    (step split345 branch347
    (step split348 branch350
    (step split351 branch353
    (endFork split354 (by decide +kernel)))))))

private def split355 := drop split336
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch319 : Closed state318 :=
  divide state318 467 (by decide +kernel)
    (step split320 branch322
    (step split333 branch335
    (step split336 branch338
    (endFork split355 (by decide +kernel)))))

private def split356 := drop split317
private def state357 := pick split356
private def split359 := fork state357 620
private def state360 := pick split359
private def split362 := fork state360 404
private def state363 := pick split362
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch364 : Closed state363 :=
  part state363 0x544c180f54a4180f54a4180f2d0c180f8b18180f9328180f050d41468311ea5a18301f1630301ea948301f2a48301e0614834b1e78710301e0c4781a860c07c58c0c07c5160c078a93464180f54a4180f9524180f0309458301e2b0d190603d5290603e5490603c0c0ac02268c8301ed40b762c20c07b541582b00c3533464180f6a0454188d460c079c9c584180f0503518301e725a482815ab569070603c68e0603c780f015a9530301f1630301e0469070603c5b52a20c07b4c1603d4798f04a98180f8b18180f022b4d5290603d68021 (by decide +kernel)

private def split365 := drop split362
private def state366 := pick split365
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch367 : Closed state366 :=
  part state366 0x544c180f54a4180f54a4180f2d0c180f8b18180f9328180f050d41468311ea5a18301f1630301ea948301f2a48301e0614834b1e78710301e0c4781a860c07c58c0c07d1160c078a93464180f54a4180f9524180f0309458301e2b0d190603d5290603e5490603c0c3504a98180f6a0b28b762c20c07b541582b00c3533464180f6a045418d1a40c07821 (by decide +kernel)

private def split368 := drop split365
private def state369 := pick split368
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch370 : Closed state369 :=
  part state369 0xa898301e54b0301e6838301e6838301e2d85a152c0c07c58c0c078113464180f2a58180f062a30b8302341c180fc41c180f2a58180f2e11630301e0445495160c078e1a0c079a320c07aa520c07952c0c07974512061e1034a41c180f1a38180f2a58180f0505c056c58c0c078115ab4838301e3868301e2d85a0b05a654b0301e9530301f1630301e0455290603d68021 (by decide +kernel)

private def split371 := drop split368
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch361 : Closed state360 :=
  divide state360 404 (by decide +kernel)
    (step split362 branch364
    (step split365 branch367
    (step split368 branch370
    (endFork split371 (by decide +kernel)))))

private def split372 := drop split359
private def state373 := pick split372
private def split375 := fork state373 24
private def state376 := pick split375
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch377 : Closed state376 :=
  part state376 0x2a520c0796860c07c58c0c07c9940c07962a0c07d2a20c078203298710301e0c4b150603cb430603e2c60603e4ca0603e8d20603da8031924c180f2c54180f3464180f3920c4101941eaa345b1ce8b18180f9328180f392a948301e5a18301f1630301f2650301e5d30e20603c18a64a0c078312e84547a82c4c94180f4d0c180f8b18180f9328180f3464180fa544180f5a05d30e20603c189a320c07a6860c07c58c0c07c9940c07d1a40c078280632518301e9928301ea948301e724188282e845546289 (by decide +kernel)

private def split378 := drop split375
private def state379 := pick split378
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch380 : Closed state379 :=
  part state379 0x54a4180f (by decide +kernel)

private def split381 := drop split378
private def state382 := pick split381
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch383 : Closed state382 :=
  part state382 0x3464180f (by decide +kernel)

private def split384 := drop split381
private def state385 := pick split384
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch386 : Closed state385 :=
  part state385 0x14838301e3470301e3cc78254c0c07c58c0c07811a41c180f1a38180f2a58180f2e11630301e0469510603c6930603c089c9a544180f0406516a8ad1a38180f8b18180f1a38180f8b18180f524728e4d2160c078116a8b54f182cc41c180f1a38180f2a58180f2e65c22c60603c08e20e0c078d1c0c078f04a98180f8b18180f0238b08301e3518301e044e4e2c20c0782822ad50560a9 (by decide +kernel)

private def split387 := drop split384
private def state388 := pick split387
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch389 : Closed state388 :=
  part state388 0x8a2c180f (by decide +kernel)

private def split390 := drop split387
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch374 : Closed state373 :=
  divide state373 24 (by decide +kernel)
    (step split375 branch377
    (step split378 branch380
    (step split381 branch383
    (step split384 branch386
    (step split387 branch389
    (endFork split390 (by decide +kernel)))))))

private def split391 := drop split372
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch358 : Closed state357 :=
  divide state357 620 (by decide +kernel)
    (step split359 branch361
    (step split372 branch374
    (endFork split391 (by decide +kernel))))

private def split392 := drop split356
private def state393 := pick split392
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch394 : Closed state393 :=
  part state393 0xd230603d3250603cd190603cd190603d3430603e2c60603e4ca0603c102d05180c4ba26860c07c58c0c079a320c07ca920c07818520b2cb9d1a40c078312e068c8301e68c8301e9a18301f1630301f2650301e0816828c0625d13430603e2c60603cd190603e5490603c0c2905965ce8d20603c1897022b8838301e3470301e080780ac4a98180f8b18180f022d531070603c70d0603c5b2cd160d4ca960603d2a60603e2c60603c089a320c07b50c584180f1a4c180f3934a88301e0806930603ce4ac90402b1aa4a0e0c078d1c0c07952c0c079708b18180f0225458301e044c4ca920c078186a78838301e3470301e54b0301e2b22c60603c08e20e0c078b02a58180f2e11630301e045a98eb3464180f6a045414a6d (by decide +kernel)

private def split395 := drop split392
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch316 : Closed state315 :=
  divide state315 617 (by decide +kernel)
    (step split317 branch319
    (step split356 branch358
    (step split392 branch394
    (endFork split395 (by decide +kernel)))))

private def split396 := drop split314
private def state397 := pick split396
private def split399 := fork state397 361
private def state400 := pick split399
private def split402 := fork state400 48
private def state403 := pick split402
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch404 : Closed state403 :=
  part state403 0x29230603d2a60603da48ad54a4180f69854b0301e061a4ad36922b55290603da6152c0c07b4a692b4c77196a544180f3203470301e3470301e3498301e58a8301e4259310603e9510603c1034b1a4c180f1a38180f2a58180f022d28d190603d9310603e9510603c103493ac3498301e3b8749a320c07b2620c07d2a20c078209328180f1a4c180f2c54180f212c988301f4a88301e0812a60603c68e0603da5820692a28b5c9260c078ee1d268c8301ec988301f4a88301e0824ca0603e4930603cb150603c84b2620c07d2a20c078204a98180f924c180f1d24259310603e9510603c1028a2d6748e861c40c07829 (by decide +kernel)

private def split405 := drop split402
private def state406 := pick split405
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch407 : Closed state406 :=
  part state406 0xa544180f (by decide +kernel)

private def split408 := drop split405
private def state409 := pick split408
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch410 : Closed state409 :=
  part state409 0x12498301e58a8301e68c8301e0a4e48f5040a352a60603e4930603ca960603d2a60603c770eb1d2a28d190603d9310603c1028922d2650301e5918301ea550301ed50b150603c0cb500525918301e58a8301e641aa162a0c0790a6a00a47aa8d4a98180f1a4c180f2c54180f2c2c180f1a38180f3268180f3212650301e0659310603c10254c0c078d260c07b20e0c078d1c0c07952c0c07a54c0c07a70022c858301e3470301e64d0301e6424ca0603c0cb2620c078205152498301e58a8301e064848f564c4180f0409530301f2498301e3ba4ca0603da98e94a98180f21a42884b2620c078205147494496b (by decide +kernel)

private def split411 := drop split408
private def state412 := pick split411
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch413 : Closed state412 :=
  part state412 0x4b0c180f (by decide +kernel)

private def split414 := drop split411
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch401 : Closed state400 :=
  divide state400 48 (by decide +kernel)
    (step split402 branch404
    (step split405 branch407
    (step split408 branch410
    (step split411 branch413
    (endFork split414 (by decide +kernel))))))

private def split415 := drop split399
private def state416 := pick split415
private def split418 := fork state416 364
private def state419 := pick split418
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch420 : Closed state419 :=
  part state419 0x4b0c180f9524180f1c8c180f62c8180f1c34180f6a6085a80291c8c180f1c34180f9524180f3a03868301ed4c853500522d566a54c0c0795160c078e1a0c078e260c07952c0c0799340c079d0042a948301f2a48301e0612a60603d5130603ca960603c0c1163ad2a48301e74010acaa22c180f1c34180f0424245aaa520c07ca920c078184a98180fa22c180f15c2b054a54c0c0790d2144255290603e5490603c0c2ca324b265230603d2a60603d5130603ca960603ca8b0603c549a320c07aa520c07ca920c078180426595130603ca960603ca8b0603c549a320c07aa520c07ca920c07818042a898301ea948301f2a48301ed2c79d1160c078a93464180f54a4180f9524180f030084c9190692c988301ed254a1d615d2a48301e7430e20603c14830 (by decide +kernel)

private def split421 := drop split418
private def state422 := pick split421
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch423 : Closed state422 :=
  part state422 0x308b0603da532620c07b4a5287585761c40c078a93464180f348c180f4a98180f52a8180f312758571d0c388180f0532a48301e060d430603e5490603e88b0603c70d0603cd190603c1498916b2a48301e06166a54c0c07d1160c078d1c0c07a54c0c078ae1582a5651a320c07aa520c07ca920c078185938458301ea50eb0aec388180f15268c8301e6918301e9530301ea550301e758571d0c388180f0532a48301e06018116 (by decide +kernel)

private def split424 := drop split421
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch417 : Closed state416 :=
  divide state416 364 (by decide +kernel)
    (step split418 branch420
    (step split421 branch423
    (endFork split424 (by decide +kernel))))

private def split425 := drop split415
private def state426 := pick split425
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch427 : Closed state426 :=
  part state426 0x350c180f3464180f3464180f8c8c180f4a98180f52a8180f040740c60294e91918301e9530301e68c8301ea948301e3b8c91904e6c590301e0a53861c40c07831350c180f3464180f3464180f8c8c180f4a98180f52a8180f040740c60294e91918301e9530301e68c8301ea948301e3b8c91904e6c590301e0a5380d260c07b2620c07ac90403498301e72564820158d51652ca6a60440c35332d8838301e3470301e54b0301e9530301e2b00895860c07a895938b08301e0c1a98eb3464180f6a00c48b16e (by decide +kernel)

private def split428 := drop split425
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch398 : Closed state397 :=
  divide state397 361 (by decide +kernel)
    (step split399 branch401
    (step split415 branch417
    (step split425 branch427
    (endFork split428 (by decide +kernel)))))

private def split429 := drop split396
private def state430 := pick split429
private def split432 := fork state430 233
private def state433 := pick split432
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch434 : Closed state433 :=
  part state433 0xaa30603d4c30603d4aa0603e4ca0603ca960603ca960603e3130603ca960603cc9a0603c0c8212a58180f51874944a743194858301e3470301e4414aa0603e4ca0603c0c952c0c078195129d0a960603d461d2512629691891d654b0301e54b0301f1898301e54b0301e64d0301e758759d0042a550301eb254a8b5596a550301eb2475a743194690301e6241831860c07952c0c07952c0c07a6260c07952c0c0799340c07ad51d6b40109c932d2650301e2d8e5c9940c079c91d65d14631640c07a89c44c180f2a58180f220c590301f4690301e0841862c20c07828 (by decide +kernel)

private def split435 := drop split432
private def state436 := pick split435
private def split438 := fork state436 237
private def state439 := pick split438
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch440 : Closed state439 :=
  part state439 0x4a460c0799860c07b4c2a58180f3268180f6920c0bb4a920c07a6260c07952c0c079732244428d20603c10970544c180f2a58180f0304488851a40c07821544c180f2a58180f030448882d515aa948301eb401099662c8180f0525618301f2a48301f4518301e54b0301e54b0301e08564a743194690301e6265130603ca960603c8831640c07d1a40c078210503898301e3868301f2a48301e74070d0603d692d0042d30a960603f08b0603c70d0603cd190603cc4ca920c078182a58180fc22c180f15268c8301e6265490603c0c34a224d2418295 (by decide +kernel)

private def split441 := drop split438
private def state442 := pick split441
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch443 : Closed state442 :=
  part state442 0xa898301e54b0301f8458301e2a4d190603d5290603e5490603c0c112220c590301f4690301e0868a30603d5290603d5130603ca960603c8831640c07d1a40c078211c4c180f3a14690301e085a6152c0c07e1160c078a93464180f54a4180f9524180f030449a482852ac618301f2a48301ea898301e54b0301e4418b20603e8d20603c108e260c07b1640c07ad0042d30a960603f08b0603c549a320c07aa520c07ca920c07818224d24184a460c07aa520c07b1860c07ca920c07aa260c07952c0c0791062c8180fa348180f0420c308b0603c70d0603c84aa520c07ca920c0781869854b0301f8458301ed28d190603d5290603e5490603c0c1126920a14a996 (by decide +kernel)

private def split444 := drop split441
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch437 : Closed state436 :=
  divide state436 237 (by decide +kernel)
    (step split438 branch440
    (step split441 branch443
    (endFork split444 (by decide +kernel))))

private def split445 := drop split435
private def state446 := pick split445
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch447 : Closed state446 :=
  part state446 0x15430603cca30603da6152c0c0799340c07b490509d55290603e3130603ca960603d39912220c590301e0853851a40c07831550c180f328c180f69854b0301e64d0301ed241427554a4180f8c4c180f2a58180f4e64488831640c078214e03518301ec988301ed24140d460c079c96920a056ad554a4180f5a00c4cb0ee (by decide +kernel)

private def split448 := drop split445
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch431 : Closed state430 :=
  divide state430 233 (by decide +kernel)
    (step split432 branch434
    (step split435 branch437
    (step split445 branch447
    (endFork split448 (by decide +kernel)))))

private def split449 := drop split429
private def state450 := pick split449
private def split452 := fork state450 169
private def state453 := pick split452
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch454 : Closed state453 :=
  part state453 0x19460c07e2160c078d1c0c0799340c07a9540c07a90032c618301e3470301e3470301f1858301e3470301e64d0301e6400c9cb9328180f392c590301f4690301f8898301eb247b0d1c0c079cb9328180f3923c0c9a0603d8b20603e8d20603c108ac0618b08301e0a06a30603d4930603ccc30603f10b0603c68e0603cc9a0603d4aa0603e4ca0603c0c8301a38180f1a38180f31c630c4d1a40c0798e3194690301e624562cb52a8180f5920818c30603c68e0603c68e0603d8b20603c0ca895aaa34ba31640c07a8915872e4ca0603ce4b1640c07d1a40c078d1c0c078d1c0c078d1c0c07acb324b24e58d1c0c07ac9592729491c91580c31610603c14354 (by decide +kernel)

private def split455 := drop split452
private def state456 := pick split455
private def split458 := fork state456 173
private def state459 := pick split458
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch460 : Closed state459 :=
  part state459 0x29260c07d2160c078d1c0c0799340c07a9540c07a900334918301e6618301ed24181761a38180f1a38180f03272e4ca0603ce497052a8180f62c8180f0534a88301e0806930603d30b0603c68e0603cc9a0603cc849940c07819328c180f060d241417621c9858301e3470301e64d0301e6424ca0603c0c8190509d4bb46160c078d1c0c0799340c07a9540c07a900331918301e0c1a48284ea43484b1860c078d1c0c078d1c0c07a8d2e8c590301ea24e5c9940c079c91a38180f1a38180f1a38180f696449a49cb1a38180f692d24e52923920c29510603c102d5 (by decide +kernel)

private def split461 := drop split458
private def state462 := pick split461
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch463 : Closed state462 :=
  part state462 0x6930603d30b0603c68e0603cc9a0603cc849940c078194c2c180f1a38180f3268180f3212650301e0640c8285aa758bb10e1a38180f1a38180f1e6d2cc9a0603da4990e0c078193ac5d9c10358c2c180f1a38180f3268180f3212650301e06630b0603c68e0603cc9a0603d4aa0603d480190320a16aa753ac43484b2620c07d2a20c07820 (by decide +kernel)

private def split464 := drop split461
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch457 : Closed state456 :=
  divide state456 173 (by decide +kernel)
    (step split458 branch460
    (step split461 branch463
    (endFork split464 (by decide +kernel))))

private def split465 := drop split455
private def state466 := pick split465
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch467 : Closed state466 :=
  part state466 0xca18301e6518301e3470301ed2cc9a0603da48284eb1858301e3470301e9d08911052a8180f032c988301e9c24ca0603c18b2860c0799460c078d1c0c07b4b3268180f6920a13ac6160c078d1c0c07a742244414aa0603c0cb2620c07a7064c4180f5200c4eb0ae (by decide +kernel)

private def split468 := drop split465
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch451 : Closed state450 :=
  divide state450 169 (by decide +kernel)
    (step split452 branch454
    (step split455 branch457
    (step split465 branch467
    (endFork split468 (by decide +kernel)))))

private def split469 := drop split449
private def state470 := pick split469
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch471 : Closed state470 :=
  part state470 0x25230603c4d15c1ba0cc3f62260c078db1b62701a95a1bc268158dd1b61f69230603c6d15b13a0d0ad09e1b40b04e89c8c8c180f2b80c8ad82a1b4578ae15b2b42683e07b0618498301e0a188b0603e88b0603c10190e0c07a90e0c07c90e0c07818 (by decide +kernel)

private def split472 := drop split469
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch313 : Closed start1 :=
  divide start1 16 (by decide +kernel)
    (step split314 branch316
    (step split396 branch398
    (step split429 branch431
    (step split449 branch451
    (step split469 branch471
    (endFork split472 (by decide +kernel)))))))

private def start2 := initial [3,3,15]
private def split474 := fork start2 188
private def state475 := pick split474
private def split477 := fork state475 32
private def state478 := pick split477
private def split480 := fork state478 713
private def state481 := pick split480
private def split483 := fork state481 402
private def state484 := pick split483
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch485 : Closed state484 :=
  part state484 0x22c5b88b2942d94690301e5a688b0603c7a9d25120a0b602152078e88b0603d3ab522125b814031220d8c1551460c07a64a0c07aa520c07a6260c07aa520c078f51e09928301e4548831640c07d1a40c078214d0c180f4eaa948301e72d3810e9524180f5205ce8d20603f0e20603c18828544c180f54a4180f54a4180f51a3d4798f36963c0b71162dc0a08a9a860c07a702258710301e0c48851460c0796e2d85a55290603d9310603d9430603d381d0c388180f0620a28d20603c10aca (by decide +kernel)

private def split486 := drop split483
private def state487 := pick split486
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch488 : Closed state487 :=
  part state487 0xaa18301f1630301e1692a60603d4a2ca52aa50e529052aa50e529022aa556532620c07a909524180f52a5b19310603d481d3050a554a2942d80862c60603c109ca5209b28d20603e2a30603d6516e528a50b651a40c0796954a4180f4d873a2c60603d36458c0c07a6c3947271610603c14031 (by decide +kernel)

private def split489 := drop split486
private def state490 := pick split489
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch491 : Closed state490 :=
  part state490 0x2a260c07952c0c07aca5945b88b2705480c9a561c40c07b4a1dc448880d1c0c07828050b28eb2701dc0ca4ca0603c1428a1dc748e851a40c07821 (by decide +kernel)

private def split492 := drop split489
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch482 : Closed state481 :=
  divide state481 402 (by decide +kernel)
    (step split483 branch485
    (step split486 branch488
    (step split489 branch491
    (endFork split492 (by decide +kernel)))))

private def split493 := drop split480
private def state494 := pick split493
private def split496 := fork state494 715
private def state497 := pick split496
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch498 : Closed state497 :=
  part state497 0x26260c0798e1ec0cda58f31e064d0301e0a0eb19340c079d34d67428d20603c10a6860c078284ea9d13a18c518a30e5a709328180fa348180f928c180f4c94180f31c6328d20603cc49ce3972650301e7271610603c140314c4c180f31c3d8c70281ea0c418b4b1e09928301e45536a64a0c07a6d0624488851460c07a64a0c0798e3186259310603d9430603ce8290c388180f0620a28d20603c10973 (by decide +kernel)

private def split499 := drop split496
private def state500 := pick split499
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch501 : Closed state500 :=
  part state500 0xc4188f631c9d13a0f60420853a18ca348180f3134438301e9928301e0c4b99151c34180f0620c4e9a69520a9019828318a3138028318085381734054438301e0865490603d4a9731c34180f042085a98e931c638b9c9460c07a64a0c0798e39c0a0b430603cb9a90a348180fc388180f0623c1c102b (by decide +kernel)

private def split502 := drop split499
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch495 : Closed state494 :=
  divide state494 715 (by decide +kernel)
    (step split496 branch498
    (step split499 branch501
    (endFork split502 (by decide +kernel))))

private def split503 := drop split493
private def state504 := pick split503
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch505 : Closed state504 :=
  part state504 0xe460c078e1a0c078e1a0c07b2860c07c58c0c07a6ba348180f06274d9430603c70d0603e3450603d451d29328180fa348180f06274070d0603c70d0603c108211d6d4c70d0603c108216a43868301e08410b52214d4014acd (by decide +kernel)

private def split506 := drop split503
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch479 : Closed state478 :=
  divide state478 713 (by decide +kernel)
    (step split480 branch482
    (step split493 branch495
    (step split503 branch505
    (endFork split506 (by decide +kernel)))))

private def split507 := drop split477
private def state508 := pick split507
private def split510 := fork state508 457
private def state511 := pick split510
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch512 : Closed state511 :=
  part state511 0x630c180f0520a48aa6d22a085361155249b0ca31640c07a698b18180f0520a48aa6d22a085361155249b0ca31640c07a693952a48301f2918301ea494910e2ed2a48301e5c1a6152c0c07912692658e51ca4d8728e526c3286418b20603f0e20603c14830 (by decide +kernel)

private def split513 := drop split510
private def state514 := pick split513
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch515 : Closed state514 :=
  part state514 0x3a18301f1a28301e0a4148f551a3d410a8c1ea9cd4617462c8180f5123918301ed30bb28c5185d0b81961dd1a28301e6418b20603f0e20603c14830630c180f8d14180f0520a47aa8d1ea085460f54e6a30ba31640c07a898c8c180f6925d94628c2e85c0cb0ee8d14180f320c590301f8710301e0a4181cb (by decide +kernel)

private def split516 := drop split513
private def state517 := pick split516
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch518 : Closed state517 :=
  part state517 0xe860c078e1a0c078e1a0c07d2460c07a54c0c0796b62c8180f052b4e9230603c70d0603d3250603cb82d252a8180f62c8180f052b4070d0603c70d0603ccb0301d6d4d463522ec3868301e08418352214d40189ce (by decide +kernel)

private def split519 := drop split516
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch509 : Closed state508 :=
  divide state508 457 (by decide +kernel)
    (step split510 branch512
    (step split513 branch515
    (step split516 branch518
    (endFork split519 (by decide +kernel)))))

private def split520 := drop split507
private def state521 := pick split520
private def split523 := fork state521 265
private def state524 := pick split523
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch525 : Closed state524 :=
  part state524 0x19460c07a5860c07a54c0c07c58c0c0799340c0799340c07a942d85acb5ad32d2428c9a0603e4ca0603cc9a0603e4ca0603c8510a5a65acb4830530c180f3268180f52a8180f3268180f52a8180f214428e9a6b4d2d48c70325a4628c485a2c54180f51ad4946a8c3a4a2546a8c3a4a24c635231cd481098c6a4a254498a3124281862c20c07828 (by decide +kernel)

private def split526 := drop split523
private def state527 := pick split526
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch528 : Closed state527 :=
  part state527 0x494d205b5481682d264a0c07a8c5a416ce90215186324a30603d3250603c2d2d2518631a634b3268180f6920a13aa9860c07c68a0c0785a5a4a30c634c69664d0301ed241846460c07a64a0c07a9860c07c68a0c0798c060d31a599340c07b490509d4bb46460c0785b042a313130603c1819340c07ad20425d94aa0603c181d68d14180f3191a28301e630e91d00526618301f1a28301f2518301e64d0301f2650301e5acb4c9460c07a8c52a8180f3a40a4140216983cc79b4b3268180f6920c13a90d (by decide +kernel)

private def split529 := drop split526
private def state530 := pick split529
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch531 : Closed state530 :=
  part state530 0x9a18301f2650301e0a16aa64a0c07ad25a4629680314d0c180f042a553250603d480285aa9928301eb496918a5a00c4bb10e (by decide +kernel)

private def split532 := drop split529
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch522 : Closed state521 :=
  divide state521 265 (by decide +kernel)
    (step split523 branch525
    (step split526 branch528
    (step split529 branch531
    (endFork split532 (by decide +kernel)))))

private def split533 := drop split520
private def state534 := pick split533
private def split536 := fork state534 233
private def state537 := pick split536
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch538 : Closed state537 :=
  part state537 0x6a30603d2c30603d36a6d2dc5b8b616b2d20acb48eb04654b0301e9530301e54b0301e9530301e3ad45289060a618301e54b0301f1630301e54b0301f1630301e3acc518952a8180f9328180f2a58180f4e8628c48eb0618b08301e0a0aa30603d2c30603cb59690669b0d216c0565b8b62d32d23aca960603d2a60603ca960603d2a60603c75a8a5120c14c30603ca960603e2c60603ca960603e2c60603c7598a312a550301f2650301e54b0301e9d0c51891d60c31610603c14353 (by decide +kernel)

private def split539 := drop split536
private def state540 := pick split539
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch541 : Closed state540 :=
  part state540 0x494d22a40b616811aa520c078235a6168e98214d85b22a30603c2dad34d85b15290603da6152c0c07b4a6920a14aa5860c0785b5a69b0b64a920c07b4c2a58180f694d24184a460c07a5860c0796c9524180f060a948301ed30a960603da5349050a54cb4a460c07a54c0c0785a0429b15130603ca960603c182d3042658181d62d85b0e9ca920c079d00525618301f1518301f1518301e9530301e9b0e98292a58180f8b18180f314624144a920c0782169854b0301e448a960603c8934a6920c14a8ed (by decide +kernel)

private def split542 := drop split539
private def state543 := pick split542
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch544 : Closed state543 :=
  part state543 0x2a860c07c58c0c078285aab4d6996b54a4180f5a00c55430603d5290603d380285aab4d6996b54a4180f5a00c4cb0ee (by decide +kernel)

private def split545 := drop split542
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch535 : Closed state534 :=
  divide state534 233 (by decide +kernel)
    (step split536 branch538
    (step split539 branch541
    (step split542 branch544
    (endFork split545 (by decide +kernel)))))

private def split546 := drop split533
private def state547 := pick split546
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch548 : Closed state547 :=
  part state547 0x8c8c180f704aa18301eb8c190de0f62686c30603c7430603c1202e5a18301e6a18301e088170400ba6860c07aa860c0781e05d9430603cf1a020380bc6460c07ca460c0781a05e9230603f1130603c0c02e01c11aa860c07ae34b89a18301ec08ae26860c078223c60a8b430603dc10dd4ba974af15b8c2c180f40436d30b0603d81023350c180f6c636a2a30603e4a30603c1825260c07a9260c07e1260c07828 (by decide +kernel)

private def split549 := drop split546
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch476 : Closed state475 :=
  divide state475 32 (by decide +kernel)
    (step split477 branch479
    (step split507 branch509
    (step split520 branch522
    (step split533 branch535
    (step split546 branch548
    (endFork split549 (by decide +kernel)))))))

private def split550 := drop split474
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch473 : Closed start2 :=
  divide start2 188 (by decide +kernel)
    (step split474 branch476
    (endFork split550 (by decide +kernel)))

private def start3 := initial [3,3,29]
private def split552 := fork start3 297
private def state553 := pick split552
private def split555 := fork state553 17
private def state556 := pick split555
private def split558 := fork state556 624
private def state559 := pick split558
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch560 : Closed state559 :=
  part state559 0x18c30603e3450603c7aa8d518a30ba31640c07a8916d2650301e065398f551a3d410a8c1ea9cd4617462c8180f51272e3130603d6697352a8180f5923d8b0b0603d46a9540c07c9940c0781939672d468f51e09cd3996e22d1a28301e4418b20603e8d20603c10e2c20c07830 (by decide +kernel)

private def split561 := drop split558
private def state562 := pick split561
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch563 : Closed state562 :=
  part state562 0x46160c0798c318b345ae2c20c078b03268180f52a8180f330c180f8d14180f9524180f318a54c9a0603e8d20603d6496c5218b08301e0c00ca9860c07c68a0c07c6160c078b02dc45a3450603c8829540c07c9940c0781916ab2d4aa0603d648b5596a550301eb247b51a40c07acd16a2d4b9acb52a8180f5926331610603c18274 (by decide +kernel)

private def split564 := drop split561
private def state565 := pick split564
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch566 : Closed state565 :=
  part state565 0x19460c0799340c0799340c07a5860c07c68a0c07ca920c07a940605b12c30603e3450603cc9a0603e4ca0603d6996ba544180f0605a71610603c14275 (by decide +kernel)

private def split567 := drop split564
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch557 : Closed state556 :=
  divide state556 624 (by decide +kernel)
    (step split558 branch560
    (step split561 branch563
    (step split564 branch566
    (endFork split567 (by decide +kernel)))))

private def split568 := drop split555
private def state569 := pick split568
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch570 : Closed state569 :=
  part state569 0x330c180f3268180f3268180f8a8c180f4c94180f54a4180f3280a13645460c07a64a0c0799340c07a9540c079894d6c988301e0a134e2c20c078302ec9858301ea30e70b6c584180f16064d0301e6518301e9928301ea948301e7385b1c9c584180f0512650301e0664a30603d3250603cb0b0603c5811052a8180f9328180f0326380ca64a0c078195a40653250603c0cad2314625461ce16d2650301e7271610603c14174a28c180f4c94180f16aa550301e065658b552a8180f2e6b2c7b18ea348180f3123898301e3d87a8f04c94180f22a4418b20603e8d20603c109ce1c4c180f1e064d0301ec590301f4690301e0865490603c10a64a0c078215245ce5130603c7819340c07b1640c07d1a40c078219524180f0429928301e085491733947271610603c14170 (by decide +kernel)

private def split571 := drop split568
private def state572 := pick split571
private def split574 := fork state572 240
private def state575 := pick split574
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch576 : Closed state575 :=
  part state575 0xc584180f (by decide +kernel)

private def split577 := drop split574
private def state578 := pick split577
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch579 : Closed state578 :=
  part state578 0x642c180f64c4180fa544180f1604588a91052a8180f9328180f0334858301e2da9510603c5811622a4414aa0603e4ca0603c0ca8d642c180f64c4180f59a2c08b115220a550301f2650301e064b0b0603c5b2cd1604588a91052a8180f9328180f032a34c749460c079162dd2650301e5acb5ad32d34858301e2c08829540c07c9940c07819642c180f1604414aa0603e4ca0603c0c98e64c4180f0512518301e458b749940c0796b2d6b4cb4d2160c078b0220a550301f2650301e064b0b0603c5811052a8180f9328180f0326385b1ce9328180f3920a1468f5 (by decide +kernel)

private def split580 := drop split577
private def state581 := pick split580
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch582 : Closed state581 :=
  part state581 0xa618301e45536a9540c07a6b4d674d34d2a20c07830530c180f22a9b54aa0603d35a6b3a69a45aacd52a8180f5920c0c70f6 (by decide +kernel)

private def split583 := drop split580
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch573 : Closed state572 :=
  divide state572 240 (by decide +kernel)
    (step split574 branch576
    (step split577 branch579
    (step split580 branch582
    (endFork split583 (by decide +kernel)))))

private def split584 := drop split571
private def state585 := pick split584
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch586 : Closed state585 :=
  part state585 0x630c180f22a9b53626c328c590301e9a65490603c1831860c079154da9b13619462c8180f4d2c590301ea24181ce16c3898301eb34e716e22c9b4e716e4da9b4e7115220c590301f4690301e0855130603cb71162dc0a08a910a28c180f2dc740b4aa520c07b2620c07828a348180f0423898301e5b88b16e4da454880e1a0c078e1a0c078283a6749451d0a348180f042b345ae2c20c078b0 (by decide +kernel)

private def split587 := drop split584
private def state588 := pick split587
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch589 : Closed state588 :=
  part state588 0xc41c180f (by decide +kernel)

private def split590 := drop split587
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch554 : Closed state553 :=
  divide state553 17 (by decide +kernel)
    (step split555 branch557
    (step split568 branch570
    (step split571 branch573
    (step split584 branch586
    (step split587 branch589
    (endFork split590 (by decide +kernel)))))))

private def split591 := drop split552
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch551 : Closed start3 :=
  divide start3 297 (by decide +kernel)
    (step split552 branch554
    (endFork split591 (by decide +kernel)))

private def start4 := initial [3,3,60]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch592 : Closed start4 :=
  part start4 0x25230603c6e8330fd8898301e2701a8de1ba36c3ed2460c0789d0682784e89c064368ad09a0f81ef0930603c1431160c07d1160c07820321c180f521c180f921c180f0303618301e5618301e9618301e6a18301eaa18301eca18301e9a408226 (by decide +kernel)

private def start5 := initial [3,5]
private def split594 := fork start5 17
private def state595 := pick split594
private def split597 := fork state595 624
private def state598 := pick split597
private def split600 := fork state598 459
private def state601 := pick split600
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch602 : Closed state601 :=
  part state601 0xc458301ec468501e6618301f1a28301f1898301e3c0c9a0603d8b20603e8d20603c109761e6d30c9a0603cc9c0a03da5e1c40c07e1c8140790d060a618301f1a28301e5cd66a9540c07a9581407acb1ed4690301f46a0501e6323230603da619340c0799381407b4b2ec1a68d20603e8d40a03cc629581407acb2e0a550301ec590301f8710301e0a4184c921407818 (by decide +kernel)

private def split603 := drop split600
private def state604 := pick split603
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch605 : Closed state604 :=
  part state604 0x188b0603d88d0a03d88d0a03d8b40a03d88b0603ea250a03ea510a03c1817662d0280f054b8c7430603e3450603f2150a03c7831681407d1a81407822c984280f060168c9c0a03e5130603e5130603da58f31e064d0301ec590301e084cc30603e3450603e9510603e9510603da5976c388180fc390280f21a0c0d201a6234280f62d0280fa894280f0605daa510a03cb83168140782a1d0c180f8d14180f1ed4690301f46a0501e6314aa0603d66e4c214078300b52918301f2918301e70c8501e5cd6597052a8180f62c8180f052a618301f1a28301e5cd66a9540c07acbc584180f0604954ac0a03c0d4a920c07818 (by decide +kernel)

private def split606 := drop split603
private def state607 := pick split606
private def split609 := fork state607 51
private def state610 := pick split609
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch611 : Closed state610 :=
  part state610 0x3898301e38a8501e1682d17352a8180f52b0280f59a1702e05a4e6c590301ec5a0501ea347816460c079a320c079742e65c0bb174a544180f2e01a4b150603c86aa520c0785a4e64355290603c0c273328c590301f8710301e0a54c30603e3450603cb9a9540c07a9581407acd06016939a732e8c590301ec5a0501ea34b230603cb81700d258a8301e9cd3999462c8180fc388180f0523c05b384 (by decide +kernel)

private def split612 := drop split609
private def state613 := pick split612
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch614 : Closed state613 :=
  part state613 0x7230603c7250a03c112c521407a7362d0280f1c34180f0b4061a985da22c180f4c4c180f1eac590301f4690301e084d190603c368184e6d8c1ab4c62c8180fc388180f0dab148501e9cd8b40a03c7999340c0799381407b4c0b4c590301ec5a0501ea300c02262d0280fa350280f0b45c30e40a03c2e99860c07c68a0c078f33268180f3270280f6980c02d2731eac590301ec5a0501ea313130603c798f50d29928301e9cd3991562c8180fa348180f0425c05b305 (by decide +kernel)

private def split615 := drop split612
private def state616 := pick split615
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch617 : Closed state616 :=
  part state616 0x146a0501e1b82f05b0b65d05b1938140786b0bc16e8d40a03f0e40a03c2d05e2e83d546b1640c07b1681407a8c (by decide +kernel)

private def split618 := drop split615
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch608 : Closed state607 :=
  divide state607 51 (by decide +kernel)
    (step split609 branch611
    (step split612 branch614
    (step split615 branch617
    (endFork split618 (by decide +kernel)))))

private def split619 := drop split606
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch599 : Closed state598 :=
  divide state598 459 (by decide +kernel)
    (step split600 branch602
    (step split603 branch605
    (step split606 branch608
    (endFork split619 (by decide +kernel)))))

private def split620 := drop split597
private def state621 := pick split620
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch622 : Closed state621 :=
  part state621 0x11858301e3918301e3928501e3da8d20603e8d40a03cc60b50da1a45a19381407b4c160c147130603c7150a03c34a9581407acd16a2d05a069c388180fc390280f21a2c1c206b3268180f52a8180f5254280f6834280f1c8c180f1c94280f16ad30583051c4c180f1c54280f16a434583840b664e0501ea560501f2898301eca18301f1a28301f2a48301e3da8d20603e8d40a03cc634bc388180fc390280f21a0c15201a5280654930603d4950a03ccc30603e3450603e30b0603c5819340c07a9540c07c9940c078192ecd305a19340c0799381407b4bc388180fc390280f21a0c02f05e0b45cc2d1732e63d85aacd52a8180f52b0280f5974690301f46a0501e63010274 (by decide +kernel)

private def split623 := drop split620
private def state624 := pick split623
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch625 : Closed state624 :=
  part state624 0x328c180f3294280f0bc1687985a2ec3cc5a34c3268180f3270280f6978710301f8720501e43414275 (by decide +kernel)

private def split626 := drop split623
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch596 : Closed state595 :=
  divide state595 624 (by decide +kernel)
    (step split597 branch599
    (step split620 branch622
    (step split623 branch625
    (endFork split626 (by decide +kernel)))))

private def split627 := drop split594
private def state628 := pick split627
private def split630 := fork state628 368
private def state631 := pick split630
private def split633 := fork state631 49
private def state634 := pick split633
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch635 : Closed state634 :=
  part state634 0x511a1407a62a1407968a1407d1a40c0798e9924280fc584180f1e14690301e63a8d20603cc7641a14078b50512660501e0687ae2c20c078f00646518301e9928301f4690301e639a310a03f1610603c1451a814078223864280f3914280f9330280fa350280fc42c180f3864280f348c180f4c94180fa348180fa350280f31d2650301f2660501e73b1610603c143630647228501f8858301f4468501e70c8501f4690301e63a6490a03c0c51a81407e2160c079c321407e2160c07e41a14079a320c07d1a40c07d1a8140798e928c180f4c94180f31c73b1610603c140186c60c8b9b53 (by decide +kernel)

private def split636 := drop split633
private def state637 := pick split636
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch638 : Closed state637 :=
  part state637 0xa348180f (by decide +kernel)

private def split639 := drop split636
private def state640 := pick split639
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch641 : Closed state640 :=
  part state640 0x190a8501f2898301f46a0501e63b2610a03c7819340c07b1640c07821328c180f4c94180fa350280f31cd188501f9308501e0a14a10e9524180f4c54280f1d14280fa350280f622c180f1c4c180f1e0c590301e08588b0603c70d0603cd190603cc74a920c078186c60ca5130603e8d40a03cc74a920c078f3030d2c7831160c07b11a14079a320c07d1a8140798e9524180f030c590301e084e5348a1407ca260c07b4621407b2160c07b41a140790e31d2a48301e0615251a81407ca460c07a64a0c07d1a8140798e68c4280fc984280f0500c94a173 (by decide +kernel)

private def split642 := drop split639
private def state643 := pick split642
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch644 : Closed state643 :=
  part state643 0x4d0c180f (by decide +kernel)

private def split645 := drop split642
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch632 : Closed state631 :=
  divide state631 49 (by decide +kernel)
    (step split633 branch635
    (step split636 branch638
    (step split639 branch641
    (step split642 branch644
    (endFork split645 (by decide +kernel))))))

private def split646 := drop split630
private def state647 := pick split646
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch648 : Closed state647 :=
  part state647 0x3314280f9330280fc42c180fc42c180f9330280f39d8b08301e2c0c9a0603e4ca0603c0c99460c07a64a0c07aa520c07c9940c07c99814079cec584180f050b8c1919860c07c9940c07e41a1407e41a1407c9940c079cec984280f16064e0501f2660501e06a9230603d3250603d6290a03e4ca0603e4cc0a03ce764c214078285a78858301f2660501e73b1610603c5819340c07e42a140799460c07a64a0c07aa520c07c99814079cec584180f0506524ca0603c0c83121d2498301f24a8501e6628501f2660501e6518301e9928301f8858301e2c0c9a0603d4aa0603e4ca0603c0ce2c20c078280646518301e9928301e9858301e2c0c9a0603d4aa0603e4ca0603c0ce4c2140782821d2650301f2660501e73810174 (by decide +kernel)

private def split649 := drop split646
private def state650 := pick split649
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch651 : Closed state650 :=
  part state650 0x6618301e6628501f8710301f8720501e43818176 (by decide +kernel)

private def split652 := drop split649
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch629 : Closed state628 :=
  divide state628 368 (by decide +kernel)
    (step split630 branch632
    (step split646 branch648
    (step split649 branch651
    (endFork split652 (by decide +kernel)))))

private def split653 := drop split627
private def state654 := pick split653
private def split656 := fork state654 240
private def state657 := pick split656
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch658 : Closed state657 :=
  part state657 0x2c8c180f550c180f54a4180f9524180fc22c180fc234280f212a948301f2a48301e06079962a0c07d2a20c07d41a1407aa520c07aa520c07c9260c07962a0c0790968c4280fa544180f040a3690b0603ea0d0a03c84aa520c0782051a06079ad33280c59430603f08d0a03e5490603cb150603d9310603d4930603cb150603c84b2620c07d4a2140782031d2a48301ec858301ed068501e4241018e9524180f0303cd4a1d3c24c180f2c54180f212c988301f4a88301e08018e1c40c07829 (by decide +kernel)

private def split659 := drop split656
private def state660 := pick split659
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch661 : Closed state660 :=
  part state660 0xa628501f2660501ea498301e58a8301f8858301e2c0c9a0603d4aa0603e4ca0603c0c90964c4180fa544180f040a498301e58a8301f8858301e2c0c9a0603d4aa0603e4ca0603c0c90968c4280fa544180f040a3419544a1407a9581407a9260c07962a0c07e2160c078b03268180f52a8180f9328180f0324259310603ea510a03c1002a524c180f2c54180fc42c180f16064d0301ea550301f2650301e0648510968c4280fa944280f040a34c749460c07c94a1407c94a1407a9581407a9260c07962a0c078192134a88301e0814930603cb150603c0c909a944280f0406381532620c07828928c180f9294280f5314280f9330280f524c180f2c54180f0324269510603c10032524c180f2c54180f03242884d4a2140782031cd188501e0a1468f5 (by decide +kernel)

private def split662 := drop split659
private def state663 := pick split662
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch664 : Closed state663 :=
  part state663 0xa618301ea628501f4690301f46a0501e638180f6 (by decide +kernel)

private def split665 := drop split662
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch655 : Closed state654 :=
  divide state654 240 (by decide +kernel)
    (step split656 branch658
    (step split659 branch661
    (step split662 branch664
    (endFork split665 (by decide +kernel)))))

private def split666 := drop split653
private def state667 := pick split666
private def split669 := fork state667 176
private def state670 := pick split669
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch671 : Closed state670 :=
  part state670 0x30950a03da450a03f08b0603e6490a03e5130603da310a03d90b0603c70d0603cd190603cc54a920c0781854878f0e40a03c1961260c07e12a14079a320c079a460c07d44a1407aa260c07d2160c078e1a0c079a320c07aa520c07a890306918b40a03f0e40a03c1531640c07e1c40c07829a944280f0400887230603f08b0603c70d0603ce190a03d5290603d44818c24c180fc254280f3864280f64c4180f650c180f1c34180f9524180f9854280f64c4180fa22c180f1c34180f3864280f3132a48301e0614a1d3a348180f0620830e20603c14b4c (by decide +kernel)

private def split672 := drop split669
private def state673 := pick split672
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch674 : Closed state673 :=
  part state673 0x3898301f4528501f90a8501e6918301f8858301e3868301e68c8301e6265490603c0c62160c078e1a0c079a320c079899924280f03073892b1681407d1a8140782222ac590301f4690301e0868a30603e8a50a03d5290603e8a50a03d8b40a03d5130603f2150a03cd230603c0c12562d0280fa350280f044c590301f4690301e08415028a28c180fa294280f58a4280f1c4c180fa294280fc854280f348c180f0304958b40a03e8d40a03c1111562c8180fa348180f0420a1668b5 (by decide +kernel)

private def split675 := drop split672
private def state676 := pick split675
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch677 : Closed state676 :=
  part state676 0xc618301ec628501ec590301ea24180b6 (by decide +kernel)

private def split678 := drop split675
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch668 : Closed state667 :=
  divide state667 176 (by decide +kernel)
    (step split669 branch671
    (step split672 branch674
    (step split675 branch677
    (endFork split678 (by decide +kernel)))))

private def split679 := drop split666
private def state680 := pick split679
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch681 : Closed state680 :=
  part state680 0x1c0e1407ac0e1407b40e1407cc0e1407d40e1407e40e140785a (by decide +kernel)

private def split682 := drop split679
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch593 : Closed start5 :=
  divide start5 17 (by decide +kernel)
    (step split594 branch596
    (step split627 branch629
    (step split653 branch655
    (step split666 branch668
    (step split679 branch681
    (endFork split682 (by decide +kernel)))))))

private def start6 := initial [3,5,15]
private def split684 := fork start6 188
private def state685 := pick split684
private def split687 := fork state685 32
private def state688 := pick split687
private def split690 := fork state688 713
private def state691 := pick split690
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch692 : Closed state691 :=
  part state691 0xa28c180fa294280f54a4180f544c180f54a4180f54a4180f396c5a0501ea347a8f0a294280fc854280f54a4180f51a3c0d230603ce492562d0280fa350280f0444558b20603e8d20603c10aa860c07b4bc390280f21a9d55290603c86aa520c078214e64355290603c10a733969c30950a03e5130603d5290603e5490603da58f3c254280f1e60aa8d40a03c1131640c078216914280f21aa948301ed188501e9c25130603da310a03d652a4a350280fc390280f064a528d20603f0e20603c18828 (by decide +kernel)

private def split693 := drop split690
private def state694 := pick split693
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch695 : Closed state694 :=
  part state694 0x9d13a0f631d4690301f46a0501e6307430603c7450a03d4a2a40660a0c628c4e00a0c60214e05cd030e260c078e2a1407973a348180fa350280f31d2518301e9928301e638e70282d0c180f0d25ce8d20603f0e20603c188f07080ae8a30603d3250603d6290a03d3130603d6290a03e4ca0603c7a8691e09928301e68c8301ea301117322ac590301f4690301e0853430603cd190603d6290a03d39a704eab148501ec988301e9c034b4bc390280f21d2a48301f84a8501e084192942e74690301f8710301e0c4142cb (by decide +kernel)

private def split696 := drop split693
private def state697 := pick split696
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch698 : Closed state697 :=
  part state697 0x1c8c180f1c8c180f1c94280f58a4280f64c4180f1c34180f650c180f4e12650301f4690301e0c59430603d38294a348180f06274c140e460c078e4a1407ac5214078e1a0c07ac2a14078f062d0280fa350280f0458898301e3c08ab1640c07d1a40c078216a78b08301e0a014acd (by decide +kernel)

private def split699 := drop split696
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch689 : Closed state688 :=
  divide state688 713 (by decide +kernel)
    (step split690 branch692
    (step split693 branch695
    (step split696 branch698
    (endFork split699 (by decide +kernel)))))

private def split700 := drop split687
private def state701 := pick split700
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch702 : Closed state701 :=
  part state701 0x630c180f6314280f2e85d07aa8d62c8180f62d0280f51873a4ca0603e4cc0a03ce58e860c078e1a0c07d2460c0797052a8180f62c8180f0534918301e5c0ca31640c078295a78710301e0c4e70e460c079a320c079742e05d9461700d238a8501e4355290603c15273328c590301f8710301e0a63230603c349769924280f2e130a8501e4355290603c15273328c590301f8710301e0a4e5ca460c07b4bc390280f21c5da5490603cb8612a1407d44a140790e9524180f2e0a898301e728d231681407e1c8140782a328c590301f8710301e0a4e4830 (by decide +kernel)

private def split703 := drop split700
private def state704 := pick split703
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch705 : Closed state704 :=
  part state704 0x328c180f3294280f530c180f5314280f4d0c180f9328180f0b6a30c503121c64e0501ea560501e1a42d98c9330280f3268180f52a8180f0d72650301ea303485a8c8c180f3268180f9328180f5181a54aa0603c2d8225146301490d4d14280f9330280f0b6a30c48328c94280f3270280f9330280f5181694ac0a03c2da895126301528d31ca341098c51a0894498a312428848304ea9d4bb34c3268180f3270280f69643b0e20603f0e40a03c86828 (by decide +kernel)

private def split706 := drop split703
private def state707 := pick split706
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch708 : Closed state707 :=
  part state707 0x5518301e9618301e7228501eb228501ed228501f3128501f5128501f90a8501e16a4a50a03c18292a1407e12a1407828 (by decide +kernel)

private def split709 := drop split706
private def state710 := pick split709
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch711 : Closed state710 :=
  part state710 0x6a18301eaa18301eca18301f2918301f4918301f8898301e1a62a30603e4a30603c1825260c07a9260c07e1260c07828 (by decide +kernel)

private def split712 := drop split709
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch686 : Closed state685 :=
  divide state685 32 (by decide +kernel)
    (step split687 branch689
    (step split700 branch702
    (step split703 branch705
    (step split706 branch708
    (step split709 branch711
    (endFork split712 (by decide +kernel)))))))

private def split713 := drop split684
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch683 : Closed start6 :=
  divide start6 188 (by decide +kernel)
    (step split684 branch686
    (endFork split713 (by decide +kernel)))

private def start7 := initial [3,5,27]
private def split715 := fork start7 282
private def state716 := pick split715
private def split718 := fork state716 17
private def state719 := pick split718
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch720 : Closed state719 :=
  part state719 0x11918301f1928501e6618301f1a28301f1868501e2c0c9c0a03d4ac0a03e4cc0a03c0d2cd16aa550301ea560501eb2e8d20603e8d40a03cc6030530c180f8d14180f8c34280f1612518301e0d144a893184954ac0a03e4cc0a03c0d2cd16aa550301ea560501eb2e8d20603e8d40a03cc60304e8c618301f1a28301e3d546b1640c07b1681407a8c16d2650301f2660501e72e3150a03d66a9540c07a9581407acb1ec3d64ca0603e4cc0a03ce5b1640c07a8d1e14518301e70c8501eb2e8d20603cc6033592b24e5a7324ac5a0501f46a0501e0881864c21407828 (by decide +kernel)

private def split721 := drop split718
private def state722 := pick split721
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch723 : Closed state722 :=
  part state722 0x4c8c280f4c94180f2d0c180f2d14280f2d0c180f9328180f034d4cba031a944280f0606394c30603d4c50a03d30d0a03c5819381407a9581407c998140781a2c34280f1604954ac0a03e4cc0a03c0d541a14078b024aa560501f2660501e068c5174a544180f0606247430603c7450a03e6490a03c7430603e8d20603c114c921407b532e60c4181ce630c180f6314280f9524180f1c54280f1e064e0501ec5a0501f46a0501e08a5490603c7150a03c7812562d0280fa350280f0445ce6150a03c7819381407b1681407d1a814078229524180f9854280f1e04958b40a03e8d40a03c111733940c0e4e4c21407828 (by decide +kernel)

private def split724 := drop split721
private def state725 := pick split724
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch726 : Closed state725 :=
  part state725 0x29860c07a98a1407d1a40c07d1a8140798e0603d8b0d0a03d9310603e9510603c5852460c0786b24aa560501f2660501e06a9230603d4aa0603da0d0a03c5812552b0280f9330280f034d068501e06835b53052a359430603e4ca0603ea0d0a03c5812552b0280f9330280f0355068501e06835b530632518301ea550301eca18301f2650301e06818b41a140781a0d6d4c14a8d31d2518301f2528501e5868501e2c092a9581407c998140781a530c180f9328180f034d4c1898e64c4180f0512518301f2528501f4918301ea550301e069a9829928c180f52a8180f062d4c1498e68c4280f050a347ae4c214078f0 (by decide +kernel)

private def split727 := drop split724
private def state728 := pick split727
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch729 : Closed state728 :=
  part state728 0xc618301ec628501ec590301ea24180b61c54280fa28c180f0d81b16686c0d8b34e712562d0280fa350280f0454518301f4528501ea948301e38a8501f4518301e73892b1681407d1a814078220514518301f4528501eb148501eb0a8501f4518301e73892b1681407d1a81407822050b345ae4c214078b0 (by decide +kernel)

private def split730 := drop split727
private def state731 := pick split730
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch732 : Closed state731 :=
  part state731 0xc81c280f (by decide +kernel)

private def split733 := drop split730
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch717 : Closed state716 :=
  divide state716 17 (by decide +kernel)
    (step split718 branch720
    (step split721 branch723
    (step split724 branch726
    (step split727 branch729
    (step split730 branch732
    (endFork split733 (by decide +kernel)))))))

private def split734 := drop split715
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch714 : Closed start7 :=
  divide start7 282 (by decide +kernel)
    (step split715 branch717
    (endFork split734 (by decide +kernel)))

private def start8 := initial [3,5,30]
private def split736 := fork start8 304
private def state737 := pick split736
private def split739 := fork state737 24
private def state740 := pick split739
private def split742 := fork state740 649
private def state743 := pick split742
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch744 : Closed state743 :=
  part state743 0x12498301f24a8501e64e0501ea560501e6324cc0a03c2d85a3270280f3480d24cc0a03d7185a4ea43b0e20603f0e40a03c86b2620c07b2860c0785ac390280f21a9d566a9540c07a9581407acba350280f318c988301e9c24ca0603e8d20603f0e20603c18820 (by decide +kernel)

private def split745 := drop split742
private def state746 := pick split745
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch747 : Closed state746 :=
  part state746 0x5a18301e68c8301e0b1e186e3464180f4e872d381742c54180f4eaa948301e72d3806ea944280f4e05d0ca0699328180f8c34280f0b49d569e1c8140790ea544180f2c34280f0652660501e0830e40a03c2d26260c07962a0c0790e3974a88301e08169974c388180f0629898301e98a8501e64d0301ea550301f2650301e1b43499340c079949328180f5a61a53ae1c40c07e1c8140790e68c4280f4d0c180f3464180f318d188501e9c13aaa520c07b4621407a700d32650301f4690301f8710301e0c41028c (by decide +kernel)

private def split748 := drop split745
private def state749 := pick split748
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch750 : Closed state749 :=
  part state749 0x2c8c180f2c54180f550c180f21aa948301ed188501e9c24ca0603e8d20603c18aa260c07962a0c07e1c8140790d68c4280fa944280f0406530e20603c14a8d (by decide +kernel)

private def split751 := drop split748
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch741 : Closed state740 :=
  divide state740 649 (by decide +kernel)
    (step split742 branch744
    (step split745 branch747
    (step split748 branch750
    (endFork split751 (by decide +kernel)))))

private def split752 := drop split739
private def state753 := pick split752
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch754 : Closed state753 :=
  part state753 0xb430603cb150603e5230603c8754a2140797052a8180f62c8180f0532898301e58a8301f8720501e439a310a03ea510a03c10294c388180f062638b230603cd190603cd190603d659732e0a50bb17352b0280f5965c034a9540c07961a1407976c390280f21ac988301f1898301e58a8301e4359310603d658204e874f0e20603c14c6260c07c62a140799340c07a9540c079d35281a4bb61c40c07e1c8140790d8c8c180f0d25d8b829540c07b1640c07e1c40c07829a944280f0406314930603d4950a03cc9c0a03d4ac0a03cf1aa4058168bb10ec388180fc390280f21b4918301e16b0e40a03c871762e0a550301ec590301f8710301e0a69510603c10189 (by decide +kernel)

private def split755 := drop split752
private def state756 := pick split755
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch757 : Closed state756 :=
  part state756 0x64e0501ec5a0501f46a0501ec458301ec468501e169e185ca350280f7861794a51a40c07bc30dd1898301f18a8501eb2dc20334eac5a0501ef0c2e99462c8180f7861b63130603e3150a03ce5b8405664e0501f1898301e1a41602e69230b0603c1502e78e3130603c3482805d5246160c0782605d7185a4ea5d88761c40c07e1c8140790d (by decide +kernel)

private def split758 := drop split755
private def state759 := pick split758
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch760 : Closed state759 :=
  part state759 0xc234280f (by decide +kernel)

private def split761 := drop split758
private def state762 := pick split761
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch763 : Closed state762 :=
  part state762 0xc22c180f (by decide +kernel)

private def split764 := drop split761
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch738 : Closed state737 :=
  divide state737 24 (by decide +kernel)
    (step split739 branch741
    (step split752 branch754
    (step split755 branch757
    (step split758 branch760
    (step split761 branch763
    (endFork split764 (by decide +kernel)))))))

private def split765 := drop split736
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch735 : Closed start8 :=
  divide start8 304 (by decide +kernel)
    (step split736 branch738
    (endFork split765 (by decide +kernel)))

private def start9 := initial [3,5,57]
private def split767 := fork start9 521
private def state768 := pick split767
private def split770 := fork state768 48
private def state771 := pick split770
private def split773 := fork state771 841
private def state774 := pick split773
private def split776 := fork state774 842
private def state777 := pick split776
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch778 : Closed state777 :=
  part state777 0x1a460c079a320c079a320c0786d0daa30ba1a320c07a8c0da5ccd190603d4606d2e6b2cb8612a14078e4a14079e3c390280f05468c8301ea302e9730dcc170e40a03dc23c30bcb2aa250a03cd190603d4654a21407970544c180fa944280f06669308b0603d4483005cf1e1c8140782a3298468501e5928501e6930e40a03c151a320c0785e0ba5d037305c390280f708f0c2f28a9894280f3464180f9924280f2e65c30930603d6482e05cd232160c07cc9214078343c78720501e0a8e9e1c40c07829 (by decide +kernel)

private def split779 := drop split776
private def state780 := pick split779
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch781 : Closed state780 :=
  part state780 0x161a140785a0b63918301e3928501e5c18283352b0280f524c180f2c8c180f2e0a550301f8710301e0a66250a03cb8295814079e3c390280f054a900d161a140785e0558720501e1687230603c7250a03c2d3050b72498301f46a0501ec170e40a03de185e2e81782f28d3492660501e068b0d0a03da310a03d669e31695128501e5c05a02ac390280f0b58498301e0a4b985c5934918301e5c0ca1d3c388180f0526930930603cb230603cb8194c388180f0533128501e5c0d21e3c390280f054a900d0f3 (by decide +kernel)

private def split782 := drop split779
private def state783 := pick split782
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch784 : Closed state783 :=
  part state783 0xe2a1407b4621407d1160c0785e0bca24b985e0bcb34f1e1160c079740b6a265230603cb81943a78710301e0a4f18b4622c180f1c8c180f2e0c590301f8710301e0a6a250a03cb81a462d0280fc390280f054b8ea510a03f08b0603c7230603cb81d3c388180f0535128501e5c0d21e3c390280f054b8c5a022 (by decide +kernel)

private def split785 := drop split782
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch775 : Closed state774 :=
  divide state774 842 (by decide +kernel)
    (step split776 branch778
    (step split779 branch781
    (step split782 branch784
    (endFork split785 (by decide +kernel)))))

private def split786 := drop split773
private def state787 := pick split786
private def split789 := fork state787 843
private def state790 := pick split789
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch791 : Closed state790 :=
  part state790 0x16160c078690d63918301e3928501e5c18283352a8180f2c54180f3894280f2e0a560501f8720501e0aa5230603cb829540c079d3c388180f052a500c96160c0786e0538710301e1a47230603c7250a03c34b050d658a8301f2660501ec170e40a03de185e2e80a83728d3292650301e064b0b0603d9310603d669d31694918301e5c05a029c388180f0d258a8301e0a8b986c5955128501e5c0d21e3c390280f054650b150603ce250a03cb81a4c390280f0552918301e5c0ca1d3c388180f052a500c8f3 (by decide +kernel)

private def split792 := drop split789
private def state793 := pick split792
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch794 : Closed state793 :=
  part state793 0x3918301e5da5490603cb80f32e01b434962a0c07aa520c07a8d0543ccca31640c07e1c40c078290bc174b9a9540c07a9581407acd9330280fa350280f928c180f9294280f0b4c170e40a03c2f1e32e746a0501f8720501e16a8a50a03c2d1e3c390280f0541b014d1a81407b050b8b34798e460c079702e01a54aa0603c70d0603c151d3c388180f0526924cc0a03cba61c8140785a9294280f0b46930e40a03c1506b0532660501ec142da8d1c8c180f2e05c034962a0c0785a05465070d0603c2d02a3a78710301e0a4798b4 (by decide +kernel)

private def split795 := drop split792
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch788 : Closed state787 :=
  divide state787 843 (by decide +kernel)
    (step split789 branch791
    (step split792 branch794
    (endFork split795 (by decide +kernel))))

private def split796 := drop split786
private def state797 := pick split796
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch798 : Closed state797 :=
  part state797 0x7130603d9310603c70d0603c2f05e5145cc1506e59a74c70d0603cba06b5153128501e5c0d21e3c390280f05474c5a0e1a0c079c4a140797062d0280fc390280f0554918301e5c0ca31640c07e1c40c078295a74a88301e3868301e7128501e5c0f1e1c8140782aa48c180f2e0650e9e1c40c078295a62d010b4c (by decide +kernel)

private def split799 := drop split796
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch772 : Closed state771 :=
  divide state771 841 (by decide +kernel)
    (step split773 branch775
    (step split786 branch788
    (step split796 branch798
    (endFork split799 (by decide +kernel)))))

private def split800 := drop split770
private def state801 := pick split800
private def split803 := fork state801 713
private def state804 := pick split803
private def split806 := fork state804 714
private def state807 := pick split806
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch808 : Closed state807 :=
  part state807 0x2a260c07aa520c07aa520c0786c0d8a347a8f0a294280fc854280f54a4180f51a3c0d230603c19925a22c180f5120d0173c746a0501e0888ad11a1407aa520c0785c1ea98a8501e3d492d1a814078220bc1b9c23c306aa2a6150a03d5290603e6490a03c7851460c0783205c92b2160c07cc9214078353c746a0501e088e9d1a40c07821 (by decide +kernel)

private def split809 := drop split806
private def state810 := pick split809
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch811 : Closed state810 :=
  part state810 0x261a14078b50b63898301e38a8501e3c1c20333270280f4c4c180f4c4c180f1e064d0301f4690301e0866150a03c78193814079e3a350280f044a900d261a140785e0b42d47130603c7150a03c5ab840b72518301e3d42f05e5184964cc0a03c0d261a1407b1681407d1a814078220b478e8d40a03db185a16b4518301f8898301e3c08a9d3a348180f0424953130603d3130603c78115a348180f04330a8501e3c0929e3a350280f044a900d173 (by decide +kernel)

private def split812 := drop split809
private def state813 := pick split812
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch814 : Closed state813 :=
  part state813 0xe4a1407b1681407b1160c078e260c078f062c8180fa348180f04390a8501e3c092b1681407d1a814078226c60a87250a03e88b0603c7a85b5132898301e3c08a9d3a348180f04278e88b0603c7130603c781d3a348180f04390a8501e3c0929e3a350280f044d8c150b5 (by decide +kernel)

private def split815 := drop split812
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch805 : Closed state804 :=
  divide state804 714 (by decide +kernel)
    (step split806 branch808
    (step split809 branch811
    (step split812 branch814
    (endFork split815 (by decide +kernel)))))

private def split816 := drop split803
private def state817 := pick split816
private def split819 := fork state817 715
private def state820 := pick split819
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch821 : Closed state820 :=
  part state820 0x26160c078b50d63898301e38a8501e3c1c20333268180f5854280f5854280f1e064e0501f46a0501e08a5130603c7819340c079d3a348180f042a500ca6160c0786e0d22d47130603c7150a03c5ab840d69928301e3d41106e5184564ca0603c0ca6160c07b1640c07d1a40c078210d274e8d20603da986916a9928301f90a8501e3c0929e3a350280f0444556150a03d6150a03c78125a350280f0452898301e3c08a9d3a348180f042a500c973 (by decide +kernel)

private def split822 := drop split819
private def state823 := pick split822
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch824 : Closed state823 :=
  part state823 0x7130603c7b4a920c078f01e03c0360694c94180f3464180f518088b991562c8180fa348180f0423898301e3d87819340c078e1a0c078223a74690301e0842d85a1eb24a8501e16892d1a814078220d60864cc0a03dc205b5183898301e3c0780694c94180f04445470d0603c2d0223a74690301e084b98b5 (by decide +kernel)

private def split825 := drop split822
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch818 : Closed state817 :=
  divide state817 715 (by decide +kernel)
    (step split819 branch821
    (step split822 branch824
    (endFork split825 (by decide +kernel))))

private def split826 := drop split816
private def state827 := pick split826
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch828 : Closed state827 :=
  part state827 0x7230603d8b20603c70d0603d6150a03c7831681407d1a81407822c44c180f1e04558b20603e8d20603c10b530523918301e3868301e3d435a8a9854280f1e0494f1d1a814078223a63868301eb0a8501e3c0f1d1a81407822c44c180f1e0454e9d1a40c078216a60a45aacd (by decide +kernel)

private def split829 := drop split826
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch802 : Closed state801 :=
  divide state801 713 (by decide +kernel)
    (step split803 branch805
    (step split816 branch818
    (step split826 branch828
    (endFork split829 (by decide +kernel)))))

private def split830 := drop split800
private def state831 := pick split830
private def split833 := fork state831 649
private def state834 := pick split833
private def split836 := fork state834 650
private def state837 := pick split836
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch838 : Closed state837 :=
  part state837 0x642c180f64c4180f1612528501f9068501ec988301e2c0d230603c1a125924c180f0700b9a49330280f0344564950a03ea0d0a03d9310603c5849460c0783605c92aa260c078353492660501e068ca49940c07819 (by decide +kernel)

private def split839 := drop split836
private def state840 := pick split839
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch841 : Closed state840 :=
  part state840 0x262a14078f50b85858301e5868501e2c1e18343270280f4c2c180f4c2c180f16064d0301f2650301e066a0d0a03c58193814079a49330280f034b8c11262a1407a9581407c998140781a0b46924cc0a03db185a1eb2518301f8858301e2c08a9949328180f03249530b0603d30b0603c581159328180f0335068501e2c0929a49330280f034b8c11174 (by decide +kernel)

private def split842 := drop split839
private def state843 := pick split842
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch844 : Closed state843 :=
  part state843 0xb250a03d4ac0a03cb0b0603cb0b0603c5829540c07c9940c07819c834280f1604954ac0a03e4cc0a03c0d3630545928501f2498301f4858301e2c08a9949328180f032690b0b0603cb0b0603c581949328180f0339068501e2c0929a49330280f034d8c150f5 (by decide +kernel)

private def split845 := drop split842
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch835 : Closed state834 :=
  divide state834 650 (by decide +kernel)
    (step split836 branch838
    (step split839 branch841
    (step split842 branch844
    (endFork split845 (by decide +kernel)))))

private def split846 := drop split833
private def state847 := pick split846
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch848 : Closed state847 :=
  part state847 0x19381407a9581407961a14078b03270280f52b0280f0352660501e16cb0b0603c5b0b03268180f2c54180f0346524ca0603c0c8f54c4c180f1ea1b0b0b0603cb0d0a03c583c306864d0301ed068501ed068501e2c0c9c0a03e4cc0a03c0d52160c078b03268180f3292650301e065698215185858301e2d858264a0c0781a22aa550301f2650301e064b0b0603c5b0b04c94180f034454b150603c0d1949328180f0323d53130603d4aa0603e4ca0603c0c8693292650301ed4c348f54c94180fc834280f160494d24998140781a22ad068501ed068501e2c092c998140781aa42c180f160454ca49940c078195a608546174 (by decide +kernel)

private def split849 := drop split846
private def state850 := pick split849
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch851 : Closed state850 :=
  part state850 0x5918301ea550301ed068501ed068501e2c14ac0a03e4cc0a03c0d62160c078b022aa550301f2650301e065a98292c8c180f2c54180fa834280f160494d24998140781a328d068501ed068501e2c0d24998140781ac42c180f160454ca49940c078196a60a47aa8d (by decide +kernel)

private def split852 := drop split849
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch832 : Closed state831 :=
  divide state831 649 (by decide +kernel)
    (step split833 branch835
    (step split846 branch848
    (step split849 branch851
    (endFork split852 (by decide +kernel)))))

private def split853 := drop split830
private def state854 := pick split853
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch855 : Closed state854 :=
  part state854 0x8d14180f (by decide +kernel)

private def split856 := drop split853
private def state857 := pick split856
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch858 : Closed state857 :=
  part state857 0x8d0c280f (by decide +kernel)

private def split859 := drop split856
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch769 : Closed state768 :=
  divide state768 48 (by decide +kernel)
    (step split770 branch772
    (step split800 branch802
    (step split830 branch832
    (step split853 branch855
    (step split856 branch858
    (endFork split859 (by decide +kernel)))))))

private def split860 := drop split767
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch766 : Closed start9 :=
  divide start9 521 (by decide +kernel)
    (step split767 branch769
    (endFork split860 (by decide +kernel)))

private def start10 := initial [3,5,58]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch861 : Closed start10 :=
  part start10 0x7038501eb038501ed038501f3038501f5038501f9038501e1687450a03cb450a03d3450a03e2c60603c08a16 (by decide +kernel)

private def start11 := initial [3,5,120]
private def split863 := fork start11 17
private def state864 := pick split863
private def split866 := fork state864 624
private def state867 := pick split866
private def split869 := fork state867 459
private def state870 := pick split869
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch871 : Closed state870 :=
  part state870 0xc458301ec468501e6618301f1a28301f1898301e3c0c9a0603d8b20603e8d20603c108f369864d0301e64e0501ed2f0e20603f0e40a03c86830530c180f8d14180f59aa550301ea560501eb2c7b51a40c07d1a8140798c8c8c180f6965d8c629581407acb2e0a550301ec590301f8710301e0a4184c921407818 (by decide +kernel)

private def split872 := drop split869
private def state873 := pick split872
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch874 : Closed state873 :=
  part state873 0xc458301ec468501ec468501ec5a0501ec458301f5128501e5d98b40a03c152e31d0c180f8d14180fc854280f1e0c5a0501f46a0501e08b2610a03c1805a3270280f944c180f944c180f1e63c0c9a0603d8b20603c1099860c07c68a0c07d2a20c07976c388180fc390280f21a0c0d201a6234280f62d0280fa894280f2ed5288501e5c18b40a03c150e860c07c68a0c0798c52a8180f59b9308501e0c02d4a460c07ca460c079c321407acb2e0a550301ec590301e0a54c30603e3450603d66a9540c07acbc584180f0604954ac0a03c0d4a920c07818 (by decide +kernel)

private def split875 := drop split872
private def state876 := pick split875
private def split878 := fork state876 182
private def state879 := pick split878
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch880 : Closed state879 :=
  part state879 0xe260c078f521a3c07ae2c20c078f00d264d0301ec590301e3868301eb0a8501e3c0c9c0a03d8b40a03d718225a60847230603c8a9703185d94652a20c079700d2a550301ec590301e3868301ea4a8501e1698b40a03c180223894280f2e0a560501ec5a0501ed8c15353052c458301e3868301e6618301f1a28301e3898301e3c0c9a0603d8b20603e8d20603c10b4cc388180fc390280f21a0c14c30603e3450603c7b51a40c07d1a8140798c1c8c180f0d2a550301ec590301f8710301e0a4180f551ac590301ec5a0501ea300c273 (by decide +kernel)

private def split881 := drop split878
private def state882 := pick split881
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch883 : Closed state882 :=
  part state882 0x7230603cd190603cd190603d461743464180f5189ccb99706985d8ba31681407a8ca544180f2e01a70950a03c2d61c8140790d54a4180f544c180f1e60628d20603c10a736998720501e4355290603f08b0603c70d0603c86aa520c07a8c0309ccca31640c07e1c40c07829 (by decide +kernel)

private def split884 := drop split881
private def state885 := pick split884
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch886 : Closed state885 :=
  part state885 0xe260c07aa520c07aa520c07a8d1ea3c1668f61eac5a0501ea3478069a294280f3464180f59b46a0501e63288b0603c70d0603cd190603cc628c0309cc8ab1640c07d1a40c07821 (by decide +kernel)

private def split887 := drop split884
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch877 : Closed state876 :=
  divide state876 182 (by decide +kernel)
    (step split878 branch880
    (step split881 branch883
    (step split884 branch886
    (endFork split887 (by decide +kernel)))))

private def split888 := drop split875
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch868 : Closed state867 :=
  divide state867 459 (by decide +kernel)
    (step split869 branch871
    (step split872 branch874
    (step split875 branch877
    (endFork split888 (by decide +kernel)))))

private def split889 := drop split866
private def state890 := pick split889
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch891 : Closed state890 :=
  part state890 0x46160c07869a348180fa350280f318a560501eb345a8b41681a70e20603f0e40a03c8699381407b4c16064d0301ea550301ea4a8501ed068501eb345a90d3268180f6982c0c9c0a03d4ac0a03e5130603d9430603e3450603e5490603cc610d060a900d294032a498301ea4a8501e6618301f1a28301f1858301e2c0c9a0603d4aa0603e4ca0603c0cb4c16864d0301e64e0501ed2f0e20603f0e40a03c868302e63d85aacd52a8180f52b0280f5974690301f46a0501e63010274 (by decide +kernel)

private def split892 := drop split889
private def state893 := pick split892
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch894 : Closed state893 :=
  part state893 0x328c180f3294280f1e63cc5a34c3268180f3270280f6978710301f8720501e43414275 (by decide +kernel)

private def split895 := drop split892
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch865 : Closed state864 :=
  divide state864 624 (by decide +kernel)
    (step split866 branch868
    (step split889 branch891
    (step split892 branch894
    (endFork split895 (by decide +kernel)))))

private def split896 := drop split863
private def state897 := pick split896
private def split899 := fork state897 368
private def state900 := pick split899
private def split902 := fork state900 49
private def state903 := pick split902
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch904 : Closed state903 :=
  part state903 0x511a1407a62a1407968a1407d1a40c0798e9924280fc584180f1e14690301e638c701a1eb8b08301e3c01919460c07a64a0c07d1a40c0798e68c4280fc584180f05146a0501e088e190a03ce450a03e4cc0a03e8d40a03f10b0603ce190a03cd230603d3250603cc71cec584180f050d8c191c8a1407e2160c07d11a14079c321407d1a40c0798e9924280f03146a0501f8858301e70c8501f8858301f9068501e68c8301e638140186c60c8b9b53 (by decide +kernel)

private def split905 := drop split902
private def state906 := pick split905
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch907 : Closed state906 :=
  part state906 0xa348180f (by decide +kernel)

private def split908 := drop split905
private def state909 := pick split908
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch910 : Closed state909 :=
  part state909 0x190a8501f2898301e63b2610a03c7819340c07b1640c07821328c180f4c94180fa350280f31cd188501f9308501e0a14a10e9524180f4c54280f1d14280fa350280f622c180f042061b1832944c180f31d2a48301ed2c7831160c07b11a14079a320c0798e9524180f030c590301e084e5348a1407ca260c07b4621407b2160c07b41a140790e31d2a48301e0615251a81407ca460c07a64a0c07d1a8140798e68c4280fc984280f0500c94a173 (by decide +kernel)

private def split911 := drop split908
private def state912 := pick split911
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch913 : Closed state912 :=
  part state912 0x4d0c180f (by decide +kernel)

private def split914 := drop split911
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch901 : Closed state900 :=
  divide state900 49 (by decide +kernel)
    (step split902 branch904
    (step split905 branch907
    (step split908 branch910
    (step split911 branch913
    (endFork split914 (by decide +kernel))))))

private def split915 := drop split899
private def state916 := pick split915
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch917 : Closed state916 :=
  part state916 0x3314280f9330280fc42c180fc42c180f39d8b08301e2c0c9a0603e4ca0603c0c99460c07a64a0c07aa520c07c9940c07c99814079cec584180f050b8c1919860c07c9940c07e41a1407e41a14079cec984280f16064e0501f2660501e06a9230603d3250603d6290a03e4ca0603e4cc0a03ce764c214078285a78858301f2660501e73b1610603c5819340c07e42a140799460c07a64a0c07aa520c079cec584180f0506524ca0603c0c83121d2498301f24a8501e6628501f2660501e6518301e9928301f8858301e2c0c9a0603d4aa0603e4ca0603c0ce2c20c078280646518301e9928301e9858301e2c0c9a0603d4aa0603e4ca0603c0ce4c2140782821d2650301f2660501e73810174 (by decide +kernel)

private def split918 := drop split915
private def state919 := pick split918
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch920 : Closed state919 :=
  part state919 0x6618301e6628501f8710301f8720501e43818176 (by decide +kernel)

private def split921 := drop split918
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch898 : Closed state897 :=
  divide state897 368 (by decide +kernel)
    (step split899 branch901
    (step split915 branch917
    (step split918 branch920
    (endFork split921 (by decide +kernel)))))

private def split922 := drop split896
private def state923 := pick split922
private def split925 := fork state923 240
private def state926 := pick split925
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch927 : Closed state926 :=
  part state926 0x2c8c180f550c180f54a4180f9524180fc22c180fc234280f212a948301f2a48301e06079962a0c07d2a20c07d41a1407aa520c07aa520c0782051b4858301f5068501e4255290603d468181e6b4cca031650c180fc234280f9524180f2c54180f64c4180f04063a5490603d90b0603da0d0a03c8498e9524180f0303cd4a1d3c24c180f2c54180f212c988301f4a88301e08018e1c40c07829 (by decide +kernel)

private def split928 := drop split925
private def state929 := pick split928
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch930 : Closed state929 :=
  part state929 0xa628501f2660501ea498301e58a8301e06484b2620c07d2a20c07820524c180f2c54180f032425a310a03e9510603c1028d0655128501ea560501ea498301e58a8301e06484b2620c07d4a21407820054a498301e58a8301e0648510968c4280fa944280f040a34c749460c07c94a1407c94a1407a9581407a9260c07962a0c07909a544180f040a498301e58a8301e426a510a03c1018e054c988301e0a24a30603e4a50a03d4c50a03e4cc0a03d4930603cb150603c84d2a20c07820064a498301e58a8301e42884d4a2140782031cd188501e0a1468f5 (by decide +kernel)

private def split931 := drop split928
private def state932 := pick split931
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch933 : Closed state932 :=
  part state932 0xa618301ea628501f4690301f46a0501e638180f6 (by decide +kernel)

private def split934 := drop split931
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch924 : Closed state923 :=
  divide state923 240 (by decide +kernel)
    (step split925 branch927
    (step split928 branch930
    (step split931 branch933
    (endFork split934 (by decide +kernel)))))

private def split935 := drop split922
private def state936 := pick split935
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch937 : Closed state936 :=
  part state936 0xc618301ec628501ec590301ea24180b61c4c180fa294280fc854280f348c180f030060e712562d0280fa350280f0444558b20603e8d20603c10d1460c07d14a1407aa520c07d14a1407b1681407aa260c07e42a140792562d0280fa350280f044c590301f4690301e08415028a28c180fa294280f58a4280f1c4c180fa294280fc854280f24ac5a0501f46a0501e0888ab1640c07d1a40c07821050b345ae12a1407b48a1407e1160c07cc921407ca260c07b4621407b2160c078e1a0c079a320c0798a9524180f030a90f1e1c81407832c24c180fc254280f3464180f348c180fa894280f544c180f0306918b40a03f0e40a03c1531640c07e1c40c07829a944280f0400887230603f08b0603c70d0603ce190a03d5290603d44818c24c180fc254280f3864280f64c4180f650c180f1c34180f9524180f9854280f64c4180f030a50e9d1a40c078310418710301e0a5a60b0 (by decide +kernel)

private def split938 := drop split935
private def state939 := pick split938
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch940 : Closed state939 :=
  part state939 0x1c0e1407ac0e1407b40e1407cc0e1407d40e1407e40e140785a (by decide +kernel)

private def split941 := drop split938
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch862 : Closed start11 :=
  divide start11 17 (by decide +kernel)
    (step split863 branch865
    (step split896 branch898
    (step split922 branch924
    (step split935 branch937
    (step split938 branch940
    (endFork split941 (by decide +kernel)))))))

private def start12 := initial [3,12]
private def split943 := fork start12 16
private def state944 := pick split943
private def split946 := fork state944 617
private def state947 := pick split946
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch948 : Closed state947 :=
  part state947 0x641c180f8a38600f2c68600f52a8180f5294600f2cb0600f70d0600fd190600f0549ac7b4592300796343007a9540c07a94a300796583007b8683007e1160c07e1c40c079092c68600f6c60a935c592300796343007e1160c07aa1a3007e1c40c0790954a4180f8b24600f0309458301ee068c01e4292a91803e2c91803c0c16583007b8683007e8c8300782a4d63cc7819340c07a6543007a6160c07b81c300799340c07a6543007992a3007a64a0c07b2620c07a900329acbb4592300799340c07a6543007d1160c07b81c300799340c07a6543007992a3007a64a0c07b2620c07a900329ae2c91803e88b0603cd0d1803cd190603cd161803e8d20603cc4c59230078184ca8600f4d0c180f4c94180f64c4180f70d0600f52b4690301f4518301e9928301f4690301f62a0c01e6399310603f1610603c140314d65ccb8458c0c07811 (by decide +kernel)

private def split949 := drop split946
private def state950 := pick split949
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch951 : Closed state950 :=
  part state950 0xa838301f1470c01e58d0c01ea948301f1648c01ea948301f1648c01e9458301fa068c01e4295290603e2c91803c0c16583007b8683007e8c8300782a1e63c1362a4c3007c58c0c07811 (by decide +kernel)

private def split952 := drop split949
private def state953 := pick split952
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch954 : Closed state953 :=
  part state953 0xd070603dc0e1803cd161803cd190603e2c91803cd190603e2c91803e88b0603ec0d1803cd190603cd161803e8d20603cc4c59230078182e65c22c60603c08a6d (by decide +kernel)

private def split955 := drop split952
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch945 : Closed state944 :=
  divide state944 617 (by decide +kernel)
    (step split946 branch948
    (step split949 branch951
    (step split952 branch954
    (endFork split955 (by decide +kernel)))))

private def split956 := drop split943
private def state957 := pick split956
private def split959 := fork state957 361
private def state960 := pick split959
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch961 : Closed state960 :=
  part state960 0x25860c079a2c3007a54c0c079a2c3007a54c0c07c9260c078eec9a0600f1d668c8301ec988301e0814528922d2650301e9548c01e4352a91803da381803d39b4983007d8a83007e8c830078321eaa352a60603d2a91803e4930603cb150603c86e8c8300790a64c4180f0403d52a60603e4930603d9070603ca8e1803ca960603d2a60603d2a91803d38011642c180f3238600f3268180f3254600f3212650301e0659310603c1028a5125ae9510603d28e1803d2a91803e5490603e5461803cb4c1803cb0b0603d2a91803cb150603e9510603cc82e3d190600f0643cd2a91803cb0b0603e48e1803cb150603e9510603cc849940c078198c2c180fd038600f2c54180f3251a50c01e064b4c1803ec541803f4641803c190f32d66838301e9470c01e68b0c01e9530301e68c8301e9548c01e68c8301e9548c01ec458301ee068c01e68c8301e9548c01e68b0c01e9530301ec590301ea240c2734e0045a4830 (by decide +kernel)

private def split962 := drop split959
private def state963 := pick split962
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch964 : Closed state963 :=
  part state963 0x941c180f4a38600f2c68600f2d30600fb150600f4aa4600f9524180fc9a0600f1e60c8b6254c0c07ca8c3007811 (by decide +kernel)

private def split965 := drop split962
private def state966 := pick split965
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch967 : Closed state966 :=
  part state966 0xd070603ec0e1803cd161803d2a60603cd190603d2a91803cd190603d2a91803d88b0603dc0d1803cd190603d2a91803cd161803d2a60603d8b20603d448184e69c00896e (by decide +kernel)

private def split968 := drop split965
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch958 : Closed state957 :=
  divide state957 361 (by decide +kernel)
    (step split959 branch961
    (step split962 branch964
    (step split965 branch967
    (endFork split968 (by decide +kernel)))))

private def split969 := drop split956
private def state970 := pick split969
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch971 : Closed state970 :=
  part state970 0x5498600f2ab0600f2a2c180f2a58180f5498600f928c180f54a4180f64c4180f9238600f2a58180f224d24142893c7a320c01e0a8774a0e0c07951c3007952c0c07a6543007a698300795323007ca920c07d4b03007973d190600f0643b65461803c0895460c07a9860c07a9540c07c9940c07e2160c07e81c300791052a8180f9328180f0323aca960603ca960603ca991803d4aa0603e34a1803f40e1803cb9a9540c07ac91d69d0c651a40c07989060c618301f2470c01e54b0301e9950c01e54c8c01e54b0301e9cd461741d6c590301ea264ca0603ce4e2260c07952c0c0791062c8180fa348180f0420c31610603c140e9 (by decide +kernel)

private def split972 := drop split969
private def state973 := pick split972
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch974 : Closed state973 :=
  part state973 0xb0d1803c39c1803c68e0603cb0d1803d31c1803e31c1803c08b41a3007d41a3007822 (by decide +kernel)

private def split975 := drop split972
private def state976 := pick split975
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch977 : Closed state976 :=
  part state976 0x7163007990e0c07a90e0c07c90e0c07818 (by decide +kernel)

private def split978 := drop split975
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch942 : Closed start12 :=
  divide start12 16 (by decide +kernel)
    (step split943 branch945
    (step split956 branch958
    (step split969 branch971
    (step split972 branch974
    (step split975 branch977
    (endFork split978 (by decide +kernel)))))))

private def start13 := initial [3,12,15]
private def split980 := fork start13 188
private def state981 := pick split980
private def split983 := fork state981 32
private def state984 := pick split983
private def split986 := fork state984 713
private def state987 := pick split986
private def split989 := fork state987 402
private def state990 := pick split989
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch991 : Closed state990 :=
  part state990 0x2a260c07aa520c07aa520c07aa4c300782351a3d55290603d5261803c11a8d21ba0e0c01e0aaa581803c118f31e0a52a581803cb711652952c0c01e5ba2c91803c141a983007d4b03007e4d0300783322a6a18301e68c8301ea948301e9cd38294054a408961c40c078312215068c01eca18301f1630301ea54b632620c07a908a8c180f2d8a948301ec988301f8b08301e0a0189692cb0600f1ea0a95261803d9430603d3ac9940c07828062a28e851a40c07821 (by decide +kernel)

private def split992 := drop split989
private def state993 := pick split992
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch994 : Closed state993 :=
  part state993 0x2a860c07c58c0c0783c05c152953458600f9470600f0740ba905204541102852aa514a16c64c4180f5200a94a8225285b1c341803d4926ca348180f5434600fc44c180f2a58180f2dd8b08301e0a08a95460c0796954a4180f64c4180fc584180f0514690301e0855261803e2c60603cc9a0603c140224d8429a8031 (by decide +kernel)

private def split995 := drop split992
private def state996 := pick split995
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch997 : Closed state996 :=
  part state996 0xa991803d5290603ca991803d5290603cb4aa4c3007c6583007b868300782a4e69c0acc1803ca8b0603ca991803c1f02e5bb2681803c77295c388180fc9a0600f1dc441b1832 (by decide +kernel)

private def split998 := drop split995
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch988 : Closed state987 :=
  divide state987 402 (by decide +kernel)
    (step split989 branch991
    (step split992 branch994
    (step split995 branch997
    (endFork split998 (by decide +kernel)))))

private def split999 := drop split986
private def state1000 := pick split999
private def split1002 := fork state1000 371
private def state1003 := pick split1002
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1004 : Closed state1003 :=
  part state1003 0x4e89d07b18ea348180fb150600f3196160c01f4438301e3acd161803e29c1803dc341803ec541803c1132860c07a95a348180f0500c534c69430078eb1ec3d479c6383007b8683007d8a830078224054438301e9a65461803cacc1803ec541803f4641803c1962260c079150514690301e0847496343007a6b4d29d0142701e05a60c01f62a0c01fa320c01e0c9c102b (by decide +kernel)

private def split1005 := drop split1002
private def state1006 := pick split1005
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1007 : Closed state1006 :=
  part state1006 0x13430603cca30603d3250603da48284ea108170800ba74042a313a18c05658d0c01f18e0c01e3d411b1640c0782b318d1c0c01e9cd462709328180fa348180f4c34600f9328180f221a0e0c01e808118ebc44c180f31d8b08301e0a07a99340c0799460c07a64a0c0798964c4180fc584180f0514690301e085a8031 (by decide +kernel)

private def split1008 := drop split1005
private def state1009 := pick split1008
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1010 : Closed state1009 :=
  part state1009 0xc951803d3250603cc951803d3250603cc4ca583007b470300782b524a40ccc1803cc870603cc951803c2202e63b4641803c87275c388180fd190600f21c3c1c1033 (by decide +kernel)

private def split1011 := drop split1008
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1001 : Closed state1000 :=
  divide state1000 371 (by decide +kernel)
    (step split1002 branch1004
    (step split1005 branch1007
    (step split1008 branch1010
    (endFork split1011 (by decide +kernel)))))

private def split1012 := drop split999
private def state1013 := pick split1012
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1014 : Closed state1013 :=
  part state1013 0x3898301e5960c01e6960c01e3868301f1560c01f2560c01e7428d20603c10acd (by decide +kernel)

private def split1015 := drop split1012
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch985 : Closed state984 :=
  divide state984 713 (by decide +kernel)
    (step split986 branch988
    (step split999 branch1001
    (step split1012 branch1014
    (endFork split1015 (by decide +kernel)))))

private def split1016 := drop split983
private def state1017 := pick split1016
private def split1019 := fork state1017 457
private def state1020 := pick split1019
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1021 : Closed state1020 :=
  part state1020 0x31860c079a460c07a54c0c07b500526918301e5c1a802922a9b42502e1201722aa898301e54b0301e455680214d8118175244541516c70d0600f5249b0ca31640c07a699524180f2c54180f5294600f2c8c180f2e0a550301ec590301f8710301e0a5494a920c07962a0c0796460c07a54c0c0799062c8180fc388180f052439a381803c190235243ccd230603cd190603e5490603cb811232c0a949194320c590301f8710301e0a651c1803da6030 (by decide +kernel)

private def split1022 := drop split1019
private def state1023 := pick split1022
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1024 : Closed state1023 :=
  part state1023 0x31860c07c68a0c0796460c07a9540c07b500525918301e641a80291eaa342802e138171ea9898301e3d4c9a0603d68021518130174e63d41598c68e0600f4e6a30ba31640c07a892c8c180f1e65d815a732e85c0b150603e3450603cc831640c07e1c40c078293464180f4aa4600f348c180f4a98180f320c590301f8710301e0a539c68a0c079a320c079a460c0797052a8180f62c8180fc388180f0523b8d161803dc341803c198224e644a31c1803da6030 (by decide +kernel)

private def split1025 := drop split1022
private def state1026 := pick split1025
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1027 : Closed state1026 :=
  part state1026 0x3a18301f1470c01f2470c01e3918301e9a60c01eaa60c01ec590301f8710301e0a4181ce (by decide +kernel)

private def split1028 := drop split1025
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1018 : Closed state1017 :=
  divide state1017 457 (by decide +kernel)
    (step split1019 branch1021
    (step split1022 branch1024
    (step split1025 branch1027
    (endFork split1028 (by decide +kernel)))))

private def split1029 := drop split1016
private def state1030 := pick split1029
private def split1032 := fork state1030 265
private def state1033 := pick split1032
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1034 : Closed state1033 :=
  part state1033 0x19460c07a5860c07a54c0c07c58c0c0799340c0799340c07a942d864d0301ea513496b2d2428c9a0603e4ca0603cc9a0603e4ca0603d2a60603d3aa892145acb4830530c180f3268180f52a8180f3268180f52a8180f2ed1630301e6248526b4d32628c01e9a60c01e1581751862419294a300785405c1128c8cb0600f0a40ba895126301528d31ca341098c51a0894498a3124281862c20c07828 (by decide +kernel)

private def split1035 := drop split1032
private def state1036 := pick split1035
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1037 : Closed state1036 :=
  part state1036 0x290e0c0796160c07961a3007a91c3007a9260c07962a0c0788005c3f02e64d0301ea4e0c01e5918301e9928301e1f0170f40ba9540c079658300787805c3b02e5a18301f1a28301e1d0170e40bc9940c079698300787005c3702e1b01700e64a8c01e1a8175270600f0d00b8220cc0b86405c10a8c3185918301e9928301e188170c00b8283254600f05124e0c01eb8c1138683007a8c4ea5a18301f1a28301e178170b80b8303254600f060a4e0c01e78c1158a8300798c3254600f2c8c180f4c94180f0603cc1426383007b8683007d8a830078224ea5da3230603c2d02e085460f604562a0c01e630bb29540c07e41a3007c68a0c0785805c1128a3187401499860c07c68a0c07c9460c0799340c07c9940c0796b2d2a354638683007a8a050e070c01e0cd46e4d030078f33268180f6920c13a90d (by decide +kernel)

private def split1038 := drop split1035
private def state1039 := pick split1038
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1040 : Closed state1039 :=
  part state1039 0x13430603e4ca0603f20d1803d3250603c4102ea30c52d00629a18301e64a8c01e9928301ea42c0d1803d3250603c7b58a8300798a5a00c4bb10e (by decide +kernel)

private def split1041 := drop split1038
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1031 : Closed state1030 :=
  divide state1030 265 (by decide +kernel)
    (step split1032 branch1034
    (step split1035 branch1037
    (step split1038 branch1040
    (endFork split1041 (by decide +kernel)))))

private def split1042 := drop split1029
private def state1043 := pick split1042
private def split1045 := fork state1043 233
private def state1046 := pick split1045
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1047 : Closed state1046 :=
  part state1046 0x15460c07a5860c07aa98300788805d36169066218170469b252c1803c4202e9a53496c0569b4b726d0425b1368234d25acb48eb2a58180f4a98180f2a58180f4a98180f32d2650301e5a475a8a5120c14c30603ca960603e2c60603ca960603e2c60603d4aa0603d4aa691d6628c4a9540c07c9940c07952c0c0798c4e854b0301e9d14498a3123ac1862c20c07828 (by decide +kernel)

private def split1048 := drop split1045
private def state1049 := pick split1048
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1050 : Closed state1049 :=
  part state1049 0x1a0e0c07a5160c079a1a3007a51c3007a5260c078b205ca960603c5802e94e0c01e6918301e2b8174a98180f54a4180f1580b9a5830078aa05c5402e6a18301e298178b18180f9524180f1480b9a9830078a205c5002e2781700e270174a70600f1340b8231300b89605c10a6c2d86918301e2501754a4180f1240b82805114e0c01ec0811b4703007a6c52a6a18301e240179524180f11c0b83006094e0c01e80811d4b0300796c348c180f060a948301e448142a383007b4703007d4b0300782352a65a5230603d2a60603c4602e0853611604752c0c01e5b0cb681a300788a05c11a6b2d92a48301e7401483222c9b536915d190600f225a0e0c01ed1c0c01e9b58134703007a6b9518600f6930600fb150600fd190600f06408d4a8ed (by decide +kernel)

private def split1051 := drop split1048
private def state1052 := pick split1051
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1053 : Closed state1052 :=
  part state1052 0x15430603e2c60603f40d1803c5a02e9b0b5aa520c07ad0062aa18301ea948301e9c2a0d1803c8b54b0300796b54a4180f5a00c4cb0ee (by decide +kernel)

private def split1054 := drop split1051
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1044 : Closed state1043 :=
  divide state1043 233 (by decide +kernel)
    (step split1045 branch1047
    (step split1048 branch1050
    (step split1051 branch1053
    (endFork split1054 (by decide +kernel)))))

private def split1055 := drop split1042
private def state1056 := pick split1055
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1057 : Closed state1056 :=
  part state1056 0x73830078b3830078d860c078e860c078c205cb430603cd430603c6002e2f8174d0c180f550c180f1780bb2860c07b4983007b89830078ba05e3230603e5230603c5c02f4918301f8898301e2d81700f5160c01f6160c01e5706f2a860c078b5830078b0e3007c6160c07a020566a18301ed8d3430603c3ac1803c38b1803e5070603cf1e8c8300782a2d0c180f7043762a30603e4a30603c1825260c07a9260c07e1260c07828 (by decide +kernel)

private def split1058 := drop split1055
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch982 : Closed state981 :=
  divide state981 32 (by decide +kernel)
    (step split983 branch985
    (step split1016 branch1018
    (step split1029 branch1031
    (step split1042 branch1044
    (step split1055 branch1057
    (endFork split1058 (by decide +kernel)))))))

private def split1059 := drop split980
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch979 : Closed start13 :=
  divide start13 188 (by decide +kernel)
    (step split980 branch982
    (endFork split1059 (by decide +kernel)))

private def start14 := initial [3,12,23]
private def split1061 := fork start14 251
private def state1062 := pick split1061
private def split1064 := fork state1062 24
private def state1065 := pick split1064
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1066 : Closed state1065 :=
  part state1065 0xb0b0603da0e1803cb1a1803cb150603e4c51803cb150603e4c51803c8516343007aa383007b4703007d4b030078233246424ca0603c0ca8d4c2c180f9238600f4c94180f9314600fd190600f2249950c01f2650301e06590b0603e48e1803cd161803d2a60603c190322dca288b498a3007e8c830079122a58180f5498600f2a64600f224a8e0c01ed1c0c01f52c0c01e08d451969314600f2a64600f54a4180f64c4180f4e05660c01fa320c01e0ca4c51803cb496583007e8c8300782a5498600f550c180f4eb4690301e0a018a8a3246424ca0603c0ca89 (by decide +kernel)

private def split1067 := drop split1064
private def state1068 := pick split1067
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1069 : Closed state1068 :=
  part state1068 0x5858301f5070c01e58d0c01ea550301e58a8301ea528c01e58a8301ea528c01e428b1a1803e51c1803da381803ea581803c11a92520064c746160c07a91c3007a94a3007c68a0c07e8c8300791252a8180f8d28600f032a618301e58d0c01ea550301e58d0c01ea550301ec858301ee070c01e58d0c01ea550301ea400ca6b4d31630301ea528c01fa320c01e4554aa0603d4a51803f4641803c8aa9540c07a94a3007976a8b0600f70d0600fd190600f0549ad3498aa544180f5238600f2c2c180f5238600f52a8180f2c54180f5294600f2c54180f5294600f052a49480195294600f3458600f8b18180f52a8180f0540a93698ad190600f224d2418189 (by decide +kernel)

private def split1070 := drop split1067
private def state1071 := pick split1070
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1072 : Closed state1071 :=
  part state1071 0x6518301e9928301e6470c01e64a8c01e9928301e0c8191765247271610603c1410e8c2c180f3238600f3268180f5498600f3254600f8d14180f3254600f8d14180f0540a93a99232043634a1803c0ce8c8300790a (by decide +kernel)

private def split1073 := drop split1070
private def state1074 := pick split1073
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1075 : Closed state1074 :=
  part state1074 0xd034600f (by decide +kernel)

private def split1076 := drop split1073
private def state1077 := pick split1076
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1078 : Closed state1077 :=
  part state1077 0x26860c078b583007c6460c07b49830079a860c078b383007b4703007d4b03007823065a320c01e0aa2a30603e8a30603c1825160c07b1160c07e1160c07828 (by decide +kernel)

private def split1079 := drop split1076
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1063 : Closed state1062 :=
  divide state1062 24 (by decide +kernel)
    (step split1064 branch1066
    (step split1067 branch1069
    (step split1070 branch1072
    (step split1073 branch1075
    (step split1076 branch1078
    (endFork split1079 (by decide +kernel)))))))

private def split1080 := drop split1061
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1060 : Closed start14 :=
  divide start14 251 (by decide +kernel)
    (step split1061 branch1063
    (endFork split1080 (by decide +kernel)))

private def start15 := initial [3,12,51]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1081 : Closed start15 :=
  part start15 0xf30600f0f30600f1a38180f2c34600f4c34600f8c34600f0225660c01e9660c01e6a60c01eaa60c01ee260c01e9ac081de (by decide +kernel)

private def start16 := initial [3,12,53]
private def split1083 := fork start16 489
private def state1084 := pick split1083
private def split1086 := fork state1084 17
private def state1087 := pick split1086
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1088 : Closed state1087 :=
  part state1087 0x9518600f (by decide +kernel)

private def split1089 := drop split1086
private def state1090 := pick split1089
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1091 : Closed state1090 :=
  part state1090 0x19860c0799340c07a654300799340c07a65430078c605d35a69c584180f0606618301e64d0301e9950c01e64d0301e9950c01e29935a69c838600f31d9340c01e3ccc9a0603da483021c5da5490603cc9a0603d32a1803cc9a0603d32a1803c2f26b4d26660c01f8858301e3da8d20603cc4a6543007ae30649898301e6387b64d030078f33268180fc834600f3268180f4ca8600f1880ba6b3a14690301e084874a920c07a64a0c0781822a9b532a1803d3250603c0c1154ca8600f642c180f7034600f21c63a5490603c0c26b4d29a60c01f62a0c01f4458301e9898301e63a5490603f2681803c79e41a3007a6b9524180f3a14690301e08688b0603cd0d1803cd190603cd161803e8d20603cc4ca920c078186c60c8b9970 (by decide +kernel)

private def split1092 := drop split1089
private def state1093 := pick split1092
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1094 : Closed state1093 :=
  part state1093 0x29860c0796343007a9540c0796343007a9540c078ca05d35a69a544180f060a618301e58d0c01ea550301e58d0c01ea550301e29935a69a838600f52a8180f5920c0c70f69524180f2c8c180f52a8180f2c34600f2c68600f52a8180f0bc3201731c9ace861c40c078299524180f2c8c180fc22c180f5434600f212a948301f2a48301e06340d1803cb1a1803e28b0603d50d1803c84aa520c078188a2c180f7034600f2126380c26b9524180f3a18710301e0a4798f0 (by decide +kernel)

private def split1095 := drop split1092
private def state1096 := pick split1095
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1097 : Closed state1096 :=
  part state1096 0x228e1803c5cc1803c70d0603cccc1803d4cc1803e5490603c0c541c3007e41c3007832 (by decide +kernel)

private def split1098 := drop split1095
private def state1099 := pick split1098
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1100 : Closed state1099 :=
  part state1099 0x941c180f (by decide +kernel)

private def split1101 := drop split1098
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1085 : Closed state1084 :=
  divide state1084 17 (by decide +kernel)
    (step split1086 branch1088
    (step split1089 branch1091
    (step split1092 branch1094
    (step split1095 branch1097
    (step split1098 branch1100
    (endFork split1101 (by decide +kernel)))))))

private def split1102 := drop split1083
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1082 : Closed start16 :=
  divide start16 489 (by decide +kernel)
    (step split1083 branch1085
    (endFork split1102 (by decide +kernel)))

private def start17 := initial [3,12,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1103 : Closed start17 :=
  part start17 0xe070c01f6070c01fa070c01e1ec70d0603ca8e1803d28e1803e28e1803c083c9 (by decide +kernel)

private def start18 := initial [3,12,48]
private def split1105 := fork start18 16
private def state1106 := pick split1105
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1107 : Closed state1106 :=
  part state1106 0x6838301f1470c01e68b0c01e68c8301f1648c01e9928301f470b001e68c8301f1648c01e68b0c01f4690301e626c2c1803f2386003f2681803c1597322a5c22c60603c08aa0e0c07c51c3007aa520c07c5923007aa520c07c5923007962a0c07e1a2c0079634300796ca960600f2d75160c01fa1a3001fa320c01e0a8ca0f31e0a930c01f1630301e0462930603cab26003ccb26003d9310603e8b26003c10269 (by decide +kernel)

private def split1108 := drop split1105
private def state1109 := pick split1108
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1110 : Closed state1109 :=
  part state1109 0x4a55800f3458600f4a70600fb0d1800fb150600f0445ba5070603d28e1803cb1a1803d2a91803e5490603ec686003c7996c4a98180f9518600f0229498301e94ab001e9530301e9530301e64d0301f1a50c01f1918301e9530301e64a8c01e642c326003c1496b21b4b13001e4269316003e9510603c10169 (by decide +kernel)

private def split1111 := drop split1108
private def state1112 := pick split1111
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1113 : Closed state1112 :=
  part state1112 0x5498600f2ab0600fd0d1800fd190600f0543ba5070603ca8e1803ca960603d32a1803ca991803e5490603f4586003cb98ed9518600f0225518301e54b0301e54b0301ea550301f1a50c01f1898301e54b0301e4434326003c108eb3198a93001e6271316003f1610603c140e9 (by decide +kernel)

private def split1114 := drop split1111
private def state1115 := pick split1114
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1116 : Closed state1115 :=
  part state1115 0xb0d1803d31c1803ce2c6003f21c1803c15341a3007d41a3007822 (by decide +kernel)

private def split1117 := drop split1114
private def state1118 := pick split1117
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1119 : Closed state1118 :=
  part state1118 0x7163007990e0c07a90e0c07c90e0c07818 (by decide +kernel)

private def split1120 := drop split1117
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1104 : Closed start18 :=
  divide start18 16 (by decide +kernel)
    (step split1105 branch1107
    (step split1108 branch1110
    (step split1111 branch1113
    (step split1114 branch1116
    (step split1117 branch1119
    (endFork split1120 (by decide +kernel)))))))

private def start19 := initial [3,12,48,15]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1121 : Closed start19 :=
  part start19 0x27c1800f2bc1800f33c1800f27c1800f2cc5800f34c5800f62c8180fa4c5800f0429b83001eab83001eb383001eb34100be (by decide +kernel)

private def start20 := initial [3,12,48,23]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1122 : Closed start20 :=
  part start20 0x328c180f4c94180f32a5800fc4c5800fc584180f05043a30b0603cc8e1803d5261803cc951803e3450603cc951803e3450603c1519232043634a1803c0ce8c8300790a348c180f4a98180f34a9800fc2c9800fc388180f05245a28b0603cd0d1803cd190603d4a51803cd161803e2c60603cd161803e2c60603c1518a3124562c91803c0c68c83007912d070600fa2e1800fa4e1800fa8e1800f47c1800f4bc1800f53c1800fd0c5800fc2e1800f0500d34586003c118fb (by decide +kernel)

private def start21 := initial [3,12,48,71]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1123 : Closed start21 :=
  part start21 0x55c3001e59c3001e8dc3001f85c3001f89c3001e495c341803ea386003c1127b (by decide +kernel)

private def start22 := initial [3,12,48,85]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1124 : Closed start22 :=
  part start22 0x541c180f3238600f5469800f5470600f7038600fb038600f046a948301ea948301f2518301e58d0c01f2650301fa2c3001e5ad5290603f4316003c140f554a4180f2d0c180f9328180f2c34600f2c68600f9328180f1a00b96b54a4180f5a18710301e0c4b1a1803cb1a1803c1196cd161800f2d65960c01fa1a3001fa320c01e0a8798f05498600f328c180f3268180f8d28600f4a98180fa589800f3268180f8d28600f19c0b96b21a5a55261803f0e20603f20e1803c6602f9340c01e3ccc9a0603da490d050a948301ea98b001e9c008ae9 (by decide +kernel)

private def start23 := initial [3,12,48,31]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1125 : Closed start23 :=
  part start23 0x13d (by decide +kernel)

private def start24 := initial [3,12,48,79]
private def split1127 := fork start24 32
private def state1128 := pick split1127
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1129 : Closed state1128 :=
  part state1128 0x3898301e5960c01e6960c01eb193001f4690301e08566a6260c07a62cc007a64a0c07a64a0c079a320c07c5923007c5460c07a64a0c07989b0c5800f0505cc8ad1c2c007910a2c9800fa348180f042a898301ea948301ea948301e58a8301f2628c01e42b41c1803ea386003ea581803c119921eb470b001e3c151a6003e8b26003e8d20603c10ac9 (by decide +kernel)

private def split1130 := drop split1127
private def state1131 := pick split1130
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1132 : Closed state1131 :=
  part state1131 0x29316003ea316003ec316003c9f06003cb706003cd706003d8b20603e9316003c10834 (by decide +kernel)

private def split1133 := drop split1130
private def state1134 := pick split1133
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1135 : Closed state1134 :=
  part state1134 0xca30603d2a60603d2a60603d2c30603cc9a0603e34a1803e9230603d2a60603cc85864c0078292d69783001e2988699340c0799340c07a54c0c07ca8c3007ca260c078f03268180fc8c9800f042428b662a4c007969212654b001e6470c01e5933001e5933001e654b001f2518301e5933001e6432326003c14e4d030078f321b8710301e424c9a0603da4828 (by decide +kernel)

private def split1136 := drop split1133
private def state1137 := pick split1136
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1138 : Closed state1137 :=
  part state1137 0xaa30603caa56003d4aa0603d4aa0603d4c30603ca960603e5461803c8ae8383007d470c007d4b03007823314a783001e29876952c0c07952c0c07a9540c07c6943007c6260c07952c0c07910d0c9800f0423acc662a4c0079891d25470c01e54b0301e6953001e6953001e552b001f1518301e5c0d2a6003f4326003c14e8c830079121db8710301e3a5a4828 (by decide +kernel)

private def split1139 := drop split1136
private def state1140 := pick split1139
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1141 : Closed state1140 :=
  part state1140 0x1346c007a5260c07a9260c07e1260c07828 (by decide +kernel)

private def split1142 := drop split1139
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1126 : Closed start24 :=
  divide start24 32 (by decide +kernel)
    (step split1127 branch1129
    (step split1130 branch1132
    (step split1133 branch1135
    (step split1136 branch1138
    (step split1139 branch1141
    (endFork split1142 (by decide +kernel)))))))

private def start25 := initial [3,12,48,87]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1143 : Closed start25 :=
  part start25 0x2fb (by decide +kernel)

private def start26 := initial [3,12,48,15,15]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1144 : Closed start26 :=
  part start26 0x27c1800f2bc1800f33c1800f27c1800f2cc5800f34c5800f62c8180fa4c5800f0429b83001eab83001eb383001eb34100be (by decide +kernel)

private def start27 := initial [3,12,48,15,23]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1145 : Closed start27 :=
  part start27 0x9783001e9b83001eb383001fa1a3001fa320c01e0a87d8be (by decide +kernel)

private def start28 := initial [3,12,48,15,51]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1146 : Closed start28 :=
  part start28 0x2b30600f2d30600f39c1800f6930600f1730600f5330600f5530600f5c6088ef0be (by decide +kernel)

private def start29 := initial [3,12,48,15,53]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1147 : Closed start29 :=
  part start29 0x25130603cb706003cd706003e50d1803cd706003d5706003d9070603e28b0603dc0d1803dc0e1803e2930603cab86003cb386003ccb26003cd706003e29c1803e2a30603d2b86003d3386003d4b26003d5706003e2ac1803d9310603c6d02ee1a0c01e36017650c180f1ac0bc58c0c078d405dc4c1803e8b86003ea386003ec326003f0b86003f1386003f2386003f4326003c6902e01d35ca920c079d09434600f4bc1800f53c1800f5a0084f48be (by decide +kernel)

private def start30 := initial [3,12,48,15,71]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1148 : Closed start30 :=
  part start30 0x55c3001e59c3001e7383001ee1a0c01f51c3001e0893d8be (by decide +kernel)

private def start31 := initial [3,12,48,15,83]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1149 : Closed start31 :=
  part start31 0x16706003d6e8be (by decide +kernel)

private def start32 := initial [3,12,48,15,85]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1150 : Closed start32 :=
  part start32 0x15706003d748be (by decide +kernel)

private def start33 := initial [3,12,48,15,113]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1151 : Closed start33 :=
  part start33 0x5470c01e5b83001e7383001ed070c01f5070c01e089e48be (by decide +kernel)

private def start34 := initial [3,12,48,23,23]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1152 : Closed start34 :=
  part start34 0xca30603d3250603cca96003f1316003f1610603c1410e8c2c180f3238600f5498600f3254600f8d14180f32464086c6943007819d190600f2146918301e9530301e6953001f8593001f8710301e0a48b45160c079a1a30079a320c07a94a30079a2c3007c58c0c0798a3124562c91803c0c68c83007912d070600fa2e1800fa4e1800fa8e1800f47c1800f4bc1800f53c1800fd0c5800fc2e1800f0500d34586003c118fb (by decide +kernel)

private def start35 := initial [3,12,48,23,27]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1153 : Closed start35 :=
  part start35 0x34641803c8d0fb (by decide +kernel)

private def start36 := initial [3,12,48,23,29]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1154 : Closed start36 :=
  part start36 0x310b0603f40e1803f1526003f4586003cb762c20c07e8c830079152a8c180f8a8c180fa28c180f320a8d3001f8a93001e5a55290603d5316003f1610603c1415460c07952c0c07ca8c3007e2a4c007989c584180f0500d31610603f4641803c8b62a4c007e8b0c00796cc4c5800f520064948fb (by decide +kernel)

private def start37 := initial [3,12,48,23,43]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1155 : Closed start37 :=
  part start37 0x3881738c5d8870a61c00b9762d65da32c1803f1346003c1510dd190600f2143781738c5b88b0a61b80b96e2dc5ce2ac1803f0b46003c15115d190600f225a0e0c01f51c3001f52c0c01e08ccd0fb (by decide +kernel)

private def start38 := initial [3,12,48,23,45]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1156 : Closed start38 :=
  part start38 0x8c2c180f3238600f4ca8600f8d28600f03243a9626003f4641803c869a460c079a320c07d2a20c0797434a9800fd0c9800fa589800f053a0e0c01f49c3001fa2c3001e08cd48fb (by decide +kernel)

private def start39 := initial [3,12,48,23,71]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1157 : Closed start39 :=
  part start39 0x46e1800f4ae1800f2ce1800fa4e1800fa8e1800f319a18b001f85c3001e0a13d8fb (by decide +kernel)

private def start40 := initial [3,12,48,23,75]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1158 : Closed start40 :=
  part start40 0x34346003d4d0fb (by decide +kernel)

private def start41 := initial [3,12,48,23,77]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1159 : Closed start41 :=
  part start41 0x34326003d548fb (by decide +kernel)

private def start42 := initial [3,12,48,23,85]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1160 : Closed start42 :=
  part start42 0x5498600f5498600f2d6a930c01f1960c01f89a3001e0a886e8c8300790a5469800f5470600f46e1800f4ae1800f54a4180f54c5800fc2e1800f051a2c3001e08d748fb (by decide +kernel)

private def start43 := initial [3,12,48,23,89]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1161 : Closed start43 :=
  part start43 0x26160c07e81c3007a64a0c07a64a0c079a860c07c58c0c07ad0c388180f0624574641803c892654300795460c07952c0c07ca8c300798a3125470c01e54b0301e449a48284c94180f4cc5800f520065848fb (by decide +kernel)

private def start44 := initial [3,12,48,23,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1162 : Closed start44 :=
  part start44 0x25160c07a6160c078b583007a368c007e8c8300782a1a8c180f328c180f2c8c180f8c8c180fa48c180f3132518301e061928fb (by decide +kernel)

private def start45 := initial [3,12,48,23,105]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1163 : Closed start45 :=
  part start45 0x5933001e5933001f8858301e6470c01e64234a1803c0c90dd190600f21458d0c01fa0e0c01e59c3001fa2c3001e08dc48fb (by decide +kernel)

private def start46 := initial [3,12,48,23,108]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1164 : Closed start46 :=
  part start46 0x4d1b001e9498301ea498301fa18b001f8498301e0a1d20fb (by decide +kernel)

private def start47 := initial [3,12,48,71,71]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1165 : Closed start47 :=
  part start47 0x55c3001e59c3001e8dc3001f85c3001f89c3001e495c341803ea386003c1127b (by decide +kernel)

private def start48 := initial [3,12,48,71,75]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1166 : Closed start48 :=
  part start48 0x1c341803d4d27b (by decide +kernel)

private def start49 := initial [3,12,48,71,77]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1167 : Closed start49 :=
  part start49 0x4dc3001e5593001e6593001ec988301f4593001e08154a7b (by decide +kernel)

private def start50 := initial [3,12,48,71,83]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1168 : Closed start50 :=
  part start50 0x5560c01e5960c01eb0e3001ee1a0c01f5160c01e0896ea7b (by decide +kernel)

private def start51 := initial [3,12,48,71,85]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1169 : Closed start51 :=
  part start51 0x8dc3001e95c3001ea948301ea98b001f85c3001e0a174a7b (by decide +kernel)

private def start52 := initial [3,12,48,71,89]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1170 : Closed start52 :=
  part start52 0x13386003d84a7b (by decide +kernel)

private def start53 := initial [3,12,48,71,92]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1171 : Closed start53 :=
  part start53 0x11b86003d92a7b (by decide +kernel)

private def start54 := initial [3,12,48,71,116]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1172 : Closed start54 :=
  part start54 0x26e1800f2a2c180f4c2c180f8c2c180fc42c180f212c458301f4458301e081f1a7b (by decide +kernel)

private def start55 := initial [3,12,48,71,120]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1173 : Closed start55 :=
  part start55 0x1c58c01ee068c01e6438301ea438301f2438301e0620127b (by decide +kernel)

private def start56 := initial [3,12,48,85,85]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1174 : Closed start56 :=
  part start56 0x15070603cc8e1803d51a6003d51c1803dc0e1803ec0e1803c11aa520c07aa520c07c9460c0796343007c9940c07e8b0c00796b54a4180fd0c5800f0503d55290603cb430603e4ca0603cb0d1803cb5aa520c07ad0c388180f06258d0c01e5b34586003cb596583007e868c007e8c8300782a1e63c15261803cca30603cc9a0603e34a1803d2a60603e9626003cb590d2d2a930c01f8710301f9070c01e3ccc9a0603da490d050a948301ea98b001e9c008ae9 (by decide +kernel)

private def start57 := initial [3,12,48,85,86]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1175 : Closed start57 :=
  part start57 0x15290603d782e9 (by decide +kernel)

private def start58 := initial [3,12,48,85,90]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1176 : Closed start58 :=
  part start58 0x541c180f4a38600f54a4180f54a4180f2d0c180f1ec0b8f405da816e0c0078a61eaa948301e5a60c01e3c8171e00bb632dc1800f0bd8458301fa068c01e4255290603c7702e060798f04a98180f4a98180f3330600f1d80b8ea05dc119e0c00785e330c180f1d00b8e605da48e405ccf06003c5310d54a4180f54c5800f4e0045882e9 (by decide +kernel)

private def start59 := initial [3,12,48,85,106]
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma branch1177 : Closed start59 :=
  part start59 0x541c180f2a38600f2a58180f5498600f2a64600f54a4180f54c5800f4e0045c82e9 (by decide +kernel)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
lemma starts_done : ClosedList starts :=
  (insert_start (xs := [3]) branch1
    (insert_start (xs := [3,3]) branch313
    (insert_start (xs := [3,3,15]) branch473
    (insert_start (xs := [3,3,29]) branch551
    (insert_start (xs := [3,3,60]) branch592
    (insert_start (xs := [3,5]) branch593
    (insert_start (xs := [3,5,15]) branch683
    (insert_start (xs := [3,5,27]) branch714
    (insert_start (xs := [3,5,30]) branch735
    (insert_start (xs := [3,5,57]) branch766
    (insert_start (xs := [3,5,58]) branch861
    (insert_start (xs := [3,5,120]) branch862
    (insert_start (xs := [3,12]) branch942
    (insert_start (xs := [3,12,15]) branch979
    (insert_start (xs := [3,12,23]) branch1060
    (insert_start (xs := [3,12,51]) branch1081
    (insert_start (xs := [3,12,53]) branch1082
    (insert_start (xs := [3,12,113]) branch1103
    (insert_start (xs := [3,12,48]) branch1104
    (insert_start (xs := [3,12,48,15]) branch1121
    (insert_start (xs := [3,12,48,23]) branch1122
    (insert_start (xs := [3,12,48,71]) branch1123
    (insert_start (xs := [3,12,48,85]) branch1124
    (insert_start (xs := [3,12,48,31]) branch1125
    (insert_start (xs := [3,12,48,79]) branch1126
    (insert_start (xs := [3,12,48,87]) branch1143
    (insert_start (xs := [3,12,48,15,15]) branch1144
    (insert_start (xs := [3,12,48,15,23]) branch1145
    (insert_start (xs := [3,12,48,15,51]) branch1146
    (insert_start (xs := [3,12,48,15,53]) branch1147
    (insert_start (xs := [3,12,48,15,71]) branch1148
    (insert_start (xs := [3,12,48,15,83]) branch1149
    (insert_start (xs := [3,12,48,15,85]) branch1150
    (insert_start (xs := [3,12,48,15,113]) branch1151
    (insert_start (xs := [3,12,48,23,23]) branch1152
    (insert_start (xs := [3,12,48,23,27]) branch1153
    (insert_start (xs := [3,12,48,23,29]) branch1154
    (insert_start (xs := [3,12,48,23,43]) branch1155
    (insert_start (xs := [3,12,48,23,45]) branch1156
    (insert_start (xs := [3,12,48,23,71]) branch1157
    (insert_start (xs := [3,12,48,23,75]) branch1158
    (insert_start (xs := [3,12,48,23,77]) branch1159
    (insert_start (xs := [3,12,48,23,85]) branch1160
    (insert_start (xs := [3,12,48,23,89]) branch1161
    (insert_start (xs := [3,12,48,23,92]) branch1162
    (insert_start (xs := [3,12,48,23,105]) branch1163
    (insert_start (xs := [3,12,48,23,108]) branch1164
    (insert_start (xs := [3,12,48,71,71]) branch1165
    (insert_start (xs := [3,12,48,71,75]) branch1166
    (insert_start (xs := [3,12,48,71,77]) branch1167
    (insert_start (xs := [3,12,48,71,83]) branch1168
    (insert_start (xs := [3,12,48,71,85]) branch1169
    (insert_start (xs := [3,12,48,71,89]) branch1170
    (insert_start (xs := [3,12,48,71,92]) branch1171
    (insert_start (xs := [3,12,48,71,116]) branch1172
    (insert_start (xs := [3,12,48,71,120]) branch1173
    (insert_start (xs := [3,12,48,85,85]) branch1174
    (insert_start (xs := [3,12,48,85,86]) branch1175
    (insert_start (xs := [3,12,48,85,90]) branch1176
    (insert_start (xs := [3,12,48,85,106]) branch1177
    no_starts))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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

private lemma pair_code {S : Fin 11 → Finset (Fin 7)} {p : Equiv.Perm (Fin 7)}
    {j : Fin 11} (a b : Fin 7) {n : ℕ} (h : S j = {p a, p b})
    (hn : Nat.ofBits (fun t : Fin 7 => decide (t = a ∨ t = b)) = n) :
    code S p j = n := by
  unfold code
  rw [← hn]
  apply congrArg Nat.ofBits
  funext t
  exact decide_eq_decide.mpr (by simp [h])

private lemma place_one (S : Fin 11 → Finset (Fin 7)) (i : Fin 11)
    (hi : (S i).card = 2) : ∃ p : Equiv.Perm (Fin 7), code S p i = 3 := by
  obtain ⟨a,b,ab,ei⟩ := card_eq_two.mp hi
  obtain ⟨p,hp⟩ := place [a,b] (by simp [ab]) (by simp)
  have pa : p 0 = a := hp ⟨0, by simp⟩
  have pb : p 1 = b := hp ⟨1, by simp⟩
  exact ⟨p, pair_code 0 1 (by rw [ei, pa, pb]) (by decide)⟩

private lemma other_end (A : Finset (Fin 7)) {a : Fin 7}
    (h : A.card = 2) (ha : a ∈ A) : ∃ b, a ≠ b ∧ A = {a,b} := by
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (A.erase a).card = 1 by rw [card_erase_of_mem ha, h])
  have ne := notMem_erase a A
  rw [hb, mem_singleton] at ne
  exact ⟨b, ne, (insert_erase ha).symm.trans (by rw [hb])⟩

private lemma two_disjoint {a b c d : Fin 7} (ab : a ≠ b) (cd : c ≠ d)
    (h : Disjoint ({a,b} : Finset _) {c,d}) : [a,b,c,d].Nodup := by
  refine List.Nodup.append (l₁ := [a,b]) (l₂ := [c,d]) (by simp [ab]) (by simp [cd]) ?_
  intro x hx hy
  exact disjoint_left.mp h (by simpa using hx) (by simpa using hy)

/-- Two rows of size two can coincide, meet once, or be disjoint. -/
private lemma place_two (S : Fin 11 → Finset (Fin 7)) (i j : Fin 11)
    (hi : (S i).card = 2) (hj : (S j).card = 2) :
    ∃ p : Equiv.Perm (Fin 7), [code S p i, code S p j] ∈ seeds := by
  by_cases eq : S i = S j
  · obtain ⟨p,hp⟩ := place_one S i hi
    have e : code S p j = code S p i := by simp only [code,eq]
    exact ⟨p, by rw [e,hp]; decide⟩
  by_cases dis : Disjoint (S i) (S j)
  · obtain ⟨a,b,ab,ei⟩ := card_eq_two.mp hi
    obtain ⟨c,d,cd,ej⟩ := card_eq_two.mp hj
    rw [ei,ej] at dis
    obtain ⟨p,hp⟩ := place [a,b,c,d] (two_disjoint ab cd dis) (by simp)
    have pa : p 0 = a := hp ⟨0, by simp⟩
    have pb : p 1 = b := hp ⟨1, by simp⟩
    have pc : p 2 = c := hp ⟨2, by simp⟩
    have pd : p 3 = d := hp ⟨3, by simp⟩
    have u : code S p i = 3 := pair_code 0 1 (by rw [ei,pa,pb]) (by decide)
    have v : code S p j = 12 := pair_code 2 3 (by rw [ej,pc,pd]) (by decide)
    exact ⟨p, by rw [u,v]; decide⟩
  obtain ⟨a,ai,aj⟩ := Finset.not_disjoint_iff.mp dis
  obtain ⟨b,ab,ei⟩ := other_end _ hi ai
  obtain ⟨c,ac,ej⟩ := other_end _ hj aj
  have bc : b ≠ c := fun e => eq (by rw [ei,ej,e])
  obtain ⟨p,hp⟩ := place [a,b,c] (by simp [ab,ac,bc]) (by simp)
  have pa : p 0 = a := hp ⟨0, by simp⟩
  have pb : p 1 = b := hp ⟨1, by simp⟩
  have pc : p 2 = c := hp ⟨2, by simp⟩
  have u : code S p i = 3 := pair_code 0 1 (by rw [ei,pa,pb]) (by decide)
  have v : code S p j = 5 := pair_code 0 2 (by rw [ej,pa,pc]) (by decide)
  exact ⟨p, by rw [u,v]; decide⟩

private lemma place_three (S : Fin 11 → Finset (Fin 7)) (i j k : Fin 11)
    (hi : (S i).card = 2) (hj : (S j).card = 2) (hk : (S k).card = 2)
    (ij : Disjoint (S i) (S j)) (ik : Disjoint (S i) (S k)) (jk : Disjoint (S j) (S k)) :
    ∃ p : Equiv.Perm (Fin 7), [code S p i, code S p j, code S p k] ∈ seeds := by
  obtain ⟨a,b,ab,ei⟩ := card_eq_two.mp hi
  obtain ⟨c,d,cd,ej⟩ := card_eq_two.mp hj
  obtain ⟨e,f,ef,ek⟩ := card_eq_two.mp hk
  rw [ei,ej] at ij
  rw [ei,ek] at ik
  rw [ej,ek] at jk
  have nd : [a,b,c,d,e,f].Nodup := by
    refine List.Nodup.append (l₁ := [a,b]) (l₂ := [c,d,e,f])
      (by simp [ab]) (two_disjoint cd ef jk) ?_
    intro x hx hy
    have ha : x ∈ ({a,b} : Finset _) := by simpa using hx
    have hb : x ∈ ({c,d} : Finset _) ∨ x ∈ ({e,f} : Finset _) := by
      simpa [or_assoc] using hy
    exact hb.elim (disjoint_left.mp ij ha) (disjoint_left.mp ik ha)
  obtain ⟨p,hp⟩ := place [a,b,c,d,e,f] nd (by simp)
  have pa : p 0 = a := hp ⟨0, by simp⟩
  have pb : p 1 = b := hp ⟨1, by simp⟩
  have pc : p 2 = c := hp ⟨2, by simp⟩
  have pd : p 3 = d := hp ⟨3, by simp⟩
  have pe : p 4 = e := hp ⟨4, by simp⟩
  have pf : p 5 = f := hp ⟨5, by simp⟩
  have u : code S p i = 3 := pair_code 0 1 (by rw [ei,pa,pb]) (by decide)
  have v : code S p j = 12 := pair_code 2 3 (by rw [ej,pc,pd]) (by decide)
  have w : code S p k = 48 := pair_code 4 5 (by rw [ek,pe,pf]) (by decide)
  exact ⟨p, by rw [u,v,w]; decide⟩

/-- Reorder indices first and then take codes. Thus a repeated support is counted twice. -/
private lemma seed_first (S : Fin 11 → Finset (Fin 7)) (hmin : ∀ j, 2 ≤ (S j).card)
    (D : List (Fin 11)) (hd : D.Nodup)
    (he : (univ.filter fun j => (S j).card = 2) = D.toFinset)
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
    have hne : (S j).card ≠ 2 := fun e => hj' ⟨mem_univ j,e⟩
    have := hmin j
    omega

lemma normalize (S : Fin 11 → Finset (Fin 7))
    (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → (S i).card ≤ 2 → (S j).card ≤ 2 →
      (S k).card ≤ 2 → (S i).card = 2 ∧ Disjoint (S i) (S j))
    (hmin : ∀ j, 2 ≤ (S j).card)
    (hl : 1 ≤ (univ.filter fun j => (S j).card = 2).card)
    (hu : (univ.filter fun j => (S j).card = 2).card ≤ 3) :
    ∃ (p : Equiv.Perm (Fin 7)) (B R : List ℕ), B ∈ seeds ∧
      ((List.finRange 11).map (code S p)).Perm (B ++ R) ∧ ∀ r ∈ R, 3 ≤ (cols r).card := by
  let D := univ.filter fun j => (S j).card = 2
  have two (i) (hi : i ∈ D) : (S i).card = 2 := (mem_filter.mp hi).2
  change 1 ≤ D.card at hl
  change D.card ≤ 3 at hu
  rcases show D.card = 1 ∨ D.card = 2 ∨ D.card = 3 by omega with ds|ds|ds
  · obtain ⟨i,di⟩ := card_eq_one.mp ds
    obtain ⟨p,hp⟩ := place_one S i (two i (by simp [di]))
    refine seed_first S hmin [i] (by simp) (by simpa using di) p ?_
    simp only [List.map_cons, List.map_nil, hp]
    decide
  · obtain ⟨i,j,ij,dij⟩ := card_eq_two.mp ds
    obtain ⟨p,hp⟩ := place_two S i j (two i (by simp [dij])) (two j (by simp [dij]))
    exact seed_first S hmin [i,j] (by simp [ij]) (by simpa using dij) p hp
  · obtain ⟨i,j,k,ij,ik,jk,dijk⟩ := card_eq_three.mp ds
    have hi := two i (by simp [dijk])
    have hj := two j (by simp [dijk])
    have hk := two k (by simp [dijk])
    obtain ⟨p,hp⟩ := place_three S i j k hi hj hk
      (h i j k ij ik jk hi.le hj.le hk.le).2
      (h i k j ik ij jk.symm hi.le hk.le hj.le).2
      (h j k i jk ij.symm ik.symm hj.le hk.le hi.le).2
    exact seed_first S hmin [i,j,k] (by simp [ij,ik,jk]) (by simpa using dijk) p hp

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

/- In each table, slot u occupies 27 bits. Seven groups of three bits
specify the column permutation, and six bits give an index in starts.
Each entry used below is checked for injectivity and for exact equality
of the multiset of rows after renaming, including multiplicities. -/
private def ordering (word : ℕ) (i : Fin 7) : Fin 7 :=
  Fin.ofNat 7 ((word >>> (3 * i.val)) % 8)

private def checkedSlot (B : List ℕ) (table u : ℕ) : Bool :=
  let word := table >>> (27 * u)
  let f := ordering word
  let d := (word >>> 21) % 64
  decide (d < starts.length ∧ (∀ i j, f i = f j → i = j) ∧
    ((B ++ [u]).map (recode f)).Perm (starts.getD d []))

private lemma slot_sound (B : List ℕ) (m table : ℕ)
    (test : ∀ i : Fin 128, (cols i.val).card = m → checkedSlot B table i.val = true)
    (u : ℕ) (hu : u < 128) (hc : (cols u).card = m) : moveExtra B u := by
  have ok : checkedSlot B table u = true := test ⟨u,hu⟩ hc
  simp only [checkedSlot, decide_eq_true_eq] at ok
  let w := table >>> (27 * u)
  let d := (w >>> 21) % 64
  have inj : Function.Injective (ordering w) := fun {i j} h => ok.2.1 i j h
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),
    starts.getD d [], ?_, ok.2.2⟩
  rw [List.getD_eq_getElem starts [] (show d < starts.length from ok.1)]
  exact List.getElem_mem _

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot0 (u : ℕ) (hu : u < 128) (hc : (cols u).card = 4) :
    moveExtra [3,3] u :=
  slot_sound [3,3] 4 0x8b58c80000000000000000000008f588800000001b5ac0436b584000000000000000000000000000093568800000001c5ab0438b564000000000000001c7aa0438f54400000000a35a900000000000000000000000000000000000000000097468800000001d5a3043ab464000000000000001d7a2043af44400000000ab5a100000000000000000000000000001d99a043b334400000000ac5990000000000000000000000ac7910000000000000000000000000000000000000000000000000000000000000000000009ac68800000001e563043cac64000000000000001e762043cec4400000000b356100000000000000000000000000001e95a043d2b4400000000b45590000000000000000000000b475100000000000000000000000000000000000000000000000000000001eb1a043d634400000000b55190000000000000000000000b57110000000000000000000000000000000000000000000000000b58d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) u hu hc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot1 (u : ℕ) (hu : u < 128) (hc : (cols u).card = 4) :
    moveExtra [3,5] u :=
  slot_sound [3,5] 4 0x17ac6880000000000000000000014f5850000000053d622097ac440000000000000000000000000001535650000000054d5a2099ab4400000000000000447aa2078f52800000001e3d51000000000000000000000000000000000000000001574650000000055d1a209ba34400000000000000457a2207af42800000001ebd1100000000000000000000000000004599a207b332800000001eccd10000000000000000000001ac7910000000000000000000000000000000000000000000000000000000000000000000015ac650000000056b1a209d63440000000000000046762207cec2800000001f3b1100000000000000000000000000004695a207d2b2800000001f4ad10000000000000000000001b4751000000000000000000000000000000000000000000000000000000046b1a207d632800000001f58d10000000000000000000001b57110000000000000000000000000000000000000000000000001b58d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) u hu hc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot2 (u : ℕ) (hu : u < 128) (hc : (cols u).card = 4) :
    moveExtra [3,12] u :=
  slot_sound [3,12] 4 0x23ac2130000000000000000000023ac21a00000008eb1a051d63440000000000000000000000000001f3521a000000084d530509aa640000000000000084d5a0509ab4400000003e6ad1000000000000000000000000000000000000000001f7421a000000085d13050ba2640000000000000085d1a050ba34400000003ee8d100000000000000000000000000007598168eb310d00000003acc990000000000000000000003accd1000000000000000000000000000000000000000000000000000000000000000000001fac21a000000086b13050d62640000000000000086b1a050d634400000003f58d100000000000000000000000000007694168ed290d00000003b4a990000000000000000000003b4ad1000000000000000000000000000000000000000000000000000000076b0168ed610d00000003b58990000000000000000000003b58d10000000000000000000000000000000000000000000000003758d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) u hu hc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot3 (u : ℕ) (hu : u < 128) (hc : (cols u).card = 4) :
    moveExtra [3,12,48] u :=
  slot_sound [3,12,48] 4 0x2b884ec000000000000000000002b886ac0000000ae681b15cd1160000000000000000000000000002b8895a0000000b6953056d2a6400000000000000b695a056d2b440000000573529000000000000000000000000000000000000000002b88b1a0000000b6b13056d626400000000000000b6b1a056d634400000005735610000000000000000000000000000aeb01695d610d00000005758990000000000000000000005758d1000000000000000000000000000000000000000000000000000000000000000000002788b1a0000000a64c1b14c991600000000000000a6681b14cd11600000004f35610000000000000000000000000000a6941694d290d0000000534a99000000000000000000000534ad10000000000000000000000000000000000000000000000000000000a6b01694d610d00000005358990000000000000000000005358d10000000000000000000000000000000000000000000000004f58d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) u hu hc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot4 (u : ℕ) (hu : u < 128) (hc : (cols u).card = 5) :
    moveExtra [3,12,48] u :=
  slot_sound [3,12,48] 5 0x3188b1a0000000ce4c1b19c991600000000000000ce681b19cd11600000006335610000000000000000000000000000ce941699d290d0000000674a99000000000000000000000674ad10000000000000000000000000000000000000000000000000000000ceb01699d610d00000006758990000000000000000000006758d10000000000000000000000000000000000000000000000006358d10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000be06c697c458d00000005f27610000000000000000000005f35610000000000000000000000000000000000000000000000005f4ad10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f58d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) u hu hc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot5 (u : ℕ) (hu : u < 128) (hc : (cols u).card = 4) :
    moveExtra [3,12,48,15] u :=
  slot_sound [3,12,48,15] 4 0x43ac2130000000000000000000043ac21a00000010eb1a061d63440000000000000000000000000003fa521a000000106953060d2a64000000000000010695a060d2b4400000007f4ad1000000000000000000000000000000000000000003fac21a000000106b13060d62640000000000000106b1a060d634400000007f58d10000000000000000000000000000f6b0169ed610d00000007b58990000000000000000000007b58d10000000000000000000000000000000000000000000000000000000000000000000039ac21a0000000eeb1305dd626400000000000000eeb1a05dd634400000007358d10000000000000000000000000000de94169bd290d00000006f4a990000000000000000000006f4ad10000000000000000000000000000000000000000000000000000000deb0169bd610d00000006f58990000000000000000000006f58d10000000000000000000000000000000000000000000000006b58d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) u hu hc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot6 (u : ℕ) (hu : u < 128) (hc : (cols u).card = 4) :
    moveExtra [3,12,48,23] u :=
  slot_sound [3,12,48,23] 4 0x5d9ab0800000000000000000000599ab0800000014e6ac069cd5840000000000000000000000000005dac68800000016eb1a06dd6344000000000000015e6ac06bcd5840000000a335610000000000000000000000000000000000000000059ac68800000015eb1a06bd63440000000000000156b1a06ad634400000009f356100000000000000000000000000014eb1a069d63440000000a358d10000000000000000000009f58d1000000000000000000000000000000000000000000000000000000000000000000003b88b1a0000001366ac066cd58400000000000001266ac064cd58400000006f3561000000000000000000000000000136b1a066d634400000009758d10000000000000000000008f3561000000000000000000000000000000000000000000000000000000126b1a064d634400000008f58d10000000000000000000008b58d10000000000000000000000000000000000000000000000006f58d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) u hu hc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot7 (u : ℕ) (hu : u < 128) (hc : (cols u).card = 4) :
    moveExtra [3,12,48,71] u :=
  slot_sound [3,12,48,71] 4 0x6fac688000000000000000000006dac6880000001ae681b35cd1160000000000000000000000000006ba56880000001a695a074d2b44000000000000019e95a073d2b440000000cb4ad1000000000000000000000000000000000000000006bac6880000001a6b1a074d6344000000000000019eb1a073d63440000000cb58d100000000000000000000000000018eb1a071d63440000000c358d1000000000000000000000bf58d1000000000000000000000000000000000000000000000000000000000000000000004388b1a0000001764c1b2ec99160000000000000166681b2ccd11600000007f356100000000000000000000000000014e9416a9d290d0000000a34a990000000000000000000009f4ad100000000000000000000000000000000000000000000000000000014eb016a9d610d0000000a358990000000000000000000009f58d10000000000000000000000000000000000000000000000007b58d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) u hu hc

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma slot8 (u : ℕ) (hu : u < 128) (hc : (cols u).card = 4) :
    moveExtra [3,12,48,85] u :=
  slot_sound [3,12,48,85] 4 0x69884ec0000000000000000000067886ac0000001a6681b33cd116000000000000000000000000000698895a0000001deb1a23ac458d00000000000001d66ac239cd1160000000d33529000000000000000000000000000000000000000006788b1a0000001d6b1a239d610d00000000000001ceb1a238d63440000000cf35610000000000000000000000000001a6b016b3d610d0000000d35899000000000000000000000cf58d1000000000000000000000000000000000000000000000000000000000000000000004188b1a00000016e4c1b2bc4276000000000000015e681b2acd116000000083356100000000000000000000000000016e9416abc44ad0000000b74a99000000000000000000000af352900000000000000000000000000000000000000000000000000000015eb016aad610d0000000af5899000000000000000000000ab58d10000000000000000000000000000000000000000000000008358d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    (by decide +kernel) u hu hc

/- These are exactly the prefixes which can afford another row of size
four or five. After adding a row the same test applies to the new prefix. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
private lemma room : ∀ B ∈ starts, 32 ≤ baseCost B ∨
    (baseCost B = 30 ∧ B = [3,12,48]) ∨
    (baseCost B = 31 ∧ (B = [3,3] ∨ B = [3,5] ∨ B = [3,12] ∨
      B = [3,12,48,15] ∨ B = [3,12,48,23] ∨ B = [3,12,48,71] ∨ B = [3,12,48,85])) := by
  decide +kernel

private lemma move_extra {B : List ℕ} (hb : B ∈ starts) {u : ℕ}
    (hu : u < 128) (hc : 3 < (cols u).card) (ht : baseCost B + (cols u).card ≤ 35) :
    moveExtra B u := by
  rcases room B hb with h|⟨h,rfl⟩|⟨h,hs⟩
  · omega
  · rcases show (cols u).card = 4 ∨ (cols u).card = 5 by omega with h4|h5
    · exact slot3 u hu h4
    · exact slot4 u hu h5
  · have h4 : (cols u).card = 4 := by omega
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact slot0 u hu h4
    · exact slot1 u hu h4
    · exact slot2 u hu h4
    · exact slot5 u hu h4
    · exact slot6 u hu h4
    · exact slot7 u hu h4
    · exact slot8 u hu h4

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
    ∀ (p : Equiv.Perm (Fin 7)) (xs : List ℕ),
      ((List.finRange 11).map (code S p)).Perm xs →
      ∃ X : SimpleGraph (Fin 11), Realized xs X := by
  intro S hL htri hcommon h46 havoid h14 h15 p xs hperm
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
  refine ⟨X, ?_, ?_, ?_, ?_, h14.trans_eq edges.symm, edges.trans_le h15, ?_, ?_⟩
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

def possible (xs : List ℕ) : ℕ :=
  (univ.filter fun ij : Fin 11 × Fin 11 =>
    ij.1 < ij.2 ∧ Disjoint (row xs ij.1) (row xs ij.2)).card

def forced (xs : List ℕ) : ℕ :=
  (univ.filter fun ij : Fin 11 × Fin 11 =>
    ij.1 < ij.2 ∧ Disjoint (row xs ij.1) (row xs ij.2) ∧
      ¬ ∃ k, Disjoint (row xs ij.1) (row xs k) ∧ Disjoint (row xs ij.2) (row xs k)).card

/-- Disjoint supports are necessary for an edge. They force an edge when
there is no third support disjoint from both. -/
lemma edge_bounds (xs : List ℕ) (X : SimpleGraph (Fin 11)) (hx : Realized xs X) :
    14 ≤ possible xs ∧ forced xs ≤ 15 ∧ forced xs + (∑ i, (row xs i).card) ≤ 46 := by
  have up : Nat.card X.edgeSet ≤ possible xs := by
    rw [edgeCard, possible]
    apply card_le_card
    intro ij h
    obtain ⟨hu,lt,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hu,lt,hx.disj _ _ e⟩
  have lo : forced xs ≤ Nat.card X.edgeSet := by
    rw [edgeCard, forced]
    apply card_le_card
    intro ij h
    obtain ⟨hu,lt,d,no⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hu,lt,?_⟩
    rcases hx.common _ _ lt.ne d with hit|⟨k,a,b⟩
    · exact hit
    · exact (no ⟨k,hx.disj _ _ a,hx.disj _ _ b⟩).elim
  exact ⟨hx.low.trans up, lo.trans hx.high, (Nat.add_le_add_right lo _).trans hx.total⟩

end Seven
end

section
namespace Seven.Search

open Finset SimpleGraph

-- Restrict to the seven relevant bits. This works even for an arbitrary
-- code, so the verifier does not require any additional bounds on its input.
private def clearPair (x y : ℕ) : Bool := ((x &&& y) &&& (2^7-1)) == 0

private lemma clearPair_ok (x y : ℕ) :
    clearPair x y = true ↔ Disjoint (cols x) (cols y) := by
  have bit (k : ℕ) : ((x &&& y) &&& (2^7-1)).testBit k = true ↔
      (x.testBit k = true ∧ y.testBit k = true) ∧ k < 7 := by
    simp only [Nat.testBit_land, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  rw [clearPair, beq_iff_eq, Finset.disjoint_left]
  constructor
  · intro h a ha hb
    have e := (bit a.val).mpr ⟨⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩, a.isLt⟩
    rw [h, Nat.zero_testBit] at e
    contradiction
  · intro d
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit]
    cases e : ((x &&& y) &&& (2^7-1)).testBit k with
    | false => rfl
    | true =>
      obtain ⟨⟨hx,hy⟩,hk⟩ := (bit k).mp e
      exact (d (a := ⟨k,hk⟩) (mem_filter.mpr ⟨mem_univ _,hx⟩)
        (mem_filter.mpr ⟨mem_univ _,hy⟩)).elim

private def canPair (xs : List ℕ) (i j : Fin 11) : Bool :=
  clearPair (xs.getD i.val 0) (xs.getD j.val 0)

private lemma canPair_ok (xs : List ℕ) (i j : Fin 11) :
    canPair xs i j = true ↔ Disjoint (row xs i) (row xs j) :=
  clearPair_ok _ _

private def mustPair (xs : List ℕ) (i j : Fin 11) : Bool :=
  canPair xs i j && !((List.finRange 11).any fun k => canPair xs i k && canPair xs j k)

private lemma mustPair_ok (xs : List ℕ) (i j : Fin 11) :
    mustPair xs i j = true ↔ Disjoint (row xs i) (row xs j) ∧
      ¬ ∃ k, Disjoint (row xs i) (row xs k) ∧ Disjoint (row xs j) (row xs k) := by
  simp only [mustPair, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    List.any_eq_true, List.mem_finRange, true_and, canPair_ok]

private def pairCount (f : Fin 11 → Fin 11 → Bool) : ℕ :=
  (List.ofFn fun i : Fin 11 => (List.ofFn fun j : Fin 11 =>
    if decide (i < j) && f i j then (1 : ℕ) else 0).sum).sum

private lemma pairCount_ok (f : Fin 11 → Fin 11 → Bool)
    (P : Fin 11 → Fin 11 → Prop) [DecidableRel P] (h : ∀ i j, f i j = true ↔ P i j) :
    pairCount f = (univ.filter fun ij : Fin 11 × Fin 11 =>
      ij.1 < ij.2 ∧ P ij.1 ij.2).card := by
  simp only [pairCount, Fin.sum_ofFn, Bool.and_eq_true, decide_eq_true_eq, h,
    Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]

private def weightSum (xs : List ℕ) : ℕ :=
  (List.ofFn fun i : Fin 11 => (List.ofFn fun a : Fin 7 =>
    if (xs.getD i.val 0).testBit a.val then (1 : ℕ) else 0).sum).sum

private lemma weightSum_ok (xs : List ℕ) :
    weightSum xs = ∑ i, (row xs i).card := by
  simp only [weightSum, Fin.sum_ofFn, row, cols, Finset.card_eq_sum_ones, Finset.sum_filter]

/-- First count possible edges, since too few of these already disqualify
most lists. Only the remaining lists require a common-neighbor search. -/
def fails (xs : List ℕ) : Bool :=
  decide (pairCount (canPair xs) < 14) ||
    (let n := pairCount (mustPair xs)
     decide (15 < n) || decide (46 < n + weightSum xs))

lemma fails_ok {xs : List ℕ} (X : SimpleGraph (Fin 11)) (hx : Realized xs X)
    (h : fails xs = true) : False := by
  have a : pairCount (canPair xs) = possible xs :=
    pairCount_ok _ (fun i j => Disjoint (row xs i) (row xs j)) (canPair_ok xs)
  have b : pairCount (mustPair xs) = forced xs :=
    pairCount_ok _ (fun i j => Disjoint (row xs i) (row xs j) ∧
      ¬ ∃ k, Disjoint (row xs i) (row xs k) ∧ Disjoint (row xs j) (row xs k)) (mustPair_ok xs)
  obtain ⟨lo,hi,total⟩ := edge_bounds xs X hx
  simp only [fails, Bool.or_eq_true, decide_eq_true_eq, a, b, weightSum_ok] at h
  omega

end Seven.Search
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

private abbrev special : List ℕ := [3,12,15,112,19,35,67,28,44,76,112]

-- Fourteen mandatory edges saturate the budget of this configuration.
private def mandatory : Finset (Fin 11 × Fin 11) :=
  {(0,7),(0,8),(0,9),(1,4),(1,5),(1,6),(2,3),(2,10),
   (4,8),(4,9),(5,7),(5,9),(6,7),(6,8)}

set_option maxHeartbeats 1600000 in
private lemma mandatory_test :
    ∀ p ∈ mandatory, p.1 < p.2 ∧ fits special p.1 p.2 ∧
      ∀ k, fits special p.1 k → ¬fits special p.2 k := by
  decide +kernel

set_option maxHeartbeats 800000 in
private lemma special_impossible (X : SimpleGraph (Fin 11)) (hx : Realized special X) :
    False := by
  let E := univ.filter fun ij : Fin 11 × Fin 11 => ij.1 < ij.2 ∧ X.Adj ij.1 ij.2
  have sub : mandatory ⊆ E := by
    intro p hp
    obtain ⟨hl,hd,hk⟩ := mandatory_test p hp
    refine mem_filter.mpr ⟨mem_univ _,hl,?_⟩
    rcases hx.common _ _ hl.ne (fits_iff.mp hd) with he|⟨k,hik,hjk⟩
    · exact he
    · exact (hk k (fits_iff.mpr (hx.disj _ _ hik))
        (fits_iff.mpr (hx.disj _ _ hjk))).elim
  have bound := hx.total
  rw [edgeCard] at bound
  have sumrows : (∑ i, (row special i).card) = 32 := by decide +kernel
  rw [sumrows] at bound
  have eq : mandatory = E := eq_of_subset_of_card_le sub (by
    have nc : mandatory.card = 14 := by decide +kernel
    change E.card + 32 ≤ 46 at bound
    omega)
  have miss (i : Fin 11) (hl : 0 < i) (h : X.Adj 0 i) : (0,i) ∈ mandatory := by
    rw [eq]
    exact mem_filter.mpr ⟨mem_univ _,hl,h⟩
  rcases hx.common 0 1 (by decide) (fits_iff.mp (by decide +kernel)) with h|⟨k,h0,h1⟩
  · exact (show ((0,1) : Fin 11 × Fin 11) ∉ mandatory by decide +kernel)
      (miss 1 (by decide) h)
  · have hk : 0 < k := lt_of_le_of_ne (Fin.zero_le k) h0.ne
    have check : ∀ i : Fin 11, (0,i) ∈ mandatory → ¬fits special 1 i := by decide +kernel
    exact check k (miss k hk h0) (fits_iff.mpr (hx.disj _ _ h1))

private abbrev tailRows (t : ℕ) : List ℕ := [3,12,48,15,53,112,74,50,56,69,t]

-- In each of the five remaining cases, row 1 is the only possible neighbor
-- of 0 containing column 2. A neighbor of 0 containing column 6 must
-- be 5 or 10. Either choice blocks an edge from 1 by triangle-freeness.
private lemma tail_contradiction {t : ℕ} {X : SimpleGraph (Fin 11)}
    (hx : Realized (tailRows t) X)
    (h2 : ∀ j, fits (tailRows t) 0 j → hasCol (tailRows t) j 2 → j = 1)
    (h6 : ∀ j, fits (tailRows t) 0 j → hasCol (tailRows t) j 6 → X.Adj 1 j) :
    False := by
  obtain ⟨j,hj,hc⟩ := hx.cover 0 2 (mt hasCol_iff.mpr (by
    change ¬(3 : ℕ).testBit 2 = true
    decide))
  have he := h2 j (fits_iff.mpr (hx.disj _ _ hj)) (hasCol_iff.mpr hc)
  subst j
  obtain ⟨k,hk,hc'⟩ := hx.cover 0 6 (mt hasCol_iff.mpr (by
    change ¬(3 : ℕ).testBit 6 = true
    decide))
  have he' := h6 k (fits_iff.mpr (hx.disj _ _ hk)) (hasCol_iff.mpr hc')
  have ht : X.IsNClique 3 {0,1,k} := is3Clique_triple_iff.mpr ⟨hj,hk,he'⟩
  exact ht.not_cliqueFree hx.tri

private lemma short_tail {t : ℕ} {X : SimpleGraph (Fin 11)}
    (hx : Realized (tailRows t) X)
    (h2 : ∀ j, fits (tailRows t) 0 j → hasCol (tailRows t) j 2 → j = 1)
    (h6 : ∀ i, i = 0 ∨ i = 1 →
      ∀ j, fits (tailRows t) i j → hasCol (tailRows t) j 6 → j = 5) : False := by
  obtain ⟨j,hj,hc⟩ := hx.cover 1 6 (mt hasCol_iff.mpr (by
    change ¬(12 : ℕ).testBit 6 = true
    decide))
  have he := h6 1 (.inr rfl) j (fits_iff.mpr (hx.disj _ _ hj)) (hasCol_iff.mpr hc)
  subst j
  apply tail_contradiction hx h2
  intro k hk hc'
  rw [h6 0 (.inl rfl) k hk hc']
  exact hj

-- For the last row list use two explicit embeddings into the eleven
-- exterior vertices and columns 0 and 1. Each forces a single edge.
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

private lemma embedding_forces {X : SimpleGraph (Fin 11)}
    (hx : Realized (tailRows 112) X) (k : Fin 11) (f : Fin 10 → V)
    (hi : ∀ i j, f i = f j → i = j)
    (hr : ∀ i, f i = L 0 ∨ f i = L 1 ∨ ∃ j, f i = Z j)
    (hp : ∀ i j, i < j → (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false →
      plausible (tailRows 112) (f i) (f j) = true → f i = Z 1 ∧ f j = Z k) :
    X.Adj 1 k := by
  let e : Fin 10 ↪ V := ⟨f, fun {a b} => hi a b⟩
  obtain ⟨i,j,hij,hm,ha⟩ := hx.avoid 0 1 e hr
  change incidence (tailRows 112) X (f i) (f j) at ha
  obtain ⟨h₁,h₂⟩ := hp i j hij hm (plausible_of_incidence hx ha)
  rw [h₁,h₂] at ha
  exact ha

set_option maxHeartbeats 1600000 in
private lemma long_tail {X : SimpleGraph (Fin 11)} (hx : Realized (tailRows 112) X) :
    False := by
  have h10 : X.Adj 1 10 :=
    embedding_forces hx 10 ![Z 6,Z 1,Z 2,Z 7,L 1,Z 4,L 0,Z 5,Z 8,Z 10]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h5 : X.Adj 1 5 :=
    embedding_forces hx 5 ![Z 6,Z 1,Z 2,Z 7,L 1,Z 4,L 0,Z 10,Z 5,Z 8]
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine tail_contradiction hx (by decide +kernel) ?_
  have test : ∀ j, fits (tailRows 112) 0 j → hasCol (tailRows 112) j 6 →
      j = 5 ∨ j = 10 := by decide +kernel
  intro j hj hc
  rcases test j hj hc with rfl|rfl
  · exact h5
  · exact h10

set_option maxHeartbeats 1600000 in
lemma excluded {xs : List ℕ} (h : xs ∈ exceptions) (X : SimpleGraph (Fin 11))
    (hx : Realized xs X) : False := by
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact special_impossible X hx
  · exact short_tail (t := 50) hx (by decide +kernel) (by decide +kernel)
  · exact short_tail (t := 56) hx (by decide +kernel) (by decide +kernel)
  · exact short_tail (t := 69) hx (by decide +kernel) (by decide +kernel)
  · exact short_tail (t := 74) hx (by decide +kernel) (by decide +kernel)
  · exact long_tail hx

end Seven
end

section
namespace Seven.Search
open SimpleGraph

def Rejected (xs : List ℕ) : Prop :=
  ∀ l : List ℕ, (∀ ys : List ℕ, l.Perm ys → ∃ X : SimpleGraph (Fin 11), Realized ys X) →
    ¬ l.Perm xs

lemma reject_count (xs : List ℕ) (h : fails xs = true) : Rejected xs := by
  intro l hg hp
  obtain ⟨X,hx⟩ := hg xs hp
  exact fails_ok X hx h

lemma reject_case (xs ys : List ℕ) (h : ys ∈ exceptions) (e : xs.Perm ys) : Rejected xs := by
  intro l hg hp
  obtain ⟨X,hx⟩ := hg ys (hp.trans e)
  exact excluded h X hx

def NoLeaves (ls : List (List ℕ)) : Prop := ∀ xs ∈ ls, Rejected xs

lemma insert_leaf {xs : List ℕ} {ls : List (List ℕ)} (a : Rejected xs)
    (b : NoLeaves ls) : NoLeaves (xs :: ls) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h
  · exact a
  · exact b c h

lemma empty_leaves : NoLeaves [] := by
  intro _ h
  simp at h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop0 : Rejected [28,44,84,112,104,67,35,19,11,7,3] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop1 : Rejected [28,76,52,112,104,67,35,19,11,7,3] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop2 : Rejected [44,52,84,88,104,67,35,19,11,7,3] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop3 : Rejected [28,100,52,88,104,67,35,19,11,7,3] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop4 : Rejected [28,100,84,56,104,67,35,19,11,7,3] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop5 : Rejected [76,52,84,56,104,67,35,19,11,7,3] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop6 : Rejected [52,44,76,112,88,67,35,19,11,7,3] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop7 : Rejected [28,100,44,112,88,67,35,19,11,7,3] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop8 : Rejected [44,84,100,56,88,67,35,19,11,7,3] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop9 : Rejected [76,52,100,56,88,67,35,19,11,7,3] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop10 : Rejected [28,100,76,112,56,67,35,19,11,7,3] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop11 : Rejected [84,44,76,112,56,67,35,19,11,7,3] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop12 : Rejected [112,28,44,76,67,35,19,112,3,3,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop13 : Rejected [76,28,44,76,67,35,19,112,3,3,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop14 : Rejected [67,28,44,76,67,35,19,112,3,3,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop15 : Rejected [44,28,44,76,67,35,19,112,3,3,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop16 : Rejected [35,28,44,76,67,35,19,112,3,3,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop17 : Rejected [28,28,44,76,67,35,19,112,3,3,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop18 : Rejected [19,28,44,76,67,35,19,112,3,3,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop19 : Rejected [42,84,56,88,70,38,25,97,3,5,30] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop20 : Rejected [50,76,56,88,70,38,25,97,3,5,30] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop21 : Rejected [74,52,56,88,70,38,25,97,3,5,30] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop22 : Rejected [82,44,56,88,70,38,25,97,3,5,30] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop23 : Rejected [82,44,76,50,28,26,97,70,3,5,57] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop24 : Rejected [74,52,84,42,28,26,97,70,3,5,57] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop25 : Rejected [98,28,76,50,44,42,81,70,3,5,57] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop26 : Rejected [74,52,100,26,44,42,81,70,3,5,57] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop27 : Rejected [98,28,84,42,52,50,73,70,3,5,57] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop28 : Rejected [82,44,100,26,52,50,73,70,3,5,57] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop29 : Rejected [37,52,26,74,69,42,81,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop30 : Rejected [37,21,26,74,69,42,81,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop31 : Rejected [74,37,26,100,21,42,81,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop32 : Rejected [56,22,41,70,73,38,81,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop33 : Rejected [25,22,41,70,73,38,81,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop34 : Rejected [70,41,22,104,25,38,81,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop35 : Rejected [37,26,84,42,69,74,49,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop36 : Rejected [100,26,21,42,69,74,49,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop37 : Rejected [37,26,21,42,69,74,49,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop38 : Rejected [41,22,88,38,73,70,49,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop39 : Rejected [104,22,25,38,73,70,49,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop40 : Rejected [41,22,25,38,73,70,49,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop41 : Rejected [22,52,70,73,41,98,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop42 : Rejected [22,38,70,73,41,98,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop43 : Rejected [22,84,38,73,41,98,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop44 : Rejected [22,73,50,41,100,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop45 : Rejected [22,73,38,41,100,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop46 : Rejected [97,22,41,88,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop47 : Rejected [73,22,41,88,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop48 : Rejected [97,22,56,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop49 : Rejected [41,22,56,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop50 : Rejected [50,84,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop51 : Rejected [22,84,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop52 : Rejected [52,82,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop53 : Rejected [22,82,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop54 : Rejected [112,22,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop55 : Rejected [104,22,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop56 : Rejected [97,22,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop57 : Rejected [73,22,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop58 : Rejected [70,22,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop59 : Rejected [52,22,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop60 : Rejected [50,22,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop61 : Rejected [41,22,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop62 : Rejected [38,22,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop63 : Rejected [25,22,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop64 : Rejected [22,22,41,73,38,70,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop65 : Rejected [22,41,82,73,100,38,25,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop66 : Rejected [26,56,74,69,37,98,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop67 : Rejected [26,42,74,69,37,98,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop68 : Rejected [26,88,42,69,37,98,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop69 : Rejected [26,69,50,37,104,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop70 : Rejected [26,69,42,37,104,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop71 : Rejected [97,26,37,84,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop72 : Rejected [69,26,37,84,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop73 : Rejected [97,26,52,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop74 : Rejected [37,26,52,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop75 : Rejected [50,88,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop76 : Rejected [26,88,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop77 : Rejected [56,82,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop78 : Rejected [26,82,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop79 : Rejected [112,26,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop80 : Rejected [100,26,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop81 : Rejected [97,26,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop82 : Rejected [74,26,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop83 : Rejected [69,26,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop84 : Rejected [56,26,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop85 : Rejected [50,26,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop86 : Rejected [42,26,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop87 : Rejected [37,26,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop88 : Rejected [26,26,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop89 : Rejected [21,26,37,69,42,74,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop90 : Rejected [26,37,82,69,104,42,21,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop91 : Rejected [112,28,76,44,67,35,19,112,3,12,15] :=
  reject_case _ [3,12,15,112,19,35,67,28,44,76,112] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop92 : Rejected [76,28,76,44,67,35,19,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop93 : Rejected [67,28,76,44,67,35,19,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop94 : Rejected [44,28,76,44,67,35,19,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop95 : Rejected [35,28,76,44,67,35,19,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop96 : Rejected [28,28,76,44,67,35,19,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop97 : Rejected [19,28,76,44,67,35,19,112,3,12,15] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop98 : Rejected [56,69,50,100,25,81,38,74,3,12,53] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop99 : Rejected [56,50,69,98,88,25,38,74,3,12,53] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop100 : Rejected [84,56,69,50,41,97,22,74,3,12,53] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop101 : Rejected [56,50,69,82,104,41,22,74,3,12,53] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop102 : Rejected [73,22,100,97,25,70,42,3,12,48,85] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop103 : Rejected [88,100,82,37,25,70,42,3,12,48,85] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop104 : Rejected [88,37,82,73,97,22,42,3,12,48,85] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop105 : Rejected [112,56,69,50,74,112,3,12,48,15,53] :=
  reject_case _ [3,12,48,15,53,112,74,50,56,69,112] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop106 : Rejected [74,56,69,50,74,112,3,12,48,15,53] :=
  reject_case _ [3,12,48,15,53,112,74,50,56,69,74] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop107 : Rejected [69,56,69,50,74,112,3,12,48,15,53] :=
  reject_case _ [3,12,48,15,53,112,74,50,56,69,69] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop108 : Rejected [56,56,69,50,74,112,3,12,48,15,53] :=
  reject_case _ [3,12,48,15,53,112,74,50,56,69,56] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop109 : Rejected [50,56,69,50,74,112,3,12,48,15,53] :=
  reject_case _ [3,12,48,15,53,112,74,50,56,69,50] (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop110 : Rejected [82,37,69,26,84,104,3,12,48,23,43] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop111 : Rejected [74,97,37,26,84,104,3,12,48,23,43] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop112 : Rejected [81,38,70,25,84,104,3,12,48,23,43] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop113 : Rejected [73,98,38,25,84,104,3,12,48,23,43] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop114 : Rejected [98,100,25,70,37,42,3,12,48,85,90] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop115 : Rejected [82,100,25,70,37,42,3,12,48,85,90] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop116 : Rejected [81,100,25,70,37,42,3,12,48,85,90] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop117 : Rejected [88,98,25,70,37,42,3,12,48,85,90] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop118 : Rejected [84,98,25,70,37,42,3,12,48,85,90] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop119 : Rejected [73,104,97,22,37,42,3,12,48,85,90] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop120 : Rejected [88,73,97,22,37,42,3,12,48,85,90] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop121 : Rejected [84,73,97,22,37,42,3,12,48,85,90] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop122 : Rejected [82,104,73,22,37,42,3,12,48,85,90] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
private lemma stop123 : Rejected [81,104,73,22,37,42,3,12,48,85,90] :=
  reject_count _ (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 24000 in
lemma leaves_done : NoLeaves leaves :=
  (insert_leaf stop0
    (insert_leaf stop1
    (insert_leaf stop2
    (insert_leaf stop3
    (insert_leaf stop4
    (insert_leaf stop5
    (insert_leaf stop6
    (insert_leaf stop7
    (insert_leaf stop8
    (insert_leaf stop9
    (insert_leaf stop10
    (insert_leaf stop11
    (insert_leaf stop12
    (insert_leaf stop13
    (insert_leaf stop14
    (insert_leaf stop15
    (insert_leaf stop16
    (insert_leaf stop17
    (insert_leaf stop18
    (insert_leaf stop19
    (insert_leaf stop20
    (insert_leaf stop21
    (insert_leaf stop22
    (insert_leaf stop23
    (insert_leaf stop24
    (insert_leaf stop25
    (insert_leaf stop26
    (insert_leaf stop27
    (insert_leaf stop28
    (insert_leaf stop29
    (insert_leaf stop30
    (insert_leaf stop31
    (insert_leaf stop32
    (insert_leaf stop33
    (insert_leaf stop34
    (insert_leaf stop35
    (insert_leaf stop36
    (insert_leaf stop37
    (insert_leaf stop38
    (insert_leaf stop39
    (insert_leaf stop40
    (insert_leaf stop41
    (insert_leaf stop42
    (insert_leaf stop43
    (insert_leaf stop44
    (insert_leaf stop45
    (insert_leaf stop46
    (insert_leaf stop47
    (insert_leaf stop48
    (insert_leaf stop49
    (insert_leaf stop50
    (insert_leaf stop51
    (insert_leaf stop52
    (insert_leaf stop53
    (insert_leaf stop54
    (insert_leaf stop55
    (insert_leaf stop56
    (insert_leaf stop57
    (insert_leaf stop58
    (insert_leaf stop59
    (insert_leaf stop60
    (insert_leaf stop61
    (insert_leaf stop62
    (insert_leaf stop63
    (insert_leaf stop64
    (insert_leaf stop65
    (insert_leaf stop66
    (insert_leaf stop67
    (insert_leaf stop68
    (insert_leaf stop69
    (insert_leaf stop70
    (insert_leaf stop71
    (insert_leaf stop72
    (insert_leaf stop73
    (insert_leaf stop74
    (insert_leaf stop75
    (insert_leaf stop76
    (insert_leaf stop77
    (insert_leaf stop78
    (insert_leaf stop79
    (insert_leaf stop80
    (insert_leaf stop81
    (insert_leaf stop82
    (insert_leaf stop83
    (insert_leaf stop84
    (insert_leaf stop85
    (insert_leaf stop86
    (insert_leaf stop87
    (insert_leaf stop88
    (insert_leaf stop89
    (insert_leaf stop90
    (insert_leaf stop91
    (insert_leaf stop92
    (insert_leaf stop93
    (insert_leaf stop94
    (insert_leaf stop95
    (insert_leaf stop96
    (insert_leaf stop97
    (insert_leaf stop98
    (insert_leaf stop99
    (insert_leaf stop100
    (insert_leaf stop101
    (insert_leaf stop102
    (insert_leaf stop103
    (insert_leaf stop104
    (insert_leaf stop105
    (insert_leaf stop106
    (insert_leaf stop107
    (insert_leaf stop108
    (insert_leaf stop109
    (insert_leaf stop110
    (insert_leaf stop111
    (insert_leaf stop112
    (insert_leaf stop113
    (insert_leaf stop114
    (insert_leaf stop115
    (insert_leaf stop116
    (insert_leaf stop117
    (insert_leaf stop118
    (insert_leaf stop119
    (insert_leaf stop120
    (insert_leaf stop121
    (insert_leaf stop122
    (insert_leaf stop123
    empty_leaves))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end Seven.Search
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
  refine ⟨h,fun xs hxs => leaves_done xs hxs l hreal,hp,?_,bits_spec B,?_⟩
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

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1
  intro V L Z G inst S hL htri hcommon h46 hsmall havoid X m A B T
    h14 h15 nonempty _cap hA hB hB' _cut
  have hmin (j : Fin 11) : 2 ≤ (S j).card := by
    have pos := Finset.card_pos.mpr (nonempty j)
    by_contra hn
    have hj : j ∈ A := mem_filter.mpr ⟨mem_univ j, by omega⟩
    rw [Finset.card_eq_zero.mp hA] at hj
    exact notMem_empty _ hj
  have hmass : (∑ j, (S j).card) + m ≤ 46 := Seven.mass G h46
  have h32 : (∑ j, (S j).card) ≤ 32 := by omega
  obtain ⟨p,b,r,hb,hp,hr⟩ := Seven.normalize S hsmall hmin hB hB'
  obtain ⟨q,d,t,hd,hq,ht⟩ := Seven.expand S p b r hb hp hr h32
  change ∃ x y z, Seven.Profile (S x) (S y) (S z)
  by_contra hmiss
  exact Seven.impossible (Seven.covering G hL htri hcommon hmiss q) (by simp)
    (Seven.realize G hL htri hcommon h46 havoid h14 h15 q) hd hq ht
end
