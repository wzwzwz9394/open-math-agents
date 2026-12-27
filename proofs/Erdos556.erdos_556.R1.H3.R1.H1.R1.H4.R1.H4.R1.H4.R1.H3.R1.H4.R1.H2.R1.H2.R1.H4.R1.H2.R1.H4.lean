import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1

namespace H10ValidE12_H4

open SimpleGraph Finset

/-! ### Exact `e(C1, C2) ≤ 60` for `m = 11, d1 = d2 = 1` (`L = 12`) -/

def isBaseEdge48 (u v : ℕ) : Bool :=
  if u < 24 && v < 24 then ((u + 1) % 24 == v) || ((v + 1) % 24 == u)
  else if 24 ≤ u && 24 ≤ v && u < 48 && v < 48 then
    let a := u - 24; let b := v - 24
    ((a + 1) % 24 == b) || ((b + 1) % 24 == a)
  else false

def isCrossEdge48 (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  es.any fun e => (u == 2 * e.1 && v == 24 + 2 * e.2 + 1) || (v == 2 * e.1 && u == 24 + 2 * e.2 + 1)

def checkNoDup48 : List ℕ → Bool
  | [] => true
  | v :: tl => (v < 48) && !(tl.contains v) && checkNoDup48 tl

def checkEdge22 (es : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  isBaseEdge48 u v || isCrossEdge48 es u v

def checkChain (es : List (ℕ × ℕ)) (first : ℕ) : List ℕ → Bool
  | [] => false
  | [last] => checkEdge22 es last first
  | u :: v :: tl => checkEdge22 es u v && checkChain es first (v :: tl)

def checkCyc22 (vs : List ℕ) (es : List (ℕ × ℕ)) : Bool :=
  (vs.length == 22) && checkNoDup48 vs &&
  match vs with
  | [] => false
  | first :: _ => checkChain es first vs

def m11ForbC22 : List ((ℕ × ℕ) × List ℕ) := [
  ((0,2), [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,30,29]),
  ((0,10), [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]),
  ((1,3), [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,2,1]),
  ((1,9), [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,2,1]),
  ((2,0), [0,25,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]),
  ((2,4), [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,4,3,2,1]),
  ((2,8), [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,4,3,2,1]),
  ((3,1), [0,25,26,27,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]),
  ((3,5), [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,6,5,4,3,2,1]),
  ((3,7), [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,6,5,4,3,2,1]),
  ((3,11), [0,25,24,47,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]),
  ((4,2), [0,25,26,27,28,29,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]),
  ((4,6), [0,25,26,27,28,29,30,31,32,33,34,35,36,37,8,7,6,5,4,3,2,1]),
  ((4,10), [0,25,24,47,46,45,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]),
  ((5,3), [0,25,26,27,28,29,30,31,10,11,12,13,14,15,16,17,18,19,20,21,22,23]),
  ((5,5), [0,25,26,27,28,29,30,31,32,33,34,35,10,9,8,7,6,5,4,3,2,1]),
  ((5,7), [0,25,24,47,46,45,44,43,42,41,40,39,10,9,8,7,6,5,4,3,2,1]),
  ((5,9), [0,25,24,47,46,45,44,43,10,11,12,13,14,15,16,17,18,19,20,21,22,23]),
  ((6,4), [0,25,26,27,28,29,30,31,32,33,12,13,14,15,16,17,18,19,20,21,22,23]),
  ((6,8), [0,25,24,47,46,45,44,43,42,41,12,13,14,15,16,17,18,19,20,21,22,23]),
  ((7,3), [0,25,26,27,28,29,30,31,14,13,12,11,10,9,8,7,6,5,4,3,2,1]),
  ((7,5), [0,25,26,27,28,29,30,31,32,33,34,35,14,15,16,17,18,19,20,21,22,23]),
  ((7,7), [0,25,24,47,46,45,44,43,42,41,40,39,14,15,16,17,18,19,20,21,22,23]),
  ((7,9), [0,25,24,47,46,45,44,43,14,13,12,11,10,9,8,7,6,5,4,3,2,1]),
  ((8,2), [0,25,26,27,28,29,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]),
  ((8,6), [0,25,26,27,28,29,30,31,32,33,34,35,36,37,16,17,18,19,20,21,22,23]),
  ((8,10), [0,25,24,47,46,45,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]),
  ((9,1), [0,25,26,27,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]),
  ((9,5), [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,18,19,20,21,22,23]),
  ((9,7), [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,18,19,20,21,22,23]),
  ((9,11), [0,25,24,47,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]),
  ((10,0), [0,25,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]),
  ((10,4), [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,20,21,22,23]),
  ((10,8), [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,20,21,22,23]),
  ((11,3), [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,22,23]),
  ((11,9), [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,22,23])
]

def m11IsForbBit (dx dy : ℕ) : Bool :=
  match dx with
  | 0 => dy == 2 || dy == 10
  | 1 => dy == 3 || dy == 9
  | 2 => dy == 0 || dy == 4 || dy == 8
  | 3 => dy == 1 || dy == 5 || dy == 7 || dy == 11
  | 4 => dy == 2 || dy == 6 || dy == 10
  | 5 => dy == 3 || dy == 5 || dy == 7 || dy == 9
  | 6 => dy == 4 || dy == 8
  | 7 => dy == 3 || dy == 5 || dy == 7 || dy == 9
  | 8 => dy == 2 || dy == 6 || dy == 10
  | 9 => dy == 1 || dy == 5 || dy == 7 || dy == 11
  | 10 => dy == 0 || dy == 4 || dy == 8
  | 11 => dy == 3 || dy == 9
  | _ => false

def m11IsS18Bit (dx dy : ℕ) : Bool :=
  match dx with
  | 0 => dy == 0 || dy == 4 || dy == 8
  | 1 => false
  | 2 => dy == 2 || dy == 6 || dy == 10
  | 3 => false
  | 4 => dy == 0 || dy == 4 || dy == 8
  | 5 => false
  | 6 => dy == 2 || dy == 6 || dy == 10
  | 7 => false
  | 8 => dy == 0 || dy == 4 || dy == 8
  | 9 => false
  | 10 => dy == 2 || dy == 6 || dy == 10
  | 11 => false
  | _ => false

def m11Cy1E : List (ℕ × ℕ) := [(0,0),(0,8),(2,6),(2,10),(6,10),(8,8)]
def m11Cy2E : List (ℕ × ℕ) := [(0,4),(2,2),(4,0),(4,8),(10,2),(10,10)]
def m11Cy3E : List (ℕ × ℕ) := [(4,4),(6,2),(6,6),(8,0),(8,4),(10,6)]
def m11Cy1V : List ℕ := [0,25,26,27,28,29,30,31,32,33,34,35,36,37,4,45,12,13,14,15,16,41]
def m11Cy2V : List ℕ := [0,33,34,35,36,37,38,39,40,41,8,25,24,47,46,45,20,29,4,3,2,1]
def m11Cy3V : List ℕ := [8,33,16,25,26,27,28,29,12,37,20,21,22,23,0,1,2,3,4,5,6,7]
def m11S18 : List (ℕ × ℕ) := [(0,0),(0,4),(0,8),(2,2),(2,6),(2,10),(4,0),(4,4),(4,8),(6,2),(6,6),(6,10),(8,0),(8,4),(8,8),(10,2),(10,6),(10,10)]
def m11OutCovers : List ((ℕ × ℕ) × List (List (ℕ × ℕ))) := [
  ((0,6), [[(1,1),(1,11),(6,6)],[(1,5),(1,7),(6,0)],[(3,3),(11,1)],[(3,9),(11,7)],[(9,3),(11,11)],[(9,9),(11,5)]]),
  ((1,1), [[(0,6),(0,8),(5,1),(7,1)],[(1,5),(1,7),(6,0),(6,2)],[(2,2),(7,11)],[(2,6),(3,3)],[(4,4),(9,9)],[(8,0),(11,7)],[(10,10)],[(11,11)]]),
  ((1,5), [[(0,4),(0,6),(5,1)],[(1,1),(1,11),(6,6)],[(2,6),(3,3)],[(2,10),(11,11)],[(4,8)],[(7,11)],[(8,4)],[(9,9)],[(10,2)],[(11,7)]]),
  ((1,7), [[(0,6),(0,8),(5,11)],[(1,1),(1,11),(6,6)],[(2,2),(11,1)],[(2,6),(3,9)],[(4,4)],[(7,1)],[(8,8)],[(9,3)],[(10,10)],[(11,5)]]),
  ((1,11), [[(0,4),(0,6),(5,11),(7,11)],[(1,5),(1,7),(6,0),(6,10)],[(2,6),(3,9)],[(2,10),(7,1)],[(4,8),(9,3)],[(8,0),(11,1)],[(10,2),(11,5)]]),
  ((3,3), [[(0,6),(2,2),(5,1)],[(1,1),(2,10),(9,3)],[(1,5),(3,9)],[(4,4),(6,0),(11,7)],[(4,8),(11,11)],[(6,6)],[(7,11)],[(8,4)],[(9,9)],[(10,2)]]),
  ((3,9), [[(0,6),(2,2)],[(1,7),(2,10),(6,0)],[(1,11),(3,3),(8,8)],[(4,4),(9,9),(11,1)],[(4,8),(5,11)],[(6,6)],[(7,1)],[(9,3)],[(10,10)],[(11,5)]]),
  ((5,1), [[(1,1),(2,10)],[(1,5),(4,0),(6,0)],[(3,3),(6,2)],[(4,8),(11,1),(11,11)],[(6,6)],[(7,11)],[(8,4)],[(9,9)],[(10,2)],[(11,7)]]),
  ((5,11), [[(1,7),(4,0),(6,0)],[(1,11),(2,2)],[(3,9),(6,10)],[(4,4),(11,1),(11,11)],[(6,6)],[(7,1)],[(8,8)],[(9,3)],[(10,10)],[(11,5)]]),
  ((6,0), [[(0,6),(5,1),(5,11)],[(1,1),(1,11),(6,6)],[(3,3),(7,1)],[(3,9),(7,11)],[(9,3),(11,11)],[(9,9),(11,1)]]),
  ((7,1), [[(1,1),(1,11),(6,6)],[(1,7),(6,0),(6,2)],[(2,2),(11,1)],[(3,9),(8,0)],[(4,4)],[(5,11)],[(8,8)],[(9,3)],[(10,10)],[(11,5)]]),
  ((7,11), [[(1,1),(1,11),(6,6)],[(1,5),(6,0),(6,10)],[(2,10),(11,11)],[(3,3),(8,0)],[(4,8)],[(5,1)],[(8,4)],[(9,9)],[(10,2)],[(11,7)]]),
  ((9,3), [[(0,6),(2,2)],[(1,7),(3,3)],[(1,11),(4,4),(9,9)],[(3,9),(8,4)],[(5,11),(10,2)],[(6,0),(8,8)],[(6,6),(11,1)],[(7,1)],[(10,10)],[(11,5)]]),
  ((9,9), [[(0,6),(2,10)],[(1,1),(3,9),(8,4)],[(1,5),(6,0),(8,8)],[(3,3),(10,10)],[(4,8),(9,3),(11,11)],[(5,1)],[(6,6)],[(7,11)],[(10,2)],[(11,7)]]),
  ((11,1), [[(0,6),(0,8),(5,1),(5,11)],[(1,7),(2,10),(6,0)],[(1,11),(4,0),(11,7)],[(3,9),(6,2)],[(7,1),(8,4)],[(9,3),(10,6)],[(10,2),(11,5)]]),
  ((11,5), [[(0,4),(0,6),(5,11)],[(1,7),(10,6)],[(1,11),(2,2)],[(3,9),(11,11)],[(4,4),(11,1)],[(6,6)],[(7,1)],[(8,8)],[(9,3)],[(10,10)]]),
  ((11,7), [[(0,6),(0,8),(5,1)],[(1,1),(2,10)],[(1,5),(10,6)],[(3,3),(11,1)],[(4,8),(11,11)],[(6,6)],[(7,11)],[(8,4)],[(9,9)],[(10,2)]]),
  ((11,11), [[(0,4),(0,6),(5,1),(5,11)],[(1,1),(4,0),(11,5)],[(1,5),(2,2),(6,0)],[(3,3),(6,10)],[(7,11),(8,8)],[(9,9),(10,6)],[(10,10),(11,7)]])
]

def m11IsForb (a b : ℕ × ℕ) : Bool :=
  m11IsForbBit ((b.1 + 12 - a.1) % 12) ((b.2 + 12 - a.2) % 12)

lemma m11_forb_mask_ok :
    ((List.range 12).all fun x => (List.range 12).all fun y =>
      if m11IsForbBit x y then m11ForbC22.any fun e => e.1 == (x, y) else true) = true := by decide +kernel

lemma m11_s18_mask_ok :
    ((List.range 12).all fun x => (List.range 12).all fun y =>
      m11IsS18Bit x y == m11S18.contains (x, y)) = true := by decide +kernel

private lemma m11_fc_0 : checkCyc22 [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,30,29] [(0, 0), (0,2)] = true := by decide +kernel
private lemma m11_fc_1 : checkCyc22 [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45] [(0, 0), (0,10)] = true := by decide +kernel
private lemma m11_fc_2 : checkCyc22 [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,2,1] [(0, 0), (1,3)] = true := by decide +kernel
private lemma m11_fc_3 : checkCyc22 [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,2,1] [(0, 0), (1,9)] = true := by decide +kernel
private lemma m11_fc_4 : checkCyc22 [0,25,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [(0, 0), (2,0)] = true := by decide +kernel
private lemma m11_fc_5 : checkCyc22 [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,4,3,2,1] [(0, 0), (2,4)] = true := by decide +kernel
private lemma m11_fc_6 : checkCyc22 [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,4,3,2,1] [(0, 0), (2,8)] = true := by decide +kernel
private lemma m11_fc_7 : checkCyc22 [0,25,26,27,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [(0, 0), (3,1)] = true := by decide +kernel
private lemma m11_fc_8 : checkCyc22 [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,6,5,4,3,2,1] [(0, 0), (3,5)] = true := by decide +kernel
private lemma m11_fc_9 : checkCyc22 [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,6,5,4,3,2,1] [(0, 0), (3,7)] = true := by decide +kernel
private lemma m11_fc_10 : checkCyc22 [0,25,24,47,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [(0, 0), (3,11)] = true := by decide +kernel
private lemma m11_fc_11 : checkCyc22 [0,25,26,27,28,29,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [(0, 0), (4,2)] = true := by decide +kernel
private lemma m11_fc_12 : checkCyc22 [0,25,26,27,28,29,30,31,32,33,34,35,36,37,8,7,6,5,4,3,2,1] [(0, 0), (4,6)] = true := by decide +kernel
private lemma m11_fc_13 : checkCyc22 [0,25,24,47,46,45,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [(0, 0), (4,10)] = true := by decide +kernel
private lemma m11_fc_14 : checkCyc22 [0,25,26,27,28,29,30,31,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [(0, 0), (5,3)] = true := by decide +kernel
private lemma m11_fc_15 : checkCyc22 [0,25,26,27,28,29,30,31,32,33,34,35,10,9,8,7,6,5,4,3,2,1] [(0, 0), (5,5)] = true := by decide +kernel
private lemma m11_fc_16 : checkCyc22 [0,25,24,47,46,45,44,43,42,41,40,39,10,9,8,7,6,5,4,3,2,1] [(0, 0), (5,7)] = true := by decide +kernel
private lemma m11_fc_17 : checkCyc22 [0,25,24,47,46,45,44,43,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [(0, 0), (5,9)] = true := by decide +kernel
private lemma m11_fc_18 : checkCyc22 [0,25,26,27,28,29,30,31,32,33,12,13,14,15,16,17,18,19,20,21,22,23] [(0, 0), (6,4)] = true := by decide +kernel
private lemma m11_fc_19 : checkCyc22 [0,25,24,47,46,45,44,43,42,41,12,13,14,15,16,17,18,19,20,21,22,23] [(0, 0), (6,8)] = true := by decide +kernel
private lemma m11_fc_20 : checkCyc22 [0,25,26,27,28,29,30,31,14,13,12,11,10,9,8,7,6,5,4,3,2,1] [(0, 0), (7,3)] = true := by decide +kernel
private lemma m11_fc_21 : checkCyc22 [0,25,26,27,28,29,30,31,32,33,34,35,14,15,16,17,18,19,20,21,22,23] [(0, 0), (7,5)] = true := by decide +kernel
private lemma m11_fc_22 : checkCyc22 [0,25,24,47,46,45,44,43,42,41,40,39,14,15,16,17,18,19,20,21,22,23] [(0, 0), (7,7)] = true := by decide +kernel
private lemma m11_fc_23 : checkCyc22 [0,25,24,47,46,45,44,43,14,13,12,11,10,9,8,7,6,5,4,3,2,1] [(0, 0), (7,9)] = true := by decide +kernel
private lemma m11_fc_24 : checkCyc22 [0,25,26,27,28,29,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1] [(0, 0), (8,2)] = true := by decide +kernel
private lemma m11_fc_25 : checkCyc22 [0,25,26,27,28,29,30,31,32,33,34,35,36,37,16,17,18,19,20,21,22,23] [(0, 0), (8,6)] = true := by decide +kernel
private lemma m11_fc_26 : checkCyc22 [0,25,24,47,46,45,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1] [(0, 0), (8,10)] = true := by decide +kernel
private lemma m11_fc_27 : checkCyc22 [0,25,26,27,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1] [(0, 0), (9,1)] = true := by decide +kernel
private lemma m11_fc_28 : checkCyc22 [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,18,19,20,21,22,23] [(0, 0), (9,5)] = true := by decide +kernel
private lemma m11_fc_29 : checkCyc22 [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,18,19,20,21,22,23] [(0, 0), (9,7)] = true := by decide +kernel
private lemma m11_fc_30 : checkCyc22 [0,25,24,47,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1] [(0, 0), (9,11)] = true := by decide +kernel
private lemma m11_fc_31 : checkCyc22 [0,25,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1] [(0, 0), (10,0)] = true := by decide +kernel
private lemma m11_fc_32 : checkCyc22 [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,20,21,22,23] [(0, 0), (10,4)] = true := by decide +kernel
private lemma m11_fc_33 : checkCyc22 [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,20,21,22,23] [(0, 0), (10,8)] = true := by decide +kernel
private lemma m11_fc_34 : checkCyc22 [0,25,24,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,22,23] [(0, 0), (11,3)] = true := by decide +kernel
private lemma m11_fc_35 : checkCyc22 [0,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,22,23] [(0, 0), (11,9)] = true := by decide +kernel
lemma m11_forb_cycs_ok :
    (m11ForbC22.all fun e => checkCyc22 e.2 [(0, 0), e.1]) = true := by
  unfold m11ForbC22
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [m11_fc_0]
  rw [m11_fc_1]
  rw [m11_fc_2]
  rw [m11_fc_3]
  rw [m11_fc_4]
  rw [m11_fc_5]
  rw [m11_fc_6]
  rw [m11_fc_7]
  rw [m11_fc_8]
  rw [m11_fc_9]
  rw [m11_fc_10]
  rw [m11_fc_11]
  rw [m11_fc_12]
  rw [m11_fc_13]
  rw [m11_fc_14]
  rw [m11_fc_15]
  rw [m11_fc_16]
  rw [m11_fc_17]
  rw [m11_fc_18]
  rw [m11_fc_19]
  rw [m11_fc_20]
  rw [m11_fc_21]
  rw [m11_fc_22]
  rw [m11_fc_23]
  rw [m11_fc_24]
  rw [m11_fc_25]
  rw [m11_fc_26]
  rw [m11_fc_27]
  rw [m11_fc_28]
  rw [m11_fc_29]
  rw [m11_fc_30]
  rw [m11_fc_31]
  rw [m11_fc_32]
  rw [m11_fc_33]
  rw [m11_fc_34]
  rw [m11_fc_35]
  rfl

lemma m11_cy123_ok :
    (checkCyc22 m11Cy1V m11Cy1E && checkCyc22 m11Cy2V m11Cy2E && checkCyc22 m11Cy3V m11Cy3E) = true := by decide +kernel

lemma m11_s18_partition_ok :
    (m11S18.all fun p => m11Cy1E.contains p || m11Cy2E.contains p || m11Cy3E.contains p) = true := by decide +kernel

def m11CheckOneCover (e : (ℕ × ℕ) × List (List (ℕ × ℕ))) : Bool :=
  let p := e.1; let cls := e.2
  (cls.length ≤ 13) &&
  ((List.range 12).all fun x => (List.range 12).all fun y =>
    if (x + y) % 2 != 0 || (x == 0 && y == 0) || (x == p.1 && y == p.2) ||
       m11IsForbBit x y || m11IsForb p (x, y) then true
    else cls.any fun cl => cl.contains (x, y)) &&
  (cls.all fun cl => cl.all fun a => cl.all fun b =>
    if a == b then true else m11IsForb a b)

lemma m11_covers_dom_ok :
    ((List.range 12).all fun x => (List.range 12).all fun y =>
      if (x + y) % 2 != 0 || (x == 0 && y == 0) || m11IsForbBit x y || m11IsS18Bit x y then true
      else m11OutCovers.any fun e => e.1 == (x, y)) = true := by decide +kernel


private lemma m11_cov_entry_0 : m11CheckOneCover (((0,6), [[(1,1),(1,11),(6,6)],[(1,5),(1,7),(6,0)],[(3,3),(11,1)],[(3,9),(11,7)],[(9,3),(11,11)],[(9,9),(11,5)]])) = true := by decide +kernel

private lemma m11_cov_entry_1 : m11CheckOneCover (((1,1), [[(0,6),(0,8),(5,1),(7,1)],[(1,5),(1,7),(6,0),(6,2)],[(2,2),(7,11)],[(2,6),(3,3)],[(4,4),(9,9)],[(8,0),(11,7)],[(10,10)],[(11,11)]])) = true := by decide +kernel

private lemma m11_cov_entry_2 : m11CheckOneCover (((1,5), [[(0,4),(0,6),(5,1)],[(1,1),(1,11),(6,6)],[(2,6),(3,3)],[(2,10),(11,11)],[(4,8)],[(7,11)],[(8,4)],[(9,9)],[(10,2)],[(11,7)]])) = true := by decide +kernel

private lemma m11_cov_entry_3 : m11CheckOneCover (((1,7), [[(0,6),(0,8),(5,11)],[(1,1),(1,11),(6,6)],[(2,2),(11,1)],[(2,6),(3,9)],[(4,4)],[(7,1)],[(8,8)],[(9,3)],[(10,10)],[(11,5)]])) = true := by decide +kernel

private lemma m11_cov_entry_4 : m11CheckOneCover (((1,11), [[(0,4),(0,6),(5,11),(7,11)],[(1,5),(1,7),(6,0),(6,10)],[(2,6),(3,9)],[(2,10),(7,1)],[(4,8),(9,3)],[(8,0),(11,1)],[(10,2),(11,5)]])) = true := by decide +kernel

private lemma m11_cov_entry_5 : m11CheckOneCover (((3,3), [[(0,6),(2,2),(5,1)],[(1,1),(2,10),(9,3)],[(1,5),(3,9)],[(4,4),(6,0),(11,7)],[(4,8),(11,11)],[(6,6)],[(7,11)],[(8,4)],[(9,9)],[(10,2)]])) = true := by decide +kernel

private lemma m11_cov_entry_6 : m11CheckOneCover (((3,9), [[(0,6),(2,2)],[(1,7),(2,10),(6,0)],[(1,11),(3,3),(8,8)],[(4,4),(9,9),(11,1)],[(4,8),(5,11)],[(6,6)],[(7,1)],[(9,3)],[(10,10)],[(11,5)]])) = true := by decide +kernel

private lemma m11_cov_entry_7 : m11CheckOneCover (((5,1), [[(1,1),(2,10)],[(1,5),(4,0),(6,0)],[(3,3),(6,2)],[(4,8),(11,1),(11,11)],[(6,6)],[(7,11)],[(8,4)],[(9,9)],[(10,2)],[(11,7)]])) = true := by decide +kernel

private lemma m11_cov_entry_8 : m11CheckOneCover (((5,11), [[(1,7),(4,0),(6,0)],[(1,11),(2,2)],[(3,9),(6,10)],[(4,4),(11,1),(11,11)],[(6,6)],[(7,1)],[(8,8)],[(9,3)],[(10,10)],[(11,5)]])) = true := by decide +kernel

private lemma m11_cov_entry_9 : m11CheckOneCover (((6,0), [[(0,6),(5,1),(5,11)],[(1,1),(1,11),(6,6)],[(3,3),(7,1)],[(3,9),(7,11)],[(9,3),(11,11)],[(9,9),(11,1)]])) = true := by decide +kernel

private lemma m11_cov_entry_10 : m11CheckOneCover (((7,1), [[(1,1),(1,11),(6,6)],[(1,7),(6,0),(6,2)],[(2,2),(11,1)],[(3,9),(8,0)],[(4,4)],[(5,11)],[(8,8)],[(9,3)],[(10,10)],[(11,5)]])) = true := by decide +kernel

private lemma m11_cov_entry_11 : m11CheckOneCover (((7,11), [[(1,1),(1,11),(6,6)],[(1,5),(6,0),(6,10)],[(2,10),(11,11)],[(3,3),(8,0)],[(4,8)],[(5,1)],[(8,4)],[(9,9)],[(10,2)],[(11,7)]])) = true := by decide +kernel

private lemma m11_cov_entry_12 : m11CheckOneCover (((9,3), [[(0,6),(2,2)],[(1,7),(3,3)],[(1,11),(4,4),(9,9)],[(3,9),(8,4)],[(5,11),(10,2)],[(6,0),(8,8)],[(6,6),(11,1)],[(7,1)],[(10,10)],[(11,5)]])) = true := by decide +kernel

private lemma m11_cov_entry_13 : m11CheckOneCover (((9,9), [[(0,6),(2,10)],[(1,1),(3,9),(8,4)],[(1,5),(6,0),(8,8)],[(3,3),(10,10)],[(4,8),(9,3),(11,11)],[(5,1)],[(6,6)],[(7,11)],[(10,2)],[(11,7)]])) = true := by decide +kernel

private lemma m11_cov_entry_14 : m11CheckOneCover (((11,1), [[(0,6),(0,8),(5,1),(5,11)],[(1,7),(2,10),(6,0)],[(1,11),(4,0),(11,7)],[(3,9),(6,2)],[(7,1),(8,4)],[(9,3),(10,6)],[(10,2),(11,5)]])) = true := by decide +kernel

private lemma m11_cov_entry_15 : m11CheckOneCover (((11,5), [[(0,4),(0,6),(5,11)],[(1,7),(10,6)],[(1,11),(2,2)],[(3,9),(11,11)],[(4,4),(11,1)],[(6,6)],[(7,1)],[(8,8)],[(9,3)],[(10,10)]])) = true := by decide +kernel

private lemma m11_cov_entry_16 : m11CheckOneCover (((11,7), [[(0,6),(0,8),(5,1)],[(1,1),(2,10)],[(1,5),(10,6)],[(3,3),(11,1)],[(4,8),(11,11)],[(6,6)],[(7,11)],[(8,4)],[(9,9)],[(10,2)]])) = true := by decide +kernel

private lemma m11_cov_entry_17 : m11CheckOneCover (((11,11), [[(0,4),(0,6),(5,1),(5,11)],[(1,1),(4,0),(11,5)],[(1,5),(2,2),(6,0)],[(3,3),(6,10)],[(7,11),(8,8)],[(9,9),(10,6)],[(10,10),(11,7)]])) = true := by decide +kernel

lemma m11_covers_all_ok : m11OutCovers.all m11CheckOneCover = true := by
  unfold m11OutCovers
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [m11_cov_entry_0]
  rw [m11_cov_entry_1]
  rw [m11_cov_entry_2]
  rw [m11_cov_entry_3]
  rw [m11_cov_entry_4]
  rw [m11_cov_entry_5]
  rw [m11_cov_entry_6]
  rw [m11_cov_entry_7]
  rw [m11_cov_entry_8]
  rw [m11_cov_entry_9]
  rw [m11_cov_entry_10]
  rw [m11_cov_entry_11]
  rw [m11_cov_entry_12]
  rw [m11_cov_entry_13]
  rw [m11_cov_entry_14]
  rw [m11_cov_entry_15]
  rw [m11_cov_entry_16]
  rw [m11_cov_entry_17]
  rfl

section
open scoped Classical

private def vOf48 (x0 y0 : ℕ) (k : ℕ) : Fin (12 + 12) ⊕ Fin (12 + 12) :=
  if k < 24 then
    let r := k
    if r % 2 = 0 then Sum.inl ⟨(r / 2 + x0) % 12, by have := Nat.mod_lt (r / 2 + x0) (by omega : 0 < 12); omega⟩
    else Sum.inr ⟨(r / 2 + x0) % 12, by have := Nat.mod_lt (r / 2 + x0) (by omega : 0 < 12); omega⟩
  else
    let r := k - 24
    if r % 2 = 0 then Sum.inl ⟨12 + (r / 2 + y0) % 12, by have := Nat.mod_lt (r / 2 + y0) (by omega : 0 < 12); omega⟩
    else Sum.inr ⟨12 + (r / 2 + y0) % 12, by have := Nat.mod_lt (r / 2 + y0) (by omega : 0 < 12); omega⟩

private lemma vOf48_inj (x0 y0 : ℕ) {a b : ℕ} (ha : a < 48) (hb : b < 48)
    (heq : vOf48 x0 y0 a = vOf48 x0 y0 b) : a = b := by
  unfold vOf48 at heq; dsimp only at heq
  by_cases ha24 : a < 24 <;> by_cases hb24 : b < 24
  · simp only [ha24, hb24, ↓reduceIte] at heq
    by_cases hae : a % 2 = 0 <;> by_cases hbe : b % 2 = 0
    · simp only [hae, hbe, ↓reduceIte] at heq
      have h1 := congrArg Fin.val (Sum.inl.inj heq); dsimp at h1; omega
    · simp only [hae, hbe, ↓reduceIte] at heq; cases heq
    · simp only [hae, hbe, ↓reduceIte] at heq; cases heq
    · simp only [hae, hbe, ↓reduceIte] at heq
      have h1 := congrArg Fin.val (Sum.inr.inj heq); dsimp at h1; omega
  · simp only [ha24, hb24, ↓reduceIte] at heq
    by_cases hae : a % 2 = 0 <;> by_cases hbe : (b - 24) % 2 = 0
    · simp only [hae, hbe, ↓reduceIte] at heq
      have h1 := congrArg Fin.val (Sum.inl.inj heq); dsimp at h1
      have := Nat.mod_lt (a / 2 + x0) (by omega : 0 < 12); omega
    · simp only [hae, hbe, ↓reduceIte] at heq; cases heq
    · simp only [hae, hbe, ↓reduceIte] at heq; cases heq
    · simp only [hae, hbe, ↓reduceIte] at heq
      have h1 := congrArg Fin.val (Sum.inr.inj heq); dsimp at h1
      have := Nat.mod_lt (a / 2 + x0) (by omega : 0 < 12); omega
  · simp only [ha24, hb24, ↓reduceIte] at heq
    by_cases hae : (a - 24) % 2 = 0 <;> by_cases hbe : b % 2 = 0
    · simp only [hae, hbe, ↓reduceIte] at heq
      have h1 := congrArg Fin.val (Sum.inl.inj heq); dsimp at h1
      have := Nat.mod_lt (b / 2 + x0) (by omega : 0 < 12); omega
    · simp only [hae, hbe, ↓reduceIte] at heq; cases heq
    · simp only [hae, hbe, ↓reduceIte] at heq; cases heq
    · simp only [hae, hbe, ↓reduceIte] at heq
      have h1 := congrArg Fin.val (Sum.inr.inj heq); dsimp at h1
      have := Nat.mod_lt (b / 2 + x0) (by omega : 0 < 12); omega
  · simp only [ha24, hb24, ↓reduceIte] at heq
    by_cases hae : (a - 24) % 2 = 0 <;> by_cases hbe : (b - 24) % 2 = 0
    · simp only [hae, hbe, ↓reduceIte] at heq
      have h1 := congrArg Fin.val (Sum.inl.inj heq); dsimp at h1; omega
    · simp only [hae, hbe, ↓reduceIte] at heq; cases heq
    · simp only [hae, hbe, ↓reduceIte] at heq; cases heq
    · simp only [hae, hbe, ↓reduceIte] at heq
      have h1 := congrArg Fin.val (Sum.inr.inj heq); dsimp at h1; omega

private lemma vOf48_base_adj (x0 y0 : ℕ)
    (G : SimpleGraph (Fin (12 + 12) ⊕ Fin (12 + 12)))
    (h1a : ∀ i : Fin 12, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin 12, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % 12, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 12); omega⟩))
    (h2a : ∀ i : Fin 12, G.Adj (Sum.inl ⟨12 + i.val, by omega⟩) (Sum.inr ⟨12 + i.val, by omega⟩))
    (h2b : ∀ i : Fin 12, G.Adj (Sum.inr ⟨12 + i.val, by omega⟩)
      (Sum.inl ⟨12 + (i.val + 1) % 12, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 12); omega⟩))
    {u v : ℕ} (h : isBaseEdge48 u v = true) :
    G.Adj (vOf48 x0 y0 u) (vOf48 x0 y0 v) := by
  have hstep1 : ∀ a < 24, G.Adj (vOf48 x0 y0 a) (vOf48 x0 y0 ((a + 1) % 24)) := by
    intro a ha
    have ha' : (a + 1) % 24 < 24 := Nat.mod_lt _ (by omega)
    unfold vOf48; simp only [ha, ha', ↓reduceIte]
    by_cases he : a % 2 = 0
    · have hlt : a + 1 < 24 := by omega
      have hmod : (a + 1) % 24 = a + 1 := Nat.mod_eq_of_lt hlt
      have ho : ¬ ((a + 1) % 24 % 2 = 0) := by rw [hmod]; omega
      simp only [he, ho, ↓reduceIte]
      have hd : (a + 1) % 24 / 2 = a / 2 := by rw [hmod]; omega
      have hi := h1a ⟨(a / 2 + x0) % 12, Nat.mod_lt _ (by omega)⟩
      simpa only [hd] using hi
    · by_cases hlast : a = 23
      · subst hlast
        have h0 : (23 + 1) % 24 = 0 := by decide
        have ho : ¬ (23 % 2 = 0) := by omega
        have he0 : (23 + 1) % 24 % 2 = 0 := by rw [h0]
        simp only [ho, he0, ↓reduceIte]
        have hi := h1b ⟨(23 / 2 + x0) % 12, Nat.mod_lt _ (by omega)⟩
        have hm : ((23 / 2 + x0) % 12 + 1) % 12 = ((23 + 1) % 24 / 2 + x0) % 12 := by
          rw [h0, Nat.mod_add_mod]; omega
        have hfeq : (⟨((23 / 2 + x0) % 12 + 1) % 12, by have := Nat.mod_lt ((23 / 2 + x0) % 12 + 1) (by omega : 0 < 12); omega⟩ : Fin 24) =
            ⟨((23 + 1) % 24 / 2 + x0) % 12, by have := Nat.mod_lt ((23 + 1) % 24 / 2 + x0) (by omega : 0 < 12); omega⟩ := Fin.ext hm
        simpa only [hfeq] using hi
      · have hlt : a + 1 < 24 := by omega
        have hmod : (a + 1) % 24 = a + 1 := Nat.mod_eq_of_lt hlt
        have he2 : (a + 1) % 24 % 2 = 0 := by rw [hmod]; omega
        simp only [he, he2, ↓reduceIte]
        have hi := h1b ⟨(a / 2 + x0) % 12, Nat.mod_lt _ (by omega)⟩
        have hm : ((a / 2 + x0) % 12 + 1) % 12 = ((a + 1) % 24 / 2 + x0) % 12 := by
          rw [hmod, Nat.mod_add_mod]; congr 1; omega
        have hfeq : (⟨((a / 2 + x0) % 12 + 1) % 12, by have := Nat.mod_lt ((a / 2 + x0) % 12 + 1) (by omega : 0 < 12); omega⟩ : Fin 24) =
            ⟨((a + 1) % 24 / 2 + x0) % 12, by have := Nat.mod_lt ((a + 1) % 24 / 2 + x0) (by omega : 0 < 12); omega⟩ := Fin.ext hm
        simpa only [hfeq] using hi
  have hstep2 : ∀ a < 24, G.Adj (vOf48 x0 y0 (24 + a)) (vOf48 x0 y0 (24 + (a + 1) % 24)) := by
    intro a ha
    have ha1 : ¬ (24 + a < 24) := by omega
    have ha2 : ¬ (24 + (a + 1) % 24 < 24) := by omega
    unfold vOf48; simp only [ha1, ha2, ↓reduceIte, Nat.add_sub_cancel_left]
    by_cases he : a % 2 = 0
    · have hlt : a + 1 < 24 := by omega
      have hmod : (a + 1) % 24 = a + 1 := Nat.mod_eq_of_lt hlt
      have ho : ¬ ((a + 1) % 24 % 2 = 0) := by rw [hmod]; omega
      simp only [he, ho, ↓reduceIte]
      have hd : (a + 1) % 24 / 2 = a / 2 := by rw [hmod]; omega
      have hi := h2a ⟨(a / 2 + y0) % 12, Nat.mod_lt _ (by omega)⟩
      simpa only [hd] using hi
    · by_cases hlast : a = 23
      · subst hlast
        have h0 : (23 + 1) % 24 = 0 := by decide
        have ho : ¬ (23 % 2 = 0) := by omega
        have he0 : (23 + 1) % 24 % 2 = 0 := by rw [h0]
        simp only [ho, he0, ↓reduceIte]
        have hi := h2b ⟨(23 / 2 + y0) % 12, Nat.mod_lt _ (by omega)⟩
        have hm : 12 + ((23 / 2 + y0) % 12 + 1) % 12 = 12 + ((23 + 1) % 24 / 2 + y0) % 12 := by
          rw [h0, Nat.mod_add_mod]; omega
        have hfeq : (⟨12 + ((23 / 2 + y0) % 12 + 1) % 12, by have := Nat.mod_lt ((23 / 2 + y0) % 12 + 1) (by omega : 0 < 12); omega⟩ : Fin 24) =
            ⟨12 + ((23 + 1) % 24 / 2 + y0) % 12, by have := Nat.mod_lt ((23 + 1) % 24 / 2 + y0) (by omega : 0 < 12); omega⟩ := Fin.ext hm
        simpa only [hfeq] using hi
      · have hlt : a + 1 < 24 := by omega
        have hmod : (a + 1) % 24 = a + 1 := Nat.mod_eq_of_lt hlt
        have he2 : (a + 1) % 24 % 2 = 0 := by rw [hmod]; omega
        simp only [he, he2, ↓reduceIte]
        have hi := h2b ⟨(a / 2 + y0) % 12, Nat.mod_lt _ (by omega)⟩
        have hm : 12 + ((a / 2 + y0) % 12 + 1) % 12 = 12 + ((a + 1) % 24 / 2 + y0) % 12 := by
          rw [hmod, Nat.mod_add_mod]; congr 2; omega
        have hfeq : (⟨12 + ((a / 2 + y0) % 12 + 1) % 12, by have := Nat.mod_lt ((a / 2 + y0) % 12 + 1) (by omega : 0 < 12); omega⟩ : Fin 24) =
            ⟨12 + ((a + 1) % 24 / 2 + y0) % 12, by have := Nat.mod_lt ((a + 1) % 24 / 2 + y0) (by omega : 0 < 12); omega⟩ := Fin.ext hm
        simpa only [hfeq] using hi
  unfold isBaseEdge48 at h
  split_ifs at h with h1 h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | rfl
    · exact hstep1 u h1.1
    · exact (hstep1 v h1.2).symm
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    have hu : u = 24 + (u - 24) := by omega
    have hv : v = 24 + (v - 24) := by omega
    rcases h with heq | heq
    · rw [hu, hv, ← heq]; exact hstep2 (u - 24) (by omega)
    · rw [hu, hv, ← heq]; exact (hstep2 (v - 24) (by omega)).symm

private lemma checkNoDup48_sound : ∀ (vs : List ℕ),
    checkNoDup48 vs = true → (∀ v ∈ vs, v < 48) ∧ vs.Nodup := by
  intro vs; induction vs with
  | nil => intro _; exact ⟨fun _ h => (by cases h), List.nodup_nil⟩
  | cons v tl ih =>
    intro h
    simp only [checkNoDup48, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨hv48, hnot⟩, htl⟩ := h
    obtain ⟨htl_lt, htl_nd⟩ := ih htl
    refine ⟨fun w hw => ?_, List.nodup_cons.mpr ⟨fun hmem => (by rw [List.contains_iff_mem.mpr hmem] at hnot; cases hnot), htl_nd⟩⟩
    rcases List.mem_cons.mp hw with rfl | h'
    · exact hv48
    · exact htl_lt w h'

private lemma checkChain_sound (es : List (ℕ × ℕ)) (first : ℕ) : ∀ (vs : List ℕ),
    checkChain es first vs = true →
    ∀ (i : ℕ) (hi : i < vs.length),
      checkEdge22 es (vs[i]'hi) (if h : i + 1 < vs.length then vs[i + 1]'h else first) = true := by
  intro vs; induction vs with
  | nil => intro h; cases h
  | cons u tl ih =>
    cases tl with
    | nil =>
      intro h i hi
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; simpa [checkChain] using h
    | cons v tl' =>
      intro h i hi
      simp only [checkChain, Bool.and_eq_true] at h
      cases i with
      | zero => simpa using h.1
      | succ k =>
        have hk : k < (v :: tl').length := by simp at hi ⊢; omega
        have hrec := ih h.2 k hk
        by_cases hkn : k + 1 < (v :: tl').length
        · have hsn : k + 1 + 1 < (u :: v :: tl').length := by simp at hkn ⊢; omega
          simpa [hkn, hsn] using hrec
        · have hsn : ¬(k + 1 + 1 < (u :: v :: tl').length) := by simp at hkn ⊢; omega
          simpa [hkn, hsn] using hrec

private lemma no_c22_of_checkCyc22 (x0 y0 : ℕ)
    (G : SimpleGraph (Fin (12 + 12) ⊕ Fin (12 + 12)))
    (h1a : ∀ i : Fin 12, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin 12, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % 12, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 12); omega⟩))
    (h2a : ∀ i : Fin 12, G.Adj (Sum.inl ⟨12 + i.val, by omega⟩) (Sum.inr ⟨12 + i.val, by omega⟩))
    (h2b : ∀ i : Fin 12, G.Adj (Sum.inr ⟨12 + i.val, by omega⟩)
      (Sum.inl ⟨12 + (i.val + 1) % 12, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 12); omega⟩))
    (hno22 : ¬ (cycleGraph 22 ⊑ G))
    (vs : List ℕ) (es : List (ℕ × ℕ))
    (hchk : checkCyc22 vs es = true)
    (hes : ∀ e ∈ es, e.1 < 12 ∧ e.2 < 12 ∧
      G.Adj (Sum.inl ⟨(e.1 + x0) % 12, by have := Nat.mod_lt (e.1 + x0) (by omega : 0 < 12); omega⟩)
            (Sum.inr ⟨12 + (e.2 + y0) % 12, by have := Nat.mod_lt (e.2 + y0) (by omega : 0 < 12); omega⟩)) :
    False := by
  unfold checkCyc22 at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hlen, hnd_chk⟩, hch_chk⟩
  obtain ⟨hlt_all, hnd⟩ := checkNoDup48_sound vs hnd_chk
  cases hvs : vs with
  | nil => rw [hvs] at hlen; cases hlen
  | cons first tl =>
    rw [hvs] at hch_chk
    have hch := checkChain_sound es first (first :: tl) hch_chk
    have hstep : ∀ i : Fin 22, G.Adj (vOf48 x0 y0 (vs[i.val]'(by omega))) (vOf48 x0 y0 (vs[(i.val + 1) % 22]'(by omega))) := by
      intro i
      have hi_len : i.val < (first :: tl).length := by rw [← hvs]; omega
      have hce := hch i.val hi_len
      have heq_next : (if h : i.val + 1 < (first :: tl).length then (first :: tl)[i.val + 1]'h else first) =
          vs[(i.val + 1) % 22]'(by omega) := by
        by_cases hlast : i.val + 1 < (first :: tl).length
        · rw [dif_pos hlast]; have hmod : (i.val + 1) % 22 = i.val + 1 := Nat.mod_eq_of_lt (by rw [← hvs] at hlast; omega)
          simp only [hvs, hmod]
        · rw [dif_neg hlast]; have hmod : (i.val + 1) % 22 = 0 := by rw [← hvs] at hlast; omega
          simp only [hvs, hmod]; rfl
      have heq_cur : (first :: tl)[i.val]'hi_len = vs[i.val]'(by omega) := by simp only [hvs]
      rw [heq_cur, heq_next] at hce
      unfold checkEdge22 at hce; rw [Bool.or_eq_true] at hce
      rcases hce with hb | hc
      · exact vOf48_base_adj x0 y0 G h1a h1b h2a h2b hb
      · unfold isCrossEdge48 at hc; rw [List.any_eq_true] at hc
        obtain ⟨e, he_in, hpair⟩ := hc
        obtain ⟨he1, he2, hadje⟩ := hes e he_in
        have hv1 : vOf48 x0 y0 (2 * e.1) = Sum.inl ⟨(e.1 + x0) % 12, by have := Nat.mod_lt (e.1 + x0) (by omega : 0 < 12); omega⟩ := by
          unfold vOf48; simp only [show 2 * e.1 < 24 by omega, show (2 * e.1) % 2 = 0 by omega, ↓reduceIte]
          exact congrArg Sum.inl (Fin.ext (by dsimp; rw [show 2 * e.1 / 2 = e.1 by omega]))
        have hv2 : vOf48 x0 y0 (24 + 2 * e.2 + 1) = Sum.inr ⟨12 + (e.2 + y0) % 12, by have := Nat.mod_lt (e.2 + y0) (by omega : 0 < 12); omega⟩ := by
          unfold vOf48; simp only [show ¬(24 + 2 * e.2 + 1 < 24) by omega, show ¬((24 + 2 * e.2 + 1 - 24) % 2 = 0) by omega, ↓reduceIte]
          exact congrArg Sum.inr (Fin.ext (by dsimp; rw [show (24 + 2 * e.2 + 1 - 24) / 2 = e.2 by omega]))
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpair
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hv1, hv2]; exact hadje
        · rw [h1, h2, hv1, hv2]; exact hadje.symm
    have hinj : Function.Injective (fun i : Fin 22 => vOf48 x0 y0 (vs[i.val]'(by omega))) := by
      intro i j hij
      have hveq := vOf48_inj x0 y0 (hlt_all _ (List.getElem_mem _)) (hlt_all _ (List.getElem_mem _)) hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hveq)
    apply hno22
    refine ⟨{
      toHom := {
        toFun := fun i : Fin 22 => vOf48 x0 y0 (vs[i.val]'(by omega))
        map_rel' := by
          intro i j hij
          rw [SimpleGraph.cycleGraph_adj] at hij
          rcases hij with h1 | h2
          · have hi : i = j + 1 := by rw [← sub_add_cancel i j, h1, add_comm]
            have hiv : i.val = (j.val + 1) % 22 := by rw [hi]; simp [Fin.val_add]
            have hfeq : vs[i.val]'(by omega) = vs[(j.val + 1) % 22]'(by omega) := by congr 1
            have hs := (hstep j).symm; rw [← hfeq] at hs; exact hs
          · have hj : j = i + 1 := by rw [← sub_add_cancel j i, h2, add_comm]
            have hjv : j.val = (i.val + 1) % 22 := by rw [hj]; simp [Fin.val_add]
            have hfeq : vs[j.val]'(by omega) = vs[(i.val + 1) % 22]'(by omega) := by congr 1
            have hs := hstep i; rw [← hfeq] at hs; exact hs }
      injective' := hinj }⟩

private lemma mod12_shift_add (a b x : ℕ) (ha : a < 12) (hb : b < 12) :
    ((b + 12 - a) % 12 + (a + x)) % 12 = (b + x) % 12 := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : b + 12 - a + (a + x) = (b + x) + 12 := by omega
  rw [h1, Nat.add_mod_right]

private lemma m11_parity_le_15 (G : SimpleGraph (Fin (12 + 12) ⊕ Fin (12 + 12)))
    (h1a : ∀ i : Fin 12, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin 12, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % 12, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 12); omega⟩))
    (h2a : ∀ i : Fin 12, G.Adj (Sum.inl ⟨12 + i.val, by omega⟩) (Sum.inr ⟨12 + i.val, by omega⟩))
    (h2b : ∀ i : Fin 12, G.Adj (Sum.inr ⟨12 + i.val, by omega⟩)
      (Sum.inl ⟨12 + (i.val + 1) % 12, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 12); omega⟩))
    (hno22 : ¬ (cycleGraph 22 ⊑ G)) (par : ℕ)
    (E : Finset (Fin 12 × Fin 12))
    (hE : ∀ p ∈ E, (p.1.val + p.2.val) % 2 = par ∧
      G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨12 + p.2.val, by omega⟩)) :
    E.card ≤ 15 := by
  by_cases hne : E.Nonempty
  · obtain ⟨⟨x0, y0⟩, h0⟩ := hne
    have h0' := hE (x0, y0) h0
    -- Shifted set S ⊆ (ℕ × ℕ) of pairs (dx, dy) in [0..11]^2 with (dx + dy) % 2 = 0 and (0, 0) ∈ S
    set S : Finset (ℕ × ℕ) := E.image fun p => ((p.1.val + 12 - x0.val) % 12, (p.2.val + 12 - y0.val) % 12)
    have hScard : S.card = E.card := by
      refine Finset.card_image_of_injOn (fun a _ b _ hab => ?_)
      have h1 := congrArg Prod.fst hab; have h2 := congrArg Prod.snd hab; dsimp at h1 h2
      have ha1 := a.1.isLt; have ha2 := a.2.isLt; have hb1 := b.1.isLt; have hb2 := b.2.isLt
      have hx0 := x0.isLt; have hy0 := y0.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [← hScard]
    have hS_spec : ∀ q ∈ S, q.1 < 12 ∧ q.2 < 12 ∧ (q.1 + q.2) % 2 = 0 ∧
        G.Adj (Sum.inl ⟨(q.1 + x0.val) % 12, by have := Nat.mod_lt (q.1 + x0.val) (by omega : 0 < 12); omega⟩)
              (Sum.inr ⟨12 + (q.2 + y0.val) % 12, by have := Nat.mod_lt (q.2 + y0.val) (by omega : 0 < 12); omega⟩) := by
      intro q hq
      obtain ⟨⟨px, py⟩, hpE, rfl⟩ := Finset.mem_image.mp hq
      have hp' := hE (px, py) hpE
      have hpx := px.isLt; have hpy := py.isLt; have hx0 := x0.isLt; have hy0 := y0.isLt
      have hrx : ((px.val + 12 - x0.val) % 12 + x0.val) % 12 = px.val := by omega
      have hry : ((py.val + 12 - y0.val) % 12 + y0.val) % 12 = py.val := by omega
      have hpar_eq : ((px.val + 12 - x0.val) % 12 + (py.val + 12 - y0.val) % 12) % 2 = 0 := by
        have hpar0 := h0'.1; have hparp := hp'.1; dsimp at hpar0 hparp
        have hx1 : (px.val + 12 - x0.val) % 12 = if x0.val ≤ px.val then px.val - x0.val else px.val + 12 - x0.val := by
          split_ifs <;> omega
        have hy1 : (py.val + 12 - y0.val) % 12 = if y0.val ≤ py.val then py.val - y0.val else py.val + 12 - y0.val := by
          split_ifs <;> omega
        rw [hx1, hy1]; split_ifs <;> omega
      refine ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), hpar_eq, ?_⟩
      have hfx : (⟨((px.val + 12 - x0.val) % 12 + x0.val) % 12, by have := Nat.mod_lt ((px.val + 12 - x0.val) % 12 + x0.val) (by omega : 0 < 12); omega⟩ : Fin 24) = ⟨px.val, by omega⟩ := Fin.ext hrx
      have hfy : (⟨12 + ((py.val + 12 - y0.val) % 12 + y0.val) % 12, by have := Nat.mod_lt ((py.val + 12 - y0.val) % 12 + y0.val) (by omega : 0 < 12); omega⟩ : Fin 24) = ⟨12 + py.val, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hfx, hfy]; exact hp'.2
    have h0S : (0, 0) ∈ S := Finset.mem_image.mpr ⟨⟨x0, y0⟩, h0, Prod.ext (by dsimp; have := x0.isLt; omega) (by dsimp; have := y0.isLt; omega)⟩
    have hno_forb : ∀ a ∈ S, ∀ b ∈ S, m11IsForb a b = false := by
      intro a ha b hb
      by_contra htr
      have hfb : m11IsForb a b = true := Bool.eq_true_of_not_eq_false htr
      unfold m11IsForb at hfb
      have hmk := List.all_eq_true.mp (List.all_eq_true.mp m11_forb_mask_ok ((b.1 + 12 - a.1) % 12) (List.mem_range.mpr (Nat.mod_lt _ (by omega))))
        ((b.2 + 12 - a.2) % 12) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
      rw [if_pos hfb, List.any_eq_true] at hmk
      obtain ⟨⟨d, vs⟩, hmem, hd_eq⟩ := hmk
      rw [beq_iff_eq] at hd_eq
      have hchk := List.all_eq_true.mp m11_forb_cycs_ok ⟨d, vs⟩ hmem
      obtain ⟨ha1, ha2, _, haA⟩ := hS_spec a ha
      obtain ⟨hb1, hb2, _, hbA⟩ := hS_spec b hb
      have hax : (0 + (a.1 + x0.val)) % 12 = (a.1 + x0.val) % 12 := by omega
      have hay : (0 + (a.2 + y0.val)) % 12 = (a.2 + y0.val) % 12 := by omega
      have hbx : (d.1 + (a.1 + x0.val)) % 12 = (b.1 + x0.val) % 12 := by
        have h1 : d.1 = (b.1 + 12 - a.1) % 12 := congrArg Prod.fst hd_eq
        rw [h1]; exact mod12_shift_add a.1 b.1 x0.val ha1 hb1
      have hby : (d.2 + (a.2 + y0.val)) % 12 = (b.2 + y0.val) % 12 := by
        have h2 : d.2 = (b.2 + 12 - a.2) % 12 := congrArg Prod.snd hd_eq
        rw [h2]; exact mod12_shift_add a.2 b.2 y0.val ha2 hb2
      have hd1 : d.1 < 12 := by
        have h1 : d.1 = (b.1 + 12 - a.1) % 12 := congrArg Prod.fst hd_eq
        rw [h1]; exact Nat.mod_lt _ (by omega)
      have hd2 : d.2 < 12 := by
        have h2 : d.2 = (b.2 + 12 - a.2) % 12 := congrArg Prod.snd hd_eq
        rw [h2]; exact Nat.mod_lt _ (by omega)
      refine no_c22_of_checkCyc22 (a.1 + x0.val) (a.2 + y0.val) G h1a h1b h2a h2b hno22 vs [(0, 0), d] hchk (fun e he => ?_)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | hde
      · refine ⟨by decide, by decide, ?_⟩
        have hfx : (⟨(0 + (a.1 + x0.val)) % 12, lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩ : Fin 24) =
            ⟨(a.1 + x0.val) % 12, lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩ := Fin.ext hax
        have hfy : (⟨12 + (0 + (a.2 + y0.val)) % 12, Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) 12⟩ : Fin 24) =
            ⟨12 + (a.2 + y0.val) % 12, Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) 12⟩ := Fin.ext (by dsimp; rw [hay])
        rw [hfx, hfy]; exact haA
      · rw [hde]; refine ⟨hd1, hd2, ?_⟩
        have hfx : (⟨(d.1 + (a.1 + x0.val)) % 12, lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩ : Fin 24) =
            ⟨(b.1 + x0.val) % 12, lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩ := Fin.ext hbx
        have hfy : (⟨12 + (d.2 + (a.2 + y0.val)) % 12, Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) 12⟩ : Fin 24) =
            ⟨12 + (b.2 + y0.val) % 12, Nat.add_lt_add_left (Nat.mod_lt _ (by decide)) 12⟩ := Fin.ext (by dsimp; rw [hby])
        rw [hfx, hfy]; exact hbA
    have hno_forb0 : ∀ q ∈ S, m11IsForbBit q.1 q.2 = false := by
      intro q hq
      have h := hno_forb (0, 0) h0S q hq
      obtain ⟨hq1, hq2, _, _⟩ := hS_spec q hq
      unfold m11IsForb at h
      have hx : (q.1 + 12 - 0) % 12 = q.1 := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hq1]
      have hy : (q.2 + 12 - 0) % 12 = q.2 := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hq2]
      rw [hx, hy] at h; exact h
    by_cases hsub : ∀ q ∈ S, m11S18.contains q = true
    · -- Case A: S ⊆ S18, partitioned into 3 disjoint 6-edge C_22 cycles!
      have hcy_ok := m11_cy123_ok
      simp only [Bool.and_eq_true] at hcy_ok
      have hnot_all : ∀ (vs : List ℕ) (es : List (ℕ × ℕ)), checkCyc22 vs es = true →
          ¬ (∀ e ∈ es, e ∈ S) := by
        intro vs es hchk hall
        exact no_c22_of_checkCyc22 x0.val y0.val G h1a h1b h2a h2b hno22 vs es hchk (fun e he =>
          let hs := hS_spec e (hall e he); ⟨hs.1, hs.2.1, hs.2.2.2⟩)
      have hlt_cy : ∀ (vs : List ℕ) (es : List (ℕ × ℕ)), checkCyc22 vs es = true → es.length = 6 →
          (S.filter fun q => es.contains q).card ≤ 5 := by
        intro vs es hchk hlen
        have hsub_es : (S.filter fun q => es.contains q) ⊆ es.toFinset := by
          intro q hq; rw [List.mem_toFinset]; exact List.contains_iff_mem.mp (Finset.mem_filter.mp hq).2
        have hle6 : (S.filter fun q => es.contains q).card ≤ es.toFinset.card := Finset.card_le_card hsub_es
        have hcard_le : es.toFinset.card ≤ 6 := (List.toFinset_card_le es).trans (by omega)
        by_contra hgt
        have heq_sub : (S.filter fun q => es.contains q) = es.toFinset :=
          Finset.eq_of_subset_of_card_le hsub_es (by omega)
        exact hnot_all vs es hchk (fun e he => (Finset.mem_filter.mp (heq_sub ▸ (List.mem_toFinset.mpr he))).1)
      have h1 := hlt_cy m11Cy1V m11Cy1E hcy_ok.1.1 rfl
      have h2 := hlt_cy m11Cy2V m11Cy2E hcy_ok.1.2 rfl
      have h3 := hlt_cy m11Cy3V m11Cy3E hcy_ok.2 rfl
      have hcov : S ⊆ (S.filter fun q => m11Cy1E.contains q) ∪
          ((S.filter fun q => m11Cy2E.contains q) ∪ (S.filter fun q => m11Cy3E.contains q)) := by
        intro q hq
        have hq18 := List.contains_iff_mem.mp (hsub q hq)
        have hp := List.all_eq_true.mp m11_s18_partition_ok q hq18
        simp only [Bool.or_eq_true] at hp
        rcases hp with (h1' | h2') | h3'
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1'⟩)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h2'⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h3'⟩))
      have hc := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left (Finset.card_union_le _ _) _))
      omega
    · -- Case B: ∃ p ∈ S outside S18 -> covered by ≤ 13 cliques -> |S| ≤ 2 + 13 = 15!
      push_neg at hsub
      obtain ⟨p, hpS, hp_not18⟩ := hsub
      have hp_not18' : m11S18.contains p = false := Bool.eq_false_iff.mpr hp_not18
      have hp_ne0 : p ≠ (0, 0) := by
        intro heq; subst heq; exact absurd (by decide : m11S18.contains (0, 0) = true) hp_not18
      obtain ⟨hp1, hp2, hppar, _⟩ := hS_spec p hpS
      have hp_in_cov := List.all_eq_true.mp (List.all_eq_true.mp m11_covers_dom_ok p.1 (List.mem_range.mpr hp1)) p.2 (List.mem_range.mpr hp2)
      have hcond_f : ((p.1 + p.2) % 2 != 0 || (p.1 == 0 && p.2 == 0) || m11IsForbBit p.1 p.2 || m11IsS18Bit p.1 p.2) = false := by
        have hpar_f : ((p.1 + p.2) % 2 != 0) = false := by simp [hppar]
        have h0_f : (p.1 == 0 && p.2 == 0) = false := by
          cases hp_eq : (p.1 == 0 && p.2 == 0)
          · rfl
          · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at hp_eq; exact hp_ne0 (Prod.ext hp_eq.1 hp_eq.2)
        have hfb_f : m11IsForbBit p.1 p.2 = false := hno_forb0 p hpS
        have h18_eq := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp m11_s18_mask_ok p.1 (List.mem_range.mpr hp1)) p.2 (List.mem_range.mpr hp2))
        have h18_f : m11IsS18Bit p.1 p.2 = false := h18_eq.trans hp_not18'
        simp [hpar_f, h0_f, hfb_f, h18_f]
      simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hp_in_cov
      obtain ⟨⟨p', cls⟩, he_mem, hp_eq'⟩ := hp_in_cov
      dsimp only at hp_eq'
      have hp_eq : p' = p := hp_eq'.trans (Prod.eta p)
      subst hp_eq
      have hcl_ok := List.all_eq_true.mp m11_covers_all_ok (p', cls) he_mem
      unfold m11CheckOneCover at hcl_ok
      dsimp only at hcl_ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcl_ok
      rcases hcl_ok with ⟨⟨hlen_le, hrem_cov⟩, hcl_forb⟩
      -- Every element of S \ {{(0,0), p'}} belongs to some clique in cls, and each clique has ≤ 1 elem of S!
      set S' := (S.erase (0, 0)).erase p'
      have hcard_S : S.card ≤ S'.card + 2 := by
        have h1 : (S.erase (0, 0)).card ≤ S'.card + 1 := by
          by_cases hmem : p' ∈ S.erase (0, 0)
          · rw [Finset.card_erase_of_mem hmem]; have := Finset.card_pos.mpr ⟨p', hmem⟩; omega
          · dsimp only [S']; rw [Finset.erase_eq_of_notMem hmem]; omega
        rw [Finset.card_erase_of_mem h0S] at h1
        have := Finset.card_pos.mpr ⟨(0, 0), h0S⟩; omega
      have hS'_sub : S' ⊆ cls.foldl (fun acc cl => acc ∪ (S'.filter fun q => cl.contains q)) ∅ := by
        have hfold_mem : ∀ (l : List (List (ℕ × ℕ))) (init : Finset (ℕ × ℕ)) (q : ℕ × ℕ),
            (q ∈ init ∨ (q ∈ S' ∧ ∃ cl ∈ l, cl.contains q = true)) →
            q ∈ l.foldl (fun acc cl => acc ∪ (S'.filter fun r => cl.contains r)) init := by
          intro l; induction l with
          | nil => intro init q h; rcases h with h | ⟨_, cl, hcl, _⟩; exact h; cases hcl
          | cons hd tl ih =>
            intro init q h; simp only [List.foldl_cons]
            apply ih
            rcases h with h | ⟨hqS, cl, hcl, hcon⟩
            · exact Or.inl (Finset.mem_union_left _ h)
            · rcases List.mem_cons.mp hcl with rfl | htl
              · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS, hcon⟩))
              · exact Or.inr ⟨hqS, cl, htl, hcon⟩
        intro q hqS'
        apply hfold_mem; right; refine ⟨hqS', ?_⟩
        have hqS : q ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hqS')
        have hq_nep : q ≠ p' := (Finset.mem_erase.mp hqS').1
        have hq_ne0 : q ≠ (0, 0) := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hqS')).1
        obtain ⟨hq1, hq2, hqpar, _⟩ := hS_spec q hqS
        have hrem_q := List.all_eq_true.mp (List.all_eq_true.mp hrem_cov q.1 (List.mem_range.mpr hq1)) q.2 (List.mem_range.mpr hq2)
        have hcf : ((q.1 + q.2) % 2 != 0 || (q.1 == 0 && q.2 == 0) || (q.1 == p'.1 && q.2 == p'.2) ||
            m11IsForbBit q.1 q.2 || m11IsForb p' (q.1, q.2)) = false := by
          have h1 : ((q.1 + q.2) % 2 != 0) = false := by simp [hqpar]
          have h2 : (q.1 == 0 && q.2 == 0) = false := by
            cases h : (q.1 == 0 && q.2 == 0)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hq_ne0 (Prod.ext h.1 h.2)
          have h3 : (q.1 == p'.1 && q.2 == p'.2) = false := by
            cases h : (q.1 == p'.1 && q.2 == p'.2)
            · rfl
            · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hq_nep (Prod.ext h.1 h.2)
          have h4 : m11IsForbBit q.1 q.2 = false := hno_forb0 q hqS
          have h5 : m11IsForb p' (q.1, q.2) = false := hno_forb p' hpS q hqS
          simp [h1, h2, h3, h4, h5]
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at hrem_q
        obtain ⟨cl, hcl_in, hcl_c⟩ := hrem_q
        exact ⟨cl, hcl_in, hcl_c⟩
      have hcl_card : ∀ cl ∈ cls, (S'.filter fun q => cl.contains q).card ≤ 1 := by
        intro cl hcl_in
        refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
        by_contra hne_ab
        have ha' := Finset.mem_filter.mp ha; have hb' := Finset.mem_filter.mp hb
        have haS : a ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha'.1)
        have hbS : b ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb'.1)
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hcl_forb cl hcl_in)
          a (List.contains_iff_mem.mp ha'.2)) b (List.contains_iff_mem.mp hb'.2)
        have hne_b : (a == b) = false := beq_false_of_ne hne_ab
        simp only [hne_b, Bool.false_eq_true, ↓reduceIte] at h1
        have h2 := hno_forb a haS b hbS
        rw [h2] at h1; cases h1
      have hfold_card : ∀ (l : List (List (ℕ × ℕ))) (init : Finset (ℕ × ℕ)),
          (∀ cl ∈ l, (S'.filter fun q => cl.contains q).card ≤ 1) →
          (l.foldl (fun acc cl => acc ∪ (S'.filter fun r => cl.contains r)) init).card ≤ init.card + l.length := by
        intro l; induction l with
        | nil => intro init _; simp
        | cons hd tl ih =>
          intro init hle; simp only [List.foldl_cons, List.length_cons]
          have h1 := ih (init ∪ (S'.filter fun r => hd.contains r)) (fun c hc => hle c (List.mem_cons_of_mem hd hc))
          have h2 : (init ∪ (S'.filter fun r => hd.contains r)).card ≤ init.card + 1 :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_left (hle hd (List.mem_cons_self ..)) _)
          omega
      have hS'_le := (Finset.card_le_card hS'_sub).trans (hfold_card cls ∅ hcl_card)
      simp only [Finset.card_empty, zero_add] at hS'_le
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

private lemma m11_e12_le_60 (G : SimpleGraph (Fin (12 + 12) ⊕ Fin (12 + 12)))
    (h1a : ∀ i : Fin 12, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin 12, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % 12, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 12); omega⟩))
    (h2a : ∀ i : Fin 12, G.Adj (Sum.inl ⟨12 + i.val, by omega⟩) (Sum.inr ⟨12 + i.val, by omega⟩))
    (h2b : ∀ i : Fin 12, G.Adj (Sum.inr ⟨12 + i.val, by omega⟩)
      (Sum.inl ⟨12 + (i.val + 1) % 12, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 12); omega⟩))
    (hno22 : ¬ (cycleGraph 22 ⊑ G))
    (Eall : Finset (Fin (12 + 12) × Fin (12 + 12)))
    (hEall : ∀ p ∈ Eall,
      ((p.1.val < 12 ∧ 12 ≤ p.2.val) ∨ (12 ≤ p.1.val ∧ p.2.val < 12)) ∧
      G.Adj (Sum.inl p.1) (Sum.inr p.2)) :
    Eall.card ≤ 60 := by
  have hdir1 : ∀ (G' : SimpleGraph (Fin (12 + 12) ⊕ Fin (12 + 12))),
      (∀ i : Fin 12, G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin 12, G'.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % 12, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 12); omega⟩)) →
      (∀ i : Fin 12, G'.Adj (Sum.inl ⟨12 + i.val, by omega⟩) (Sum.inr ⟨12 + i.val, by omega⟩)) →
      (∀ i : Fin 12, G'.Adj (Sum.inr ⟨12 + i.val, by omega⟩)
        (Sum.inl ⟨12 + (i.val + 1) % 12, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 12); omega⟩)) →
      ¬ (cycleGraph 22 ⊑ G') →
      ∀ (E : Finset (Fin 12 × Fin 12)),
        (∀ p ∈ E, G'.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr ⟨12 + p.2.val, by omega⟩)) →
        E.card ≤ 30 := by
    intro G' g1a g1b g2a g2b gno E hE
    have h0 := m11_parity_le_15 G' g1a g1b g2a g2b gno 0
      (E.filter fun p => (p.1.val + p.2.val) % 2 = 0)
      (fun p hp => let h := Finset.mem_filter.mp hp; ⟨h.2, hE p h.1⟩)
    have h1 := m11_parity_le_15 G' g1a g1b g2a g2b gno 1
      (E.filter fun p => (p.1.val + p.2.val) % 2 = 1)
      (fun p hp => let h := Finset.mem_filter.mp hp; ⟨h.2, hE p h.1⟩)
    have hsub : E ⊆
        (E.filter fun p => (p.1.val + p.2.val) % 2 = 0) ∪
        (E.filter fun p => (p.1.val + p.2.val) % 2 = 1) := by
      intro p hp
      rcases Nat.mod_two_eq_zero_or_one (p.1.val + p.2.val) with hp0 | hp1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hp0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hp1⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  -- Split Eall into Eall1 (a < 12, b >= 12) and Eall2 (a >= 12, b < 12)
  let Eall1 := Eall.filter fun p => p.1.val < 12 ∧ 12 ≤ p.2.val
  let Eall2 := Eall.filter fun p => 12 ≤ p.1.val ∧ p.2.val < 12
  let proj1 : Fin (12 + 12) × Fin (12 + 12) → Fin 12 × Fin 12 :=
    fun p => (⟨p.1.val % 12, Nat.mod_lt _ (by omega)⟩, ⟨(p.2.val - 12) % 12, Nat.mod_lt _ (by omega)⟩)
  let proj2 : Fin (12 + 12) × Fin (12 + 12) → Fin 12 × Fin 12 :=
    fun p => (⟨(p.1.val - 12) % 12, Nat.mod_lt _ (by omega)⟩, ⟨p.2.val % 12, Nat.mod_lt _ (by omega)⟩)
  have hE1_card : Eall1.card ≤ 30 := by
    have hinj : Set.InjOn proj1 Eall1 := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      have h1 := congrArg (fun q : Fin 12 × Fin 12 => q.1.val) hab
      have h2 := congrArg (fun q : Fin 12 × Fin 12 => q.2.val) hab
      dsimp only [proj1] at h1 h2
      have ha2 := a.2.isLt; have hb2 := b.2.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [← Finset.card_image_of_injOn hinj]
    refine hdir1 G h1a h1b h2a h2b hno22 (Eall1.image proj1) (fun q hq => ?_)
    obtain ⟨p, hp1, rfl⟩ := Finset.mem_image.mp hq
    have hpE := (Finset.mem_filter.mp hp1).1
    have hpc := (Finset.mem_filter.mp hp1).2
    have hadj := (hEall p hpE).2
    have hp2lt := p.2.isLt
    have hfa : (⟨p.1.val % 12, by have := Nat.mod_lt p.1.val (by omega : 0 < 12); omega⟩ : Fin 24) = p.1 :=
      Fin.ext (by dsimp; omega)
    have hfb : (⟨12 + (p.2.val - 12) % 12, by have := Nat.mod_lt (p.2.val - 12) (by omega : 0 < 12); omega⟩ : Fin 24) = p.2 :=
      Fin.ext (by dsimp; omega)
    dsimp only [proj1]; rw [hfa, hfb]; exact hadj
  -- Swap C1 <-> C2 via involution swFin on Fin 24 to bound Eall2 ≤ 30!
  let swFin : Fin (12 + 12) → Fin (12 + 12) := fun i =>
    if h : i.val < 12 then ⟨12 + i.val, by omega⟩ else ⟨i.val - 12, by have := i.isLt; omega⟩
  have hsw_inj : Function.Injective swFin := by
    intro a b hab; dsimp only [swFin] at hab
    split_ifs at hab with h1 h2 h2
    · exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
    · have := congrArg Fin.val hab; dsimp at this; omega
    · have := congrArg Fin.val hab; dsimp at this; omega
    · exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
  let Gsw : SimpleGraph (Fin (12 + 12) ⊕ Fin (12 + 12)) := G.comap (Sum.map swFin swFin)
  have hE2_card : Eall2.card ≤ 30 := by
    have hinj : Set.InjOn proj2 Eall2 := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      have h1 := congrArg (fun q : Fin 12 × Fin 12 => q.1.val) hab
      have h2 := congrArg (fun q : Fin 12 × Fin 12 => q.2.val) hab
      dsimp only [proj2] at h1 h2
      have ha1 := a.1.isLt; have hb1 := b.1.isLt
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [← Finset.card_image_of_injOn hinj]
    refine hdir1 Gsw
      (fun i => by
        change G.Adj (Sum.inl (swFin ⟨i.val, by omega⟩)) (Sum.inr (swFin ⟨i.val, by omega⟩))
        dsimp only [swFin]; simp only [i.isLt, ↓reduceDIte]; exact h2a i)
      (fun i => by
        change G.Adj (Sum.inr (swFin ⟨i.val, by omega⟩)) (Sum.inl (swFin ⟨(i.val + 1) % 12, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 12); omega⟩))
        dsimp only [swFin]; simp only [i.isLt, Nat.mod_lt (i.val + 1) (by omega : 0 < 12), ↓reduceDIte]; exact h2b i)
      (fun i => by
        change G.Adj (Sum.inl (swFin ⟨12 + i.val, by omega⟩)) (Sum.inr (swFin ⟨12 + i.val, by omega⟩))
        dsimp only [swFin]; simp only [show ¬(12 + i.val < 12) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]; exact h1a i)
      (fun i => by
        change G.Adj (Sum.inr (swFin ⟨12 + i.val, by omega⟩)) (Sum.inl (swFin ⟨12 + (i.val + 1) % 12, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < 12); omega⟩))
        dsimp only [swFin]; simp only [show ¬(12 + i.val < 12) by omega, show ¬(12 + (i.val + 1) % 12 < 12) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]; exact h1b i)
      (fun ⟨emb⟩ => hno22 ⟨{
        toHom := { toFun := Sum.map swFin swFin ∘ emb.toHom.toFun, map_rel' := fun h => emb.toHom.map_rel' h }
        injective' := (Function.Injective.sumMap hsw_inj hsw_inj).comp emb.injective' }⟩)
      (Eall2.image proj2) (fun q hq => ?_)
    obtain ⟨p, hp2, rfl⟩ := Finset.mem_image.mp hq
    have hpE := (Finset.mem_filter.mp hp2).1
    have hpc := (Finset.mem_filter.mp hp2).2
    have hadj := (hEall p hpE).2
    have hp1lt := p.1.isLt
    change G.Adj (Sum.inl (swFin ⟨(p.1.val - 12) % 12, _⟩)) (Sum.inr (swFin ⟨12 + p.2.val % 12, _⟩))
    dsimp only [swFin]
    have hlt1 : (p.1.val - 12) % 12 < 12 := Nat.mod_lt _ (by omega)
    simp only [hlt1, show ¬(12 + p.2.val % 12 < 12) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hfa : (⟨12 + (p.1.val - 12) % 12, by omega⟩ : Fin 24) = p.1 := Fin.ext (by dsimp; omega)
    have hfb : (⟨p.2.val % 12, by have := Nat.mod_lt p.2.val (by omega : 0 < 12); omega⟩ : Fin 24) = p.2 :=
      Fin.ext (by dsimp; omega)
    rw [hfa, hfb]; exact hadj
  have hcov : Eall ⊆ Eall1 ∪ Eall2 := by
    intro p hp
    rcases (hEall p hp).1 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)
  exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (by omega))

lemma main : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 := by
  intro _ _ _ d1 d2 _ _ _ hP
  rcases hP with ⟨rfl, rfl⟩
  dsimp only []
  intro G _ h1a h1b h2a h2b hmid
  exact m11_e12_le_60 G h1a h1b h2a h2b (hmid 11 (le_refl 11) (by omega)) _
    (fun p hp => (Finset.mem_filter.mp hp).2)

end

end H10ValidE12_H4

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H4 :=
  H10ValidE12_H4.main
