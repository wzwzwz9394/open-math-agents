import OMAReductions.R_ScholzConjecture_scholz_conjecture_R1_H2_R2_H1_R1

-- Credit: @damred

/-
For each odd n up to 299 the table exhibits a star chain. Its length is
optimal among all chains, including those which do not use their previous
entry in every step. We certify optimality by a single search to depth 10.

At a prefix with r steps left, bit x in mask r flags a proposed endpoint
whose witness would be beaten by this prefix. The table check verifies
that every shorter length really is flagged. We can skip prefixes that
fall below floorVal since every extension at most doubles the largest entry.
Both the witness table and the exclusion search are kernel computations.
-/

namespace OddSchedule

def floorVal : Nat → Nat
  | 0 => 191
  | r+1 => (floorVal r + 1) / 2

def mask : Nat → Nat
  | 0 => 1082503010672876060119474926778743411292244300011769382168529646259689503884826881556480000
  | 1 => 1358023984222759140000489159882008861046879624396999735364032599748426322141043142822985728
  | 2 => 1358023984222990724178963792272918774034312262443956819859358998693394786239124909768835072
  | 3 => 1358023984222990724178963792272918774034312262443957500424093632902920829612541327773270016
  | 4 => 1358023984222990724178963792272918774034312262443957500424093632902920866508891128686706688
  | 5 => 1358023984222990724178963792272918774034312262443957500424093632902920866508891137455423488
  | 6 => 1358023984222990724178963792272918774034312262443957500424093632902920866508891137455597568
  | 7 => 1358023984222990724178963792272918774034312262443957500424093632902920866508891137455598208
  | 8 => 1358023984222990724178963792272918774034312262443957500424093632902920866508891137455598240
  | 9 => 1358023984222990724178963792272918774034312262443957500424093632902920866508891137455598248
  | 10 => 1358023984222990724178963792272918774034312262443957500424093632902920866508891137455598248
  | _ => 0

def row (a low : Nat) (f : Nat → Bool) : List Nat → Bool
  | [] => true
  | b :: bs => if a + b < low then true else f (a + b) && row a low f bs

def pairs (low : Nat) (f : Nat → Bool) : List Nat → Bool
  | [] => true
  | a :: as => if a + a < low then true else row a low f (a :: as) && pairs low f as

def bad (r x : Nat) : Bool := decide (floorVal r ≤ x) && (mask r).testBit x

def audit : Nat → Nat → List Nat → Bool
  | 0, x, _ => !(bad 0 x)
  | r+1, x, xs =>
    !(bad (r+1) x) && pairs (max (x+1) (floorVal r)) (fun y => audit r y (y :: xs)) xs

theorem row_ok {a low : Nat} {f : Nat → Bool} {xs : List Nat}
    (hs : xs.Pairwise (· > ·)) (h : row a low f xs = true)
    {b : Nat} (hb : b ∈ xs) (hl : low ≤ a+b) : f (a+b) = true := by
  induction xs with
  | nil => simp at hb
  | cons chainVals cs ih =>
    obtain ⟨ht, hs'⟩ := List.pairwise_cons.mp hs
    have hbc : b ≤ chainVals := by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (ht _ hb)
    rw [row, if_neg (by omega), Bool.and_eq_true] at h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h.1
    · exact ih hs' h.2 hb

theorem pairs_ok {low : Nat} {f : Nat → Bool} {xs : List Nat}
    (hs : xs.Pairwise (· > ·)) (h : pairs low f xs = true)
    {a b : Nat} (ha : a ∈ xs) (hb : b ∈ xs) (hl : low ≤ a+b) : f (a+b) = true := by
  induction xs with
  | nil => simp at ha
  | cons chainVals cs ih =>
    obtain ⟨ht, hs'⟩ := List.pairwise_cons.mp hs
    have top : ∀ z ∈ chainVals :: cs, z ≤ chainVals := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (ht _ hz)
    have hca := top a ha
    have hcb := top b hb
    rw [pairs, if_neg (by omega), Bool.and_eq_true] at h
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact row_ok hs h.1 hb hl
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [Nat.add_comm] at hl ⊢
      exact row_ok hs h.1 ha hl
    · exact ih hs' h.2 ha' hb'

theorem reachable (root : audit 10 1 [1] = true) (x : Nat) (xs : List Nat) (r : Nat)
    (hlen : r + xs.length = 10) (hc : IsAdditionChain (x :: xs).reverse) :
    x < floorVal r ∨ audit r x (x :: xs) = true := by
  induction xs generalizing x r with
  | nil =>
    have e : x = 1 := by simpa using hc.1
    have er : r = 10 := by simpa using hlen
    subst x
    subst r
    exact Or.inr root
  | cons y ys ih =>
    rw [List.reverse_cons] at hc
    have hp := hc.dropLast (by simp)
    have hy : y ∈ (y :: ys).reverse := by simp
    have hxy : y < x :=
      (List.pairwise_append.mp hc.2.1).2.2 _ hy x (List.mem_singleton_self _)
    have hy1 := hp.one_le_of_mem hy
    obtain ⟨a, ha, b, hb, e⟩ := hc.2.2 x (by simp) (by omega)
    have ha1 := hc.one_le_of_mem ha
    have hb1 := hc.one_le_of_mem hb
    have ha' : a ∈ y :: ys := by
      rcases List.mem_append.mp ha with h | h
      · exact List.mem_reverse.mp h
      · have := List.mem_singleton.mp h
        omega
    have hb' : b ∈ y :: ys := by
      rcases List.mem_append.mp hb with h | h
      · exact List.mem_reverse.mp h
      · have := List.mem_singleton.mp h
        omega
    have hs : (y :: ys).Pairwise (· > ·) := List.pairwise_reverse.mp hp.2.1
    have top : ∀ z ∈ y :: ys, z ≤ y := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp hs).1 _ hz)
    have hay := top a ha'
    have hby := top b hb'
    simp only [List.length_cons] at hlen
    by_cases small : x < floorVal r
    · exact Or.inl small
    right
    rcases ih y (r+1) (by omega) hp with h | h
    · rw [floorVal] at h
      omega
    rw [audit, Bool.and_eq_true] at h
    have hl : max (y+1) (floorVal r) ≤ a+b := by omega
    have hnext := pairs_ok hs h.2 ha' hb' hl
    rw [e]
    exact hnext

theorem excluded (root : audit 10 1 [1] = true) {chainVals : List Nat} {n k : Nat}
    (hc : IsAdditionChain chainVals) (hl : chainVals.getLast? = some n)
    (hs : chainVals.length = k+1) (hk : k ≤ 10) : bad (10-k) n = false := by
  obtain ⟨xs, eq⟩ := List.getLast?_eq_some_iff.mp hl
  subst chainVals
  simp only [List.length_append, List.length_cons, List.length_nil] at hs
  have hc' : IsAdditionChain (n :: xs.reverse).reverse := by simpa using hc
  have h := reachable root n xs.reverse (10-k) (by rw [List.length_reverse]; omega) hc'
  rcases h with h | h
  · simp [bad, Nat.not_le.mpr h]
  · cases he : 10-k with
    | zero => rw [he, audit] at h; simpa using h
    | succ r => rw [he, audit, Bool.and_eq_true] at h; simpa using h.1

-- Keep kernel checks of disjoint subtrees in separate declarations.
theorem combine {r x : Nat} {xs : List Nat} (h : bad (r+1) x = false)
    (hp : pairs (max (x+1) (floorVal r)) (fun y => audit r y (y :: xs)) xs = true) :
    audit (r+1) x xs = true := by
  rw [audit, h]
  exact hp

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_32_64 : audit 4 64 [64,32,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_32_48 : audit 4 48 [48,32,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_32_40 : audit 4 40 [40,32,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_32_36 : audit 4 36 [36,32,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_32_34 : audit 4 34 [34,32,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_32_33 : audit 4 33 [33,32,16,8,4,2,1] = true := by decide +kernel

theorem join_1 (f : Nat → Bool)
    (h64 : f 64 = true) (h48 : f 48 = true) (h40 : f 40 = true) (h36 : f 36 = true) (h34 : f 34 = true) (h33 : f 33 = true) :
    pairs 33 f [32,16,8,4,2,1] = true := by
  change ((f 64 && (f 48 && (f 40 && (f 36 && (f 34 && (f 33 && true)))))) && true) = true
  simp only [h64, h48, h40, h36, h34, h33, Bool.true_and]

theorem prefix_2_4_8_16_32 : audit 5 32 [32,16,8,4,2,1] = true :=
  combine (r := 4) (x := 32) (xs := [32,16,8,4,2,1]) (by decide +kernel)
    (join_1 (fun y => audit 4 y (y :: [32,16,8,4,2,1]))
      prefix_2_4_8_16_32_64 prefix_2_4_8_16_32_48 prefix_2_4_8_16_32_40 prefix_2_4_8_16_32_36 prefix_2_4_8_16_32_34 prefix_2_4_8_16_32_33)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_24 : audit 5 24 [24,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_20 : audit 5 20 [20,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_18 : audit 5 18 [18,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_17 : audit 5 17 [17,16,8,4,2,1] = true := by decide +kernel

theorem join_2 (f : Nat → Bool)
    (h32 : f 32 = true) (h24 : f 24 = true) (h20 : f 20 = true) (h18 : f 18 = true) (h17 : f 17 = true) :
    pairs 17 f [16,8,4,2,1] = true := by
  change ((f 32 && (f 24 && (f 20 && (f 18 && (f 17 && true))))) && true) = true
  simp only [h32, h24, h20, h18, h17, Bool.true_and]

theorem prefix_2_4_8_16 : audit 6 16 [16,8,4,2,1] = true :=
  combine (r := 5) (x := 16) (xs := [16,8,4,2,1]) (by decide +kernel)
    (join_2 (fun y => audit 5 y (y :: [16,8,4,2,1]))
      prefix_2_4_8_16_32 prefix_2_4_8_16_24 prefix_2_4_8_16_20 prefix_2_4_8_16_18 prefix_2_4_8_16_17)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_12_24 : audit 5 24 [24,12,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_12_20 : audit 5 20 [20,12,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_12_16 : audit 5 16 [16,12,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_12_14 : audit 5 14 [14,12,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_12_13 : audit 5 13 [13,12,8,4,2,1] = true := by decide +kernel

theorem join_3 (f : Nat → Bool)
    (h24 : f 24 = true) (h20 : f 20 = true) (h16 : f 16 = true) (h14 : f 14 = true) (h13 : f 13 = true) :
    pairs 13 f [12,8,4,2,1] = true := by
  change ((f 24 && (f 20 && (f 16 && (f 14 && (f 13 && true))))) && ((f 16 && true) && true)) = true
  simp only [h24, h20, h16, h14, h13, Bool.true_and]

theorem prefix_2_4_8_12 : audit 6 12 [12,8,4,2,1] = true :=
  combine (r := 5) (x := 12) (xs := [12,8,4,2,1]) (by decide +kernel)
    (join_3 (fun y => audit 5 y (y :: [12,8,4,2,1]))
      prefix_2_4_8_12_24 prefix_2_4_8_12_20 prefix_2_4_8_12_16 prefix_2_4_8_12_14 prefix_2_4_8_12_13)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_10 : audit 6 10 [10,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_9 : audit 6 9 [9,8,4,2,1] = true := by decide +kernel

theorem join_4 (f : Nat → Bool)
    (h16 : f 16 = true) (h12 : f 12 = true) (h10 : f 10 = true) (h9 : f 9 = true) :
    pairs 9 f [8,4,2,1] = true := by
  change ((f 16 && (f 12 && (f 10 && (f 9 && true)))) && true) = true
  simp only [h16, h12, h10, h9, Bool.true_and]

theorem prefix_2_4_8 : audit 7 8 [8,4,2,1] = true :=
  combine (r := 6) (x := 8) (xs := [8,4,2,1]) (by decide +kernel)
    (join_4 (fun y => audit 6 y (y :: [8,4,2,1]))
      prefix_2_4_8_16 prefix_2_4_8_12 prefix_2_4_8_10 prefix_2_4_8_9)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_6_12_24 : audit 5 24 [24,12,6,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_6_12_18 : audit 5 18 [18,12,6,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_6_12_16 : audit 5 16 [16,12,6,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_6_12_14 : audit 5 14 [14,12,6,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_6_12_13 : audit 5 13 [13,12,6,4,2,1] = true := by decide +kernel

theorem join_5 (f : Nat → Bool)
    (h24 : f 24 = true) (h18 : f 18 = true) (h16 : f 16 = true) (h14 : f 14 = true) (h13 : f 13 = true) :
    pairs 13 f [12,6,4,2,1] = true := by
  change ((f 24 && (f 18 && (f 16 && (f 14 && (f 13 && true))))) && true) = true
  simp only [h24, h18, h16, h14, h13, Bool.true_and]

theorem prefix_2_4_6_12 : audit 6 12 [12,6,4,2,1] = true :=
  combine (r := 5) (x := 12) (xs := [12,6,4,2,1]) (by decide +kernel)
    (join_5 (fun y => audit 5 y (y :: [12,6,4,2,1]))
      prefix_2_4_6_12_24 prefix_2_4_6_12_18 prefix_2_4_6_12_16 prefix_2_4_6_12_14 prefix_2_4_6_12_13)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_6_10 : audit 6 10 [10,6,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_6_8 : audit 6 8 [8,6,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_6_7 : audit 6 7 [7,6,4,2,1] = true := by decide +kernel

theorem join_6 (f : Nat → Bool)
    (h12 : f 12 = true) (h10 : f 10 = true) (h8 : f 8 = true) (h7 : f 7 = true) :
    pairs 7 f [6,4,2,1] = true := by
  change ((f 12 && (f 10 && (f 8 && (f 7 && true)))) && ((f 8 && true) && true)) = true
  simp only [h12, h10, h8, h7, Bool.true_and]

theorem prefix_2_4_6 : audit 7 6 [6,4,2,1] = true :=
  combine (r := 6) (x := 6) (xs := [6,4,2,1]) (by decide +kernel)
    (join_6 (fun y => audit 6 y (y :: [6,4,2,1]))
      prefix_2_4_6_12 prefix_2_4_6_10 prefix_2_4_6_8 prefix_2_4_6_7)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_5_10 : audit 6 10 [10,5,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_5_9 : audit 6 9 [9,5,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_5_7 : audit 6 7 [7,5,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_5_6 : audit 6 6 [6,5,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_5_8 : audit 6 8 [8,5,4,2,1] = true := by decide +kernel

theorem join_7 (f : Nat → Bool)
    (h10 : f 10 = true) (h9 : f 9 = true) (h7 : f 7 = true) (h6 : f 6 = true) (h8 : f 8 = true) :
    pairs 6 f [5,4,2,1] = true := by
  change ((f 10 && (f 9 && (f 7 && (f 6 && true)))) && ((f 8 && (f 6 && true)) && true)) = true
  simp only [h10, h9, h7, h6, h8, Bool.true_and]

theorem prefix_2_4_5 : audit 7 5 [5,4,2,1] = true :=
  combine (r := 6) (x := 5) (xs := [5,4,2,1]) (by decide +kernel)
    (join_7 (fun y => audit 6 y (y :: [5,4,2,1]))
      prefix_2_4_5_10 prefix_2_4_5_9 prefix_2_4_5_7 prefix_2_4_5_6 prefix_2_4_5_8)

theorem join_8 (f : Nat → Bool)
    (h8 : f 8 = true) (h6 : f 6 = true) (h5 : f 5 = true) :
    pairs 5 f [4,2,1] = true := by
  change ((f 8 && (f 6 && (f 5 && true))) && true) = true
  simp only [h8, h6, h5, Bool.true_and]

theorem prefix_2_4 : audit 8 4 [4,2,1] = true :=
  combine (r := 7) (x := 4) (xs := [4,2,1]) (by decide +kernel)
    (join_8 (fun y => audit 7 y (y :: [4,2,1]))
      prefix_2_4_8 prefix_2_4_6 prefix_2_4_5)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_3_6_12 : audit 6 12 [12,6,3,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_3_6_9 : audit 6 9 [9,6,3,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_3_6_8 : audit 6 8 [8,6,3,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_3_6_7 : audit 6 7 [7,6,3,2,1] = true := by decide +kernel

theorem join_9 (f : Nat → Bool)
    (h12 : f 12 = true) (h9 : f 9 = true) (h8 : f 8 = true) (h7 : f 7 = true) :
    pairs 7 f [6,3,2,1] = true := by
  change ((f 12 && (f 9 && (f 8 && (f 7 && true)))) && true) = true
  simp only [h12, h9, h8, h7, Bool.true_and]

theorem prefix_2_3_6 : audit 7 6 [6,3,2,1] = true :=
  combine (r := 6) (x := 6) (xs := [6,3,2,1]) (by decide +kernel)
    (join_9 (fun y => audit 6 y (y :: [6,3,2,1]))
      prefix_2_3_6_12 prefix_2_3_6_9 prefix_2_3_6_8 prefix_2_3_6_7)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_3_5 : audit 7 5 [5,3,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_3_4 : audit 7 4 [4,3,2,1] = true := by decide +kernel

theorem join_10 (f : Nat → Bool)
    (h6 : f 6 = true) (h5 : f 5 = true) (h4 : f 4 = true) :
    pairs 4 f [3,2,1] = true := by
  change ((f 6 && (f 5 && (f 4 && true))) && ((f 4 && true) && true)) = true
  simp only [h6, h5, h4, Bool.true_and]

theorem prefix_2_3 : audit 8 3 [3,2,1] = true :=
  combine (r := 7) (x := 3) (xs := [3,2,1]) (by decide +kernel)
    (join_10 (fun y => audit 7 y (y :: [3,2,1]))
      prefix_2_3_6 prefix_2_3_5 prefix_2_3_4)

theorem join_11 (f : Nat → Bool)
    (h4 : f 4 = true) (h3 : f 3 = true) :
    pairs 3 f [2,1] = true := by
  change ((f 4 && (f 3 && true)) && true) = true
  simp only [h4, h3, Bool.true_and]

theorem prefix_2 : audit 9 2 [2,1] = true :=
  combine (r := 8) (x := 2) (xs := [2,1]) (by decide +kernel)
    (join_11 (fun y => audit 8 y (y :: [2,1]))
      prefix_2_4 prefix_2_3)

theorem join_12 (f : Nat → Bool)
    (h2 : f 2 = true) :
    pairs 2 f [1] = true := by
  change ((f 2 && true) && true) = true
  simp only [h2, Bool.true_and]

theorem checked : audit 10 1 [1] = true :=
  combine (r := 9) (x := 1) (xs := [1]) (by decide +kernel)
    (join_12 (fun y => audit 9 y (y :: [1]))
      prefix_2)

def links (pool : List Nat) : List Nat → Bool
  | x :: y :: zs =>
    (decide (x < y) && decide (y - x ∈ pool)) && links pool (y :: zs)
  | _ => true

def certify (n : Nat) (chainVals : List Nat) : Bool :=
  (((decide (chainVals.head? = some 1) && decide (chainVals.getLast? = some n)) &&
      decide (chainVals.length ≤ 12)) && links chainVals chainVals) &&
    (List.range (chainVals.length - 1)).all (fun k => bad (10-k) n)

def tableOK (i : Nat) : List (List Nat) → Bool
  | [] => true
  | chainVals :: cs => certify (i+i+1) chainVals && tableOK (i+1) cs

theorem links_sound {pool chainVals : List Nat} (h : links pool chainVals = true) :
    chainVals.Pairwise (· < ·) ∧
    (∀ z ∈ chainVals, chainVals.head? ≠ some z → ∃ a ∈ chainVals, ∃ b ∈ pool, z = a + b) ∧
    (∀ (i : Nat) (hi : i + 1 < chainVals.length), ∃ j ∈ pool, chainVals[i+1] = chainVals[i] + j) := by
  induction chainVals with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨by simp, ?_, ?_⟩
      · simp
      · intro i hi
        simp at hi
    | cons y ys =>
      simp only [links, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hlt, hm⟩, htail⟩ := h
      obtain ⟨hp, hs, hi⟩ := ih htail
      have step : ∃ j ∈ pool, y = x + j := ⟨y - x, hm, by omega⟩
      refine ⟨List.pairwise_cons.mpr ⟨?_, hp⟩, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hlt
        · exact Nat.lt_trans hlt ((List.pairwise_cons.mp hp).1 z hz)
      · intro z hz hne
        rcases List.mem_cons.mp hz with rfl | hz
        · exact False.elim (hne rfl)
        by_cases he : y = z
        · subst z
          exact ⟨x, List.mem_cons_self .., step⟩
        obtain ⟨a, ha, e⟩ := hs z hz (by simpa using he)
        exact ⟨a, List.mem_cons_of_mem _ ha, e⟩
      · intro i hi'
        cases i with
        | zero => exact step
        | succ i =>
          have ht : i+1 < (y :: ys).length := Nat.lt_of_succ_lt_succ hi'
          exact hi i ht

theorem certificate_at {cs : List (List Nat)} {i j : Nat}
    (h : tableOK i cs = true) (hle : i ≤ j) (hlt : j < i + cs.length) :
    ∃ chainVals, certify (j+j+1) chainVals = true := by
  induction cs generalizing i with
  | nil => simp at hlt; omega
  | cons chainVals cs ih =>
    rw [tableOK, Bool.and_eq_true] at h
    by_cases he : i = j
    · subst j
      exact ⟨chainVals, h.1⟩
    rw [List.length_cons] at hlt
    exact ih h.2 (by omega) (by omega)

set_option maxHeartbeats 600000 in
theorem shortest (root : audit 10 1 [1] = true) {n : Nat} {chainVals : List Nat}
    (h : certify n chainVals = true) :
    IsAdditionChain chainVals ∧ chainVals.getLast? = some n ∧
    (∀ (i : Nat) (hi : i + 1 < chainVals.length), ∃ j ∈ chainVals, chainVals[i+1] = chainVals[i] + j) ∧
    (∀ d : List Nat, IsAdditionChain d → d.getLast? = some n → chainVals.length ≤ d.length) := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hhead, hend⟩, hlen⟩, hlinks⟩, hm⟩ := h
  obtain ⟨hp, hs, hi⟩ := links_sound hlinks
  refine ⟨⟨hhead, hp, ?_⟩, hend, hi, ?_⟩
  · intro z hz hne
    exact hs z hz (by rw [hhead]; intro e; exact hne (Option.some.inj e).symm)
  · intro d hd hdlast
    have hpos : 0 < d.length := by
      cases d with
      | nil => simp at hdlast
      | cons => simp
    by_cases hle : chainVals.length ≤ d.length
    · exact hle
    have hb := List.all_eq_true.mp hm (d.length - 1) (List.mem_range.mpr (by omega))
    have no := excluded root hd hdlast (k := d.length - 1) (by omega) (by omega)
    rw [no] at hb
    cases hb

def witnesses : List (List Nat) := [
  [1],
  [1,2,3],
  [1,2,4,5],
  [1,2,4,6,7],
  [1,2,4,8,9],
  [1,2,4,8,10,11],
  [1,2,4,8,12,13],
  [1,2,4,5,10,15],
  [1,2,4,8,16,17],
  [1,2,4,8,16,18,19],
  [1,2,4,8,16,20,21],
  [1,2,4,5,9,18,23],
  [1,2,4,8,16,24,25],
  [1,2,4,8,9,18,27],
  [1,2,4,8,16,24,28,29],
  [1,2,4,8,10,20,30,31],
  [1,2,4,8,16,32,33],
  [1,2,4,8,16,32,34,35],
  [1,2,4,8,16,32,36,37],
  [1,2,4,8,12,13,26,39],
  [1,2,4,8,16,32,40,41],
  [1,2,4,8,9,17,34,43],
  [1,2,4,8,9,18,36,45],
  [1,2,4,8,12,13,26,39,47],
  [1,2,4,8,16,32,48,49],
  [1,2,4,8,16,17,34,51],
  [1,2,4,8,16,32,48,52,53],
  [1,2,4,8,16,18,36,54,55],
  [1,2,4,8,16,32,48,56,57],
  [1,2,4,8,16,17,34,51,59],
  [1,2,4,8,16,20,40,60,61],
  [1,2,4,8,16,20,21,42,63],
  [1,2,4,8,16,32,64,65],
  [1,2,4,8,16,32,64,66,67],
  [1,2,4,8,16,32,64,68,69],
  [1,2,4,8,16,32,64,68,70,71],
  [1,2,4,8,16,32,64,72,73],
  [1,2,4,8,16,24,25,50,75],
  [1,2,4,8,9,17,34,68,77],
  [1,2,4,8,16,24,26,52,78,79],
  [1,2,4,8,16,32,64,80,81],
  [1,2,4,8,16,17,33,66,83],
  [1,2,4,8,16,17,34,68,85],
  [1,2,4,8,16,24,28,29,58,87],
  [1,2,4,8,16,32,64,80,88,89],
  [1,2,4,8,16,24,25,50,75,91],
  [1,2,4,8,16,20,36,72,92,93],
  [1,2,4,8,16,20,21,37,74,95],
  [1,2,4,8,16,32,64,96,97],
  [1,2,4,8,16,32,33,66,99],
  [1,2,4,8,16,32,64,96,100,101],
  [1,2,4,8,16,32,34,68,102,103],
  [1,2,4,8,16,32,64,96,104,105],
  [1,2,4,8,16,32,33,66,99,107],
  [1,2,4,8,16,32,36,72,108,109],
  [1,2,4,8,16,32,36,37,74,111],
  [1,2,4,8,16,32,64,96,112,113],
  [1,2,4,8,16,32,33,66,99,115],
  [1,2,4,8,16,17,34,50,100,117],
  [1,2,4,8,16,17,34,68,102,119],
  [1,2,4,8,16,32,40,80,120,121],
  [1,2,4,8,16,32,40,41,82,123],
  [1,2,4,8,16,24,25,50,100,125],
  [1,2,4,8,16,32,40,42,84,126,127],
  [1,2,4,8,16,32,64,128,129],
  [1,2,4,8,16,32,64,128,130,131],
  [1,2,4,8,16,32,64,128,132,133],
  [1,2,4,8,9,18,36,45,90,135],
  [1,2,4,8,16,32,64,128,136,137],
  [1,2,4,8,16,32,64,128,136,138,139],
  [1,2,4,8,16,32,64,128,136,140,141],
  [1,2,4,8,16,32,36,37,74,111,143],
  [1,2,4,8,16,32,64,128,144,145],
  [1,2,4,8,16,32,48,49,98,147],
  [1,2,4,8,16,17,33,66,132,149],
  [1,2,4,8,16,32,48,50,100,150,151],
  [1,2,4,8,16,17,34,68,136,153],
  [1,2,4,8,16,32,48,49,98,147,155],
  [1,2,4,8,16,32,48,52,104,156,157],
  [1,2,4,8,16,32,48,52,53,106,159],
  [1,2,4,8,16,32,64,128,160,161],
  [1,2,4,8,16,32,33,65,130,163],
  [1,2,4,8,16,32,33,66,132,165],
  [1,2,4,8,16,32,34,66,132,166,167],
  [1,2,4,8,16,32,64,128,160,168,169],
  [1,2,4,8,16,32,48,56,57,114,171],
  [1,2,4,8,16,32,36,68,136,172,173],
  [1,2,4,8,16,32,36,37,69,138,175],
  [1,2,4,8,16,32,64,128,160,176,177],
  [1,2,4,8,16,32,48,49,98,147,179],
  [1,2,4,8,16,32,36,72,144,180,181],
  [1,2,4,8,16,32,36,37,73,146,183],
  [1,2,4,8,16,32,40,72,144,184,185],
  [1,2,4,8,16,32,40,41,73,146,187],
  [1,2,4,8,16,32,33,41,74,148,189],
  [1,2,4,8,16,32,48,52,53,106,159,191],
  [1,2,4,8,16,32,64,128,192,193],
  [1,2,4,8,16,32,64,65,130,195],
  [1,2,4,8,16,32,64,128,192,196,197],
  [1,2,4,8,16,32,64,66,132,198,199],
  [1,2,4,8,16,32,64,128,192,200,201],
  [1,2,4,8,16,32,64,65,130,195,203],
  [1,2,4,8,16,32,64,68,136,204,205],
  [1,2,4,8,16,32,64,68,69,138,207],
  [1,2,4,8,16,32,64,128,192,208,209],
  [1,2,4,8,16,32,64,65,130,195,211],
  [1,2,4,8,16,32,33,49,82,164,213],
  [1,2,4,8,16,17,33,66,132,198,215],
  [1,2,4,8,16,32,64,72,144,216,217],
  [1,2,4,8,16,32,64,72,73,146,219],
  [1,2,4,8,16,24,25,49,98,196,221],
  [1,2,4,8,16,32,64,72,74,148,222,223],
  [1,2,4,8,16,32,64,128,192,224,225],
  [1,2,4,8,16,32,64,65,130,195,227],
  [1,2,4,8,16,32,33,66,98,196,229],
  [1,2,4,8,16,32,33,66,132,198,231],
  [1,2,4,8,16,17,33,50,100,200,233],
  [1,2,4,8,16,32,64,72,73,146,219,235],
  [1,2,4,8,16,32,64,68,136,204,236,237],
  [1,2,4,8,16,32,64,68,69,138,207,239],
  [1,2,4,8,16,32,64,80,160,240,241],
  [1,2,4,8,16,32,64,80,81,162,243],
  [1,2,4,8,16,32,48,49,98,196,245],
  [1,2,4,8,16,32,64,80,82,164,246,247],
  [1,2,4,8,16,17,33,66,83,166,249],
  [1,2,4,8,16,32,64,80,81,162,243,251],
  [1,2,4,8,16,32,64,80,84,168,252,253],
  [1,2,4,8,16,17,34,68,85,170,255],
  [1,2,4,8,16,32,64,128,256,257],
  [1,2,4,8,16,32,64,128,256,258,259],
  [1,2,4,8,16,32,64,128,256,260,261],
  [1,2,4,8,16,32,64,128,256,260,262,263],
  [1,2,4,8,16,32,64,128,256,264,265],
  [1,2,4,8,16,32,64,128,256,264,266,267],
  [1,2,4,8,16,32,64,128,256,264,268,269],
  [1,2,4,8,16,32,64,68,69,138,207,271],
  [1,2,4,8,16,32,64,128,256,272,273],
  [1,2,4,8,16,32,64,128,256,272,274,275],
  [1,2,4,8,16,32,64,128,256,272,276,277],
  [1,2,4,8,16,32,36,68,69,105,210,279],
  [1,2,4,8,16,17,33,66,132,264,281],
  [1,2,4,8,16,32,64,72,73,146,219,283],
  [1,2,4,8,16,32,48,56,57,114,228,285],
  [1,2,4,8,16,32,40,41,82,164,246,287],
  [1,2,4,8,16,32,64,128,256,288,289],
  [1,2,4,8,16,32,64,96,97,194,291],
  [1,2,4,8,16,32,33,65,130,260,293],
  [1,2,4,8,16,32,64,96,98,196,294,295],
  [1,2,4,8,16,32,33,66,132,264,297],
  [1,2,4,8,16,32,64,96,97,194,291,299]]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem tableChecked : tableOK 0 witnesses = true ∧ witnesses.length = 150 := by
  decide +kernel

theorem best (root : audit 10 1 [1] = true) {n : Nat} (hn : n ≤ 300)
    (ho : ∃ t, n = t+t+1) :
    ∃ chainVals : List Nat, IsAdditionChain chainVals ∧ chainVals.getLast? = some n ∧
    (∀ (i : Nat) (hi : i + 1 < chainVals.length), ∃ j ∈ chainVals, chainVals[i+1] = chainVals[i] + j) ∧
    (∀ d : List Nat, IsAdditionChain d → d.getLast? = some n → chainVals.length ≤ d.length) := by
  obtain ⟨i, rfl⟩ := ho
  obtain ⟨hok, hlen⟩ := tableChecked
  obtain ⟨chainVals, hc⟩ := certificate_at (j := i) hok (Nat.zero_le _) (by omega)
  exact ⟨chainVals, shortest root hc⟩

-- Use the entries of the star chain as consecutive anchors. The
-- differences telescope by @pRizz's lemma in the parent reduction.
set_option maxHeartbeats 700000 in
theorem schedule {n : Nat} {chainVals : List Nat} (hc : IsAdditionChain chainVals)
    (hl : chainVals.getLast? = some n) (hlen : chainVals.length = additionChainLength n + 1)
    (hs : ∀ (i : Nat) (hi : i + 1 < chainVals.length), ∃ j ∈ chainVals, chainVals[i+1] = chainVals[i] + j) :
    ∃ (E : Finset Nat) (r : Nat) (a t : Nat → Nat),
      1 ∈ E ∧ n ∈ E ∧ E.card = additionChainLength n + 1 ∧
      (∀ i < r, 0 < a i ∧ a i ∈ E) ∧
      (∀ e ∈ E, 1 < e → ∃ i < r, ∃ b ∈ E, 0 < b ∧ b ≤ t i ∧ e = a i + b) ∧
      (∑ i ∈ Finset.range r, t i) ≤ n - 1 := by
  let r := chainVals.length - 1
  let a := fun i : Nat => chainVals[i]?.getD 0
  have hr : r + 1 = chainVals.length := by unfold r; omega
  have nth (i : Nat) (hi : i < chainVals.length) : a i = chainVals[i] := by
    have e : chainVals[i]? = some chainVals[i] := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
    exact congrArg (fun o : Option Nat => o.getD 0) e
  have first : a 0 = 1 := by
    have h := hc.1
    rw [List.head?_eq_getElem?] at h
    exact congrArg (fun o : Option Nat => o.getD 0) h
  have last : a r = n := by
    rw [List.getLast?_eq_getElem?] at hl
    exact congrArg (fun o : Option Nat => o.getD 0) hl
  have at_mem (i : Nat) (hi : i ≤ r) : a i ∈ chainVals := by
    have h : i < chainVals.length := by omega
    rw [nth i h]
    exact List.getElem_mem h
  have move (i : Nat) (hi : i < r) : ∃ b ∈ chainVals, a (i+1) = a i + b := by
    obtain ⟨b, hb, e⟩ := hs i (by omega)
    refine ⟨b, hb, ?_⟩
    rw [nth (i+1) (by omega), nth i (by omega)]
    exact e
  have mono : ∀ i < r, a i ≤ a (i+1) := by
    intro i hi
    obtain ⟨b, _, e⟩ := move i hi
    omega
  refine ⟨chainVals.toFinset, r, a, fun i => a (i+1) - a i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := at_mem 0 (Nat.zero_le _)
    rw [first] at h
    exact List.mem_toFinset.mpr h
  · exact List.mem_toFinset.mpr (List.mem_of_getLast? hl)
  · rw [List.toFinset_card_of_nodup (hc.2.1.imp ne_of_lt)]
    exact hlen
  · intro i hi
    have h := at_mem i (Nat.le_of_lt hi)
    exact ⟨hc.one_le_of_mem h, List.mem_toFinset.mpr h⟩
  · intro e he he1
    obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp he)
    have heq : a i = e := (nth i hi).trans hie
    cases i with
    | zero => omega
    | succ i =>
      have hir : i < r := by omega
      obtain ⟨b, hb, he'⟩ := move i hir
      have hbnd : b ≤ a (i+1) - a i := by omega
      exact ⟨i, hir, b, List.mem_toFinset.mpr hb, hc.one_le_of_mem hb, hbnd, by omega⟩
  · have h := OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R2.telescoping_budget r a mono
    rw [first, last] at h
    have bound : (∑ i ∈ Finset.range r, (a (i+1) - a i)) ≤ n - 1 := by omega
    exact bound

end OddSchedule

theorem OMA.solution : OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro n _ hn ho hno
  obtain ⟨t, ht⟩ := ho
  obtain ⟨chainVals, hc, hl, hs, hmin⟩ := OddSchedule.best OddSchedule.checked hn ⟨t, by omega⟩
  have hcpos : chainVals.length = (chainVals.length - 1) + 1 := by
    cases chainVals with
    | nil => simp at hl
    | cons => simp
  have hu := additionChainLength_le chainVals hc hl hcpos
  have hopt : ∃ d : List Nat, IsAdditionChain d ∧ d.getLast? = some n ∧
      d.length = additionChainLength n + 1 :=
    Nat.sInf_mem (additionChainSteps_nonempty chainVals hc hl hcpos)
  obtain ⟨d, hd, he, hdlen⟩ := hopt
  have hlower := hmin d hd he
  exact False.elim (hno (OddSchedule.schedule hc hl (by omega) hs))
