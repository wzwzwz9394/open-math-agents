import OMAReductions.R_ScholzConjecture_scholz_conjecture_R1_H2_R2_H2_R1

-- Credit: @damred

/-
Compare a witness chain for m against all possible chains to 2*m.
Except for m = 191 the latter must be strictly longer. In the exceptional
case the lower bound is eleven additions, attained by a star chain.

For a prefix with r steps left, bit x in mask r flags endpoints x which
would violate a lower bound. The witness table verifies coverage of all
required lengths. A prefix below floorVal cannot reach a flagged endpoint
even by doubling at every step. Both checks use kernel reduction.
-/

namespace EvenSchedule

def floorVal : Nat → Nat
  | 0 => 446
  | r+1 => (floorVal r + 1) / 2

def mask : Nat → Nat
  | 0 => 1041431235942564974700200428689820834959175462629053029045499927251402752271318900057808489760124070713379210665607597735038499586247725264676585221211980872293116416736102885359616
  | 1 => 5532687177844255747325030779536153499796515893127950004039850867099594936992081572852740030231428716711001338915454393830500649685795162253306405769553470012983939615735219329433600
  | 2 => 5532687425174657278016543804847073604740664543415890868455030312068769255095089671594966261071145840899540886985371473157544237267026104968695137898668447823387766511625458902106112
  | 3 => 5532687425174657278016543818254881534683261642989915866660876439587537081883877528532942731929471725717481390059163736047763686680470164297866391686205341968671525556221441055129600
  | 4 => 5532687425174657278016543818254881534683261642989915866660876439587537081883877528532942731929471725717597182148401052243193534767215700410515492829784951414908227948868977341497344
  | 5 => 5532687425174657278016543818254881534683261642989915866660876439587537081883877528532942731929471725717597182148401052243193534767215700410515833112151951582748223957508606207721472
  | 6 => 5532687425174657278016543818254881534683261642989915866660876439587537081883877528532942731929471725717597182148401052243193534767215700410515833112151951582748242404535341718437888
  | 7 => 5532687425174657278016543818254881534683261642989915866660876439587537081883877528532942731929471725717597182148401052243193534767215700410515833112151951582748242404535346031509504
  | 8 => 5532687425174657278016543818254881534683261642989915866660876439587537081883877528532942731929471725717597182148401052243193534767215700410515833112151951582748242404535346031580160
  | 9 => 5532687425174657278016543818254881534683261642989915866660876439587537081883877528532942731929471725717597182148401052243193534767215700410515833112151951582748242404535346031580480
  | 10 => 5532687425174657278016543818254881534683261642989915866660876439587537081883877528532942731929471725717597182148401052243193534767215700410515833112151951582748242404535346031580496
  | 11 => 5532687425174657278016543818254881534683261642989915866660876439587537081883877528532942731929471725717597182148401052243193534767215700410515833112151951582748242404535346031580500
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

theorem reachable (root : audit 11 1 [1] = true) (x : Nat) (xs : List Nat) (r : Nat)
    (hlen : r + xs.length = 11) (hc : IsAdditionChain (x :: xs).reverse) :
    x < floorVal r ∨ audit r x (x :: xs) = true := by
  induction xs generalizing x r with
  | nil =>
    have e : x = 1 := by simpa using hc.1
    have er : r = 11 := by simpa using hlen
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

theorem excluded (root : audit 11 1 [1] = true) {chainVals : List Nat} {n k : Nat}
    (hc : IsAdditionChain chainVals) (hl : chainVals.getLast? = some n)
    (hs : chainVals.length = k+1) (hk : k ≤ 11) : bad (11-k) n = false := by
  obtain ⟨xs, eq⟩ := List.getLast?_eq_some_iff.mp hl
  subst chainVals
  simp only [List.length_append, List.length_cons, List.length_nil] at hs
  have hc' : IsAdditionChain (n :: xs.reverse).reverse := by simpa using hc
  have h := reachable root n xs.reverse (11-k) (by rw [List.length_reverse]; omega) hc'
  rcases h with h | h
  · simp [bad, Nat.not_le.mpr h]
  · cases he : 11-k with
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
theorem prefix_2_4_8_16_32_64 : audit 5 64 [64,32,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_32_48 : audit 5 48 [48,32,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_32_40 : audit 5 40 [40,32,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_32_36 : audit 5 36 [36,32,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_32_34 : audit 5 34 [34,32,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_32_33 : audit 5 33 [33,32,16,8,4,2,1] = true := by decide +kernel

theorem join_1 (f : Nat → Bool)
    (h64 : f 64 = true) (h48 : f 48 = true) (h40 : f 40 = true) (h36 : f 36 = true) (h34 : f 34 = true) (h33 : f 33 = true) :
    pairs 33 f [32,16,8,4,2,1] = true := by
  change ((f 64 && (f 48 && (f 40 && (f 36 && (f 34 && (f 33 && true)))))) && true) = true
  simp only [h64, h48, h40, h36, h34, h33, Bool.true_and]

theorem prefix_2_4_8_16_32 : audit 6 32 [32,16,8,4,2,1] = true :=
  combine (r := 5) (x := 32) (xs := [32,16,8,4,2,1]) (by decide +kernel)
    (join_1 (fun y => audit 5 y (y :: [32,16,8,4,2,1]))
      prefix_2_4_8_16_32_64 prefix_2_4_8_16_32_48 prefix_2_4_8_16_32_40 prefix_2_4_8_16_32_36 prefix_2_4_8_16_32_34 prefix_2_4_8_16_32_33)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_24 : audit 6 24 [24,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_20 : audit 6 20 [20,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_18 : audit 6 18 [18,16,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_16_17 : audit 6 17 [17,16,8,4,2,1] = true := by decide +kernel

theorem join_2 (f : Nat → Bool)
    (h32 : f 32 = true) (h24 : f 24 = true) (h20 : f 20 = true) (h18 : f 18 = true) (h17 : f 17 = true) :
    pairs 17 f [16,8,4,2,1] = true := by
  change ((f 32 && (f 24 && (f 20 && (f 18 && (f 17 && true))))) && true) = true
  simp only [h32, h24, h20, h18, h17, Bool.true_and]

theorem prefix_2_4_8_16 : audit 7 16 [16,8,4,2,1] = true :=
  combine (r := 6) (x := 16) (xs := [16,8,4,2,1]) (by decide +kernel)
    (join_2 (fun y => audit 6 y (y :: [16,8,4,2,1]))
      prefix_2_4_8_16_32 prefix_2_4_8_16_24 prefix_2_4_8_16_20 prefix_2_4_8_16_18 prefix_2_4_8_16_17)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_12 : audit 7 12 [12,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_10 : audit 7 10 [10,8,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_8_9 : audit 7 9 [9,8,4,2,1] = true := by decide +kernel

theorem join_3 (f : Nat → Bool)
    (h16 : f 16 = true) (h12 : f 12 = true) (h10 : f 10 = true) (h9 : f 9 = true) :
    pairs 9 f [8,4,2,1] = true := by
  change ((f 16 && (f 12 && (f 10 && (f 9 && true)))) && true) = true
  simp only [h16, h12, h10, h9, Bool.true_and]

theorem prefix_2_4_8 : audit 8 8 [8,4,2,1] = true :=
  combine (r := 7) (x := 8) (xs := [8,4,2,1]) (by decide +kernel)
    (join_3 (fun y => audit 7 y (y :: [8,4,2,1]))
      prefix_2_4_8_16 prefix_2_4_8_12 prefix_2_4_8_10 prefix_2_4_8_9)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_6_12 : audit 7 12 [12,6,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_6_10 : audit 7 10 [10,6,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_6_8 : audit 7 8 [8,6,4,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_6_7 : audit 7 7 [7,6,4,2,1] = true := by decide +kernel

theorem join_4 (f : Nat → Bool)
    (h12 : f 12 = true) (h10 : f 10 = true) (h8 : f 8 = true) (h7 : f 7 = true) :
    pairs 7 f [6,4,2,1] = true := by
  change ((f 12 && (f 10 && (f 8 && (f 7 && true)))) && ((f 8 && true) && true)) = true
  simp only [h12, h10, h8, h7, Bool.true_and]

theorem prefix_2_4_6 : audit 8 6 [6,4,2,1] = true :=
  combine (r := 7) (x := 6) (xs := [6,4,2,1]) (by decide +kernel)
    (join_4 (fun y => audit 7 y (y :: [6,4,2,1]))
      prefix_2_4_6_12 prefix_2_4_6_10 prefix_2_4_6_8 prefix_2_4_6_7)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_4_5 : audit 8 5 [5,4,2,1] = true := by decide +kernel

theorem join_5 (f : Nat → Bool)
    (h8 : f 8 = true) (h6 : f 6 = true) (h5 : f 5 = true) :
    pairs 5 f [4,2,1] = true := by
  change ((f 8 && (f 6 && (f 5 && true))) && true) = true
  simp only [h8, h6, h5, Bool.true_and]

theorem prefix_2_4 : audit 9 4 [4,2,1] = true :=
  combine (r := 8) (x := 4) (xs := [4,2,1]) (by decide +kernel)
    (join_5 (fun y => audit 8 y (y :: [4,2,1]))
      prefix_2_4_8 prefix_2_4_6 prefix_2_4_5)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_3_6_12 : audit 7 12 [12,6,3,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_3_6_9 : audit 7 9 [9,6,3,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_3_6_8 : audit 7 8 [8,6,3,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_3_6_7 : audit 7 7 [7,6,3,2,1] = true := by decide +kernel

theorem join_6 (f : Nat → Bool)
    (h12 : f 12 = true) (h9 : f 9 = true) (h8 : f 8 = true) (h7 : f 7 = true) :
    pairs 7 f [6,3,2,1] = true := by
  change ((f 12 && (f 9 && (f 8 && (f 7 && true)))) && true) = true
  simp only [h12, h9, h8, h7, Bool.true_and]

theorem prefix_2_3_6 : audit 8 6 [6,3,2,1] = true :=
  combine (r := 7) (x := 6) (xs := [6,3,2,1]) (by decide +kernel)
    (join_6 (fun y => audit 7 y (y :: [6,3,2,1]))
      prefix_2_3_6_12 prefix_2_3_6_9 prefix_2_3_6_8 prefix_2_3_6_7)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_3_5 : audit 8 5 [5,3,2,1] = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem prefix_2_3_4 : audit 8 4 [4,3,2,1] = true := by decide +kernel

theorem join_7 (f : Nat → Bool)
    (h6 : f 6 = true) (h5 : f 5 = true) (h4 : f 4 = true) :
    pairs 4 f [3,2,1] = true := by
  change ((f 6 && (f 5 && (f 4 && true))) && ((f 4 && true) && true)) = true
  simp only [h6, h5, h4, Bool.true_and]

theorem prefix_2_3 : audit 9 3 [3,2,1] = true :=
  combine (r := 8) (x := 3) (xs := [3,2,1]) (by decide +kernel)
    (join_7 (fun y => audit 8 y (y :: [3,2,1]))
      prefix_2_3_6 prefix_2_3_5 prefix_2_3_4)

theorem join_8 (f : Nat → Bool)
    (h4 : f 4 = true) (h3 : f 3 = true) :
    pairs 3 f [2,1] = true := by
  change ((f 4 && (f 3 && true)) && true) = true
  simp only [h4, h3, Bool.true_and]

theorem prefix_2 : audit 10 2 [2,1] = true :=
  combine (r := 9) (x := 2) (xs := [2,1]) (by decide +kernel)
    (join_8 (fun y => audit 9 y (y :: [2,1]))
      prefix_2_4 prefix_2_3)

theorem join_9 (f : Nat → Bool)
    (h2 : f 2 = true) :
    pairs 2 f [1] = true := by
  change ((f 2 && true) && true) = true
  simp only [h2, Bool.true_and]

theorem checked : audit 11 1 [1] = true :=
  combine (r := 10) (x := 1) (xs := [1]) (by decide +kernel)
    (join_9 (fun y => audit 10 y (y :: [1]))
      prefix_2)

def links (pool : List Nat) : List Nat → Bool
  | x :: y :: zs =>
    (decide (x < y) && decide (y - x ∈ pool)) && links pool (y :: zs)
  | _ => true

def need (n : Nat) (chainVals : List Nat) : Nat := if n = 191 then 11 else chainVals.length

def certify (n : Nat) (chainVals : List Nat) : Bool :=
  (((decide (chainVals.head? = some 1) && decide (chainVals.getLast? = some n)) &&
      decide (chainVals.length ≤ 12)) && links chainVals chainVals) &&
    (List.range (need n chainVals)).all (fun k => bad (11-k) (2*n))

def tableOK (i : Nat) : List (List Nat) → Bool
  | [] => true
  | chainVals :: cs => certify i chainVals && tableOK (i+1) cs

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
    ∃ chainVals, certify j chainVals = true := by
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
theorem lower (root : audit 11 1 [1] = true) {m : Nat} {chainVals : List Nat}
    (h : certify m chainVals = true) :
    IsAdditionChain chainVals ∧ chainVals.getLast? = some m ∧
    (∀ d : List Nat, IsAdditionChain d → d.getLast? = some (2*m) → need m chainVals ≤ d.length - 1) := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hhead, hend⟩, hlen⟩, hlinks⟩, hm⟩ := h
  obtain ⟨hp, hs, _⟩ := links_sound hlinks
  refine ⟨⟨hhead, hp, ?_⟩, hend, ?_⟩
  · intro z hz hne
    exact hs z hz (by rw [hhead]; intro e; exact hne (Option.some.inj e).symm)
  · intro d hd hdlast
    have hpos : 0 < d.length := by
      cases d with
      | nil => simp at hdlast
      | cons => simp
    by_cases hle : need m chainVals ≤ d.length - 1
    · exact hle
    have hbnd : need m chainVals ≤ 12 := by
      unfold need
      split <;> omega
    have hb := List.all_eq_true.mp hm (d.length - 1) (List.mem_range.mpr (by omega))
    have no := excluded root hd hdlast (k := d.length - 1) (by omega) (by omega)
    rw [no] at hb
    cases hb

theorem twice {chainVals : List Nat} {m : Nat} (hm : 0 < m)
    (hc : IsAdditionChain chainVals) (hl : chainVals.getLast? = some m) :
    IsAdditionChain (chainVals ++ [2*m]) := by
  obtain ⟨ds, he⟩ := List.getLast?_eq_some_iff.mp hl
  subst chainVals
  have top : ∀ a ∈ ds ++ [m], a < 2*m := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · have := (List.pairwise_append.mp hc.2.1).2.2 _ h _ (List.mem_singleton_self m)
      omega
    · have := List.mem_singleton.mp h
      omega
  refine ⟨?_, List.pairwise_append.mpr ⟨hc.2.1, by simp, ?_⟩, ?_⟩
  · cases ds with
    | nil =>
      have : m = 1 := by simpa using hc.1
      simp [this]
    | cons => simpa using hc.1
  · intro a ha b hb
    rw [List.mem_singleton.mp hb]
    exact top _ ha
  · intro x hx h1
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨a, ha, b, hb, e⟩ := hc.2.2 _ hx h1
      exact ⟨a, List.mem_append_left _ ha, b, List.mem_append_left _ hb, e⟩
    · have := List.mem_singleton.mp hx
      exact ⟨m, by simp, m, by simp, by omega⟩

def witnesses : List (List Nat) := [
  [1],
  [1,2],
  [1,2,3],
  [1,2,4],
  [1,2,4,5],
  [1,2,4,6],
  [1,2,4,6,7],
  [1,2,4,8],
  [1,2,4,8,9],
  [1,2,4,8,10],
  [1,2,4,8,10,11],
  [1,2,4,8,12],
  [1,2,4,8,12,13],
  [1,2,4,8,12,14],
  [1,2,4,5,10,15],
  [1,2,4,8,16],
  [1,2,4,8,16,17],
  [1,2,4,8,16,18],
  [1,2,4,8,16,18,19],
  [1,2,4,8,16,20],
  [1,2,4,8,16,20,21],
  [1,2,4,8,16,20,22],
  [1,2,4,5,9,18,23],
  [1,2,4,8,16,24],
  [1,2,4,8,16,24,25],
  [1,2,4,8,16,24,26],
  [1,2,4,8,9,18,27],
  [1,2,4,8,16,24,28],
  [1,2,4,8,16,24,28,29],
  [1,2,4,8,10,20,30],
  [1,2,4,8,10,20,30,31],
  [1,2,4,8,16,32],
  [1,2,4,8,16,32,33],
  [1,2,4,8,16,32,34],
  [1,2,4,8,16,32,34,35],
  [1,2,4,8,16,32,36],
  [1,2,4,8,16,32,36,37],
  [1,2,4,8,16,32,36,38],
  [1,2,4,8,12,13,26,39],
  [1,2,4,8,16,32,40],
  [1,2,4,8,16,32,40,41],
  [1,2,4,8,16,32,40,42],
  [1,2,4,8,9,17,34,43],
  [1,2,4,8,16,32,40,44],
  [1,2,4,8,9,18,36,45],
  [1,2,4,8,10,18,36,46],
  [1,2,4,8,12,13,26,39,47],
  [1,2,4,8,16,32,48],
  [1,2,4,8,16,32,48,49],
  [1,2,4,8,16,32,48,50],
  [1,2,4,8,16,17,34,51],
  [1,2,4,8,16,32,48,52],
  [1,2,4,8,16,32,48,52,53],
  [1,2,4,8,16,18,36,54],
  [1,2,4,8,16,18,36,54,55],
  [1,2,4,8,16,32,48,56],
  [1,2,4,8,16,32,48,56,57],
  [1,2,4,8,16,32,48,56,58],
  [1,2,4,8,16,17,34,51,59],
  [1,2,4,8,16,20,40,60],
  [1,2,4,8,16,20,40,60,61],
  [1,2,4,8,16,20,40,60,62],
  [1,2,4,8,16,20,21,42,63],
  [1,2,4,8,16,32,64],
  [1,2,4,8,16,32,64,65],
  [1,2,4,8,16,32,64,66],
  [1,2,4,8,16,32,64,66,67],
  [1,2,4,8,16,32,64,68],
  [1,2,4,8,16,32,64,68,69],
  [1,2,4,8,16,32,64,68,70],
  [1,2,4,8,16,32,64,68,70,71],
  [1,2,4,8,16,32,64,72],
  [1,2,4,8,16,32,64,72,73],
  [1,2,4,8,16,32,64,72,74],
  [1,2,4,8,16,24,25,50,75],
  [1,2,4,8,16,32,64,72,76],
  [1,2,4,8,9,17,34,68,77],
  [1,2,4,8,16,24,26,52,78],
  [1,2,4,8,16,24,26,52,78,79],
  [1,2,4,8,16,32,64,80],
  [1,2,4,8,16,32,64,80,81],
  [1,2,4,8,16,32,64,80,82],
  [1,2,4,8,16,17,33,66,83],
  [1,2,4,8,16,32,64,80,84],
  [1,2,4,8,16,17,34,68,85],
  [1,2,4,8,16,18,34,68,86],
  [1,2,4,8,16,24,28,29,58,87],
  [1,2,4,8,16,32,64,80,88],
  [1,2,4,8,16,32,64,80,88,89],
  [1,2,4,8,16,18,36,72,90],
  [1,2,4,8,16,24,25,50,75,91],
  [1,2,4,8,16,20,36,72,92],
  [1,2,4,8,16,20,36,72,92,93],
  [1,2,4,8,16,24,26,52,78,94],
  [1,2,4,8,16,20,21,37,74,95],
  [1,2,4,8,16,32,64,96],
  [1,2,4,8,16,32,64,96,97],
  [1,2,4,8,16,32,64,96,98],
  [1,2,4,8,16,32,33,66,99],
  [1,2,4,8,16,32,64,96,100],
  [1,2,4,8,16,32,64,96,100,101],
  [1,2,4,8,16,32,34,68,102],
  [1,2,4,8,16,32,34,68,102,103],
  [1,2,4,8,16,32,64,96,104],
  [1,2,4,8,16,32,64,96,104,105],
  [1,2,4,8,16,32,64,96,104,106],
  [1,2,4,8,16,32,33,66,99,107],
  [1,2,4,8,16,32,36,72,108],
  [1,2,4,8,16,32,36,72,108,109],
  [1,2,4,8,16,32,36,72,108,110],
  [1,2,4,8,16,32,36,37,74,111],
  [1,2,4,8,16,32,64,96,112],
  [1,2,4,8,16,32,64,96,112,113],
  [1,2,4,8,16,32,64,96,112,114],
  [1,2,4,8,16,32,33,66,99,115],
  [1,2,4,8,16,32,64,96,112,116],
  [1,2,4,8,16,17,34,50,100,117],
  [1,2,4,8,16,32,34,68,102,118],
  [1,2,4,8,16,17,34,68,102,119],
  [1,2,4,8,16,32,40,80,120],
  [1,2,4,8,16,32,40,80,120,121],
  [1,2,4,8,16,32,40,80,120,122],
  [1,2,4,8,16,32,40,41,82,123],
  [1,2,4,8,16,32,40,80,120,124],
  [1,2,4,8,16,24,25,50,100,125],
  [1,2,4,8,16,32,40,42,84,126],
  [1,2,4,8,16,32,40,42,84,126,127],
  [1,2,4,8,16,32,64,128],
  [1,2,4,8,16,32,64,128,129],
  [1,2,4,8,16,32,64,128,130],
  [1,2,4,8,16,32,64,128,130,131],
  [1,2,4,8,16,32,64,128,132],
  [1,2,4,8,16,32,64,128,132,133],
  [1,2,4,8,16,32,64,128,132,134],
  [1,2,4,8,9,18,36,45,90,135],
  [1,2,4,8,16,32,64,128,136],
  [1,2,4,8,16,32,64,128,136,137],
  [1,2,4,8,16,32,64,128,136,138],
  [1,2,4,8,16,32,64,128,136,138,139],
  [1,2,4,8,16,32,64,128,136,140],
  [1,2,4,8,16,32,64,128,136,140,141],
  [1,2,4,8,16,32,64,128,136,140,142],
  [1,2,4,8,16,32,36,37,74,111,143],
  [1,2,4,8,16,32,64,128,144],
  [1,2,4,8,16,32,64,128,144,145],
  [1,2,4,8,16,32,64,128,144,146],
  [1,2,4,8,16,32,48,49,98,147],
  [1,2,4,8,16,32,64,128,144,148],
  [1,2,4,8,16,17,33,66,132,149],
  [1,2,4,8,16,32,48,50,100,150],
  [1,2,4,8,16,32,48,50,100,150,151],
  [1,2,4,8,16,32,64,128,144,152],
  [1,2,4,8,16,17,34,68,136,153],
  [1,2,4,8,16,18,34,68,136,154],
  [1,2,4,8,16,32,48,49,98,147,155],
  [1,2,4,8,16,32,48,52,104,156],
  [1,2,4,8,16,32,48,52,104,156,157],
  [1,2,4,8,16,32,48,52,104,156,158],
  [1,2,4,8,16,32,48,52,53,106,159],
  [1,2,4,8,16,32,64,128,160],
  [1,2,4,8,16,32,64,128,160,161],
  [1,2,4,8,16,32,64,128,160,162],
  [1,2,4,8,16,32,33,65,130,163],
  [1,2,4,8,16,32,64,128,160,164],
  [1,2,4,8,16,32,33,66,132,165],
  [1,2,4,8,16,32,34,66,132,166],
  [1,2,4,8,16,32,34,66,132,166,167],
  [1,2,4,8,16,32,64,128,160,168],
  [1,2,4,8,16,32,64,128,160,168,169],
  [1,2,4,8,16,32,34,68,136,170],
  [1,2,4,8,16,32,48,56,57,114,171],
  [1,2,4,8,16,32,36,68,136,172],
  [1,2,4,8,16,32,36,68,136,172,173],
  [1,2,4,8,16,32,48,56,58,116,174],
  [1,2,4,8,16,32,36,37,69,138,175],
  [1,2,4,8,16,32,64,128,160,176],
  [1,2,4,8,16,32,64,128,160,176,177],
  [1,2,4,8,16,32,64,128,160,176,178],
  [1,2,4,8,16,32,48,49,98,147,179],
  [1,2,4,8,16,32,36,72,144,180],
  [1,2,4,8,16,32,36,72,144,180,181],
  [1,2,4,8,16,32,48,50,100,150,182],
  [1,2,4,8,16,32,36,37,73,146,183],
  [1,2,4,8,16,32,40,72,144,184],
  [1,2,4,8,16,32,40,72,144,184,185],
  [1,2,4,8,16,32,40,72,144,184,186],
  [1,2,4,8,16,32,40,41,73,146,187],
  [1,2,4,8,16,32,48,52,104,156,188],
  [1,2,4,8,16,32,33,41,74,148,189],
  [1,2,4,8,16,32,40,42,74,148,190],
  [1,2,4,8,16,32,48,52,53,106,159,191],
  [1,2,4,8,16,32,64,128,192],
  [1,2,4,8,16,32,64,128,192,193],
  [1,2,4,8,16,32,64,128,192,194],
  [1,2,4,8,16,32,64,65,130,195],
  [1,2,4,8,16,32,64,128,192,196],
  [1,2,4,8,16,32,64,128,192,196,197],
  [1,2,4,8,16,32,64,66,132,198],
  [1,2,4,8,16,32,64,66,132,198,199],
  [1,2,4,8,16,32,64,128,192,200],
  [1,2,4,8,16,32,64,128,192,200,201],
  [1,2,4,8,16,32,64,128,192,200,202],
  [1,2,4,8,16,32,64,65,130,195,203],
  [1,2,4,8,16,32,64,68,136,204],
  [1,2,4,8,16,32,64,68,136,204,205],
  [1,2,4,8,16,32,64,68,136,204,206],
  [1,2,4,8,16,32,64,68,69,138,207],
  [1,2,4,8,16,32,64,128,192,208],
  [1,2,4,8,16,32,64,128,192,208,209],
  [1,2,4,8,16,32,64,128,192,208,210],
  [1,2,4,8,16,32,64,65,130,195,211],
  [1,2,4,8,16,32,64,128,192,208,212],
  [1,2,4,8,16,32,33,49,82,164,213],
  [1,2,4,8,16,32,64,66,132,198,214],
  [1,2,4,8,16,17,33,66,132,198,215],
  [1,2,4,8,16,32,64,72,144,216],
  [1,2,4,8,16,32,64,72,144,216,217],
  [1,2,4,8,16,32,64,72,144,216,218],
  [1,2,4,8,16,32,64,72,73,146,219],
  [1,2,4,8,16,32,64,72,144,216,220],
  [1,2,4,8,16,24,25,49,98,196,221],
  [1,2,4,8,16,32,64,72,74,148,222],
  [1,2,4,8,16,32,64,72,74,148,222,223],
  [1,2,4,8,16,32,64,128,192,224],
  [1,2,4,8,16,32,64,128,192,224,225],
  [1,2,4,8,16,32,64,128,192,224,226],
  [1,2,4,8,16,32,64,65,130,195,227],
  [1,2,4,8,16,32,64,128,192,224,228],
  [1,2,4,8,16,32,33,66,98,196,229],
  [1,2,4,8,16,32,64,66,132,198,230],
  [1,2,4,8,16,32,33,66,132,198,231],
  [1,2,4,8,16,32,64,128,192,224,232],
  [1,2,4,8,16,17,33,50,100,200,233],
  [1,2,4,8,16,32,34,68,100,200,234],
  [1,2,4,8,16,32,64,72,73,146,219,235],
  [1,2,4,8,16,32,64,68,136,204,236],
  [1,2,4,8,16,32,64,68,136,204,236,237],
  [1,2,4,8,16,32,34,68,136,204,238],
  [1,2,4,8,16,32,64,68,69,138,207,239],
  [1,2,4,8,16,32,64,80,160,240],
  [1,2,4,8,16,32,64,80,160,240,241],
  [1,2,4,8,16,32,64,80,160,240,242],
  [1,2,4,8,16,32,64,80,81,162,243],
  [1,2,4,8,16,32,64,80,160,240,244],
  [1,2,4,8,16,32,48,49,98,196,245],
  [1,2,4,8,16,32,64,80,82,164,246],
  [1,2,4,8,16,32,64,80,82,164,246,247],
  [1,2,4,8,16,32,64,80,160,240,248],
  [1,2,4,8,16,17,33,66,83,166,249],
  [1,2,4,8,16,32,48,50,100,200,250],
  [1,2,4,8,16,32,64,80,81,162,243,251],
  [1,2,4,8,16,32,64,80,84,168,252],
  [1,2,4,8,16,32,64,80,84,168,252,253],
  [1,2,4,8,16,32,64,80,84,168,252,254],
  [1,2,4,8,16,17,34,68,85,170,255],
  [1,2,4,8,16,32,64,128,256],
  [1,2,4,8,16,32,64,128,256,257],
  [1,2,4,8,16,32,64,128,256,258],
  [1,2,4,8,16,32,64,128,256,258,259],
  [1,2,4,8,16,32,64,128,256,260],
  [1,2,4,8,16,32,64,128,256,260,261],
  [1,2,4,8,16,32,64,128,256,260,262],
  [1,2,4,8,16,32,64,128,256,260,262,263],
  [1,2,4,8,16,32,64,128,256,264],
  [1,2,4,8,16,32,64,128,256,264,265],
  [1,2,4,8,16,32,64,128,256,264,266],
  [1,2,4,8,16,32,64,128,256,264,266,267],
  [1,2,4,8,16,32,64,128,256,264,268],
  [1,2,4,8,16,32,64,128,256,264,268,269],
  [1,2,4,8,16,18,36,72,90,180,270],
  [1,2,4,8,16,32,64,68,69,138,207,271],
  [1,2,4,8,16,32,64,128,256,272],
  [1,2,4,8,16,32,64,128,256,272,273],
  [1,2,4,8,16,32,64,128,256,272,274],
  [1,2,4,8,16,32,64,128,256,272,274,275],
  [1,2,4,8,16,32,64,128,256,272,276],
  [1,2,4,8,16,32,64,128,256,272,276,277],
  [1,2,4,8,16,32,64,128,256,272,276,278],
  [1,2,4,8,16,32,36,68,69,105,210,279],
  [1,2,4,8,16,32,64,128,256,272,280],
  [1,2,4,8,16,17,33,66,132,264,281],
  [1,2,4,8,16,32,64,128,256,272,280,282],
  [1,2,4,8,16,32,64,72,73,146,219,283],
  [1,2,4,8,16,32,64,128,256,272,280,284],
  [1,2,4,8,16,32,48,56,57,114,228,285],
  [1,2,4,8,16,32,64,72,74,148,222,286],
  [1,2,4,8,16,32,40,41,82,164,246,287],
  [1,2,4,8,16,32,64,128,256,288],
  [1,2,4,8,16,32,64,128,256,288,289],
  [1,2,4,8,16,32,64,128,256,288,290],
  [1,2,4,8,16,32,64,96,97,194,291],
  [1,2,4,8,16,32,64,128,256,288,292],
  [1,2,4,8,16,32,33,65,130,260,293],
  [1,2,4,8,16,32,64,96,98,196,294],
  [1,2,4,8,16,32,64,96,98,196,294,295],
  [1,2,4,8,16,32,64,128,256,288,296],
  [1,2,4,8,16,32,33,66,132,264,297],
  [1,2,4,8,16,32,34,66,132,264,298],
  [1,2,4,8,16,32,64,96,97,194,291,299],
  [1,2,4,8,16,32,64,96,100,200,300]]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem tableChecked : tableOK 1 witnesses = true ∧ witnesses.length = 300 := by
  decide +kernel

def special : List Nat := [1,2,4,8,16,17,33,50,83,166,332,382]

theorem optimal_at_382 (ge : 11 ≤ additionChainLength 382) :
    ∃ chainVals : List Nat, IsAdditionChain chainVals ∧ chainVals.getLast? = some 382 ∧
      chainVals.length = additionChainLength 382 + 1 ∧
      ∀ (i : Nat) (hi : i + 1 < chainVals.length), ∃ j ∈ chainVals, chainVals[i+1] = chainVals[i] + j := by
  have good : links special special = true := by decide +kernel
  obtain ⟨hp, hs, hi⟩ := links_sound good
  have head : special.head? = some 1 := rfl
  have last : special.getLast? = some 382 := rfl
  have len : special.length = 11 + 1 := rfl
  have hc : IsAdditionChain special := by
    refine ⟨head, hp, ?_⟩
    intro z hz hne
    exact hs z hz (by rw [head]; intro e; exact hne (Option.some.inj e).symm)
  have le := additionChainLength_le special hc last len
  exact ⟨special, hc, last, by omega, hi⟩

theorem at_drop (m : Nat) (hm : 0 < m) (hm' : m ≤ 300)
    (hdrop : additionChainLength (2*m) ≤ additionChainLength m) :
    ∃ chainVals : List Nat, IsAdditionChain chainVals ∧ chainVals.getLast? = some (2*m) ∧
      chainVals.length = additionChainLength (2*m) + 1 ∧
      ∀ (i : Nat) (hi : i + 1 < chainVals.length), ∃ j ∈ chainVals, chainVals[i+1] = chainVals[i] + j := by
  obtain ⟨hok, hlen⟩ := tableChecked
  obtain ⟨chainVals, h⟩ := certificate_at (j := m) hok hm (by rw [hlen]; omega)
  obtain ⟨hc, hl, hmin⟩ := lower checked h
  have hcpos : chainVals.length = (chainVals.length - 1) + 1 := by
    cases chainVals with
    | nil => simp at hl
    | cons => simp
  have hu := additionChainLength_le chainVals hc hl hcpos
  have hopt : ∃ d : List Nat, IsAdditionChain d ∧ d.getLast? = some (2*m) ∧
      d.length = additionChainLength (2*m) + 1 :=
    Nat.sInf_mem (additionChainSteps_nonempty (n := 2*m) (r := chainVals.length)
      (chainVals ++ [2*m]) (twice hm hc hl) (by simp) (by simp))
  obtain ⟨d, hd, he, hdlen⟩ := hopt
  have hle := hmin d hd he
  rw [hdlen, Nat.add_sub_cancel] at hle
  by_cases hm191 : m = 191
  · subst m
    have ge : 11 ≤ additionChainLength 382 := hle
    exact optimal_at_382 ge
  · rw [need, if_neg hm191] at hle
    omega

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

end EvenSchedule

theorem OMA.solution : OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro m hm hm1 hdrop hno
  obtain ⟨chainVals, hc, hl, hlen, hs⟩ := EvenSchedule.at_drop m hm hm1 hdrop
  exact False.elim (hno (EvenSchedule.schedule hc hl hlen hs))
