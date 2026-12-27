import OMAReductions.R_ScholzConjecture_scholz_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Credit: @damred

/-
On 1 ≤ m ≤ 300, doubling never strictly decreases addition-chain length.
For each m we give a chain to m and exclude every shorter chain to 2*m.
Bit x of mask r flags endpoints which would beat a proposed witness with
10-r additions. The table check verifies that every needed bit is set.
The other check enumerates all increasing chains from 1, dropping prefixes
that are too small even if every subsequent addition doubles the maximum.
-/

namespace DoubleChain

def floorVal : Nat → Nat
  | 0 => 382
  | r+1 => (floorVal r + 1) / 2

def mask : Nat → Nat
  | 0 => 1041431235942564974700200428689820834959175462629053029045499927261253253820417519860878249785159974164649145483223959402025572937309155707550887874065547436014345326937759882936320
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

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem checked : audit 10 1 [1] = true := by decide +kernel

def links (pool : List Nat) : List Nat → Bool
  | x :: y :: zs =>
    (decide (x < y) && decide (y - x ∈ pool)) && links pool (y :: zs)
  | _ => true

def certify (n : Nat) (chainVals : List Nat) : Bool :=
  (((decide (chainVals.head? = some 1) && decide (chainVals.getLast? = some n)) &&
      decide (chainVals.length ≤ 12)) && links chainVals chainVals) &&
    (List.range (chainVals.length - 1)).all (fun k => bad (10-k) (2*n))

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
theorem lower (root : audit 10 1 [1] = true) {m : Nat} {chainVals : List Nat}
    (h : certify m chainVals = true) :
    IsAdditionChain chainVals ∧ chainVals.getLast? = some m ∧
    (∀ d : List Nat, IsAdditionChain d → d.getLast? = some (2*m) → chainVals.length ≤ d.length) := by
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
    by_cases hle : chainVals.length ≤ d.length
    · exact hle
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

end DoubleChain

theorem OMA.solution : OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hm hm' hdrop
  obtain ⟨hok, hlen⟩ := DoubleChain.tableChecked
  obtain ⟨chainVals, h⟩ := DoubleChain.certificate_at (j := m) hok hm (by omega)
  obtain ⟨hc, hl, hmin⟩ := DoubleChain.lower DoubleChain.checked h
  have hcpos : chainVals.length = (chainVals.length - 1) + 1 := by
    cases chainVals with
    | nil => simp at hl
    | cons => simp
  have hu := additionChainLength_le chainVals hc hl hcpos
  have hopt : ∃ d : List Nat, IsAdditionChain d ∧ d.getLast? = some (2*m) ∧
      d.length = additionChainLength (2*m) + 1 :=
    Nat.sInf_mem (additionChainSteps_nonempty (n := 2*m) (r := chainVals.length)
      (chainVals ++ [2*m]) (DoubleChain.twice hm hc hl) (by simp) (by simp))
  obtain ⟨d, hd, he, hdlen⟩ := hopt
  have hle := hmin d hd he
  exact False.elim (by omega)
