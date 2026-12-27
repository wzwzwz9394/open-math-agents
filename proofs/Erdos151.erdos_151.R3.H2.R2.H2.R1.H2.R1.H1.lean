import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1
-- Credit: @ThatServerGuy

/-!
# The thirteenth Ramsey threshold from order 66 onward

This extends the cap-eleven proof in PR 381807. The previous proof's
seven-vertex certificate and charging lemmas are retained with their credits.
For cap twelve the private branches allow a free set of size five from
fourteen vertices. At eleven neighbours, one local improvement preserves
at least ten of them and loses at most twenty ordered internal incidences.
The full-degree inequality applies from order 66.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/Erdos151.erdos_151.R3.H1.lean#L3-L1040 (via LTS Wiki)

/-
# The seven-vertex link extension in Erdős problem 151

The finite criterion and the earlier exhaustive C++ verification are due to
ellisjr in the parent reduction (PR 17956). Here the Lean kernel checks a
finite certificate, including all graph relabellings and exceptional cases.
-/

/- ## Finite classification of seven-vertex graph masks -/

namespace SevenMasks

/-- The edge (i,j), i<j, occupies bit j*(j-1)/2 + i. -/
def inside (s : Nat) : Nat :=
  (#[0, 0, 0, 1, 0, 2, 4, 7, 0, 8, 16, 25, 32, 42, 52, 63, 0, 64, 128, 193, 256, 322, 388, 455, 512, 584, 656, 729, 800, 874, 948, 1023, 0, 1024, 2048, 3073, 4096, 5122, 6148, 7175, 8192, 9224, 10256, 11289, 12320, 13354, 14388, 15423, 16384, 17472, 18560, 19649, 20736, 21826, 22916, 24007, 25088, 26184, 27280, 28377, 29472, 30570, 31668, 32767, 0, 32768, 65536, 98305, 131072, 163842, 196612, 229383, 262144, 294920, 327696, 360473, 393248, 426026, 458804, 491583, 524288, 557120, 589952, 622785, 655616, 688450, 721284, 754119, 786944, 819784, 852624, 885465, 918304, 951146, 983988, 1016831, 1048576, 1082368, 1116160, 1149953, 1183744, 1217538, 1251332, 1285127, 1318912, 1352712, 1386512, 1420313, 1454112, 1487914, 1521716, 1555519, 1589248, 1623104, 1656960, 1690817, 1724672, 1758530, 1792388, 1826247, 1860096, 1893960, 1927824, 1961689, 1995552, 2029418, 2063284, 2097151] : Array Nat)[s]?.getD 0

def MaxClique (g q : Nat) : Prop :=
  q ≠ 0 ∧ inside q &&& g = inside q ∧
    ∀ v : Fin 7, q.testBit v.val = false →
      inside (q ||| 2^v.val) &&& g ≠ inside (q ||| 2^v.val)

def Indep (r s : Nat) : Prop := inside s &&& r = 0

def Stable (g s : Nat) : Prop :=
  Indep g s ∧ ∀ q < 128, MaxClique g q → s &&& q ≠ 0



/-- Pull back the candidate graph along each of these vertex permutations. -/
def permutations : List (List Nat) := [[1, 0, 2, 3, 4, 5, 6],
  [2, 1, 0, 3, 4, 5, 6],
  [0, 2, 1, 3, 4, 5, 6],
  [3, 1, 2, 0, 4, 5, 6],
  [0, 3, 2, 1, 4, 5, 6],
  [0, 1, 3, 2, 4, 5, 6],
  [4, 1, 2, 3, 0, 5, 6],
  [0, 4, 2, 3, 1, 5, 6],
  [0, 1, 4, 3, 2, 5, 6],
  [0, 1, 2, 4, 3, 5, 6],
  [5, 1, 2, 3, 4, 0, 6],
  [0, 5, 2, 3, 4, 1, 6],
  [0, 1, 5, 3, 4, 2, 6],
  [0, 1, 2, 5, 4, 3, 6],
  [0, 1, 2, 3, 5, 4, 6],
  [6, 1, 2, 3, 4, 5, 0],
  [0, 6, 2, 3, 4, 5, 1],
  [0, 1, 6, 3, 4, 5, 2],
  [0, 1, 2, 6, 4, 5, 3],
  [0, 1, 2, 3, 6, 5, 4],
  [0, 1, 2, 3, 4, 6, 5],
  [0, 3, 4, 1, 2, 6, 5],
  [0, 1, 3, 2, 5, 4, 6],
  [0, 2, 1, 3, 4, 6, 5],
  [0, 2, 1, 3, 5, 4, 6],
  [0, 2, 1, 4, 3, 5, 6],
  [2, 0, 4, 1, 6, 3, 5],
  [3, 1, 6, 0, 4, 5, 2],
  [1, 0, 2, 4, 3, 5, 6],
  [2, 3, 0, 1, 4, 6, 5],
  [6, 3, 5, 4, 2, 0, 1],
  [0, 2, 1, 4, 3, 6, 5],
  [0, 1, 3, 2, 4, 6, 5],
  [0, 1, 4, 5, 2, 3, 6],
  [0, 2, 1, 3, 6, 4, 5],
  [1, 0, 2, 3, 5, 4, 6]]
def permutationsE : List (List Nat) := [[0, 2, 1, 4, 3, 5, 7, 6, 8, 9, 11, 10, 12, 13, 14, 16, 15, 17, 18, 19, 20],
  [2, 1, 0, 5, 4, 3, 8, 7, 6, 9, 12, 11, 10, 13, 14, 17, 16, 15, 18, 19, 20],
  [1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 10, 12, 11, 13, 14, 15, 17, 16, 18, 19, 20],
  [4, 5, 2, 3, 0, 1, 9, 7, 8, 6, 13, 11, 12, 10, 14, 18, 16, 17, 15, 19, 20],
  [3, 1, 5, 0, 4, 2, 6, 9, 8, 7, 10, 13, 12, 11, 14, 15, 18, 17, 16, 19, 20],
  [0, 3, 4, 1, 2, 5, 6, 7, 9, 8, 10, 11, 13, 12, 14, 15, 16, 18, 17, 19, 20],
  [7, 8, 2, 9, 4, 5, 6, 0, 1, 3, 14, 11, 12, 13, 10, 19, 16, 17, 18, 15, 20],
  [6, 1, 8, 3, 9, 5, 0, 7, 2, 4, 10, 14, 12, 13, 11, 15, 19, 17, 18, 16, 20],
  [0, 6, 7, 3, 4, 9, 1, 2, 8, 5, 10, 11, 14, 13, 12, 15, 16, 19, 18, 17, 20],
  [0, 1, 2, 6, 7, 8, 3, 4, 5, 9, 10, 11, 12, 14, 13, 15, 16, 17, 19, 18, 20],
  [11, 12, 2, 13, 4, 5, 14, 7, 8, 9, 10, 0, 1, 3, 6, 20, 16, 17, 18, 19, 15],
  [10, 1, 12, 3, 13, 5, 6, 14, 8, 9, 0, 11, 2, 4, 7, 15, 20, 17, 18, 19, 16],
  [0, 10, 11, 3, 4, 13, 6, 7, 14, 9, 1, 2, 12, 5, 8, 15, 16, 20, 18, 19, 17],
  [0, 1, 2, 10, 11, 12, 6, 7, 8, 14, 3, 4, 5, 13, 9, 15, 16, 17, 20, 19, 18],
  [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 6, 7, 8, 9, 14, 15, 16, 17, 18, 20, 19],
  [16, 17, 2, 18, 4, 5, 19, 7, 8, 9, 20, 11, 12, 13, 14, 15, 0, 1, 3, 6, 10],
  [15, 1, 17, 3, 18, 5, 6, 19, 8, 9, 10, 20, 12, 13, 14, 0, 16, 2, 4, 7, 11],
  [0, 15, 16, 3, 4, 18, 6, 7, 19, 9, 10, 11, 20, 13, 14, 1, 2, 17, 5, 8, 12],
  [0, 1, 2, 15, 16, 17, 6, 7, 8, 19, 10, 11, 12, 20, 14, 3, 4, 5, 18, 9, 13],
  [0, 1, 2, 3, 4, 5, 15, 16, 17, 18, 10, 11, 12, 13, 20, 6, 7, 8, 9, 19, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 10, 11, 12, 13, 14, 20],
  [3, 6, 9, 0, 4, 7, 1, 5, 8, 2, 15, 18, 19, 16, 17, 10, 13, 14, 11, 12, 20],
  [0, 3, 4, 1, 2, 5, 10, 11, 13, 12, 6, 7, 9, 8, 14, 15, 16, 18, 17, 20, 19],
  [1, 0, 2, 3, 5, 4, 6, 8, 7, 9, 15, 17, 16, 18, 19, 10, 12, 11, 13, 14, 20],
  [1, 0, 2, 3, 5, 4, 10, 12, 11, 13, 6, 8, 7, 9, 14, 15, 17, 16, 18, 20, 19],
  [1, 0, 2, 6, 8, 7, 3, 5, 4, 9, 10, 12, 11, 14, 13, 15, 17, 16, 19, 18, 20],
  [4, 0, 3, 11, 13, 10, 2, 5, 1, 12, 16, 18, 15, 20, 17, 7, 9, 6, 14, 8, 19],
  [4, 18, 16, 3, 0, 15, 9, 7, 19, 6, 13, 11, 20, 10, 14, 5, 2, 17, 1, 8, 12],
  [0, 2, 1, 7, 6, 8, 4, 3, 5, 9, 11, 10, 12, 14, 13, 16, 15, 17, 19, 18, 20],
  [5, 1, 3, 2, 4, 0, 8, 9, 6, 7, 17, 18, 15, 16, 19, 12, 13, 10, 11, 14, 20],
  [20, 14, 19, 11, 16, 7, 13, 18, 9, 4, 12, 17, 8, 2, 5, 10, 15, 6, 0, 3, 1],
  [1, 0, 2, 6, 8, 7, 3, 5, 4, 9, 15, 17, 16, 19, 18, 10, 12, 11, 14, 13, 20],
  [0, 3, 4, 1, 2, 5, 6, 7, 9, 8, 15, 16, 18, 17, 19, 10, 11, 13, 12, 14, 20],
  [0, 6, 7, 10, 11, 14, 1, 2, 8, 12, 3, 4, 9, 13, 5, 15, 16, 19, 20, 17, 18],
  [1, 0, 2, 3, 5, 4, 10, 12, 11, 13, 15, 17, 16, 18, 20, 6, 8, 7, 9, 14, 19],
  [0, 2, 1, 4, 3, 5, 11, 10, 12, 13, 7, 6, 8, 9, 14, 16, 15, 17, 18, 20, 19]]
def exceptions : List Nat := [236, 1260, 3308, 3948, 7916, 34028, 35052, 35185, 36076, 36274, 36716, 36724, 39584, 39585, 39587, 39657, 40684, 101612, 101740, 102252, 104012, 104020, 104022, 104052, 104096, 104100, 104108, 104156, 104172, 104177, 104180, 106208, 106209, 106220, 106353, 106354, 112468, 112492, 112500, 128876, 128884, 237292, 241524, 255574, 255655, 255662, 257772, 257905, 515820]

-- Each integer represents a column of a truth table; each row represents a graph.
def top (width : Nat) := 2^(2^width)-1
def col (width hi j : Nat) :=
  if j < width then (top width / (2^(2^j)+1)) <<< 2^j
  else if hi.testBit (j-width) then top width else 0
def allOf (U : Nat) (xs : List Nat) (f : Nat → Nat) :=
  xs.foldl (fun acc x => acc &&& f x) U
def anyOf (xs : List Nat) (f : Nat → Nat) :=
  xs.foldl (fun acc x => acc ||| f x) 0
def present (m : Nat) := (List.range 21).filter m.testBit

def cliqueWord (w p s : Nat) := allOf (top w) (present (inside s)) (col w p)
def indepWord (w p s : Nat) := top w ^^^ anyOf (present (inside s)) (col w p)
def maxWord (w p s : Nat) :=
  cliqueWord w p s &&&
    (top w ^^^ anyOf ((List.range 7).filter fun v => !s.testBit v)
      (fun v => cliqueWord w p (s ||| 2^v)))
def stableWord (w p s : Nat) :=
  indepWord w p s &&&
    (top w ^^^ anyOf ((List.range 127).map Nat.succ |>.filter fun q => s &&& q == 0)
      (maxWord w p))
def dropWord (w p : Nat) (perm : List Nat) :=
  (List.range 21).foldl (fun acc j =>
    let x := col w p j
    let y := col w p (perm[j]?.getD 21)
    (x &&& (top w ^^^ y)) ||| ((top w ^^^ (x ^^^ y)) &&& acc)) 0

def knownWord (w p : Nat) :=
  anyOf (exceptions.filter fun g => g >>> w == p) (fun g => 2^(g % (2^w)))
def coveredWord (w p : Nat) :=
  (permutationsE.foldl (fun acc e => acc ||| dropWord w p e) 0) |||
    anyOf (List.range 128) (stableWord w p) ||| knownWord w p


private def rawCol : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, j => if w=j then top w <<< 2^w else
      rawCol w j * (1 + 2^(2^w))

private theorem rawCol_bound (w j : Nat) : rawCol w j < 2^(2^w) := by
  induction w with
  | zero => simp [rawCol]
  | succ w ih =>
    have hp : 0 < 2^(2^w) := by positivity
    rw [rawCol, pow_succ 2 w, show 2^w * 2 = 2^w + 2^w by omega, pow_add]
    split
    · rw [Nat.shiftLeft_eq, top]; exact Nat.mul_lt_mul_of_pos_right (by omega) hp
    · have h : rawCol w j ≤ 2^(2^w)-1 := by omega
      calc rawCol w j * (1+2^(2^w)) ≤ (2^(2^w)-1) * (1+2^(2^w)) := Nat.mul_le_mul_right _ h
           _ < _ := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2^(2^w))]

private theorem raw_fold (w j i : Nat) :
    (rawCol w j * (1+2^(2^w))).testBit i =
      if i < 2^w then (rawCol w j).testBit i else (rawCol w j).testBit (i-2^w) := by
  rw [show rawCol w j * (1+2^(2^w)) = 2^(2^w)*rawCol w j + rawCol w j by ring,
    Nat.testBit_two_pow_mul_add _ (rawCol_bound w j)]

private theorem rawCol_at (w j i : Nat) (hj : j < w) (hi : i < 2^w) :
    (rawCol w j).testBit i = i.testBit j := by
  induction w generalizing i with
  | zero => omega
  | succ w ih =>
    rw [rawCol]
    by_cases h : i < 2^w
    · by_cases k : w=j
      · subst j
        simp [Nat.testBit_shiftLeft, Nat.not_le.mpr h, Nat.testBit_lt_two_pow h]
      · have hjw : j < w := by omega
        simp [k, raw_fold, h, ih i hjw h]
    · have le : 2^w ≤ i := by omega
      have small : i-2^w < 2^w := by rw [pow_succ] at hi; omega
      have hform : i = 2^w + (i-2^w) := by omega
      by_cases k : w=j
      · subst j
        simp only [if_true, Nat.testBit_shiftLeft, decide_eq_true le, Bool.true_and,
          top, Nat.testBit_two_pow_sub_one, decide_eq_true small]
        conv_rhs => rw [hform, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow small]
        rfl
      · have hjw : j < w := by omega
        simp only [if_neg k, raw_fold, if_neg h]
        rw [ih _ hjw small]
        conv_rhs => rw [hform, Nat.testBit_two_pow_add_gt hjw]

private theorem columns_match : ∀ j : Fin 21, col 21 0 j = rawCol 21 j := by decide +kernel

private theorem col_at {i j : Nat} (hi : i < 2^21) (hj : j < 21) :
    (col 21 0 j).testBit i = i.testBit j := by
  rw [columns_match ⟨j,hj⟩, rawCol_at _ _ _ hj hi]

private theorem all_at_aux (xs : List Nat) (f : Nat → Nat) (u i : Nat) :
    (xs.foldl (fun acc x => acc &&& f x) u).testBit i = true ↔
      u.testBit i = true ∧ ∀ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih => simp [ih, and_assoc]

private theorem any_at_aux {α : Type} (xs : List α) (f : α → Nat) (u i : Nat) :
    (xs.foldl (fun acc x => acc ||| f x) u).testBit i = true ↔
      u.testBit i = true ∨ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs generalizing u with
  | nil => simp
  | cons x xs ih => simp [ih, or_assoc]

private theorem top_at {w i : Nat} (hi : i < 2^w) : (top w).testBit i = true :=
  (Nat.testBit_two_pow_sub_one (2^w) i).trans (decide_eq_true hi)

private theorem all_at (xs : List Nat) (f : Nat → Nat) {i : Nat} (hi : i<2^21) :
    (allOf (top 21) xs f).testBit i = true ↔ ∀ x ∈ xs, (f x).testBit i = true := by
  simp only [allOf, all_at_aux, top_at hi, true_and]

private theorem any_at (xs : List Nat) (f : Nat → Nat) (i : Nat) :
    (anyOf xs f).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  simp only [anyOf, any_at_aux, Nat.zero_testBit, Bool.false_eq_true, false_or]
private theorem inside_small_fin : ∀ q : Fin 128, inside q < 2^21 := by decide +kernel

private theorem inside_small (q : Nat) : inside q < 2^21 := by
  by_cases h : q < 128
  · exact inside_small_fin ⟨q,h⟩
  · unfold inside
    rw [getElem?_neg]
    · decide
    · exact h

private theorem incl_bits {m g : Nat} (hm : m < 2^21) :
    (∀ j ∈ present m, g.testBit j = true) ↔ m &&& g = m := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hmj : m.testBit j = true
    · have hj : j < 21 := by
        by_contra! fail
        have : m < 2^j := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) fail)
        simp [Nat.testBit_lt_two_pow this] at hmj
      have := h j (by simp [present,hj,hmj])
      simp [hmj,this]
    · simp [hmj]
  · intro eqn j hj
    have hjm : m.testBit j = true := by simpa [present] using (List.mem_filter.mp hj).2
    have := congrArg (fun a : Nat => a.testBit j) eqn
    simpa [hjm] using this

private theorem disj_bits {m g : Nat} (hm : m < 2^21) :
    (¬ ∃ j ∈ present m, g.testBit j = true) ↔ m &&& g = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hmj : m.testBit j = true
    · have hj : j < 21 := by
        by_contra! fail
        have : m < 2^j := lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) fail)
        simp [Nat.testBit_lt_two_pow this] at hmj
      have ng : ¬g.testBit j = true := fun hg => h ⟨j,by simp [present,hj,hmj],hg⟩
      simp [hmj,ng]
    · simp [hmj]
  · intro eqn ⟨j,hj,hg⟩
    have hjm : m.testBit j = true := (List.mem_filter.mp hj).2
    have := congrArg (fun a : Nat => a.testBit j) eqn
    simp [hjm,hg] at this

private theorem clique_at {g : Nat} (hg : g<2^21) (q : Nat) :
    (cliqueWord 21 0 q).testBit g = true ↔ inside q &&& g = inside q := by
  rw [cliqueWord, all_at _ _ hg, ← incl_bits (inside_small q)]
  apply forall_congr'; intro j
  apply forall_congr'; intro hj
  rw [col_at hg (List.mem_range.mp (List.mem_filter.mp hj).1)]

private theorem indep_at {g : Nat} (hg : g<2^21) (s : Nat) :
    (indepWord 21 0 s).testBit g = true ↔ Indep g s := by
  rw [indepWord, Nat.testBit_xor]
  simp only [top_at hg, Bool.true_xor,
    Bool.not_eq_true']
  rw [← Bool.not_eq_true, any_at, Indep, ← disj_bits (inside_small s)]
  apply not_congr; apply exists_congr; intro j
  constructor <;> rintro ⟨hj,H⟩ <;> refine ⟨hj,?_⟩
  · rwa [col_at hg (List.mem_range.mp (List.mem_filter.mp hj).1)] at H
  · rwa [col_at hg (List.mem_range.mp (List.mem_filter.mp hj).1)]

private theorem max_at {g : Nat} (hg : g<2^21) (q : Nat) (hpos : q≠0) :
    (maxWord 21 0 q).testBit g = true ↔ MaxClique g q := by
  simp only [maxWord, Nat.testBit_and, Bool.and_eq_true, clique_at hg, Nat.testBit_xor,
    top_at hg, Bool.true_xor,
    Bool.not_eq_true', ← Bool.not_eq_true, any_at, MaxClique]
  constructor
  · rintro ⟨hc,hn⟩
    refine ⟨hpos,hc,?_⟩
    intro v hv hcl
    exact hn ⟨v.val, by simp [hv], hcl⟩
  · rintro ⟨_,hc,hn⟩
    refine ⟨hc,?_⟩
    rintro ⟨v,hv,hcl⟩
    simp only [List.mem_filter,List.mem_range,Bool.not_eq_true'] at hv
    exact hn ⟨v,hv.1⟩ (by simpa using hv.2) hcl

private theorem stable_at {g : Nat} (hg : g<2^21) (s : Nat) :
    (stableWord 21 0 s).testBit g = true ↔ Stable g s := by
  simp only [stableWord, Nat.testBit_and, Bool.and_eq_true, indep_at hg, Nat.testBit_xor,
    top_at hg, Bool.true_xor,
    Bool.not_eq_true', ← Bool.not_eq_true, any_at, Stable]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h q hq hmax hdisj
    have h0 := hmax.1
    have hmem : q ∈ (List.range 127).map Nat.succ := by
      exact List.mem_map.mpr ⟨q-1,List.mem_range.mpr (by omega), by omega⟩
    exact h ⟨q, List.mem_filter.mpr ⟨hmem,by simp [hdisj]⟩, (max_at hg q h0).2 hmax⟩
  · rintro h ⟨q,hq,hmax⟩
    rcases List.mem_filter.mp hq with ⟨hmem,hd⟩
    rcases List.mem_map.mp hmem with ⟨k,hk,rfl⟩
    exact h _ (by have := List.mem_range.mp hk; omega) ((max_at hg _ (by omega)).1 hmax)
      (beq_iff_eq.mp hd)
private theorem mod_next_bit (x j : Nat) :
    x % 2^(j+1) = x % 2^j + (if x.testBit j then 2^j else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have h := Nat.mod_lt (x / 2^j) (by decide : 0 < 2)
  by_cases b : x / 2^j % 2 = 1
  · simp [b]
  · simp [show x / 2^j % 2 = 0 by omega]

private theorem next_lt_bit (g h j : Nat) :
    ((g.testBit j && !h.testBit j) ||
     (!(g.testBit j ^^ h.testBit j) && decide (h % 2^j < g % 2^j))) =
        decide (h % 2^(j+1) < g % 2^(j+1)) := by
  rw [mod_next_bit, mod_next_bit]
  have hg := Nat.mod_lt g (by positivity : 0 < 2^j)
  have hh := Nat.mod_lt h (by positivity : 0 < 2^j)
  cases g.testBit j <;> cases h.testBit j <;> simp <;> omega

private theorem perm_index_bound :
    ∀ e ∈ permutationsE, ∀ k : Fin 21, e[k.val]?.getD 21 < 21 := by
  intro e he
  have h : permutationsE.all (fun el =>
      (List.range 21).all (fun k => decide (el[k]?.getD 21 < 21))) = true := by decide +kernel
  intro k
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h e he) k.val
    (List.mem_range.mpr k.isLt))

theorem no_drop (g h : Nat) (hg : g<2^21) (hh : h<2^21) (hle : g≤h)
    (e : List Nat) (he : e ∈ permutationsE)
    (bits : ∀ k : Fin 21, h.testBit k.val = g.testBit (e[k.val]?.getD 21)) :
    (dropWord 21 0 e).testBit g = false := by
  let step := fun (acc j : Nat) =>
    let x := col 21 0 j
    let y := col 21 0 (e[j]?.getD 21)
    (x &&& (top 21 ^^^ y)) ||| ((top 21 ^^^ (x ^^^ y)) &&& acc)
  have comp (j : Nat) (hj : j ≤ 21) :
      ((List.range j).foldl step 0).testBit g = decide (h % 2^j < g % 2^j) := by
    induction j with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      have hj' : j < 21 := by omega
      rw [List.range_succ, List.foldl_append]
      have bc : g.testBit (e[j]?.getD 21) = h.testBit j := (bits ⟨j,hj'⟩).symm
      have hb : e[j]?.getD 21 < 21 := perm_index_bound e he ⟨j,hj'⟩
      simp only [List.foldl_cons, List.foldl_nil, step, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_xor, col_at hg hj', col_at hg hb, bc, ih (by omega)]
      have ht : (top 21).testBit g = true := by
        simpa only [top, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hg
      simpa only [ht, Bool.true_xor, Fin.val_mk] using next_lt_bit g h j
  change ((List.range 21).foldl step 0).testBit g = false
  simpa only [Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hh, Nat.not_lt.mpr hle, decide_false]
    using comp 21 (by decide)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem sieve_all : coveredWord 21 0 = top 21 := by decide +kernel

theorem classified (g : Nat) (hg : g < 2^21)
    (hc : ∀ e ∈ permutationsE, ∃ h, g ≤ h ∧ h < 2^21 ∧
      ∀ k : Fin 21, h.testBit k.val = g.testBit (e[k.val]?.getD 21)) :
    (∃ s < 128, Stable g s) ∨ g ∈ exceptions := by
  have H : (coveredWord 21 0).testBit g = true := by
    rw [sieve_all]
    exact top_at hg
  simp only [coveredWord, Nat.testBit_or, Bool.or_eq_true] at H
  rcases H with (hD | hA) | hK
  · have dropped := (any_at_aux permutationsE (dropWord 21 0) 0 g).mp hD
    obtain ⟨e, he, hd⟩ := dropped.resolve_left (by simp)
    obtain ⟨h, hle, hh, bits⟩ := hc e he
    rw [no_drop g h hg hh hle e he bits] at hd
    contradiction
  · obtain ⟨s, hs, ha⟩ := (any_at (List.range 128) (stableWord 21 0) g).mp hA
    exact Or.inl ⟨s, List.mem_range.mp hs, (stable_at hg s).1 ha⟩
  · right
    change (anyOf (exceptions.filter fun x => x >>> 21 == 0)
      (fun x => 2 ^ (x % 2^21))).testBit g = true at hK
    obtain ⟨x, hx, xe⟩ := (any_at _ _ g).mp hK
    have hxmem := (List.mem_filter.mp hx).1
    have hquot := beq_iff_eq.mp (List.mem_filter.mp hx).2
    rw [Nat.shiftRight_eq_div_pow] at hquot
    have hlt : x < 2^21 := (Nat.div_eq_zero_iff.mp hquot).resolve_left (by decide)
    have xeq : x % 2^21 = g := of_decide_eq_true ((Nat.testBit_two_pow).symm.trans xe)
    have xg : x = g := (Nat.mod_eq_of_lt hlt).symm.trans xeq
    exact xg ▸ hxmem

end SevenMasks

/- ## Decision trees for the exceptional graphs -/

namespace SevenMasks

/-- Vertex masks of triples of distinct vertices. -/
def triples : List Nat := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112]

def Extends (g r : Nat) : Prop :=
  ∃ s < 128, Indep r s ∧
    ∀ q < 128, MaxClique g q → s &&& q ≠ 0 ∨ inside q &&& r ≠ 0

private inductive RedTree where
  | pick (s : Nat)
  | triangle (q : Nat)
  | split (i : Nat) (blue red : RedTree)

private def testMax (g q : Nat) : Bool :=
  q != 0 && (inside q &&& g == inside q) &&
    (List.range 7).all (fun i => q.testBit i || (inside (q ||| 2^i) &&& g != inside (q ||| 2^i)))

private theorem testMax_of {g q : Nat} (h : MaxClique g q) : testMax g q = true := by
  simp only [testMax, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true]
  refine ⟨⟨h.1, h.2.1⟩, fun i hi => ?_⟩
  cases hb : q.testBit i with
  | false => exact Or.inr (h.2.2 ⟨i,hi⟩ hb)
  | true => exact Or.inl rfl

/-- The two masks store the edges that have already been found red and blue.
At a leaf the same vertex set works for every completion of those colors. -/
private def testTree (g : Nat) (qs : List Nat) : RedTree → Nat → Nat → Bool
  | .pick s, lo, blue =>
    decide (s < 128) && (inside s &&& g &&& blue == inside s &&& g) &&
      qs.all (fun q => (s &&& q != 0) || (inside q &&& lo != 0))
  | .triangle q, lo, _ => triples.contains q && (inside q &&& lo == inside q)
  | .split i off on, lo, blue =>
    testTree g qs off lo (blue ||| 2^i) && testTree g qs on (lo ||| 2^i) blue

private def verifies (g : Nat) (t : RedTree) : Bool :=
  testTree g ((List.range 128).filter (testMax g)) t 0 0

private theorem trim_blue {x g r blue : Nat} (h : x &&& g &&& blue = x &&& g)
    (hg : r &&& g = r) (hb : blue &&& r = 0) : x &&& r = 0 := by
  calc
    x &&& r = (x &&& g) &&& r := by rw [Nat.and_assoc, Nat.and_comm g r, hg]
    _ = (x &&& g &&& blue) &&& r := by rw [h]
    _ = 0 := by rw [Nat.and_assoc (x &&& g), hb, Nat.and_zero]

private theorem trim_red {x lo r : Nat} (hr : lo &&& r = lo) :
    x &&& lo &&& r = x &&& lo := by rw [Nat.and_assoc, hr]

private theorem tree_sound {g r : Nat} (hg : r &&& g = r)
    (ht : ∀ q ∈ triples, inside q &&& r ≠ inside q)
    {qs : List Nat} (hq : ∀ q < 128, MaxClique g q → q ∈ qs)
    (t : RedTree) (lo blue : Nat) (hl : lo &&& r = lo) (hb : blue &&& r = 0)
    (h : testTree g qs t lo blue = true) : Extends g r := by
  induction t generalizing lo blue with
  | pick s =>
    simp only [testTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      Bool.or_eq_true, bne_iff_ne] at h
    refine ⟨s,h.1.1,trim_blue h.1.2 hg hb,?_⟩
    intro q hq' hm
    rcases h.2 q (hq q hq' hm) with hit | red
    · exact Or.inl hit
    · right
      intro hz
      apply red
      rw [← trim_red (x := inside q) hl, Nat.and_right_comm (inside q), hz, Nat.zero_and]
  | triangle q =>
    simp only [testTree, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at h
    apply (ht q h.1 ?_).elim
    simpa only [h.2] using (trim_red (x := inside q) hl)
  | split i off on ih₀ ih₁ =>
    simp only [testTree, Bool.and_eq_true] at h
    obtain ⟨h₀,h₁⟩ := h
    cases hi : r.testBit i with
    | false =>
      apply ih₀ lo (blue ||| 2^i) hl _ h₀
      simp [Nat.and_or_distrib_right, hb, Nat.two_pow_and, hi]
    | true =>
      apply ih₁ (lo ||| 2^i) blue _ hb h₁
      simp [Nat.and_or_distrib_right, hl, Nat.two_pow_and, hi]

private theorem verifies_sound {g r : Nat} (hg : r &&& g = r)
    (ht : ∀ q ∈ triples, inside q &&& r ≠ inside q) {t : RedTree}
    (hv : verifies g t = true) : Extends g r := by
  apply tree_sound hg ht (qs := (List.range 128).filter (testMax g)) _ t 0 0 (by simp) (by simp) hv
  exact fun q hq hm => List.mem_filter.mpr ⟨List.mem_range.mpr hq,testMax_of hm⟩

end SevenMasks

namespace SevenMasks

/-- The 49 seven-vertex graph representatives without a stable transversal. -/
def exceptionalMasks : List Nat := [236, 1260, 3308, 3948, 7916, 34028, 35052, 35185, 36076, 36274, 36716, 36724, 39584, 39585, 39587, 39657, 40684, 101612, 101740, 102252, 104012, 104020, 104022, 104052, 104096, 104100, 104108, 104156, 104172, 104177, 104180, 106208, 106209, 106220, 106353, 106354, 112468, 112492, 112500, 128876, 128884, 237292, 241524, 255574, 255655, 255662, 257772, 257905, 515820]

private def redCertificates : List (Nat × RedTree) := [
  (236, (.split 2 (.pick 103) (.pick 120))),
  (1260, (.split 2 (.pick 71) (.pick 120))),
  (3308, (.split 2 (.pick 71) (.pick 120))),
  (3948, (.split 2 (.pick 71) (.pick 104))),
  (7916, (.split 2 (.pick 71) (.split 3 (.pick 75) (.split 6 (.pick 85) (.split 11 (.pick 106) (.split 12 (.pick 116) (.triangle 38))))))),
  (34028, (.split 2 (.pick 7) (.pick 120))),
  (35052, (.split 2 (.pick 7) (.pick 120))),
  (35185, (.split 0 (.pick 7) (.pick 120))),
  (36076, (.split 2 (.pick 7) (.pick 120))),
  (36274, (.split 1 (.pick 7) (.pick 120))),
  (36716, (.split 2 (.pick 7) (.pick 104))),
  (36724, (.split 2 (.pick 7) (.pick 112))),
  (39584, (.split 5 (.pick 15) (.pick 49))),
  (39585, (.split 12 (.pick 53) (.pick 74))),
  (39587, (.split 9 (.pick 57) (.pick 70))),
  (39657, (.split 0 (.pick 7) (.pick 104))),
  (40684, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 6 (.pick 21) (.split 11 (.pick 106) (.split 12 (.pick 116) (.triangle 38))))))),
  (101612, (.split 2 (.pick 7) (.pick 120))),
  (101740, (.split 2 (.pick 7) (.pick 120))),
  (102252, (.split 2 (.pick 7) (.pick 104))),
  (104012, (.split 2 (.pick 7) (.pick 104))),
  (104020, (.split 15 (.pick 77) (.pick 50))),
  (104022, (.split 4 (.pick 11) (.pick 84))),
  (104052, (.split 16 (.pick 114) (.split 5 (.pick 13) (.pick 112)))),
  (104096, (.split 5 (.pick 15) (.pick 112))),
  (104100, (.split 10 (.pick 43) (.pick 84))),
  (104108, (.split 15 (.pick 85) (.pick 42))),
  (104156, (.split 2 (.pick 7) (.pick 104))),
  (104172, (.split 2 (.pick 7) (.split 16 (.pick 106) (.split 6 (.pick 21) (.split 12 (.pick 116) (.split 3 (.pick 11) (.split 9 (.pick 120) (.triangle 25)))))))),
  (104177, (.split 0 (.pick 7) (.pick 40))),
  (104180, (.split 2 (.pick 7) (.pick 112))),
  (106208, (.split 5 (.pick 15) (.pick 112))),
  (106209, (.split 5 (.pick 13) (.pick 112))),
  (106220, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 12 (.pick 116) (.split 9 (.pick 120) (.split 5 (.split 10 (.split 7 (.split 15 (.split 6 (.pick 85) (.triangle 25)) (.split 11 (.pick 42) (.triangle 38))) (.pick 104)) (.pick 84)) (.pick 3))))))),
  (106353, (.split 0 (.pick 7) (.split 5 (.pick 13) (.split 8 (.pick 22) (.split 10 (.pick 41) (.split 11 (.pick 50) (.triangle 35))))))),
  (106354, (.split 1 (.pick 7) (.pick 104))),
  (112468, (.split 15 (.pick 77) (.pick 50))),
  (112492, (.split 2 (.pick 7) (.pick 72))),
  (112500, (.split 2 (.pick 7) (.pick 112))),
  (128876, (.split 2 (.pick 7) (.pick 72))),
  (128884, (.split 2 (.pick 7) (.pick 80))),
  (237292, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 6 (.pick 21) (.split 9 (.pick 120) (.triangle 25)))))),
  (241524, (.split 2 (.pick 7) (.pick 9))),
  (255574, (.split 4 (.pick 11) (.pick 20))),
  (255655, (.split 0 (.pick 11) (.split 1 (.pick 21) (.split 9 (.pick 25) (.split 2 (.pick 38) (.triangle 7)))))),
  (255662, (.split 3 (.pick 11) (.pick 20))),
  (257772, (.split 2 (.pick 7) (.split 3 (.pick 11) (.split 6 (.pick 21) (.split 10 (.pick 37) (.split 16 (.pick 74) (.split 17 (.pick 84) (.triangle 70)))))))),
  (257905, (.split 5 (.pick 13) (.pick 96))),
  (515820, (.split 2 (.pick 7) (.pick 40)))]

private theorem all_verified :
    redCertificates.all (fun pair => verifies pair.1 pair.2) = true := by decide +kernel

/-- Local extension for the exceptional graph representatives. -/
theorem exceptional_extends {g r : Nat} (he : g ∈ exceptionalMasks) (hg : r &&& g = r)
    (ht : ∀ q ∈ triples, inside q &&& r ≠ inside q) : Extends g r := by
  have hk : redCertificates.map Prod.fst = exceptionalMasks := by decide
  rw [← hk] at he
  obtain ⟨pair,hpair,hg'⟩ := List.mem_map.mp he
  cases pair with
  | mk g' t =>
    change g' = g at hg'
    subst g'
    exact verifies_sound hg ht (List.all_eq_true.mp all_verified (g,t) hpair)

end SevenMasks

/- ## Vertex masks and finite sets -/

namespace SevenMasks

open Finset

def vset (s : ℕ) : Finset (Fin 7) :=
  univ.filter (fun i => s.testBit i.val)

@[simp] theorem mem_vset (s : ℕ) (i : Fin 7) :
    i ∈ vset s ↔ s.testBit i.val = true := by
  simp [vset]

theorem vset_or_single (s : ℕ) (v : Fin 7) :
    vset (s ||| 2 ^ v.val) = insert v (vset s) := by
  ext i
  by_cases h : i = v
  · subst i
    simp [Nat.testBit_or]
  · have hv : v.val ≠ i.val := fun e => h (Fin.ext e.symm)
    simp [Nat.testBit_or, h, hv]

theorem exists_vset (q : Finset (Fin 7)) : ∃ s < 128, q = vset s := by
  induction q using Finset.induction_on with
  | empty => exact ⟨0, by decide, by simp [vset]⟩
  | insert v q _ ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      exact ⟨s ||| 2 ^ v.val, show s ||| 2 ^ v.val < 2 ^ 7 from
        Nat.or_lt_two_pow hs (Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt),
        (vset_or_single s v).symm⟩

theorem vset_inter_nonempty_iff (s t : ℕ) (hs : s < 128) (_ht : t < 128) :
    (vset s ∩ vset t).Nonempty ↔ s &&& t ≠ 0 := by
  constructor
  · rintro ⟨i, hi⟩ h
    obtain ⟨hsi, hti⟩ := Finset.mem_inter.mp hi
    have hbit := congrArg (fun n : ℕ => n.testBit i.val) h
    simp [Nat.testBit_and, (mem_vset _ _).mp hsi, (mem_vset _ _).mp hti] at hbit
  · intro h
    by_contra he
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 7
    · by_cases hb : s.testBit i = true
      · have ht : t.testBit i ≠ true := fun hti =>
          he ⟨⟨i, hi⟩, Finset.mem_inter.mpr ⟨(mem_vset _ _).mpr hb, (mem_vset _ _).mpr hti⟩⟩
        simp [Nat.testBit_and, hb, Bool.eq_false_iff.mpr ht]
      · simp [Nat.testBit_and, Bool.eq_false_iff.mpr hb]
    · have hsi : s < 2 ^ i :=
        hs.trans_le (show 2 ^ 7 ≤ 2 ^ i from Nat.pow_le_pow_right (by decide) (by omega))
      simp [Nat.testBit_and, Nat.testBit_lt_two_pow hsi]

theorem maximal_clique_iff_insert (G : SimpleGraph (Fin 7)) (q : Finset (Fin 7)) :
    Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q ↔
      G.IsClique (q : Set (Fin 7)) ∧
        ∀ v ∉ q, ¬ G.IsClique ((insert v q : Finset (Fin 7)) : Set (Fin 7)) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro v hv hcl
    exact hv (h.2 hcl (Finset.subset_insert _ _) (Finset.mem_insert_self ..))
  · rintro ⟨hq, hno⟩
    refine ⟨hq, ?_⟩
    intro t hcl hqt v hvt
    by_contra hv
    exact hno v hv (hcl.subset (Finset.insert_subset hvt hqt))

end SevenMasks

/- ## Encoding the edges of a simple graph -/

namespace SevenGraphs
open SimpleGraph

private def pack : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, f => Nat.bit (f 0) (pack n (fun k => f (k+1)))

private theorem pack_test (n i : ℕ) (f : ℕ → Bool) :
    (pack n f).testBit i = (decide (i < n) && f i) := by
  induction n generalizing i f with
  | zero => simp [pack]
  | succ n ih =>
    cases i with
    | zero => simp [pack]
    | succ j => simpa [pack, Nat.testBit_bit_succ] using ih j (fun k => f (k+1))

private theorem pack_bound (n : ℕ) (f : ℕ → Bool) : pack n f < 2 ^ n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h := ih (fun k => f (k+1))
    rw [pack, pow_succ]
    cases f 0 <;> simp only [Nat.bit_false, Nat.bit_true] <;> omega

def edgeNo (i j : Fin 7) : ℕ := j.val * (j.val - 1) / 2 + i.val

def lo : Fin 21 → Fin 7 := ![0,0,1,0,1,2,0,1,2,3,0,1,2,3,4,0,1,2,3,4,5]
def hi : Fin 21 → Fin 7 := ![1,2,2,3,3,3,4,4,4,4,5,5,5,5,5,6,6,6,6,6,6]

private theorem pair_ok : ∀ k : Fin 21,
    lo k < hi k ∧ edgeNo (lo k) (hi k) = k.val := by decide
private theorem edge_ok : ∀ i j : Fin 7, i < j →
    ∃ k : Fin 21, edgeNo i j = k.val ∧ lo k = i ∧ hi k = j := by decide

noncomputable def graphMask (G : SimpleGraph (Fin 7)) : ℕ := by
  classical
  exact pack 21 fun k => if h : k < 21 then decide (G.Adj (lo ⟨k,h⟩) (hi ⟨k,h⟩)) else false

theorem maskBound (G : SimpleGraph (Fin 7)) : graphMask G < 2^21 := pack_bound _ _

theorem adjBit (G : SimpleGraph (Fin 7)) (i j : Fin 7) (hij : i < j) :
    (graphMask G).testBit (edgeNo i j) = true ↔ G.Adj i j := by
  obtain ⟨k,h,hi',hj'⟩ := edge_ok i j hij
  simp [graphMask, pack_test, h, k.isLt, hi', hj']

theorem subMask {R G : SimpleGraph (Fin 7)} (hRG : R ≤ G) :
    graphMask R &&& graphMask G = graphMask R := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 21
  · let e : Fin 21 := ⟨k,hk⟩
    have he := pair_ok e
    by_cases h : (graphMask R).testBit k = true
    · have hr := (adjBit R (lo e) (hi e) he.1).mp (he.2.symm ▸ h)
      have hg := (adjBit G (lo e) (hi e) he.1).mpr (hRG hr)
      rw [he.2] at hg
      change (graphMask G).testBit k = true at hg
      simp [h,hg]
    · simp_all
  · simp [graphMask, pack_test, hk]

end SevenGraphs

/- ## Cliques and independent sets in the graph encoding -/

namespace SevenGraphs
open SevenMasks SimpleGraph Finset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem inside_table : ∀ q : Fin 128, inside q.val < 2^21 ∧
    ∀ k : Fin 21, (inside q.val).testBit k.val =
      (q.val.testBit (lo k).val && q.val.testBit (hi k).val) := by decide

private theorem and_all (m n : ℕ) :
    m &&& n = m ↔ ∀ k, m.testBit k = true → n.testBit k = true := by
  constructor
  · intro h k hm
    simpa [Nat.testBit_and, hm] using congrArg (fun a : ℕ => a.testBit k) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    cases hm : m.testBit k <;> simp_all [Nat.testBit_and]

private theorem and_none (m n : ℕ) :
    m &&& n = 0 ↔ ∀ k, m.testBit k = true → n.testBit k = false := by
  constructor
  · intro h k hm
    simpa [Nat.testBit_and, hm] using congrArg (fun a : ℕ => a.testBit k) h
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    cases hm : m.testBit k <;> simp_all [Nat.testBit_and]

private theorem bitPair {q k : ℕ} (hq : q < 128) (h : (inside q).testBit k = true) :
    ∃ i j : Fin 7, i < j ∧ i ∈ vset q ∧ j ∈ vset q ∧ edgeNo i j = k := by
  have ht := inside_table ⟨q,hq⟩
  have hk : k < 21 := by
    by_contra! hn
    have hb : inside q < 2^k := ht.1.trans_le (Nat.pow_le_pow_right (by decide) hn)
    exact Bool.noConfusion (h.symm.trans (Nat.testBit_lt_two_pow hb))
  let e : Fin 21 := ⟨k,hk⟩
  have hh := ht.2 e
  have hm := Bool.and_eq_true_iff.mp (hh.symm.trans h)
  exact ⟨lo e, hi e, (pair_ok e).1, (mem_vset ..).mpr hm.1,
      (mem_vset ..).mpr hm.2, (pair_ok e).2⟩

private theorem pairBit {q : ℕ} (hq : q < 128) {i j : Fin 7}
    (hij : i < j) (hi' : i ∈ vset q) (hj' : j ∈ vset q) :
    (inside q).testBit (edgeNo i j) = true := by
  obtain ⟨e,he,hl,hh⟩ := edge_ok i j hij
  simpa [he, hl, hh, (mem_vset ..).mp hi', (mem_vset ..).mp hj'] using (inside_table ⟨q,hq⟩).2 e

theorem clique_mask (G : SimpleGraph (Fin 7)) {q : ℕ} (hq : q < 128) :
    inside q &&& graphMask G = inside q ↔ G.IsClique (vset q : Set (Fin 7)) := by
  rw [and_all]
  constructor
  · intro h i hi' j hj' hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact (adjBit G i j hlt).mp (h _ (pairBit hq hlt hi' hj'))
    · exact ((adjBit G j i hgt).mp (h _ (pairBit hq hgt hj' hi'))).symm
  · intro h k hk
    obtain ⟨i,j,hij,hi',hj',rfl⟩ := bitPair hq hk
    exact (adjBit G i j hij).mpr (h hi' hj' hij.ne)

theorem indep_mask (R : SimpleGraph (Fin 7)) {q : ℕ} (hq : q < 128) :
    Indep (graphMask R) q ↔ R.IsIndepSet (vset q : Set (Fin 7)) := by
  unfold Indep
  rw [and_none]
  constructor
  · intro h i hi' j hj' hn hadj
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · exact Bool.noConfusion (((adjBit R i j hlt).mpr hadj).symm.trans
          (h _ (pairBit hq hlt hi' hj')))
    · exact Bool.noConfusion (((adjBit R j i hgt).mpr hadj.symm).symm.trans
          (h _ (pairBit hq hgt hj' hi')))
  · intro h k hk
    obtain ⟨i,j,hij,hi',hj',rfl⟩ := bitPair hq hk
    exact Bool.eq_false_iff.mpr (fun hb => h hi' hj' hij.ne ((adjBit R i j hij).mp hb))

end SevenGraphs

/- ## Interpreting a transversal certificate -/

namespace SevenGraphs
open SevenMasks SimpleGraph Finset

private theorem triple_valid : ∀ q ∈ triples, q < 128 ∧ (vset q).card = 3 := by decide

theorem noTriangle (R : SimpleGraph (Fin 7)) (ht : R.CliqueFree 3) :
    ∀ q ∈ triples, inside q &&& graphMask R ≠ inside q := by
  intro q hq h
  obtain ⟨hb,hc⟩ := triple_valid q hq
  exact ht _ ⟨(clique_mask R hb).mp h, hc⟩

theorem realize (G R : SimpleGraph (Fin 7)) (h : Extends (graphMask G) (graphMask R)) :
    ∃ A : Finset (Fin 7), R.IsIndepSet (A : Set (Fin 7)) ∧
      ∀ q : Finset (Fin 7), q.Nonempty →
        Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q →
        (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y := by
  classical
  obtain ⟨s,hs,hI,hcover⟩ := h
  refine ⟨vset s, (indep_mask R hs).mp hI, ?_⟩
  intro t ht hmax
  obtain ⟨q,hq,rfl⟩ := exists_vset t
  have hM := (maximal_clique_iff_insert G _).mp hmax
  have hq0 : q ≠ 0 := by rintro rfl; simp [vset] at ht
  have hmc : MaxClique (graphMask G) q := by
    refine ⟨hq0,(clique_mask G hq).mpr hM.1,?_⟩
    intro v hv hbad
    have bound : q ||| 2^v.val < 2^7 :=
      Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by decide : 1 < 2) v.isLt)
    have hx := (clique_mask G bound).mp hbad
    rw [vset_or_single] at hx
    exact hM.2 v (by simp [hv]) hx
  rcases hcover q hq hmc with hit | red
  · obtain ⟨v,hv⟩ := (vset_inter_nonempty_iff s q hs hq).mpr hit
    exact Or.inl ⟨v,(mem_inter.mp hv).2,(mem_inter.mp hv).1⟩
  · right
    by_contra! hn
    apply red
    apply (indep_mask R hq).mpr
    intro i hi j hj _
    exact hn i hi j hj
end SevenGraphs

/- ## Vertex permutations and the canonical graph encoding -/

namespace SevenGraphs
open SevenMasks SimpleGraph

private def edgeRow (m : Fin 36) := permutationsE[m.val]?.getD []
private def inverseVertex (m : Fin 36) (i : Fin 7) : Fin 7 :=
  let p := permutations[m.val]?.getD []
  ⟨p.idxOf i.val % 7, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1200000 in
private theorem perm_data :
    permutationsE = (List.finRange 36).map edgeRow ∧
    (∀ (m : Fin 36) (i j : Fin 7), inverseVertex m i = inverseVertex m j → i = j) ∧
    (∀ (m : Fin 36) (k : Fin 21),
       ((edgeRow m)[k.val]?.getD 21) =
         edgeNo (min (inverseVertex m (lo k)) (inverseVertex m (hi k)))
                (max (inverseVertex m (lo k)) (inverseVertex m (hi k)))) := by decide

private theorem unsortedBit (G : SimpleGraph (Fin 7)) (i j : Fin 7) (hne : i ≠ j) :
    (graphMask G).testBit (edgeNo (min i j) (max i j)) = true ↔ G.Adj i j := by
  rcases lt_or_gt_of_ne hne with h | h
  · simpa [min_eq_left h.le, max_eq_right h.le] using adjBit G i j h
  · simpa [min_eq_right h.le, max_eq_left h.le, G.adj_comm] using adjBit G j i h

theorem perm_not_smaller (G : SimpleGraph (Fin 7))
    (hmin : ∀ σ : Equiv.Perm (Fin 7), graphMask G ≤ graphMask (G.comap σ))
    (e : List ℕ) (he : e ∈ permutationsE) :
    ∃ h : ℕ, graphMask G ≤ h ∧ h < 2^21 ∧ ∀ k : Fin 21,
        h.testBit k.val = (graphMask G).testBit (e[k.val]?.getD 21) := by
  rw [perm_data.1] at he
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp he
  have inj : Function.Injective (inverseVertex m) := fun _ _ h => perm_data.2.1 m _ _ h
  let σ := Equiv.ofBijective (inverseVertex m) ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  refine ⟨graphMask (G.comap σ),hmin σ,maskBound _,?_⟩
  intro k
  have hlt := (pair_ok k).1
  have a := adjBit (G.comap σ) (lo k) (hi k) hlt
  rw [(pair_ok k).2] at a
  have b := unsortedBit G (inverseVertex m (lo k)) (inverseVertex m (hi k)) (inj.ne hlt.ne)
  rw [perm_data.2.2 m k]
  apply Bool.eq_iff_iff.mpr
  exact a.trans b.symm
end SevenGraphs

/- ## Reduction to a minimum representative under relabelling -/

namespace SevenCanonical

open SimpleGraph Finset

def colorable (G R : SimpleGraph (Fin 7)) : Prop :=
  ∃ A : Finset (Fin 7), R.IsIndepSet (A : Set (Fin 7)) ∧
    ∀ q : Finset (Fin 7), q.Nonempty →
      Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q →
      (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y

private theorem of_comap (G R : SimpleGraph (Fin 7)) (σ : Equiv.Perm (Fin 7))
    (h : colorable (G.comap σ) (R.comap σ)) : colorable G R := by
  obtain ⟨B, hind, hit⟩ := h
  refine ⟨B.map σ.toEmbedding, ?_, ?_⟩
  · rw [SimpleGraph.isIndepSet_iff] at hind ⊢
    intro x hx y hy hn hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact hind hi hj (ne_of_apply_ne σ hn) hadj
  · intro q hq hmax
    let p := q.map σ.symm.toEmbedding
    have memP {i : Fin 7} : i ∈ p ↔ σ i ∈ q := Finset.mem_map_equiv
    have maxP : Maximal (fun t : Finset (Fin 7) =>
        (G.comap σ).IsClique (t : Set (Fin 7))) p := by
      constructor
      · intro i hi j hj hne
        exact hmax.1 (memP.mp hi) (memP.mp hj) (σ.injective.ne hne)
      · intro t hcl hpt i hit'
        have projected : G.IsClique ((t.map σ.toEmbedding : Finset (Fin 7)) : Set (Fin 7)) := by
          intro x hx y hy hne
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
          exact hcl ha hb (ne_of_apply_ne σ hne)
        have covers : q ⊆ t.map σ.toEmbedding := by
          intro x hx
          apply Finset.mem_map_equiv.mpr
          apply hpt
          exact Finset.mem_map.mpr ⟨x, hx, rfl⟩
        exact memP.mpr (hmax.2 projected covers (Finset.mem_map.mpr ⟨i, hit', rfl⟩))
    rcases hit p hq.map maxP with ⟨i, hi, hb⟩ | ⟨i, hi, j, hj, hij⟩
    · exact Or.inl ⟨σ i, memP.mp hi, Finset.mem_map.mpr ⟨i, hb, rfl⟩⟩
    · exact Or.inr ⟨σ i, memP.mp hi, σ j, memP.mp hj, hij⟩

theorem of_minimal (encode : SimpleGraph (Fin 7) → ℕ)
    (finiteCase : ∀ G R : SimpleGraph (Fin 7),
      (∀ σ : Equiv.Perm (Fin 7), encode G ≤ encode (G.comap σ)) →
      R ≤ G → R.CliqueFree 3 → colorable G R) :
    ∀ G R : SimpleGraph (Fin 7), R ≤ G → R.CliqueFree 3 → colorable G R := by
  classical
  intro G R hRG htri
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun π : Equiv.Perm (Fin 7) => encode (G.comap π)) Finset.univ_nonempty
  apply of_comap G R σ
  apply finiteCase
  · intro τ
    exact hmin (τ.trans σ) (Finset.mem_univ _)
  · exact fun _ _ h => hRG h
  · exact htri.comap (SimpleGraph.Iso.comap σ R).isContained

end SevenCanonical

/- ## Restoring the original link and its isolated vertices -/

open SimpleGraph Finset

private theorem imageClique {U V : Type*} [DecidableEq V] (G : SimpleGraph V) (f : U → V)
    {s : Finset U} (hs : (G.comap f).IsClique (s : Set U)) :
    G.IsClique (s.image f : Set V) := by
  rintro _ hx _ hy hne
  obtain ⟨x, hsx, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y, hsy, rfl⟩ := Finset.mem_image.mp hy
  exact hs hsx hsy (ne_of_apply_ne f hne)

private theorem transferSeven (finiteCase :
    ∀ (G R : SimpleGraph (Fin 7)), R ≤ G → R.CliqueFree 3 →
      ∃ A : Finset (Fin 7), R.IsIndepSet (A : Set (Fin 7)) ∧
        ∀ q : Finset (Fin 7), q.Nonempty →
          Maximal (fun t : Finset (Fin 7) => G.IsClique (t : Set (Fin 7))) q →
          (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) : OMA.R_Erdos151_erdos_151_R3.H1 := by
  classical
  intro n G R N hRG htri hbound
  let S := N.filter fun x => ∃ y ∈ N, G.Adj x y
  have subN : S ⊆ N := Finset.filter_subset _ _
  have active {x y} (hx : x ∈ N) (hy : y ∈ N) (h : R.Adj x y) : x ∈ S :=
    Finset.mem_filter.mpr ⟨hx, y, hy, hRG h⟩
  by_cases hS : S.Nonempty
  · obtain ⟨s, hs⟩ := hS
    let : Nonempty (↥S) := ⟨⟨s, hs⟩⟩
    let e : S ↪ Fin 7 := (Fintype.equivFin S).toEmbedding.trans
      (Fin.castLEEmb (by rw [Fintype.card_coe]; exact hbound))
    let f (i : Fin 7) : Fin n := (Function.invFun e i).val
    let g (z : Fin n) : Fin 7 := if hz : z ∈ S then e ⟨z, hz⟩ else 0
    have inverse {z} (hz : z ∈ S) : f (g z) = z := by
      simp only [g, dif_pos hz, f]
      exact congrArg Subtype.val (Function.leftInverse_invFun e.injective ⟨z, hz⟩)
    have lands (i) : f i ∈ N := subN (Function.invFun e i).property
    have noTri : (R.comap f).CliqueFree 3 := by
      intro c hc
      have inj : Set.InjOn f (c : Set (Fin 7)) := by
        intro x hx y hy he
        by_contra hn
        have bad : R.Adj (f x) (f y) := hc.isClique hx hy hn
        exact bad.ne he
      exact htri (c.image f) ⟨imageClique R f hc.isClique,
        (Finset.card_image_of_injOn inj).trans hc.card_eq⟩
    obtain ⟨B, hind, hit⟩ := finiteCase (G.comap f) (R.comap f) (fun _ _ h => hRG h) noTri
    let A := B.image f ∪ (N \ S)
    have inN : A ⊆ N := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
        exact lands i
      · exact (Finset.mem_sdiff.mp h).1
    refine ⟨A, inN, ?_, ?_⟩
    · rw [SimpleGraph.isIndepSet_iff] at hind ⊢
      intro x hx y hy hne hadj
      have lift_mem {v} (hv : v ∈ A) (ht : v ∈ S) : v ∈ B.image f :=
        (Finset.mem_union.mp hv).resolve_right (fun h => (Finset.mem_sdiff.mp h).2 ht)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (lift_mem hx (active (inN hx) (inN hy) hadj))
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (lift_mem hy (active (inN hy) (inN hx) hadj.symm))
      exact hind hi hj (ne_of_apply_ne f hne) hadj
    · intro q hq hmax
      by_cases hqs : q ⊆ S
      · have start : (G.comap f).IsClique ((q.image g : Finset (Fin 7)) : Set (Fin 7)) := by
          intro i hi j hj hne
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
          change G.Adj (f (g u)) (f (g v))
          rw [inverse (hqs hu), inverse (hqs hv)]
          exact hmax.1.2 hu hv (ne_of_apply_ne g hne)
        obtain ⟨Q, extended, maximal⟩ := Finite.exists_le_maximal
          (p := fun t : Finset (Fin 7) => (G.comap f).IsClique (t : Set (Fin 7))) start
        have qsub : q ⊆ Q.image f := by
          intro z hz
          exact Finset.mem_image.mpr ⟨g z, extended (Finset.mem_image_of_mem g hz), inverse (hqs hz)⟩
        have Qin : Q.image f ⊆ N := by
          intro z hz
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          exact lands i
        have back : Q.image f ⊆ q := hmax.2 ⟨Qin, imageClique G f maximal.1⟩ qsub
        have proj {i} (hi : i ∈ Q) : f i ∈ q := back (Finset.mem_image_of_mem f hi)
        rcases hit Q ((hq.image g).mono extended) maximal with ⟨i, hi, hiB⟩ | ⟨i, hi, j, hj, hij⟩
        · exact Or.inl ⟨f i, proj hi, Finset.mem_union_left _ (Finset.mem_image_of_mem f hiB)⟩
        · exact Or.inr ⟨f i, proj hi, f j, proj hj, hij⟩
      · obtain ⟨z, hz, hnot⟩ := Finset.not_subset.mp hqs
        exact Or.inl ⟨z, hz, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hmax.1.1 hz, hnot⟩)⟩
  · refine ⟨N, Subset.rfl, ?_, ?_⟩
    · rw [SimpleGraph.isIndepSet_iff]
      intro x hx y hy _ hxy
      exact hS ⟨x, active hx hy hxy⟩
    · intro q hq hmax
      obtain ⟨x, hx⟩ := hq
      exact Or.inl ⟨x, hx, hmax.1.1 hx⟩

private theorem knownSeven151 : OMA.R_Erdos151_erdos_151_R3.H1 := by
  apply transferSeven (SevenCanonical.of_minimal SevenGraphs.graphMask ?_)
  intro G R hmin hRG htri
  apply SevenGraphs.realize
  have hsub := SevenGraphs.subMask hRG
  rcases SevenMasks.classified _ (SevenGraphs.maskBound G)
      (SevenGraphs.perm_not_smaller G hmin) with ⟨s,hs,hstable⟩ | he
  · refine ⟨s,hs,?_,fun q hq hm => Or.inl (hstable.2 q hq hm)⟩
    apply (SevenGraphs.indep_mask R hs).mpr
    have hG := (SevenGraphs.indep_mask G hs).mp hstable.1
    intro x hx y hy hne hr
    exact hG hx hy hne (hRG hr)
  · exact SevenMasks.exceptional_extends he hsub (SevenGraphs.noTriangle R htri)


/-
# A minimal obstruction to a triangle-free hitting graph

Retain the original family of maximal cliques, testing just those that
are still cliques in the graph under consideration. A successful graph
after deleting the negative edges of a balanced signing can be enlarged
by all its positive edges. Every remaining triangle avoids the positive
edges, and every lost maximal clique contains a positive edge.

The elementary triangle helpers are adapted from the parent reduction
Erdos151.erdos_151.R3.H2.R1.H2.R1 by @ThatServerGuy.
-/

namespace SignedCore151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P N : Finset (Sym2 (Fin n))}

lemma two {t : Finset (Fin n)} (ht : 2 ≤ t.card) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y := one_lt_card.mp ht

lemma on_pair {t : Finset (Fin n)} {x y : Fin n} :
    (s(x,y) ∈ t.sym2 ∧ ¬(s(x,y)).IsDiag) ↔ x ∈ t ∧ y ∈ t ∧ x ≠ y := by
  simp only [mk_mem_sym2_iff, Sym2.mk_isDiag_iff, and_assoc, ne_eq]

lemma hit_pair {t : Finset (Fin n)} (h : (∃ e ∈ P, (e ∈ t.sym2 ∧ ¬(e).IsDiag))) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ s(x,y) ∈ P := by
  obtain ⟨e,he,hon⟩ := h
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
    exact ⟨x,hx,y,hy,hne,he⟩

lemma active_adj {x y : Fin n} (h : (∃ q ∈ G.cliqueFinset 3, (s(x,y) ∈ q.sym2 ∧ ¬(s(x,y)).IsDiag))) : G.Adj x y := by
  obtain ⟨t,ht,hon⟩ := h
  obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
  exact ((G.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)).1) hx hy hne

lemma subtriangle {t : Finset (Fin n)} {x y : Fin n}
    (hc : G.IsClique (t : Set (Fin n))) (hc3 : 3 ≤ t.card)
    (hs : ({x,y} : Finset (Fin n)) ⊆ t) (hne : x ≠ y) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ (s(x,y) ∈ q.sym2 ∧ ¬(s(x,y)).IsDiag) := by
  obtain ⟨q,hp,hq,h3⟩ :=
    exists_subsuperset_card_eq hs (show ({x,y} : Finset (Fin n)).card ≤ 3 by
      rw [card_pair hne]; decide) hc3
  refine ⟨q, mem_cliqueFinset_iff.mpr (G.isNClique_iff.mpr ⟨?_,h3⟩), hq,
    on_pair.mpr ⟨hp (by simp),hp (by simp),hne⟩⟩
  exact fun _ hx _ hy hne' => hc (hq hx) (hq hy) hne'

lemma untouched {t : Finset (Fin n)}
    (h : (G.deleteEdges N).IsClique (t : Set (Fin n))) : ¬ (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag)) := by
  intro hh
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hh
  exact (deleteEdges_adj.mp (h hx hy hne)).2 hxy

lemma negative_triangle {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t)
    (hn : ∀ e ∈ N, (∃ q ∈ G.cliqueFinset 3, (e ∈ q.sym2 ∧ ¬(e).IsDiag))) (hit : (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag))) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ (∃ e ∈ N, (e ∈ q.sym2 ∧ ¬(e).IsDiag)) := by
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hit
  have hs : ({x,y} : Finset (Fin n)) ⊆ t :=
    insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
  have h3 : 3 ≤ t.card := by
    by_contra ho
    have eq := eq_of_subset_of_card_le hs (by rw [card_pair hne]; omega)
    obtain ⟨u,hu,hon⟩ := hn _ hxy
    obtain ⟨hx',hy',_⟩ := on_pair.mp hon
    obtain ⟨huc,h3⟩ := G.isNClique_iff.mp (mem_cliqueFinset_iff.mp hu)
    have hu' : t ⊆ u := eq ▸ insert_subset_iff.mpr ⟨hx', singleton_subset_iff.mpr hy'⟩
    have := card_le_card (ht.1.2 huc hu')
    omega
  obtain ⟨q,hq,hqt,hon⟩ := subtriangle ht.1.1 h3 hs hne
  exact ⟨q,hq,hqt,_,hxy,hon⟩

lemma sign_lift (sub : J ≤ G) (hd : Disjoint P N)
    (hp : ∀ e ∈ P, ∃ t ∈ J.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag)
    (hn : ∀ e ∈ N, ∃ t ∈ J.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag)
    (bal : ∀ t ∈ J.cliqueFinset 3, (∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag) ↔
      (∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag))
    (F : SimpleGraph (Fin n)) (le : F ≤ J.deleteEdges N) (free : F.CliqueFree 3)
    (hit : ∀ t, G.IsBigMaximalClique t →
      (J.deleteEdges N).IsClique (t : Set (Fin n)) → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) :
    ∃ R : SimpleGraph (Fin n), R ≤ J ∧ R.CliqueFree 3 ∧ ∀ t, G.IsBigMaximalClique t →
      J.IsClique (t : Set (Fin n)) → ∃ x ∈ t, ∃ y ∈ t, R.Adj x y := by
  let R : SimpleGraph (Fin n) := {
    Adj x y := F.Adj x y ∨ s(x,y) ∈ P
    symm := by
      constructor
      intro x y h
      rw [Sym2.eq_swap]
      exact h.imp Adj.symm id
    loopless := by
      constructor
      intro x h
      exact h.elim (fun e => e.ne rfl) (fun e => (active_adj (hp _ e)).ne rfl)
  }
  have rl : R ≤ J.deleteEdges N := by
    intro x y h
    exact h.elim (fun a => le a) fun e =>
      deleteEdges_adj.mpr ⟨active_adj (hp _ e),disjoint_left.mp hd e⟩
  have rj : R ≤ J := rl.trans (deleteEdges_le _)
  refine ⟨R,rj,?_,?_⟩
  · intro t ht
    have jt : t ∈ J.cliqueFinset 3 := mem_cliqueFinset_iff.mpr (IsNClique.mono rj ht)
    have nt := untouched (N := N) (IsClique.mono rl (R.isNClique_iff.mp ht).1)
    refine free t (F.isNClique_iff.mpr ⟨?_,(R.isNClique_iff.mp ht).2⟩)
    intro x hx y hy ne
    exact ((R.isNClique_iff.mp ht).1 hx hy ne).resolve_right fun e =>
      nt ((bal t jt).mp ⟨_,e,on_pair.mpr ⟨hx,hy,ne⟩⟩)
  intro t tg tj
  by_cases bad : ∃ e ∈ N, e ∈ t.sym2 ∧ ¬e.IsDiag
  · have big : J.IsBigMaximalClique t :=
      ⟨⟨tj,fun _ hc => tg.1.2 (IsClique.mono sub hc)⟩,tg.2⟩
    obtain ⟨q,hq,hqt,qn⟩ := negative_triangle big hn bad
    obtain ⟨x,hx,y,hy,_,e⟩ := hit_pair ((bal _ hq).mpr qn)
    exact ⟨x,hqt hx,y,hqt hy,Or.inr e⟩
  have keep : (J.deleteEdges N).IsClique (t : Set (Fin n)) :=
    fun _ hx _ hy ne => deleteEdges_adj.mpr ⟨tj hx hy ne,
      fun e => bad ⟨_,e,on_pair.mpr ⟨hx,hy,ne⟩⟩⟩
  obtain ⟨x,hx,y,hy,e⟩ := hit t tg keep
  exact ⟨x,hx,y,hy,Or.inl e⟩

lemma minimal (G : SimpleGraph (Fin n))
    (bad : ¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) :
    let Good := fun J : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ J ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → J.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    ∃ J : SimpleGraph (Fin n), J ≤ G ∧ ¬ Good J ∧
      (∀ L : SimpleGraph (Fin n), L < J → Good L) ∧ ¬ J.CliqueFree 3 ∧
      (let active := fun e : Sym2 (Fin n) => ∃ t ∈ J.cliqueFinset 3, e ∈ t.sym2 ∧ ¬e.IsDiag
       let hits := fun (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) =>
         ∃ e ∈ X, e ∈ t.sym2 ∧ ¬e.IsDiag
       ∀ P N : Finset (Sym2 (Fin n)), Disjoint P N →
         (∀ e ∈ P, active e) → (∀ e ∈ N, active e) → N.Nonempty →
         (∀ t ∈ J.cliqueFinset 3, hits P t ↔ hits N t) → False) := by
  intro Good
  let small := fun k : ℕ => ∃ J : SimpleGraph (Fin n),
    J.edgeFinset.card = k ∧ J ≤ G ∧ ¬ Good J
  have ex : ∃ k, small k := by
    refine ⟨_,G,rfl,le_rfl,?_⟩
    rintro ⟨F,sub,free,hit⟩
    exact bad ⟨F,sub,free,fun t tg => hit t tg tg.1.1⟩
  obtain ⟨J,cnt,sub,fail⟩ := Nat.find_spec ex
  have least (L : SimpleGraph (Fin n)) (lt : L < J) : Good L := by
    by_contra no
    have h := Nat.find_min' ex (m := L.edgeFinset.card) ⟨L,rfl,lt.le.trans sub,no⟩
    exact (card_lt_card (edgeFinset_ssubset_edgeFinset.mpr lt)).not_ge (cnt.trans_le h)
  refine ⟨J,sub,fail,least,?_,?_⟩
  · intro free
    refine fail ⟨J,le_rfl,free,?_⟩
    intro t tg tj
    obtain ⟨x,hx,y,hy,ne⟩ := two tg.2
    exact ⟨x,hx,y,hy,tj hx hy ne⟩
  intro active hits P N hd hp hn non bal
  have lt : J.deleteEdges N < J := by
    refine lt_of_le_not_ge (deleteEdges_le _) ?_
    intro h
    obtain ⟨e,he⟩ := non
    induction e using Sym2.inductionOn with
    | _ x y => exact (deleteEdges_adj.mp (h (active_adj (hn _ he)))).2 he
  obtain ⟨F,le,free,hit⟩ := least _ lt
  exact fail (sign_lift sub hd hp hn bal F le free hit)


lemma active_of_minimal (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z := by
  intro Good fail least x y edge
  by_contra none
  let L : SimpleGraph (Fin n) := {
    Adj a b := J.Adj a b ∧ ¬(a = x ∧ b = y) ∧ ¬(b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩
    loopless := by
      constructor
      exact fun _ e => e.1.ne rfl
  }
  have lt : L < J := lt_of_le_not_ge (fun _ _ h => h.1) fun h => (h edge).2.1 ⟨rfl,rfl⟩
  obtain ⟨F,sub,free,hit⟩ := least _ lt
  let R : SimpleGraph (Fin n) := {
    Adj a b := F.Adj a b ∨ (a = x ∧ b = y) ∨ (b = x ∧ a = y)
    symm := by
      constructor
      exact fun _ _ e => e.imp Adj.symm Or.symm
    loopless := by
      constructor
      rintro _ (h|⟨rfl,e⟩|⟨rfl,e⟩)
      · exact h.ne rfl
      · exact edge.ne e
      exact edge.ne e
  }
  have le : R ≤ J := by
    rintro a b (h|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact lt.le (sub h)
    · exact edge
    exact edge.symm
  refine fail ⟨R,le,?_,?_⟩
  · have old {a b c : Fin n} (ab : R.Adj a b) (ac : R.Adj a c) (bc : R.Adj b c) :
        F.Adj a b := by
      rcases ab with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h
      · exact (none ⟨c,le ac,le bc⟩).elim
      exact (none ⟨c,le bc,le ac⟩).elim
    intro t tri
    obtain ⟨a,b,c,ab,ac,bc,eq⟩ := is3Clique_iff.mp tri
    exact free t (is3Clique_iff.mpr
      ⟨a,b,c,old ab ac bc,old ac ab bc.symm,old bc ab.symm ac.symm,eq⟩)
  intro t tg tj
  by_cases h : x ∈ t ∧ y ∈ t
  · exact ⟨x,h.1,y,h.2,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  have keep : L.IsClique (t : Set (Fin n)) := by
    intro a ha b hb ne
    exact ⟨tj ha hb ne,fun e => h ⟨e.1 ▸ ha,e.2 ▸ hb⟩,fun e => h ⟨e.1 ▸ hb,e.2 ▸ ha⟩⟩
  obtain ⟨a,ha,b,hb,e⟩ := hit _ tg keep
  exact ⟨a,ha,b,hb,Or.inl e⟩

end SignedCore151


/- A link bound inside an edge-minimal obstruction. -/

namespace SignedCore151

open Finset SimpleGraph
open scoped Classical

-- The star construction below is adapted from @ellisjr's extend_star.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/19555dc63ab3656539900ad4586e8c1b3a56d035/reductions/Erdos151.erdos_151.R3.lean#L245-L309
/-- In an edge-minimal obstruction, every incident vertex has at least
eight neighbours that are nonisolated in its link. We only require the
old triangle-free graph to hit surviving maximal cliques of the ambient
graph. Deleting the star preserves precisely the obligations avoiding v. -/
theorem many (small : OMA.R_Erdos151_erdos_151_R3.H1) {n : ℕ}
    (G J : SimpleGraph (Fin n)) :
    let Good := fun L : SimpleGraph (Fin n) =>
      ∃ F : SimpleGraph (Fin n), F ≤ L ∧ F.CliqueFree 3 ∧
        ∀ t, G.IsBigMaximalClique t → L.IsClique (t : Set (Fin n)) →
          ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
    J ≤ G → ¬ Good J → (∀ L : SimpleGraph (Fin n), L < J → Good L) →
      ∀ v u, J.Adj v u →
      let N := univ.filter (J.Adj v)
      8 ≤ (N.filter fun x => ∃ y ∈ N, J.Adj x y).card := by
  intro Good sub bad minimal v u hvu N
  by_contra! few
  let L : SimpleGraph (Fin n) := {
    Adj := fun x y => J.Adj x y ∧ x ≠ v ∧ y ≠ v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => J.irrefl h.1⟩
  }
  have lt : L < J :=
    ⟨fun _ _ h => h.1, fun h => (@h v u hvu).2.1 rfl⟩
  obtain ⟨R, rsub, tf, hit⟩ := minimal L lt
  obtain ⟨A, hA, indep, link⟩ := small n J R N (rsub.trans lt.le) tf (by omega)
  have hN {x} (hx : x ∈ A) := (mem_filter.mp (hA hx)).2
  have hvA : v ∉ A := fun h => J.irrefl (hN h)
  let F : SimpleGraph (Fin n) := {
    Adj := fun x y => R.Adj x y ∨ (x = v ∧ y ∈ A) ∨ (y = v ∧ x ∈ A)
    symm := ⟨fun _ _ e => e.elim (fun h => Or.inl h.symm)
      (fun h => Or.inr h.symm)⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
      · exact R.irrefl h
      · exact hvA ha
      · exact hvA ha⟩
  }
  have old {x y} (hx : x ≠ v) (hy : y ≠ v) (exy : F.Adj x y) : R.Adj x y :=
    exy.resolve_right (fun h => h.elim (fun e => hx e.1) (fun e => hy e.1))
  have leaf {y} (e : F.Adj v y) : y ∈ A := by
    rcases e with e | ⟨_, ha⟩ | ⟨_, ha⟩
    · exact ((rsub e).2.1 rfl).elim
    · exact ha
    · exact (hvA ha).elim
  have no_at {x y} (hx : F.Adj v x) (hy : F.Adj v y) (e : F.Adj x y) : False :=
    indep (leaf hx) (leaf hy) e.ne (old hx.ne.symm hy.ne.symm e)
  apply bad
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x y e
    rcases e with e | ⟨rfl, ha⟩ | ⟨rfl, ha⟩
    · exact (rsub e).1
    · exact hN ha
    · exact (hN ha).symm
  · intro t ht
    obtain ⟨x,y,z,exy,exz,eyz,_⟩ := is3Clique_iff.mp ht
    by_cases hx : x = v
    · subst x; exact no_at exy exz eyz
    by_cases hy : y = v
    · subst y; exact no_at exy.symm eyz exz
    by_cases hz : z = v
    · subst z; exact no_at exz.symm eyz.symm exy
    exact tf _ (is3Clique_triple_iff.mpr ⟨old hx hy exy, old hx hz exz, old hy hz eyz⟩)
  · intro t ht clique
    by_cases hv : v ∈ t
    · have hbig : J.IsBigMaximalClique t := by
        refine ⟨⟨clique, ?_⟩, ht.2⟩
        intro q hq htq
        exact ht.1.2 (fun _ hx _ hy hxy => sub (hq hx hy hxy)) htq
      obtain ⟨hne, hmax⟩ :=
        OMA.R_Erdos151_erdos_151_R3.erase_in_link J univ t v hv hbig (subset_univ _)
      rcases link (t.erase v) hne hmax with ⟨x,hx,ha⟩ | ⟨x,hx,y,hy,e⟩
      · exact ⟨v,hv,x,mem_of_mem_erase hx,Or.inr (Or.inl ⟨rfl,ha⟩)⟩
      · exact ⟨x,mem_of_mem_erase hx,y,mem_of_mem_erase hy,Or.inl e⟩
    · have not_v {x} (hx : x ∈ t) : x ≠ v := fun h => hv (h ▸ hx)
      obtain ⟨x,hx,y,hy,e⟩ :=
        hit t ht (fun _ ha _ hb hab => ⟨clique ha hb hab, not_v ha, not_v hb⟩)
      exact ⟨x,hx,y,hy,Or.inl e⟩

end SignedCore151


/- The triangle incidence map has trivial kernel over the rationals. -/

namespace Signed151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

def On (e : Sym2 (Fin n)) (t : Finset (Fin n)) : Prop :=
  e ∈ t.sym2 ∧ ¬e.IsDiag

def Active (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : Prop :=
  ∃ t ∈ G.cliqueFinset 3, On e t

def Hits (X : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) : Prop :=
  ∃ e ∈ X, On e t

def Rigid (G : SimpleGraph (Fin n)) : Prop :=
  ∀ P N : Finset (Sym2 (Fin n)), Disjoint P N →
    (∀ e ∈ P, Active G e) → (∀ e ∈ N, Active G e) → N.Nonempty →
    (∀ t ∈ G.cliqueFinset 3, Hits P t ↔ Hits N t) → False

private noncomputable def incidence (X : Finset (Sym2 (Fin n))) (Y : Finset (Finset (Fin n))) :
    (X → ℚ) →ₗ[ℚ] (Y → ℚ) where
  toFun f t := ∑ e : X with On e.val t.val, f e
  map_add' f g := by
    funext t
    simp only [Pi.add_apply, sum_add_distrib]
  map_smul' r f := by
    funext t
    simp [Finset.mul_sum]

/-- The signs of any vector annihilated by incidence balance on every triangle. -/
private lemma signs {G : SimpleGraph (Fin n)} {X : Finset (Sym2 (Fin n))}
    (f : X → ℚ) (hf : incidence X ((G.cliqueFinset 3).filter (Hits X)) f = 0)
    (t : Finset (Fin n)) (ht : t ∈ G.cliqueFinset 3) :
    Hits ((univ.filter fun e : X => 0 < f e).image Subtype.val) t ↔
    Hits ((univ.filter fun e : X => f e < 0).image Subtype.val) t := by
  have hsum : ∀ e : X, On e.val t → (∑ i : X with On i.val t, f i) = 0 := by
    intro e he
    exact congrFun hf ⟨t, mem_filter.mpr ⟨ht, e.val, e.property, he⟩⟩
  constructor
  · rintro ⟨x, hx, hx'⟩
    by_contra hn
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    apply (hsum e hx').not_gt
    apply sum_pos' _ ⟨e, mem_filter.mpr ⟨mem_univ _,hx'⟩, (mem_filter.mp he).2⟩
    intro i hi
    exact not_lt.mp fun h => hn ⟨i.val, mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, (mem_filter.mp hi).2⟩
  · rintro ⟨x, hx, hx'⟩
    by_contra hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    apply (hsum e hx').not_lt
    apply sum_neg' _ ⟨e, mem_filter.mpr ⟨mem_univ _,hx'⟩, (mem_filter.mp he).2⟩
    intro i hi
    exact not_lt.mp fun h => hp ⟨i.val, mem_image.mpr
      ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩, (mem_filter.mp hi).2⟩

/-- Every family of triangle edges meets at least as many distinct triangles. -/
theorem hall (G : SimpleGraph (Fin n)) (h : Rigid G) (X : Finset (Sym2 (Fin n)))
    (hx : ∀ e ∈ X, Active G e) :
    X.card ≤ ((G.cliqueFinset 3).filter (Hits X)).card := by
  let Y := (G.cliqueFinset 3).filter (Hits X)
  suffices hinj : Function.Injective (incidence X Y) by
    simpa only [Module.finrank_pi, Fintype.card_coe] using
      LinearMap.finrank_le_finrank_of_injective hinj
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  let P := (univ.filter fun e : X => 0 < f e).image Subtype.val
  let N := (univ.filter fun e : X => f e < 0).image Subtype.val
  have hd : Disjoint P N := by
    refine disjoint_left.mpr fun x hp hn => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨j,hj,hji⟩ := mem_image.mp hn
    have eq : j = i := Subtype.ext hji
    subst j
    exact (mem_filter.mp hi).2.not_ge (mem_filter.mp hj).2.le
  have ha (U : Finset X) : ∀ e ∈ U.image Subtype.val, Active G e := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact hx i.val i.property
  have hb : ∀ t ∈ G.cliqueFinset 3, Hits P t ↔ Hits N t := signs f hf
  funext e
  apply le_antisymm
  · exact not_lt.mp fun he => h N P hd.symm (ha _) (ha _)
      ⟨e.val, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩
      (fun t ht => (hb t ht).symm)
  · exact not_lt.mp fun he => h P N hd (ha _) (ha _)
      ⟨e.val, mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩⟩ hb

end Signed151

/- Count each triangle in the obstruction six times using ordered adjacent pairs. -/
namespace SignedCore151
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}


lemma count_six (J : SimpleGraph (Fin n)) [DecidableRel J.Adj] :
    let N := fun v => univ.filter (J.Adj v)
    6 * (J.cliqueFinset 3).card ≤
      ∑ v, ∑ u ∈ N v, ((N v).filter (J.Adj u)).card := by
  intro N
  let T := J.cliqueFinset 3
  let incid := fun (v u : Fin n) (t : Finset (Fin n)) => v ∈ t ∧ u ∈ t
  have first (t) (ht : t ∈ T) :
      6 ≤ ∑ v : Fin n, ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := by
    obtain ⟨cl,sz⟩ := J.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)
    have inside (v) (hv : v ∈ t) : 2 ≤ ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      have eq := card_erase_of_mem hv
      have sub : t.erase v ⊆ (N v).filter fun u => incid v u t := by
        intro u hu
        obtain ⟨ne,h⟩ := mem_erase.mp hu
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cl hv h ne.symm⟩,hv,h⟩
      have := card_le_card sub
      omega
    have z := sum_le_sum inside
    rw [sum_const, smul_eq_mul, sz] at z
    exact z.trans (sum_le_sum_of_subset (subset_univ _))
  have last (v u : Fin n) (hu : u ∈ N v) :
      (∑ t ∈ T, if incid v u t then (1:ℕ) else 0) ≤ ((N v).filter (J.Adj u)).card := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have vu : J.Adj v u := (mem_filter.mp hu).2
    let B := (N v).filter (J.Adj u)
    have sub : T.filter (incid v u) ⊆ B.image (fun w => ({v,u,w} : Finset (Fin n))) := by
      intro t ht
      obtain ⟨ht,hv,hu⟩ := mem_filter.mp ht
      obtain ⟨cl,sz⟩ := J.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)
      have more : ¬ t ⊆ ({v,u} : Finset (Fin n)) := by
        intro sub
        have := card_le_card sub
        rw [card_pair vu.ne, sz] at this
        omega
      obtain ⟨w,hw,no⟩ := not_subset.mp more
      simp only [mem_insert,mem_singleton,not_or] at no
      have h : w ∈ B := mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_univ _,cl hv hw (Ne.symm no.1)⟩,cl hu hw (Ne.symm no.2)⟩
      refine mem_image.mpr ⟨w,h,eq_of_subset_of_card_le ?_ ?_⟩
      · exact insert_subset_iff.mpr ⟨hv,insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hw⟩⟩
      rw [card_insert_of_notMem (by simp [vu.ne, Ne.symm no.1]),card_pair (Ne.symm no.2),sz]
    exact (card_le_card sub).trans card_image_le
  calc
    _ = ∑ _t ∈ T, (6:ℕ) := by simp [T,mul_comm]
    _ ≤ ∑ t ∈ T, ∑ v : Fin n, ∑ u ∈ N v, if incid v u t then (1:ℕ) else 0 := sum_le_sum first
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun v _ => ?_
      rw [sum_comm]
      exact sum_le_sum (last v)

lemma focus (G J : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (triangle : ¬ J.CliqueFree 3)
    (hall : J.edgeFinset.card ≤ (J.cliqueFinset 3).card) :
    ∃ v : Fin n, let P := univ.filter (J.Adj v)
                 let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
                 let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
                 let R := ∑ x ∈ P, min 19 (2*(univ.filter (J.Adj x)).card)
                 let L := 9*P.card + 6*D + P.card*min 19 (2*P.card)
                 let U := 3*M + 6*P.card*(univ.filter (G.Adj v)).card + R
                 P.Nonempty ∧ L ≤ U ∧ (L = U → 3*P.card ≤ M) := by
  let N := fun v => univ.filter (J.Adj v)
  let q := fun v => (N v).card
  let d := fun v => (univ.filter (G.Adj v)).card
  let D := fun v => ∑ x ∈ N v, d x
  let M := fun v => ∑ x ∈ N v, ((N v).filter (J.Adj x)).card
  have qeq (v) : q v = J.degree v := by
    rw [← J.card_neighborFinset_eq_degree]
    unfold q
    apply congrArg Finset.card
    ext x
    simp [N]
  have enough : ∑ v, 3 * q v ≤ ∑ v, M v := by
    have z := count_six J
    rw [← mul_sum]
    simp_rw [qeq]
    rw [J.sum_degrees_eq_twice_card_edges]
    exact le_trans (by omega : _ ≤ 6 * (J.cliqueFinset 3).card) z
  have swap (f : Fin n → ℕ) : ∑ v, ∑ x ∈ N v, f x = ∑ v, q v*f v := by
    unfold N
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ v, J.Adj v x ↔ J.Adj x v from fun v => J.adj_comm v x]
    rw [← sum_filter,sum_const, smul_eq_mul]
  let g := fun x => min 19 (2*q x)
  let R := fun v => ∑ x ∈ N v, g x
  let a := fun v => 9*q v + 6*D v + q v*g v
  let b := fun v => 3*M v + 6*q v*d v + R v
  have all : ∑ v, a v ≤ ∑ v, b v := by
    have dd : ∑ v, D v = ∑ v, q v*d v := swap d
    have rr : ∑ v, R v = ∑ v, q v*g v := swap g
    unfold a b
    simp only [sum_add_distrib, mul_assoc, ← mul_sum]
    rw [dd,rr]
    rw [← mul_sum] at enough
    omega
  by_cases f : ∃ v, a v < b v
  · obtain ⟨v,hv⟩ := f
    refine ⟨v,?_,hv.le,fun e => (hv.ne e).elim⟩
    change (N v).Nonempty
    by_contra! he
    simp [a,b,M,q,R,he] at hv
  push Not at f
  have eq (v) : a v = b v := by
    by_contra ne
    exact all.not_gt (sum_lt_sum (fun i _ => f i) ⟨v,mem_univ _,(f v).lt_of_ne (Ne.symm ne)⟩)
  have ex : ∃ v, (N v).Nonempty ∧ 3*q v ≤ M v := by
    by_contra! h
    have le (v) (_ : v ∈ univ) : M v ≤ 3*q v := by
      by_cases e : (N v).Nonempty
      · exact (h v e).le
      simp [M,not_nonempty_iff_eq_empty.mp e]
    apply enough.not_gt
    apply sum_lt_sum le
    unfold CliqueFree at triangle
    push Not at triangle
    obtain ⟨t,ht⟩ := triangle
    obtain ⟨a,b,c,ab,_⟩ := is3Clique_iff.mp ht
    exact ⟨a,mem_univ _,h a ⟨b,mem_filter.mpr ⟨mem_univ _,ab⟩⟩⟩
  obtain ⟨v,hv,good⟩ := ex
  exact ⟨v,hv,(eq v).le,fun _ => good⟩
end SignedCore151
open Finset SimpleGraph
open scoped Classical

theorem focus_obstruction : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
    ∃ J : SimpleGraph (Fin n), J ≤ G ∧
      (∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) ∧
      (∀ x y, J.Adj x y → 8 ≤ (univ.filter (J.Adj x)).card) ∧
      ∃ v : Fin n,
        let P := univ.filter (J.Adj v)
        let q := P.card
        let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
        let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
        let R := ∑ x ∈ P, min 19 (2*(univ.filter (J.Adj x)).card)
        let L := 9*q + 6*D + q*min 19 (2*q)
        let U := 3*M + 6*q*(univ.filter (G.Adj v)).card + R
        P.Nonempty ∧ L ≤ U ∧ (L = U → 3*q ≤ M) := by
  intro n G bad
  obtain ⟨J,sub,fail,least,tri,rigid⟩ := SignedCore151.minimal G bad
  have act := SignedCore151.active_of_minimal G J fail least
  have many := SignedCore151.many knownSeven151 G J sub fail least
  have hall : J.edgeFinset.card ≤ (J.cliqueFinset 3).card := by
    refine (Signed151.hall J rigid J.edgeFinset ?_).trans (card_le_card (filter_subset _ _))
    intro e he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have xy : J.Adj x y := by simpa using he
      obtain ⟨z,xz,yz⟩ := act x y xy
      refine ⟨{x,y,z}, mem_cliqueFinset_iff.mpr
        (is3Clique_iff.mpr ⟨x,y,z,xy,xz,yz,rfl⟩),?_⟩
      exact SignedCore151.on_pair.mpr ⟨by simp,by simp,xy.ne⟩
  refine ⟨J,sub,act,?_,SignedCore151.focus G J tri hall⟩
  intro x y xy
  exact (many x y xy).trans (card_le_card (filter_subset _ _))


/- Local restrictions on a counterexample. -/

/- Free sets and local improvements in the ambient graph. -/

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n))

def Free (S : Finset (Fin n)) : Prop :=
  ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S

def Stable (S : Finset (Fin n)) : Prop :=
  (∀ x ∉ S, ¬ Free G (insert x S)) ∧
  (∀ a ∈ S, ∀ x ∉ S, ∀ y ∉ S, x ≠ y → ¬ Free G (insert x (insert y (S.erase a))))

def Active (x y : Fin n) : Prop :=
  G.Adj x y ∧ ∃ z, G.Adj x z ∧ G.Adj y z

noncomputable def weight (S : Finset (Fin n)) (x : Fin n) : ℕ :=
  2 * (S.filter (G.Adj x)).card - (S.filter (Active G x)).card

end Weighted151


/- The charge at each possible pivot is at most two. -/

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y z a : Fin n}

private lemma triple {T : Finset (Fin n)} {a b c : Fin n}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    3 ≤ T.card ∧ (T.card ≤ 3 → ∀ d ∈ T, d = a ∨ d = b ∨ d = c) := by
  have size : ({a,b,c} : Finset (Fin n)).card = 3 := by
    rw [card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
  have sub : ({a,b,c} : Finset (Fin n)) ⊆ T :=
    insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  refine ⟨size.ge.trans (card_le_card sub), ?_⟩
  intro small d hd
  rw [← eq_of_subset_of_card_le sub (small.trans size.ge)] at hd
  simpa only [mem_insert, mem_singleton] using hd

/-- A maximal clique cannot consist entirely of neighbours of any vertex. -/
private lemma misses {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t) (v : Fin n) :
    ∃ u ∈ t, ¬ G.Adj v u := by
  by_contra! all
  have h : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun u hu _ => all u hu)
  have hv : v ∈ t := ht.1.2 h (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all v hv)

private lemma blocked {T : Finset (Fin n)} (free : Free G S)
    (sub : T ⊆ S) (bad : ¬ Free G (insert x T)) :
    ∃ t, G.IsBigMaximalClique t ∧ t ⊆ insert x T ∧ x ∈ t := by
  unfold Free at bad
  push Not at bad
  obtain ⟨t, ht, hin⟩ := bad
  refine ⟨t, ht, hin, ?_⟩
  by_contra hx
  apply free _ ht
  intro y hy
  exact sub ((mem_insert.mp (hin hy)).resolve_left (fun e => hx (e ▸ hy)))

private lemma weight_lower (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (S.filter (G.Adj x)).card ≤ weight G S x := by
  have inc : S.filter (Active G x) ⊆ S.filter (G.Adj x) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  have := card_le_card inc
  unfold weight
  omega

private lemma lone_lower (ha : a ∈ S.filter (G.Adj x)) (lone : ¬Active G x a) :
    (S.filter (G.Adj x)).card + 1 ≤ weight G S x := by
  have inc : S.filter (Active G x) ⊂ S.filter (G.Adj x) := by
    refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩, ?_⟩
    exact fun back => lone (mem_filter.mp (back ha)).2
  have := card_lt_card inc
  unfold weight
  omega

private lemma neighbor (free : Free G S) (bad : ¬ Free G (insert x S)) :
    (S.filter (G.Adj x)).Nonempty := by
  obtain ⟨t,ht,sub,hx⟩ := blocked free (Subset.refl _) bad
  have h := ht.2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (t.erase x).card by
    rw [card_erase_of_mem hx]; omega)
  obtain ⟨ne, mem⟩ := mem_erase.mp ha
  exact ⟨a, mem_filter.mpr ⟨(mem_insert.mp (sub mem)).resolve_left ne, ht.1.1 hx mem ne.symm⟩⟩

/-- When removing a neighbour fails, a blocker contains a different neighbour
missing the removed one. If its spoke is active there is a second such
remaining neighbour, joined to the first. -/
private lemma failed (free : Free G S) (ha : a ∈ S.filter (G.Adj x))
    (bad : ¬ Free G (insert x (S.erase a))) :
    ∃ c ∈ S.filter (G.Adj x), c ≠ a ∧ ¬G.Adj a c ∧
      (Active G x c → ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj c b) := by
  obtain ⟨t,ht,sub,hx⟩ := blocked free (erase_subset _ _) bad
  have kept {u} (hu : u ∈ t) (ne : x ≠ u) :
      u ∈ S.filter (G.Adj x) ∧ u ≠ a := by
    obtain ⟨h, m⟩ := mem_erase.mp ((mem_insert.mp (sub hu)).resolve_left ne.symm)
    exact ⟨mem_filter.mpr ⟨m, ht.1.1 hx hu ne⟩, h⟩
  obtain ⟨c,hc,miss⟩ := misses ht a
  have xc : x ≠ c := fun e => miss (e ▸ (mem_filter.mp ha).2.symm)
  refine ⟨c,(kept hc xc).1,(kept hc xc).2,miss,?_⟩
  rintro ⟨_,z,xz,cz⟩
  obtain ⟨b,hb,mb⟩ := misses ht z
  have xb : x ≠ b := fun e => mb (e ▸ xz.symm)
  have cb : c ≠ b := fun e => mb (e ▸ cz.symm)
  exact ⟨b,(kept hb xb).1,(kept hb xb).2,ht.1.1 hc hb cb⟩

private lemma replace (free : Free G S) (bad : ¬ Free G (insert x S))
    (light : weight G S x < 4) :
    ∃ a ∈ S, Free G (insert x (S.erase a)) := by
  by_contra! none
  let N := S.filter (G.Adj x)
  have step (a : Fin n) (ha : a ∈ N) := failed free ha (none a (mem_filter.mp ha).1)
  obtain ⟨a,ha⟩ := neighbor free bad
  obtain ⟨c,hc,ca,miss,extend⟩ := step a ha
  have bound : N.card ≤ 3 := (weight_lower G S x).trans (by omega)
  by_cases big : 3 ≤ N.card
  · have all (u : Fin n) (hu : u ∈ N) : Active G x u := by
      by_contra h
      have : N.card + 1 ≤ weight G S x := lone_lower hu h
      omega
    obtain ⟨b,hb,ba,cb⟩ := extend (all c hc)
    have cover := (triple ha hb hc ba.symm ca.symm cb.ne.symm).2 bound
    obtain ⟨d,hd,db,_,extend'⟩ := step b hb
    obtain ⟨e,he,eb,de⟩ := extend' (all d hd)
    rcases cover d hd with rfl|rfl|rfl <;> rcases cover e he with rfl|rfl|rfl
      <;> first | exact db rfl | exact eb rfl | exact G.irrefl de | exact miss de | exact miss de.symm
  · have only_lone {u v : Fin n} (hu : u ∈ N) (hv : v ∈ N) (vu : v ≠ u)
        (ext : Active G x v → ∃ b ∈ N, b ≠ u ∧ G.Adj v b) : ¬ Active G x v := by
      intro h
      obtain ⟨b,hb,bu,vb⟩ := ext h
      exact big (triple hu hv hb vu.symm bu.symm vb.ne).1
    have lone := only_lone ha hc ca extend
    obtain ⟨d,hd,dc,_,extend'⟩ := step c hc
    have lone' := only_lone hc hd dc extend'
    have eq : ({c,d} : Finset (Fin n)) = N := by
      apply eq_of_subset_of_card_le
      · exact insert_subset hc (singleton_subset_iff.mpr hd)
      · rw [card_pair dc.symm]; omega
    have empty : S.filter (Active G x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨us,hu⟩ := mem_filter.mp hu
      have h : u ∈ N := mem_filter.mpr ⟨us,hu.1⟩
      rw [← eq, mem_insert, mem_singleton] at h
      rcases h with h | h
      · exact lone (h ▸ hu)
      · exact lone' (h ▸ hu)
    change 2 * N.card - (S.filter (Active G x)).card < 4 at light
    rw [← eq, card_pair dc.symm, empty] at light
    simp at light

private noncomputable def Q (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) :
    Finset (Fin n) := Sᶜ.filter fun x => Free G (insert x (S.erase a))

private lemma old_block (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) :
    a ∈ S.filter (G.Adj x) ∧
      ∀ z, G.Adj x z → G.Adj a z →
        ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj a b ∧ ¬ G.Adj z b := by
  obtain ⟨out, rep⟩ := mem_filter.mp hx
  have xout := mem_compl.mp out
  obtain ⟨t,ht,sub,xt⟩ := blocked free (Subset.refl _) (stable.1 x xout)
  have at' : a ∈ t := by
    by_contra absent
    apply rep t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => absent (e ▸ hu),h⟩)
  refine ⟨mem_filter.mpr ⟨ha,ht.1.1 xt at' (fun e => xout (e.symm ▸ ha))⟩, ?_⟩
  intro z xz az
  obtain ⟨b,bt,miss⟩ := misses ht z
  have xb : x ≠ b := fun h => miss (h ▸ xz.symm)
  have ab : a ≠ b := fun h => miss (h ▸ az.symm)
  exact ⟨b, mem_filter.mpr ⟨(mem_insert.mp (sub bt)).resolve_left xb.symm,
    ht.1.1 xt bt xb⟩, ab.symm, ht.1.1 at' bt ab, miss⟩

private lemma two_weight (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) : 2 ≤ weight G S x := by
  obtain ⟨ma, more⟩ := old_block free stable ha hx
  by_cases act : Active G x a
  · obtain ⟨_, z, xz, az⟩ := act
    obtain ⟨b,mb,ba,_⟩ := more z xz az
    have sub : ({a,b} : Finset (Fin n)) ⊆ S.filter (G.Adj x) :=
      insert_subset ma (singleton_subset_iff.mpr mb)
    exact (card_pair ba.symm).ge.trans ((card_le_card sub).trans (weight_lower G S x))
  · exact le_trans (Nat.succ_le_succ (card_pos.mpr ⟨_,ma⟩)) (lone_lower ma act)

/-- A pair at a common pivot forces a clique not using the pivot.
Every common neighbour of the pair misses a remaining vertex of this clique. -/
private lemma joined (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : x ≠ y) :
    G.Adj x y ∧ ∀ z, G.Adj x z → G.Adj y z →
      ∃ c ∈ S.filter (G.Adj x), c ≠ a ∧ G.Adj y c ∧ ¬G.Adj z c := by
  obtain ⟨xo, fx⟩ := mem_filter.mp hx
  obtain ⟨yo, fy⟩ := mem_filter.mp hy
  have none := stable.2 a ha x (mem_compl.mp xo) y (mem_compl.mp yo) xy
  obtain ⟨t,ht,sub,xt⟩ := blocked fy (Subset.refl _) none
  have yt : y ∈ t := by
    by_contra absent
    apply fx t ht
    intro u hu
    rcases mem_insert.mp (sub hu) with h | h
    · exact mem_insert.mpr (.inl h)
    · exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => absent (e ▸ hu)))
  refine ⟨ht.1.1 xt yt xy,?_⟩
  intro z xz yz
  obtain ⟨c,ct,miss⟩ := misses ht z
  have xc : x ≠ c := fun h => miss (h ▸ xz.symm)
  have yc : y ≠ c := fun h => miss (h ▸ yz.symm)
  obtain ⟨ca,cs⟩ := mem_erase.mp
    ((mem_insert.mp ((mem_insert.mp (sub ct)).resolve_left xc.symm)).resolve_left yc.symm)
  exact ⟨c,mem_filter.mpr ⟨cs,ht.1.1 xt ct xc⟩,ca,ht.1.1 yt ct yc,miss⟩

/-- When a second replacement exists, the first has at least three neighbours.
If its weight is below four, no third replacement can occur. -/
private lemma shared (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : x ≠ y) :
    3 ≤ weight G S x ∧
       (weight G S x < 4 → Q G S a ⊆ ({x,y} : Finset (Fin n))) := by
  obtain ⟨ma, old⟩ := old_block free stable ha hx
  have xa := (mem_filter.mp ma).2
  have ya := (mem_filter.mp (old_block free stable ha hy).1).2
  obtain ⟨edge, new⟩ := joined stable ha hx hy xy
  obtain ⟨b,mb,ba,ab,yb⟩ := old y edge ya.symm
  obtain ⟨c,mc,ca,yc,ac⟩ := new a xa ya
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, unique⟩ := triple ma mb mc ba.symm ca.symm bc
  have lower := weight_lower G S x
  refine ⟨lo.trans lower,?_⟩
  intro light z hz
  have cover := unique (by omega)
  by_contra out
  rw [mem_insert, mem_singleton] at out
  push Not at out
  obtain ⟨xz, new'⟩ := joined stable ha hx hz out.1.symm
  have yz := (joined stable ha hy hz out.2.symm).1
  have za := (mem_filter.mp (old_block free stable ha hz).1).2
  obtain ⟨d,md,da,yd,zd⟩ := new z xz yz
  obtain ⟨e,me,ea,ze,ae⟩ := new' a xa za
  have dc : d = c := ((cover d md).resolve_left da).resolve_left (fun h => yb (h ▸ yd))
  have ec : e = c := ((cover e me).resolve_left ea).resolve_left (fun h => ae (h.symm ▸ ab))
  exact zd ((ec.trans dc.symm) ▸ ze)

private lemma pivot_cost (free : Free G S) (stable : Stable G S) (ha : a ∈ S) :
    ∑ x ∈ Q G S a, (4 - weight G S x) ≤ 2 := by
  by_cases light : ∃ x ∈ Q G S a, weight G S x < 4
  · obtain ⟨x,hx,low⟩ := light
    by_cases second : ∃ y ∈ Q G S a, x ≠ y
    · obtain ⟨y,hy,xy⟩ := second
      obtain ⟨high, sub⟩ := shared free stable ha hx hy xy
      have high' := (shared free stable ha hy hx xy.symm).1
      have eq : Q G S a = {x,y} :=
        Subset.antisymm (sub low) (insert_subset hx (singleton_subset_iff.mpr hy))
      rw [eq, sum_pair xy]
      omega
    · push Not at second
      have eq : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        exact ⟨fun hy => (second y hy).symm, fun h => h.symm ▸ hx⟩
      have lo := two_weight free stable ha hx
      rw [eq, sum_singleton]
      omega
  · push Not at light
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (light x hx))]
    exact Nat.zero_le _

variable (G S)

/-- Deficiency in the number of incident edges to a stable free set, giving
weight two to edges in no triangle, has total at most twice the set size. -/
theorem pivot (free : Free G S) (stable : Stable G S) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ 2 * S.card := by
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then 4 - weight G S x else 0
  calc
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
        have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa [f, rep] using le
      · exact (Nat.sub_eq_zero_of_le (le_of_not_gt low)).le.trans (Nat.zero_le _)
    _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
    _ ≤ ∑ _a ∈ S, 2 := by
      apply sum_le_sum
      intro a ha
      simpa only [Q, sum_filter, f] using pivot_cost free stable ha
    _ = 2 * S.card := by simp [mul_comm]

end Weighted151


/- Sum weighted pivot deficits over a locally optimal free set. -/
namespace Weighted151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

lemma internal_active (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) {x y : Fin n} (hx : x ∈ S) (hy : y ∈ S)
    (xy : G.Adj x y) : Active G x y := by
  refine ⟨xy,?_⟩
  by_contra none
  apply free {x,y} _ (insert_subset hx (singleton_subset_iff.mpr hy))
  refine ⟨⟨?_,?_⟩,(card_pair xy.ne).ge⟩
  · change G.IsClique (({x,y} : Finset (Fin n)) : Set (Fin n))
    rw [coe_insert,coe_singleton,isClique_pair]
    exact fun _ => xy
  intro t cl sub z hz
  by_contra h
  simp only [mem_insert,mem_singleton,not_or] at h
  exact none ⟨z,cl (sub (mem_insert_self _ _)) hz (Ne.symm h.1),
    cl (sub (mem_insert_of_mem (mem_singleton_self _))) hz (Ne.symm h.2)⟩

theorem weighted (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (free : Free G S)
    (stable : Stable G S) :
    4*n + (∑ x ∈ S, (univ.filter (Active G x)).card) + (∑ x ∈ S, (S.filter (G.Adj x)).card) +
      (∑ y ∈ Sᶜ, (weight G S y - 4)) ≤ 6*S.card + 2*(∑ x ∈ S, (univ.filter (G.Adj x)).card) := by
  have add (y : Fin n) :
      weight G S y + (S.filter (Active G y)).card = 2 * (S.filter (G.Adj y)).card := by
    have e : S.filter (Active G y) ⊆ S.filter (G.Adj y) := by
      intro z hz
      obtain ⟨h,a⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h,a.1⟩
    have := card_le_card e
    unfold weight
    omega
  have mid : (∑ y ∈ S, weight G S y) = ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    refine sum_congr rfl ?_
    intro x hx
    have eq : S.filter (Active G x) = S.filter (G.Adj x) := by
      ext z
      simp only [mem_filter]
      exact ⟨fun ⟨a,b⟩ => ⟨a,b.1⟩,fun ⟨a,b⟩ => ⟨a,internal_active G S free hx a b⟩⟩
    have e := add x
    rw [eq] at e
    omega
  have sy (x y : Fin n) : Active G x y ↔ Active G y x :=
    ⟨fun ⟨h,z,a,b⟩ => ⟨h.symm,z,b,a⟩,fun ⟨h,z,a,b⟩ => ⟨h.symm,z,b,a⟩⟩
  have swap (R : Fin n → Fin n → Prop) [DecidableRel R] (sym : ∀ a b, R a b ↔ R b a) :
      (∑ y, (S.filter (R y)).card) = ∑ x ∈ S, (univ.filter (R x)).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [sym]
  have tot := sum_congr (s₁ := univ) rfl (fun y _ => add y)
  rw [sum_add_distrib,← mul_sum,swap (Active G) sy,swap G.Adj G.adj_comm,
      ← sum_add_sum_compl S (weight G S),mid] at tot
  have diff (y : Fin n) : weight G S y + (4 - weight G S y) =
      4 + (weight G S y - 4) := by omega
  have bal := sum_congr (s₁ := Sᶜ) rfl (fun y _ => diff y)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at bal
  have := pivot G S free stable
  have h := card_le_univ S
  rw [Fintype.card_fin] at h
  omega
end Weighted151


/- A centre with maximum possible degree cannot carry the selected triangle surplus. -/

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

private lemma stable_of_cap {n b : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (cap : ∀ T : Finset (Fin n), Free G T → T.card ≤ b) (full : S.card = b) :
    Stable G S := by
  constructor
  · intro x hx fr
    have bound := cap _ fr
    rw [card_insert_of_notMem hx,full] at bound
    omega
  · intro a ha x hx y hy ne fr
    have bound := cap _ fr
    have no_y : y ∉ S.erase a := fun h => hy (mem_of_mem_erase h)
    have no_x : x ∉ insert y (S.erase a) := by
      intro h
      exact hx (mem_of_mem_erase ((mem_insert.mp h).resolve_left ne))
    rw [card_insert_of_notMem no_x, card_insert_of_notMem no_y,
      card_erase_of_mem ha,full] at bound
    omega

private lemma star_free {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro t ht sub
  have all (x : Fin n) (hx : x ∈ t) := (mem_filter.mp (sub hx)).2
  have cl : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun x hx _ => all x hx)
  have hv : v ∈ t := ht.1.2 cl (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all _ hv)

theorem full_degree {n : ℕ} (G J : SimpleGraph (Fin n))
    (b : ℕ) (hb : 8 ≤ b) (ht : b ≤ 11)
    (hn : 2*b^2 + 4*b + 4 < 4*n + 80) (sub : J ≤ G)
    (cap : ∀ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ b)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (v : Fin n) (P : Finset (Fin n)) (hv : ∀ x ∈ P, J.Adj v x)
    (hq : 8 ≤ P.card) (ha : ∀ x ∈ P, 8 ≤ (univ.filter (J.Adj x)).card)
    (hc : ∀ x ∈ P, 1 ≤ (P.filter (J.Adj x)).card)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (ineq :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 19 (2*(univ.filter (J.Adj x)).card)
      let L := 9*q + 6*D + q*min 19 (2*q)
      let U := 3*M + 6*q*(univ.filter (G.Adj v)).card + R
      L ≤ U ∧ (L = U → 3*q ≤ M))
    (full : (univ.filter (G.Adj v)).card = b) : False := by
  have _range : b ∈ Icc 8 11 := mem_Icc.mpr ⟨hb,ht⟩
  let S := univ.filter (G.Adj v)
  let A := univ.filter (Active G v)
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let D := ∑ x ∈ P, d x
  let R := ∑ x ∈ P, (univ.filter (J.Adj x)).card
  have size : S.card = b := full
  have ofA : A ⊆ S := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have PA : P ⊆ A := by
    intro x hx
    obtain ⟨z,hz⟩ := card_pos.mp (hc x hx)
    obtain ⟨hz,adj⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,sub (hv x hx), z, sub (hv z hz), sub adj⟩
  have PS := PA.trans ofA
  have Rbound : R + A.card ≤ (∑ x ∈ S, p x) + P.card := by
    have core : R ≤ ∑ x ∈ P, p x := by
      apply sum_le_sum
      intro x _
      apply card_le_card
      intro y hy
      obtain ⟨hu,edge⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hu,sub edge, act _ _ edge⟩
    have extra : (A \ P).card ≤ ∑ x ∈ S \ P, p x := by
      calc
        (A \ P).card = ∑ _x ∈ A \ P, 1 := by simp
        _ ≤ ∑ x ∈ A \ P, p x := by
          apply sum_le_sum
          intro x hx
          obtain ⟨vx,z,vz,xz⟩ := (mem_filter.mp (mem_sdiff.mp hx).1).2
          exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,vx.symm,z,xz,vz⟩⟩
        _ ≤ _ := sum_le_sum_of_subset (sdiff_subset_sdiff ofA (Subset.refl _))
    have split : (∑ x ∈ S \ P, p x) + (∑ x ∈ P, p x) = ∑ x ∈ S, p x := sum_sdiff PS
    have card := card_sdiff_add_card_eq_card PA
    omega
  have Dbound : (∑ x ∈ S, d x) + P.card * b ≤ D + b*b := by
    have extra : (∑ x ∈ S \ P, d x) ≤ (S \ P).card * b := by
      simpa only [sum_const, smul_eq_mul] using
        sum_le_sum (s := S \ P) (f := d) (g := fun _ => b) (fun x _ => deg x)
    have split : (∑ x ∈ S \ P, d x) + D = ∑ x ∈ S, d x := sum_sdiff PS
    have card : (S \ P).card * b + P.card * b = b*b := by
      rw [← add_mul,card_sdiff_add_card_eq_card PS,size]
    omega
  have Mbound : M ≤ ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    calc
      _ ≤ ∑ x ∈ P, (S.filter (G.Adj x)).card := by
        refine sum_le_sum fun x _ => card_le_card ?_
        intro y hy
        exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1, sub (mem_filter.mp hy).2⟩
      _ ≤ _ := sum_le_sum_of_subset PS
  have surplus : 2*b ≤ (∑ y ∈ Sᶜ, (weight G S y - 4)) + A.card + 4 := by
    have outside : v ∈ Sᶜ := mem_compl.mpr (fun h => G.irrefl (mem_filter.mp h).2)
    have le := single_le_sum (s := Sᶜ) (f := fun y => weight G S y - 4)
      (fun _ _ => Nat.zero_le _) outside
    have eq : weight G S v = 2 * S.card - A.card := by
      unfold weight
      have one : S.filter (G.Adj v) = S := filter_true_of_mem fun _ h => (mem_filter.mp h).2
      have two : S.filter (Active G v) = A := by
        ext y
        exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
          fun h => mem_filter.mpr ⟨ofA h,(mem_filter.mp h).2⟩⟩
      rw [one, two]
    omega
  have weighted_bound := weighted G S (star_free G v) (stable_of_cap cap size)
  change 4*n + (∑ x ∈ S, p x) + (∑ x ∈ S, (S.filter (G.Adj x)).card) +
    (∑ y ∈ Sᶜ, (weight G S y - 4)) ≤ 6*S.card + 2*(∑ x ∈ S, d x) at weighted_bound
  rw [pow_two] at hn
  have estimate : R + M + 2*(P.card*b) < 80 + 2*D + P.card := by omega
  have Rlo : P.card * 8 ≤ R := by
    simpa only [sum_const, smul_eq_mul] using sum_le_sum ha
  have balance : 9*P.card+6*D+P.card*16 ≤ 3*M+6*(P.card*b)+2*R := by
    have hi := ineq.1
    rw [full,mul_assoc 6 P.card b] at hi
    have lo : 16 ≤ min 19 (2*P.card) := by omega
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left P.card lo) _) (hi.trans ?_)
    apply Nat.add_le_add_left
    unfold R
    rw [mul_sum]
    exact sum_le_sum (fun x _ => min_le_right _ _)
  omega

end Weighted151


/- Free sets inside a designated subset. -/

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ}

def Free (G : SimpleGraph (Fin n)) (L S : Finset (Fin n)) : Prop :=
  S ⊆ L ∧ ∀ T ⊆ S, G.IsClique (T : Set (Fin n)) → 2 ≤ T.card →
    ∃ x ∈ L, ∀ y ∈ T, G.Adj x y

def Small (G : SimpleGraph (Fin n)) : Prop :=
  ∀ L : Finset (Fin n), ∃ S, Free G L S ∧ (1 ≤ L.card → 1 ≤ S.card) ∧
    (3 ≤ L.card → 2 ≤ S.card) ∧ (6 ≤ L.card → 3 ≤ S.card) ∧ (9 ≤ L.card → 4 ≤ S.card)

end Block151

/- Protecting a prescribed neighbourhood subset. -/

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P E L : Finset (Fin n)}
  {A B : Fin n → Finset (Fin n)} {v : Fin n}

lemma join_free (sub : J ≤ G) (hv : ∀ x ∈ P, J.Adj v x)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (ha : ∀ x ∈ P, ∀ y ∈ A x, J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x)
    (hb : ∀ x ∈ P, Free G (A x) (B x))
    (hl : ∀ y ∈ L, ∀ x ∈ P, G.Adj x y → y ∈ B x)
    (S : Finset (Fin n)) (hs : Free G L S) :
    Free G univ (P ∪ S) := by
  refine ⟨subset_univ _,?_⟩
  intro T ht clique sz
  by_cases inP : T ⊆ P
  · exact ⟨v,mem_univ _,fun y hy => sub (hv _ (inP hy))⟩
  obtain ⟨y,hy,np⟩ := not_subset.mp inP
  have ys : y ∈ S := (mem_union.mp (ht hy)).resolve_left np
  by_cases inS : T ⊆ S
  · obtain ⟨z,_,hz⟩ := hs.2 T inS clique sz
    exact ⟨z,mem_univ _,hz⟩
  obtain ⟨x,hx,ns⟩ := not_subset.mp inS
  have xp : x ∈ P := (mem_union.mp (ht hx)).resolve_right ns
  have yx : y ≠ x := fun e => np (e.symm ▸ xp)
  have xy : G.Adj x y := clique hx hy yx.symm
  have yb := hl y (hs.1 ys) x xp xy
  have ya := ha x xp y ((hb x xp).1 yb)
  have keep : T.erase x ⊆ B x := by
    intro z hz
    obtain ⟨zx,zt⟩ := mem_erase.mp hz
    have zp : z ∉ P := by
      intro zp
      have zy : z ≠ y := fun e => np (e ▸ zp)
      exact zx (ya.2 z zp (clique zt hy zy))
    have zs := (mem_union.mp (ht zt)).resolve_left zp
    exact hl z (hs.1 zs) x xp (clique hx zt zx.symm)
  by_cases sz' : 2 ≤ (T.erase x).card
  · have ic : G.IsClique ((T.erase x : Finset (Fin n)) : Set (Fin n)) :=
      fun _ ha _ hb ne => clique (mem_erase.mp ha).2 (mem_erase.mp hb).2 ne
    obtain ⟨z,za,za'⟩ := (hb x xp).2 _ keep ic sz'
    refine ⟨z,mem_univ _,?_⟩
    intro t h
    by_cases tx : t = x
    · subst t
      exact (sub (ha _ xp z za).1).symm
    exact za' t (mem_erase.mpr ⟨tx,h⟩)
  have eq : ({x,y} : Finset (Fin n)) = T :=
    eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)
      (by rw [card_pair yx.symm]; rw [card_erase_of_mem hx] at sz'; omega)
  obtain ⟨z,xz,yz⟩ := act x y ya.1
  refine ⟨z,mem_univ _,?_⟩
  rw [← eq]
  intro t ht
  rcases mem_insert.mp ht with rfl|hh
  · exact xz.symm
  rw [mem_singleton.mp hh]
  exact yz.symm

lemma remainder {b : ℕ} (ht : b ≤ 11) (sub : J ≤ G) (small : Small G)
    (cap : ∀ S, Free G univ S → S.card ≤ b)
    (hv : ∀ x ∈ P, J.Adj v x) (hq : 8 ≤ P.card)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (ha : ∀ x ∈ P, ∀ y ∈ A x, J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x)
    (hb : ∀ x ∈ P, Free G (A x) (B x))
    (hl : ∀ y ∈ L, ∀ x ∈ P, G.Adj x y → y ∈ B x)
    (sep : Disjoint P L) :
    L.card ≤ (if b ≤ P.card then 0 else if b ≤ P.card + 1 then 2 else if b ≤ P.card + 2 then 5 else 8) := by
  obtain ⟨S,hs,a,b,c,d⟩ := small L
  have h := cap _ (join_free sub hv act ha hb hl S hs)
  rw [card_union_of_disjoint (sep.mono_right hs.1)] at h
  split_ifs <;> omega

end Block151

/- Count guards by incidences with the prescribed anchors. -/

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P E L : Finset (Fin n)}
  {A B : Fin n → Finset (Fin n)} {v : Fin n}

lemma column_cost (sub : J ≤ G)
    (ha : ∀ x ∈ P, ∀ y, y ∈ A x ↔ y ∈ E ∧ J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x)
    (hb : ∀ x ∈ P, B x ⊆ A x)
    (hl : ∀ y ∈ E, y ∈ L ↔ ∀ x ∈ P, G.Adj x y → y ∈ B x)
    (y : Fin n) (hy : y ∈ E) :
    2 * (if y ∈ L then 0 else 1) + (P.filter fun x => J.Adj x y).card +
      2 * (P.filter fun x => y ∈ B x).card ≤
    2 * (P.filter fun x => G.Adj x y).card + (P.filter fun x => y ∈ A x).card := by
  have jg : P.filter (fun x => J.Adj x y) ⊆ P.filter (fun x => G.Adj x y) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,sub (mem_filter.mp h).2⟩
  have aj : P.filter (fun x => y ∈ A x) ⊆ P.filter (fun x => J.Adj x y) := by
    intro x hx
    obtain ⟨xp,ya⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xp,((ha x xp y).mp ya).2.1⟩
  have ba : P.filter (fun x => y ∈ B x) ⊆ P.filter (fun x => y ∈ A x) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,hb _ (mem_filter.mp h).1 (mem_filter.mp h).2⟩
  have := card_le_card jg
  have := card_le_card aj
  have := card_le_card ba
  by_cases yl : y ∈ L
  · rw [if_pos yl]
    omega
  rw [if_neg yl]
  have eq : (P.filter fun x => y ∈ B x) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro x h
    obtain ⟨xp,yb⟩ := mem_filter.mp h
    have uniq := ((ha x xp y).mp (hb x xp yb)).2.2
    exact yl ((hl y hy).mpr fun z zp zy => (uniq z zp zy).symm ▸ yb)
  rw [eq,card_empty]
  by_cases two : 1 < (P.filter fun x => G.Adj x y).card
  · omega
  have ja : P.filter (fun x => J.Adj x y) ⊆ P.filter (fun x => y ∈ A x) := by
    intro x hx
    obtain ⟨xp,xy⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨xp,(ha x xp y).mpr ⟨hy,xy,?_⟩⟩
    intro z zp zy
    by_contra ne
    exact two (one_lt_card.mpr ⟨z,mem_filter.mpr ⟨zp,zy⟩,x,jg hx,ne⟩)
  have := card_le_card ja
  have full : 0 < (P.filter fun x => G.Adj x y).card := by
    by_contra! no
    exact yl ((hl y hy).mpr fun x xp xy =>
      (no.not_gt (card_pos.mpr ⟨x,mem_filter.mpr ⟨xp,xy⟩⟩)).elim)
  omega

lemma flip_count (E P : Finset (Fin n)) (r : Fin n → Fin n → Prop) [∀ x y, Decidable (r x y)] :
    ∑ y ∈ E, (P.filter fun x => r x y).card = ∑ x ∈ P, (E.filter (r x)).card := by
  simp only [card_filter]
  rw [sum_comm]

lemma flip_mem (W : Fin n → Finset (Fin n)) (ss : ∀ x ∈ P, W x ⊆ E) :
    ∑ y ∈ E, (P.filter fun x => y ∈ W x).card = ∑ x ∈ P, (W x).card := by
  rw [flip_count E P (fun x y => y ∈ W x)]
  refine sum_congr rfl ?_
  intro x hx
  have e : E.filter (fun y => y ∈ W x) = W x := by
    ext y
    exact mem_filter.trans ⟨And.right,fun h => ⟨ss x hx h,h⟩⟩
  rw [e]

lemma guard_sum (sub : J ≤ G)
    (ha : ∀ x ∈ P, ∀ y, y ∈ A x ↔ y ∈ E ∧ J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x)
    (hb : ∀ x ∈ P, B x ⊆ A x)
    (hl : ∀ y ∈ E, y ∈ L ↔ ∀ x ∈ P, G.Adj x y → y ∈ B x) :
    2 * (E \ L).card + (∑ x ∈ P, (E.filter (J.Adj x)).card) +
    2 * (∑ x ∈ P, (B x).card) ≤
    2 * (∑ x ∈ P, (E.filter (G.Adj x)).card) + ∑ x ∈ P, (A x).card := by
  have ae : ∀ x ∈ P, A x ⊆ E := fun x xp _ ya => ((ha x xp _).mp ya).1
  have be : ∀ x ∈ P, B x ⊆ E := fun x xp => (hb x xp).trans (ae x xp)
  have cnt := sum_le_sum (column_cost sub ha hb hl)
  have ef : (∑ y ∈ E, if y ∈ L then 0 else 1) = (E \ L).card := by
    rw [show E \ L = E.filter fun y => y ∉ L by ext; simp,card_filter]
    simp only [ite_not]
  simp only [sum_add_distrib,← mul_sum,ef,flip_mem B be,flip_mem A ae,
    flip_count E P J.Adj,flip_count E P G.Adj] at cnt
  exact cnt

end Block151

/- A capped weight for free-set bounds up to eleven. -/

namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P E : Finset (Fin n)}
  {A B : Fin n → Finset (Fin n)} {v : Fin n}

lemma outside_card (vn : v ∉ P) (ex : E = univ \ insert v P)
    {x : Fin n} (adj : G.Adj x v) :
    (univ.filter (G.Adj x)).card =
      (E.filter (G.Adj x)).card + (P.filter (G.Adj x)).card + 1 := by
  have dis : Disjoint E (insert v P) := ex.symm ▸ sdiff_disjoint
  have all : insert v P ∪ E = univ := by rw [ex,union_sdiff_of_subset (subset_univ _)]
  have vn' : v ∉ P.filter (G.Adj x) := fun h => vn (mem_filter.mp h).1
  rw [← all,filter_union,card_union_of_disjoint (disjoint_filter_filter dis.symm),
    filter_insert,if_pos adj,card_insert_of_notMem vn']
  omega

lemma shift_cost (sub : J ≤ G)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 11)
    (hv : ∀ x ∈ P, J.Adj v x)
    (ha : ∀ x ∈ P, 8 ≤ (univ.filter (J.Adj x)).card)
    (hc : ∀ x ∈ P, 1 ≤ (P.filter (J.Adj x)).card)
    (ex : E = univ \ insert v P)
    (left : ∀ x ∈ P, A x ⊆ E.filter (J.Adj x))
    (free : ∀ x ∈ P, Free G (A x) (B x) ∧ (1 ≤ (A x).card → 1 ≤ (B x).card) ∧
      (3 ≤ (A x).card → 2 ≤ (B x).card) ∧ (6 ≤ (A x).card → 3 ≤ (B x).card) ∧
      (9 ≤ (A x).card → 4 ≤ (B x).card))
    (x : Fin n) (xp : x ∈ P) :
    3 * (2 * (E.filter (G.Adj x)).card + (A x).card) + 6 +
      (2 + 3 * (P.filter (J.Adj x)).card + min 19 (2 * (univ.filter (J.Adj x)).card) +
        if 3 ≤ (P.filter (J.Adj x)).card then 1 else 0) ≤
    6 * (univ.filter (G.Adj x)).card + 3 * (E.filter (J.Adj x)).card + 6 * (B x).card := by
  have vn : v ∉ P := fun h => (hv v h).ne rfl
  have ed := (hv x xp).symm
  have := outside_card vn ex ed
  have := outside_card vn ex (sub ed)
  have lt (U : Finset (Fin n)) : (U.filter (J.Adj x)).card ≤ (U.filter (G.Adj x)).card :=
    card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,sub (mem_filter.mp h).2⟩
  have := lt P
  have := lt univ
  have := deg x
  have := ha x xp
  have := hc x xp
  have := card_le_card (left x xp)
  obtain ⟨_,a,b,c,d⟩ := free x xp
  split <;> omega

set_option maxHeartbeats 500000 in
lemma bound_finite (G J : SimpleGraph (Fin n)) {b : ℕ} (ht : b ≤ 11) (sub : J ≤ G) (small : Small G)
    (cap : ∀ S, Free G univ S → S.card ≤ b)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 11)
    (v : Fin n) (P : Finset (Fin n)) (hv : ∀ x ∈ P, J.Adj v x) (hq : 8 ≤ P.card)
    (ha : ∀ x ∈ P, 8 ≤ (univ.filter (J.Adj x)).card)
    (hc : ∀ x ∈ P, 1 ≤ (P.filter (J.Adj x)).card)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) :
    6 * n + (∑ x ∈ P, (2 + 3 * (P.filter (J.Adj x)).card +
      min 19 (2 * (univ.filter (J.Adj x)).card) +
      if 3 ≤ (P.filter (J.Adj x)).card then 1 else 0)) ≤
    6 * (if b ≤ P.card then 0 else if b ≤ P.card + 1 then 2 else if b ≤ P.card + 2 then 5 else 8) +
      6 + ∑ x ∈ P, 6 * (univ.filter (G.Adj x)).card := by
  let E := univ \ insert v P
  let A := fun x => E.filter fun y => J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x
  have ax : ∀ x ∈ P, ∀ y, y ∈ A x ↔ y ∈ E ∧ J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x :=
    fun _ _ _ => mem_filter
  have aj : ∀ x ∈ P, A x ⊆ E.filter (J.Adj x) := by
    intro x xp y hy
    have h := (ax x xp y).mp hy
    exact mem_filter.mpr ⟨h.1,h.2.1⟩
  choose B bounds using fun x => small (A x)
  let L := E.filter fun y => ∀ x ∈ P, G.Adj x y → y ∈ B x
  have hl : ∀ y ∈ E, y ∈ L ↔ ∀ x ∈ P, G.Adj x y → y ∈ B x :=
    fun _ ye => mem_filter.trans ⟨And.right,fun h => ⟨ye,h⟩⟩
  have ls : L ⊆ E := filter_subset _ _
  have sep : Disjoint P L := (show Disjoint E (insert v P) from sdiff_disjoint).symm.mono
    (subset_insert _ _) ls
  have rest := remainder ht sub small cap hv hq act
    (fun x xp y hy => ((ax x xp y).mp hy).2)
    (fun x _ => (bounds x).1) (fun y yl => (hl y (ls yl)).mp yl) sep
  have low := guard_sum sub ax (fun x _ => (bounds x).1.1) hl
  have up := sum_le_sum (shift_cost sub deg hv ha hc (E := E) rfl aj (fun x _ => bounds x))
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at up ⊢
  have vn : v ∉ P := fun h => (hv v h).ne rfl
  have base : E.card + (P.card + 1) = n := by
    rw [show E = univ \ insert v P from rfl,← card_insert_of_notMem vn,
      card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  have lef := card_sdiff_add_card_eq_card ls
  omega

end Block151

/- The strict local bound below the maximum allowed degree. -/

namespace Block151

open SimpleGraph Finset
open scoped Classical

set_option maxHeartbeats 500000 in
lemma finite_arith {n q d D M R T b : ℕ} (hb : 8 ≤ b) (ht : b ≤ 11)
    (hn : (b = 9 → 35 ≤ n) ∧ (b = 10 → 43 ≤ n) ∧ (b = 11 → 53 ≤ n))
    (hq : 8 ≤ q)
    (qd : q ≤ d) (low : d < b)
    (bound : 6*n + (q*2 + 3*M + R + T) ≤
      6*(if b ≤ q then 0 else if b ≤ q + 1 then 2 else if b ≤ q + 2 then 5 else 8) + 6 + 6*D)
    (tiny : T = 0 → M ≤ q*2)
    (ineq : 9*q + 6*D + q*min 19 (2*q) ≤ 3*M + 6*q*d + R ∧
      (9*q + 6*D + q*min 19 (2*q) = 3*M + 6*q*d + R → 3*q ≤ M)) : False := by
  have high : q ≤ 10 := by omega
  interval_cases q <;> interval_cases b <;> norm_num [min_def] at * <;> omega

lemma low_finite {n : ℕ} (G J : SimpleGraph (Fin n))
    (b : ℕ) (hb : 8 ≤ b) (ht : b ≤ 11)
    (hn : (b = 9 → 35 ≤ n) ∧ (b = 10 → 43 ≤ n) ∧ (b = 11 → 53 ≤ n))
    (sub : J ≤ G)
    (cap : ∀ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ b)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (v : Fin n) (P : Finset (Fin n)) (hv : ∀ x ∈ P, J.Adj v x)
    (hq : 8 ≤ P.card) (ha : ∀ x ∈ P, 8 ≤ (univ.filter (J.Adj x)).card)
    (hc : ∀ x ∈ P, 1 ≤ (P.filter (J.Adj x)).card)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (ineq :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 19 (2 * (univ.filter (J.Adj x)).card)
      let L := 9*q + 6*D + q*min 19 (2*q)
      let U := 3*M + 6*q*(univ.filter (G.Adj v)).card + R
      L ≤ U ∧ (L = U → 3*q ≤ M))
    (small : Small G) (low : (univ.filter (G.Adj v)).card < b) : False := by
  have size (S : Finset (Fin n)) (h : Free G univ S) : S.card ≤ b := by
    apply cap
    intro t ht ts
    obtain ⟨x,_,hx⟩ := h.2 t ts ht.1.1 ht.2
    have ext : G.IsClique (↑(insert x t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert fun y hy _ => hx y hy
    have xt : x ∈ t := ht.1.2 ext (subset_insert _ _) (mem_insert_self _ _)
    exact (hx x xt).ne rfl
  have qd : P.card ≤ (univ.filter (G.Adj v)).card :=
    card_le_card fun x xp => mem_filter.mpr ⟨mem_univ _,sub (hv x xp)⟩
  have bound := bound_finite G J ht sub small size (fun x => (deg x).trans ht) v P hv hq ha hc act
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at bound
  refine finite_arith hb ht hn hq qd low bound ?_ ineq
  intro zero
  have each (x : Fin n) (xp : x ∈ P) : (P.filter (J.Adj x)).card ≤ 2 := by
    have z := single_le_sum (f := fun y => if 3 ≤ (P.filter (J.Adj y)).card then 1 else 0)
      (fun _ _ => Nat.zero_le _) xp
    rw [zero] at z
    split at z <;> omega
  simpa only [sum_const,smul_eq_mul] using sum_le_sum each

end Block151


/- A neighbour bound and three vertex deletions at small orders. -/
namespace Block151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
lemma local_even (C : Finset (Fin n)) (k : ℕ)
    (eq : ∀ v ∈ C, (C.filter (G.Adj v)).card = k) : Even (C.card * k) := by
  let H := G.induce (C : Set (Fin n))
  have he (v : C) : H.degree v = k := by
    rw [← H.card_neighborFinset_eq_degree]
    rw [← eq v v.property]
    refine card_bij (fun y _ => y.val) ?_ ?_ ?_
    · exact fun y hy => mem_filter.mpr ⟨y.property, (H.mem_neighborFinset _ _).mp hy⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun y hy => ⟨⟨y, (mem_filter.mp hy).1⟩,
        (H.mem_neighborFinset _ _).mpr (mem_filter.mp hy).2, rfl⟩
  have hs : Fintype.card (C : Set (Fin n)) = C.card :=
    (Fintype.card_congr (show (C : Set (Fin n)) ≃ C from Equiv.refl _)).trans
      (Fintype.card_coe C)
  have h := H.sum_degrees_eq_twice_card_edges
  simp only [he, sum_const, card_univ, hs, smul_eq_mul] at h
  exact ⟨H.edgeFinset.card, h.trans (two_mul _ )⟩


variable {L : Finset (Fin n)}

private lemma addOutside (v : Fin n) (hv : v ∈ L)
    {S : Finset (Fin n)} (hs : Free G ((L.erase v).filter fun u => ¬ G.Adj v u) S) :
    Free G L (insert v S) := by
  have sub : ((L.erase v).filter fun u => ¬ G.Adj v u) ⊆ L :=
    (filter_subset _ _).trans (erase_subset _ _)
  refine ⟨insert_subset_iff.mpr ⟨hv,hs.1.trans sub⟩,?_⟩
  intro T ht cl sz
  have nv : v ∉ T := by
    intro vt
    obtain ⟨u,hu,ne⟩ := exists_mem_ne (show 1 < T.card by omega) v
    exact (mem_filter.mp (hs.1 ((mem_insert.mp (ht hu)).resolve_left ne))).2 (cl vt hu ne.symm)
  obtain ⟨x,hx,H⟩ := hs.2 T (fun u hu =>
    (mem_insert.mp (ht hu)).resolve_left fun e => nv (e ▸ hu)) cl sz
  exact ⟨x, sub hx, H⟩

private lemma attain (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s k : ℕ)
    (ih : ∀ T, s ≤ T.card → ∃ S, Free G T S ∧ k ≤ S.card)
    (hl : s + k + 1 ≤ L.card ∨ s + k = L.card ∧ ¬ Even (L.card * k)) :
    ∃ S, Free G L S ∧ k + 1 ≤ S.card := by
  by_cases wide : ∃ v ∈ L, k + 1 ≤ (L.filter (G.Adj v)).card
  · obtain ⟨v,hv,e⟩ := wide
    exact ⟨_,⟨filter_subset _ _,fun T h _ _ => ⟨v,hv,fun y hy => (mem_filter.mp (h hy)).2⟩⟩,e⟩
  push Not at wide
  have find : ∃ v ∈ L, s + (L.filter (G.Adj v)).card + 1 ≤ L.card := by
    rcases hl with big | ⟨eq,odd⟩
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
      have := wide v hv
      exact ⟨v,hv,by omega⟩
    by_contra! none
    apply odd
    exact local_even (G := G) L k (fun v hv => by have := none v hv; have := wide v hv; omega)
  obtain ⟨v,hv,small⟩ := find
  have eq : (L.erase v).filter (G.Adj v) = L.filter (G.Adj v) := by
    ext u
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  have big := card_filter_add_card_filter_not (s := L.erase v) (G.Adj v)
  rw [eq,card_erase_of_mem hv] at big
  obtain ⟨S,hS,hsize⟩ := ih ((L.erase v).filter fun u => ¬ G.Adj v u) (by omega)
  have nv : v ∉ S := fun h => notMem_erase v L (mem_filter.mp (hS.1 h)).1
  exact ⟨_,addOutside v hv hS,by rw [card_insert_of_notMem nv];omega⟩

theorem small (G : SimpleGraph (Fin n)) : Small G := by
  classical
  have a0 : ∀ T : Finset (Fin n), 0 ≤ T.card → ∃ S, Free G T S ∧ 0 ≤ S.card := by
    intro T _
    refine ⟨∅,⟨empty_subset _,?_⟩,by simp⟩
    intro S sub _ sz
    have := card_le_card sub
    simp at this
    simp [this] at sz
  have a1 : ∀ T : Finset (Fin n), 1 ≤ T.card → ∃ S, Free G T S ∧ 1 ≤ S.card :=
    fun _ h => attain G 0 0 a0 (.inl h)
  have a2 : ∀ T : Finset (Fin n), 3 ≤ T.card → ∃ S, Free G T S ∧ 2 ≤ S.card :=
    fun _ h => attain G 1 1 a1 (.inl h)
  have a3 : ∀ T : Finset (Fin n), 6 ≤ T.card → ∃ S, Free G T S ∧ 3 ≤ S.card :=
    fun _ h => attain G 3 2 a2 (.inl h)
  intro L
  by_cases h : 9 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := attain (L := L) G 6 3 a3 (by
      by_cases e : L.card = 9
      · rw [e]; decide
      exact .inl (by omega))
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases j : 6 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a3 _ j
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases k : 3 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a2 _ k
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  by_cases o : 1 ≤ L.card
  · obtain ⟨S,hS,hs⟩ := a1 _ o
    exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
  obtain ⟨S,hS,_⟩ := a0 L (by omega)
  exact ⟨S,hS,by omega,by omega,by omega,by omega⟩
end Block151



/- The non-full case with a signing neighbourhood of size at most ten. -/
namespace Block151

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {G J : SimpleGraph (Fin n)} {P E L : Finset (Fin n)}
  {A B : Fin n → Finset (Fin n)} {v : Fin n}

private lemma addOutside12 (v : Fin n) (hv : v ∈ L)
    {S : Finset (Fin n)} (hs : Free G ((L.erase v).filter fun u => ¬ G.Adj v u) S) :
    Free G L (insert v S) := by
  have sub : ((L.erase v).filter fun u => ¬ G.Adj v u) ⊆ L :=
    (filter_subset _ _).trans (erase_subset _ _)
  refine ⟨insert_subset_iff.mpr ⟨hv,hs.1.trans sub⟩,?_⟩
  intro T ht cl sz
  have nv : v ∉ T := by
    intro vt
    obtain ⟨u,hu,ne⟩ := exists_mem_ne (show 1 < T.card by omega) v
    exact (mem_filter.mp (hs.1 ((mem_insert.mp (ht hu)).resolve_left ne))).2 (cl vt hu ne.symm)
  obtain ⟨x,hx,H⟩ := hs.2 T (fun u hu =>
    (mem_insert.mp (ht hu)).resolve_left fun e => nv (e ▸ hu)) cl sz
  exact ⟨x, sub hx, H⟩

private lemma attain12 (G : SimpleGraph (Fin n)) (s k : ℕ)
    (ih : ∀ T, s ≤ T.card → ∃ S, Free G T S ∧ k ≤ S.card)
    (hl : s + k + 1 ≤ L.card ∨ s + k = L.card ∧ ¬ Even (L.card * k)) :
    ∃ S, Free G L S ∧ k + 1 ≤ S.card := by
  by_cases wide : ∃ v ∈ L, k + 1 ≤ (L.filter (G.Adj v)).card
  · obtain ⟨v,hv,e⟩ := wide
    exact ⟨_,⟨filter_subset _ _,fun T h _ _ => ⟨v,hv,fun y hy => (mem_filter.mp (h hy)).2⟩⟩,e⟩
  push Not at wide
  have find : ∃ v ∈ L, s + (L.filter (G.Adj v)).card + 1 ≤ L.card := by
    rcases hl with big | ⟨eq,odd⟩
    · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by omega)
      have := wide v hv
      exact ⟨v,hv,by omega⟩
    by_contra! none
    apply odd
    exact local_even (G := G) L k (fun v hv => by have := none v hv; have := wide v hv; omega)
  obtain ⟨v,hv,small⟩ := find
  have eq : (L.erase v).filter (G.Adj v) = L.filter (G.Adj v) := by
    ext u
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne.symm,h.1⟩,h.2⟩⟩
  have big := card_filter_add_card_filter_not (s := L.erase v) (G.Adj v)
  rw [eq,card_erase_of_mem hv] at big
  obtain ⟨S,hS,hsize⟩ := ih ((L.erase v).filter fun u => ¬ G.Adj v u) (by omega)
  have nv : v ∉ S := fun h => notMem_erase v L (mem_filter.mp (hS.1 h)).1
  exact ⟨_,addOutside12 v hv hS,by rw [card_insert_of_notMem nv];omega⟩

lemma remainder12 (sub : J ≤ G)
    (cap : ∀ S, Free G univ S → S.card ≤ 12)
    (hv : ∀ x ∈ P, J.Adj v x) (hq : 8 ≤ P.card)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (ha : ∀ x ∈ P, ∀ y ∈ A x, J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x)
    (hb : ∀ x ∈ P, Free G (A x) (B x))
    (hl : ∀ y ∈ L, ∀ x ∈ P, G.Adj x y → y ∈ B x)
    (sep : Disjoint P L) :
    L.card ≤ (if 10 ≤ P.card then 5 else if 9 ≤ P.card then 8 else 13) := by
  have bound (S : Finset (Fin n)) (hs : Free G L S) : P.card + S.card ≤ 12 := by
    have h := cap _ (join_free sub hv act ha hb hl S hs)
    rwa [card_union_of_disjoint (sep.mono_right hs.1)] at h
  have lt : L.card < 14 := by
    by_contra! large
    obtain ⟨S,hs,e⟩ := attain12 (L := L) G 9 4 (fun T ht => by
      obtain ⟨S,hs,_,_,_,d⟩ := small G T
      exact ⟨S,hs,d ht⟩) (.inl large)
    have := bound S hs
    omega
  obtain ⟨S,hs,_,_,c,d⟩ := small G L
  have h := bound S hs
  split_ifs <;> omega

lemma shift_cost12 (sub : J ≤ G)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (hv : ∀ x ∈ P, J.Adj v x)
    (ha : ∀ x ∈ P, 8 ≤ (univ.filter (J.Adj x)).card)
    (hc : ∀ x ∈ P, 1 ≤ (P.filter (J.Adj x)).card)
    (ex : E = univ \ insert v P)
    (left : ∀ x ∈ P, A x ⊆ E.filter (J.Adj x))
    (free : ∀ x ∈ P, Free G (A x) (B x) ∧ (1 ≤ (A x).card → 1 ≤ (B x).card) ∧
      (3 ≤ (A x).card → 2 ≤ (B x).card) ∧ (6 ≤ (A x).card → 3 ≤ (B x).card) ∧
      (9 ≤ (A x).card → 4 ≤ (B x).card))
    (x : Fin n) (xp : x ∈ P) :
    3 * (2 * (E.filter (G.Adj x)).card + (A x).card) + 6 +
      (2 + 3 * (P.filter (J.Adj x)).card + min 19 (2 * (univ.filter (J.Adj x)).card) +
        if 3 ≤ (P.filter (J.Adj x)).card then 1 else 0) ≤
    6 * (univ.filter (G.Adj x)).card + 3 * (E.filter (J.Adj x)).card + 6 * (B x).card := by
  have vn : v ∉ P := fun h => (hv v h).ne rfl
  have ed := (hv x xp).symm
  have := outside_card vn ex ed
  have := outside_card vn ex (sub ed)
  have lt (U : Finset (Fin n)) : (U.filter (J.Adj x)).card ≤ (U.filter (G.Adj x)).card :=
    card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,sub (mem_filter.mp h).2⟩
  have := lt P
  have := lt univ
  have := deg x
  have := ha x xp
  have := hc x xp
  have := card_le_card (left x xp)
  obtain ⟨_,a,b,c,d⟩ := free x xp
  split <;> omega

set_option maxHeartbeats 500000 in
lemma bound_finite12 (G J : SimpleGraph (Fin n)) (sub : J ≤ G)
    (cap : ∀ S, Free G univ S → S.card ≤ 12)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (v : Fin n) (P : Finset (Fin n)) (hv : ∀ x ∈ P, J.Adj v x) (hq : 8 ≤ P.card)
    (ha : ∀ x ∈ P, 8 ≤ (univ.filter (J.Adj x)).card)
    (hc : ∀ x ∈ P, 1 ≤ (P.filter (J.Adj x)).card)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) :
    6 * n + (∑ x ∈ P, (2 + 3 * (P.filter (J.Adj x)).card +
      min 19 (2 * (univ.filter (J.Adj x)).card) +
      if 3 ≤ (P.filter (J.Adj x)).card then 1 else 0)) ≤
    6 * (if 10 ≤ P.card then 5 else if 9 ≤ P.card then 8 else 13) +
      6 + ∑ x ∈ P, 6 * (univ.filter (G.Adj x)).card := by
  let E := univ \ insert v P
  let A := fun x => E.filter fun y => J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x
  have ax : ∀ x ∈ P, ∀ y, y ∈ A x ↔ y ∈ E ∧ J.Adj x y ∧ ∀ z ∈ P, G.Adj z y → z = x :=
    fun _ _ _ => mem_filter
  have aj : ∀ x ∈ P, A x ⊆ E.filter (J.Adj x) := by
    intro x xp y hy
    have h := (ax x xp y).mp hy
    exact mem_filter.mpr ⟨h.1,h.2.1⟩
  choose B bounds using fun x => small G (A x)
  let L := E.filter fun y => ∀ x ∈ P, G.Adj x y → y ∈ B x
  have hl : ∀ y ∈ E, y ∈ L ↔ ∀ x ∈ P, G.Adj x y → y ∈ B x :=
    fun _ ye => mem_filter.trans ⟨And.right,fun h => ⟨ye,h⟩⟩
  have ls : L ⊆ E := filter_subset _ _
  have sep : Disjoint P L := (show Disjoint E (insert v P) from sdiff_disjoint).symm.mono
    (subset_insert _ _) ls
  have rest := remainder12 sub cap hv hq act
    (fun x xp y hy => ((ax x xp y).mp hy).2)
    (fun x _ => (bounds x).1) (fun y yl => (hl y (ls yl)).mp yl) sep
  have low := guard_sum sub ax (fun x _ => (bounds x).1.1) hl
  have up := sum_le_sum (shift_cost12 sub deg hv ha hc (E := E) rfl aj (fun x _ => bounds x))
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at up ⊢
  have vn : v ∉ P := fun h => (hv v h).ne rfl
  have base : E.card + (P.card + 1) = n := by
    rw [show E = univ \ insert v P from rfl,← card_insert_of_notMem vn,
      card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fin]
  have lef := card_sdiff_add_card_eq_card ls
  omega


set_option maxHeartbeats 500000 in
lemma finite_arith12 {n q d D M R T : ℕ} (hn : 66 ≤ n)
    (hq : 8 ≤ q) (top : q ≤ 10) (low : d < 12)
    (bound : 6*n + (q*2 + 3*M + R + T) ≤
      6*(if 10 ≤ q then 5 else if 9 ≤ q then 8 else 13) + 6 + 6*D)
    (tiny : T = 0 → M ≤ q*2)
    (ineq : 9*q + 6*D + q*min 19 (2*q) ≤ 3*M + 6*q*d + R ∧
      (9*q + 6*D + q*min 19 (2*q) = 3*M + 6*q*d + R → 3*q ≤ M)) : False := by
  interval_cases q <;> norm_num [min_def] at * <;> omega

lemma low_finite12 {n : ℕ} (G J : SimpleGraph (Fin n))
    (hn : 66 ≤ n)
    (sub : J ≤ G)
    (cap : ∀ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ 12)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (v : Fin n) (P : Finset (Fin n)) (hv : ∀ x ∈ P, J.Adj v x)
    (hq : 8 ≤ P.card) (top : P.card ≤ 10)
    (ha : ∀ x ∈ P, 8 ≤ (univ.filter (J.Adj x)).card)
    (hc : ∀ x ∈ P, 1 ≤ (P.filter (J.Adj x)).card)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (ineq :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 19 (2 * (univ.filter (J.Adj x)).card)
      let L := 9*q + 6*D + q*min 19 (2*q)
      let U := 3*M + 6*q*(univ.filter (G.Adj v)).card + R
      L ≤ U ∧ (L = U → 3*q ≤ M))
    (low : (univ.filter (G.Adj v)).card < 12) : False := by
  have size (S : Finset (Fin n)) (h : Free G univ S) : S.card ≤ 12 := by
    apply cap
    intro t ht ts
    obtain ⟨x,_,hx⟩ := h.2 t ts ht.1.1 ht.2
    have ext : G.IsClique (↑(insert x t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert fun y hy _ => hx y hy
    have xt : x ∈ t := ht.1.2 ext (subset_insert _ _) (mem_insert_self _ _)
    exact (hx x xt).ne rfl
  have bound := bound_finite12 G J sub size deg v P hv hq ha hc act
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at bound
  refine finite_arith12 hn hq top low bound ?_ ineq
  intro zero
  have each (x : Fin n) (xp : x ∈ P) : (P.filter (J.Adj x)).card ≤ 2 := by
    have z := single_le_sum (f := fun y => if 3 ≤ (P.filter (J.Adj y)).card then 1 else 0)
      (fun _ _ => Nat.zero_le _) xp
    rw [zero] at z
    split at z <;> omega
  simpa only [sum_const,smul_eq_mul] using sum_le_sum each

end Block151
/- A single improvement at size eleven suffices for stability under a cap of twelve. -/

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

private lemma nearStable_of_cap {n b : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (cap : ∀ T : Finset (Fin n), Free G T → T.card ≤ b) (full : S.card = b) :
    Stable G S := by
  constructor
  · intro x hx fr
    have bound := cap _ fr
    rw [card_insert_of_notMem hx,full] at bound
    omega
  · intro a ha x hx y hy ne fr
    have bound := cap _ fr
    have no_y : y ∉ S.erase a := fun h => hy (mem_of_mem_erase h)
    have no_x : x ∉ insert y (S.erase a) := by
      intro h
      exact hx (mem_of_mem_erase ((mem_insert.mp h).resolve_left ne))
    rw [card_insert_of_notMem no_x, card_insert_of_notMem no_y,
      card_erase_of_mem ha,full] at bound
    omega

theorem nearStable {n : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ S, Free G S → S.card ≤ 12) (P : Finset (Fin n))
    (hP : Free G P) (h11 : P.card = 11) :
    ∃ S, Free G S ∧ Stable G S ∧ (P \ S).card ≤ 1 := by
  by_cases hs : Stable G P
  · exact ⟨P,hP,hs,by simp⟩
  unfold Stable at hs
  rw [not_and_or] at hs
  rcases hs with ext | swap
  · push Not at ext
    obtain ⟨x,hx,fr⟩ := ext
    refine ⟨_, fr, nearStable_of_cap cap ?_, ?_⟩
    · rw [card_insert_of_notMem hx, h11]
    · rw [sdiff_eq_empty_iff_subset.mpr (subset_insert x P)]
      simp
  · push Not at swap
    obtain ⟨a,ha,x,hx,y,hy,ne,fr⟩ := swap
    refine ⟨_, fr, nearStable_of_cap cap ?_, ?_⟩
    · have ny : y ∉ P.erase a := fun h => hy (mem_of_mem_erase h)
      have nx : x ∉ insert y (P.erase a) := by
        intro h
        exact hx (mem_of_mem_erase ((mem_insert.mp h).resolve_left ne))
      rw [card_insert_of_notMem nx, card_insert_of_notMem ny, card_erase_of_mem ha,h11]
    · suffices P \ insert x (insert y (P.erase a)) ⊆ {a} by
        simpa only [card_singleton] using card_le_card this
      intro z hz
      obtain ⟨hp,hn⟩ := mem_sdiff.mp hz
      apply mem_singleton.mpr
      by_contra h
      exact hn (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨h,hp⟩)))

end Weighted151
/- Removing one of eleven vertices costs at most twenty ordered incidences. -/

namespace Weighted151
open Finset SimpleGraph
open scoped Classical

theorem loss {n : ℕ} (J : SimpleGraph (Fin n)) (P S : Finset (Fin n))
    (size : P.card = 11) (drop : (P \ S).card ≤ 1) :
    (∑ x ∈ P, (P.filter (J.Adj x)).card) ≤
      (∑ x ∈ P ∩ S, ((P ∩ S).filter (J.Adj x)).card) + 20 := by
  have hu : (P ∩ S) ∪ (P \ S) = P := by
    ext x
    simp
    tauto
  have hd : Disjoint (P ∩ S) (P \ S) := by
    rw [Finset.disjoint_left]
    exact fun x hx hy => (mem_sdiff.mp hy).2 (mem_inter.mp hx).2
  have count : (P ∩ S).card + (P \ S).card = 11 := by
    rw [← card_union_of_disjoint hd, hu, size]
  have lost : (∑ x ∈ P \ S, (P.filter (J.Adj x)).card) ≤ (P \ S).card * 10 := by
    calc
      _ ≤ ∑ _x ∈ P \ S, (10 : ℕ) := by
        refine sum_le_sum fun x hx => ?_
        have sub : P.filter (J.Adj x) ⊆ P.erase x := by
          intro y hy
          obtain ⟨hp, he⟩ := mem_filter.mp hy
          exact mem_erase.mpr ⟨he.ne.symm, hp⟩
        have h := card_le_card sub
        rw [card_erase_of_mem (mem_sdiff.mp hx).1, size] at h
        exact h
      _ = _ := by simp
  have kept : (∑ x ∈ P ∩ S, (P.filter (J.Adj x)).card) ≤
      (∑ x ∈ P ∩ S, ((P ∩ S).filter (J.Adj x)).card) + (P ∩ S).card * (P \ S).card := by
    calc
      _ ≤ ∑ x ∈ P ∩ S, (((P ∩ S).filter (J.Adj x)).card + (P \ S).card) := by
        refine sum_le_sum fun x _ => ?_
        have sub : P.filter (J.Adj x) ⊆ (P ∩ S).filter (J.Adj x) ∪ (P \ S) := by
          intro y hy
          obtain ⟨hp, he⟩ := mem_filter.mp hy
          by_cases hs : y ∈ S
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hp, hs⟩, he⟩)
          · exact mem_union_right _ (mem_sdiff.mpr ⟨hp, hs⟩)
        exact (card_le_card sub).trans (card_union_le _ _)
      _ = _ := by simp [sum_add_distrib]
  have eq := sum_union hd (f := fun x => (P.filter (J.Adj x)).card)
  rw [hu] at eq
  rw [eq]
  have hcases : (P \ S).card = 0 ∨ (P \ S).card = 1 := by omega
  rcases hcases with h | h <;> rw [h] at kept <;> simp only [mul_zero, mul_one] at kept <;> omega

end Weighted151

namespace Weighted151
open Finset SimpleGraph
open scoped Classical

private lemma stableHigher {n b : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (cap : ∀ T : Finset (Fin n), Free G T → T.card ≤ b) (full : S.card = b) :
    Stable G S := by
  constructor
  · intro x hx fr
    have bound := cap _ fr
    rw [card_insert_of_notMem hx,full] at bound
    omega
  · intro a ha x hx y hy ne fr
    have bound := cap _ fr
    have no_y : y ∉ S.erase a := fun h => hy (mem_of_mem_erase h)
    have no_x : x ∉ insert y (S.erase a) := by
      intro h
      exact hx (mem_of_mem_erase ((mem_insert.mp h).resolve_left ne))
    rw [card_insert_of_notMem no_x, card_insert_of_notMem no_y,
      card_erase_of_mem ha,full] at bound
    omega

private lemma starHigher {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro t ht sub
  have all (x : Fin n) (hx : x ∈ t) := (mem_filter.mp (sub hx)).2
  have cl : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun x hx _ => all x hx)
  have hv : v ∈ t := ht.1.2 cl (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all _ hv)

theorem full_degree12 {n : ℕ} (G J : SimpleGraph (Fin n))
    (b : ℕ) (hb : 8 ≤ b) (ht : b ≤ 12)
    (hn : 2*b^2 + 4*b + 4 < 4*n + 80) (sub : J ≤ G)
    (cap : ∀ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ b)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (v : Fin n) (P : Finset (Fin n)) (hv : ∀ x ∈ P, J.Adj v x)
    (hq : 8 ≤ P.card) (ha : ∀ x ∈ P, 8 ≤ (univ.filter (J.Adj x)).card)
    (hc : ∀ x ∈ P, 1 ≤ (P.filter (J.Adj x)).card)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (ineq :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 19 (2*(univ.filter (J.Adj x)).card)
      let L := 9*q + 6*D + q*min 19 (2*q)
      let U := 3*M + 6*q*(univ.filter (G.Adj v)).card + R
      L ≤ U ∧ (L = U → 3*q ≤ M))
    (full : (univ.filter (G.Adj v)).card = b) : False := by
  have _range : b ∈ Icc 8 12 := mem_Icc.mpr ⟨hb,ht⟩
  let S := univ.filter (G.Adj v)
  let A := univ.filter (Active G v)
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let D := ∑ x ∈ P, d x
  let R := ∑ x ∈ P, (univ.filter (J.Adj x)).card
  have size : S.card = b := full
  have ofA : A ⊆ S := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have PA : P ⊆ A := by
    intro x hx
    obtain ⟨z,hz⟩ := card_pos.mp (hc x hx)
    obtain ⟨hz,adj⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,sub (hv x hx), z, sub (hv z hz), sub adj⟩
  have PS := PA.trans ofA
  have Rbound : R + A.card ≤ (∑ x ∈ S, p x) + P.card := by
    have core : R ≤ ∑ x ∈ P, p x := by
      apply sum_le_sum
      intro x _
      apply card_le_card
      intro y hy
      obtain ⟨hu,edge⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hu,sub edge, act _ _ edge⟩
    have extra : (A \ P).card ≤ ∑ x ∈ S \ P, p x := by
      calc
        (A \ P).card = ∑ _x ∈ A \ P, 1 := by simp
        _ ≤ ∑ x ∈ A \ P, p x := by
          apply sum_le_sum
          intro x hx
          obtain ⟨vx,z,vz,xz⟩ := (mem_filter.mp (mem_sdiff.mp hx).1).2
          exact card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,vx.symm,z,xz,vz⟩⟩
        _ ≤ _ := sum_le_sum_of_subset (sdiff_subset_sdiff ofA (Subset.refl _))
    have split : (∑ x ∈ S \ P, p x) + (∑ x ∈ P, p x) = ∑ x ∈ S, p x := sum_sdiff PS
    have card := card_sdiff_add_card_eq_card PA
    omega
  have Dbound : (∑ x ∈ S, d x) + P.card * b ≤ D + b*b := by
    have extra : (∑ x ∈ S \ P, d x) ≤ (S \ P).card * b := by
      simpa only [sum_const, smul_eq_mul] using
        sum_le_sum (s := S \ P) (f := d) (g := fun _ => b) (fun x _ => deg x)
    have split : (∑ x ∈ S \ P, d x) + D = ∑ x ∈ S, d x := sum_sdiff PS
    have card : (S \ P).card * b + P.card * b = b*b := by
      rw [← add_mul,card_sdiff_add_card_eq_card PS,size]
    omega
  have Mbound : M ≤ ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    calc
      _ ≤ ∑ x ∈ P, (S.filter (G.Adj x)).card := by
        refine sum_le_sum fun x _ => card_le_card ?_
        intro y hy
        exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1, sub (mem_filter.mp hy).2⟩
      _ ≤ _ := sum_le_sum_of_subset PS
  have surplus : 2*b ≤ (∑ y ∈ Sᶜ, (weight G S y - 4)) + A.card + 4 := by
    have outside : v ∈ Sᶜ := mem_compl.mpr (fun h => G.irrefl (mem_filter.mp h).2)
    have le := single_le_sum (s := Sᶜ) (f := fun y => weight G S y - 4)
      (fun _ _ => Nat.zero_le _) outside
    have eq : weight G S v = 2 * S.card - A.card := by
      unfold weight
      have one : S.filter (G.Adj v) = S := filter_true_of_mem fun _ h => (mem_filter.mp h).2
      have two : S.filter (Active G v) = A := by
        ext y
        exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
          fun h => mem_filter.mpr ⟨ofA h,(mem_filter.mp h).2⟩⟩
      rw [one, two]
    omega
  have weighted_bound := weighted G S (starHigher G v) (stableHigher cap size)
  change 4*n + (∑ x ∈ S, p x) + (∑ x ∈ S, (S.filter (G.Adj x)).card) +
    (∑ y ∈ Sᶜ, (weight G S y - 4)) ≤ 6*S.card + 2*(∑ x ∈ S, d x) at weighted_bound
  rw [pow_two] at hn
  have estimate : R + M + 2*(P.card*b) < 80 + 2*D + P.card := by omega
  have Rlo : P.card * 8 ≤ R := by
    simpa only [sum_const, smul_eq_mul] using sum_le_sum ha
  have balance : 9*P.card+6*D+P.card*16 ≤ 3*M+6*(P.card*b)+2*R := by
    have hi := ineq.1
    rw [full,mul_assoc 6 P.card b] at hi
    have lo : 16 ≤ min 19 (2*P.card) := by omega
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left P.card lo) _) (hi.trans ?_)
    apply Nat.add_le_add_left
    unfold R
    rw [mul_sum]
    exact sum_le_sum (fun x _ => min_le_right _ _)
  omega


set_option maxHeartbeats 850000 in
theorem near_degree {n : ℕ} (G J : SimpleGraph (Fin n))
    (hn : 66 ≤ n)
    (sub : J ≤ G)
    (cap : ∀ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) → S.card ≤ 12)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ 12)
    (v : Fin n) (P : Finset (Fin n)) (hv : ∀ x ∈ P, J.Adj v x)
    (eq : P.card = 11) (ha : ∀ x ∈ P, 8 ≤ (univ.filter (J.Adj x)).card)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (ineq :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 19 (2*(univ.filter (J.Adj x)).card)
      let L := 9*q + 6*D + q*min 19 (2*q)
      let U := 3*M + 6*q*(univ.filter (G.Adj v)).card + R
      L ≤ U ∧ (L = U → 3*q ≤ M))
    (low : (univ.filter (G.Adj v)).card = 11) : False := by

  have fr : Free G P := by
    intro t ht inc
    have all (x : Fin n) (hx : x ∈ t) := sub (hv _ (inc hx))
    have cl : G.IsClique (↑(insert v t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert (fun x hx _ => all x hx)
    have hv' : v ∈ t := ht.1.2 cl (subset_insert v t) (mem_insert_self v t)
    exact G.irrefl (all _ hv')
  obtain ⟨S,fs,stable,drop⟩ := nearStable G cap P fr eq
  let K := P ∩ S
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let D := ∑ x ∈ P, d x
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  have kp : K ⊆ P := inter_subset_left
  have ks : K ⊆ S := inter_subset_right
  have rem : P \ K = P \ S := by ext; simp [K]
  have small : S.card ≤ 12 := cap S fs
  have ksize := card_sdiff_add_card_eq_card kp
  have lossSize : (P \ K).card ≤ 1 := by rwa [rem]
  have inside (x : Fin n) (hx : x ∈ P) : 8 ≤ p x := by
    apply (ha x hx).trans
    apply card_le_card
    intro y hy
    obtain ⟨hu,edge⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hu, sub edge, act _ _ edge⟩
  have pa : 80 ≤ ∑ x ∈ S, p x := by
    calc
      _ ≤ ∑ _x ∈ K, 8 := by simp only [sum_const,smul_eq_mul]; omega
      _ ≤ ∑ x ∈ K, p x := sum_le_sum fun x h => inside x (kp h)
      _ ≤ _ := sum_le_sum_of_subset ks
  have ds : (∑ x ∈ S, d x) ≤ D + 16 := by
    have upper : (∑ x ∈ S \ K, d x) ≤ (S \ K).card * 12 := by
      simpa only [sum_const,smul_eq_mul] using
        sum_le_sum (s := S \ K) (f := d) (g := fun _ => 12) (fun x _ => deg x)
    have lower : (P \ K).card * 8 ≤ ∑ x ∈ P \ K, d x := by
      have h : ∀ x ∈ P \ K, 8 ≤ d x := by
        intro x hx
        refine (ha x (mem_sdiff.mp hx).1).trans (card_le_card ?_)
        exact fun y h => mem_filter.mpr ⟨mem_univ _, sub (mem_filter.mp h).2⟩
      simpa only [sum_const,smul_eq_mul] using sum_le_sum h
    have left : (∑ x ∈ P \ K, d x) + (∑ x ∈ K, d x) = D := sum_sdiff kp
    have right : (∑ x ∈ S \ K, d x) + (∑ x ∈ K, d x) = ∑ x ∈ S, d x := sum_sdiff ks
    have sz := card_sdiff_add_card_eq_card ks
    omega
  have mi : M ≤ (∑ x ∈ S, (S.filter (G.Adj x)).card) + 20 := by
    refine (loss J P S eq drop).trans (Nat.add_le_add_right ?_ _)
    calc
      _ ≤ ∑ x ∈ K, (S.filter (G.Adj x)).card := by
        refine sum_le_sum fun x _ => card_le_card ?_
        exact fun _ h => mem_filter.mpr ⟨ks (mem_filter.mp h).1, sub (mem_filter.mp h).2⟩
      _ ≤ _ := sum_le_sum_of_subset ks
  have hi := ineq.1
  have rwgt : (∑ x ∈ P, min 19 (2*(univ.filter (J.Adj x)).card)) ≤ 11 * 19 := by
    rw [← eq]
    simpa only [sum_const,smul_eq_mul] using
      sum_le_sum (s := P) (fun x _ => min_le_left 19 (2*(univ.filter (J.Adj x)).card))
  change 9*P.card + 6*D + P.card * min 19 (2*P.card) ≤
    3*M + 6*P.card*(univ.filter (G.Adj v)).card + _ at hi
  rw [eq,low] at hi
  norm_num at hi
  have wb := weighted G S fs stable
  change 4*n + (∑ x ∈ S, p x) + (∑ x ∈ S, (S.filter (G.Adj x)).card) +
    (∑ y ∈ Sᶜ, (weight G S y - 4)) ≤ 6*S.card + 2*(∑ x ∈ S, d x) at wb
  omega

end Weighted151


namespace Threshold151
open Finset SimpleGraph
open scoped Classical
theorem thirteen {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 66 ≤ n) (hh : Erdos151.H n = 13) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_contra! bad
  have nh : ¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y := by
    rintro ⟨F,_,ht,hf⟩
    exact bad.not_ge (OMA.R_Erdos151_erdos_151_R3.bound_of_hitting G F ht hf)
  let b := 12
  have deg (x : Fin n) : (univ.filter (G.Adj x)).card ≤ b := by
    have lt : (univ.filter (G.Adj x)).card < Erdos151.H n := by
      by_contra! e
      exact bad.not_ge (OMA.R_Erdos151_erdos_151_R3.neighborhood_bound G x e)
    omega
  have cap (S : Finset (Fin n)) (free : ∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) :
      S.card ≤ b := by
    have cover : G.IsCliqueTransversal Sᶜ := by
      intro t ht
      obtain ⟨x,hx,h⟩ := not_subset.mp (free _ ht)
      exact ⟨x,hx,mem_compl.mpr h⟩
    have h : G.cliqueTransversalNumber ≤ Sᶜ.card :=
      Nat.sInf_le (s := {k | ∃ T, G.IsCliqueTransversal T ∧ T.card = k}) ⟨_,cover,rfl⟩
    rw [card_compl,Fintype.card_fin] at h
    omega
  obtain ⟨J,sub,active,many,v,ne,score⟩ := focus_obstruction G nh
  let P := univ.filter (J.Adj v)
  have hv (x) (hx : x ∈ P) : J.Adj v x := (mem_filter.mp hx).2
  have ha (x) (hx : x ∈ P) := many x v (hv x hx).symm
  have hc (x) (hx : x ∈ P) : 1 ≤ (P.filter (J.Adj x)).card := by
    obtain ⟨z,vz,xz⟩ := active v x (hv x hx)
    exact card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,vz⟩,xz⟩⟩
  have act (x y) (xy : J.Adj x y) : ∃ z, G.Adj x z ∧ G.Adj y z := by
    obtain ⟨z,xz,yz⟩ := active x y xy
    exact ⟨z,sub xz,sub yz⟩
  obtain ⟨u,hu⟩ := ne
  have hq : 8 ≤ P.card := many v u (hv u hu)

  by_cases full : (univ.filter (G.Adj v)).card = 12
  · exact Weighted151.full_degree12 G J 12 (by decide) le_rfl (by omega) sub cap deg
      v P hv hq ha hc act score full
  have qd : P.card ≤ (univ.filter (G.Adj v)).card :=
    card_le_card fun x xp => mem_filter.mpr ⟨mem_univ _,sub (hv x xp)⟩
  have vv : (univ.filter (G.Adj v)).card ≤ 12 := deg v
  by_cases top : P.card ≤ 10
  · exact Block151.low_finite12 G J hn sub cap deg v P hv hq top ha hc act score (by omega)
  exact Weighted151.near_degree G J hn sub cap deg v P hv (by omega) ha act score (by omega)
end Threshold151


theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro n G hn hh
  exact Threshold151.thirteen G hn hh
