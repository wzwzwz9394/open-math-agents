import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H3_R1
-- Credit: @ThatServerGuy

/-!
# A uniform bound on higher jumps of the inverse Ramsey function

We use the first exchange to rule out independent transversals of the
links of vertices on triangles. An averaged obstruction to a triangle-free
hitting subgraph supplies an active centre. Count weighted contacts with
its neighbourhood, charging absent private replacements to the pivot.
When the proposed bound fails, the centre has full degree and exactly
eight active neighbours. Its remaining neighbours are pure. The small
budget forces enough overlap among their partner sets to contradict
the available number of good anchors.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383252
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383281
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382371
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

end SignedCore151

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

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y z a : Fin n}

lemma triple {T : Finset (Fin n)} {a b c : Fin n}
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
lemma misses {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t) (v : Fin n) :
    ∃ u ∈ t, ¬ G.Adj v u := by
  by_contra! all
  have h : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun u hu _ => all u hu)
  have hv : v ∈ t := ht.1.2 h (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all v hv)

lemma blocked {T : Finset (Fin n)} (free : Free G S)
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

lemma weight_lower (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (S.filter (G.Adj x)).card ≤ weight G S x := by
  have inc : S.filter (Active G x) ⊆ S.filter (G.Adj x) :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩
  have := card_le_card inc
  unfold weight
  omega

lemma lone_lower (ha : a ∈ S.filter (G.Adj x)) (lone : ¬Active G x a) :
    (S.filter (G.Adj x)).card + 1 ≤ weight G S x := by
  have inc : S.filter (Active G x) ⊂ S.filter (G.Adj x) := by
    refine ⟨fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.1⟩, ?_⟩
    exact fun back => lone (mem_filter.mp (back ha)).2
  have := card_lt_card inc
  unfold weight
  omega

lemma neighbor (free : Free G S) (bad : ¬ Free G (insert x S)) :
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
lemma failed (free : Free G S) (ha : a ∈ S.filter (G.Adj x))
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

lemma replace (free : Free G S) (bad : ¬ Free G (insert x S))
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

noncomputable def Q (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) :
    Finset (Fin n) := Sᶜ.filter fun x => Free G (insert x (S.erase a))

lemma old_block (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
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

lemma two_weight (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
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
lemma joined (stable : Stable G S) (ha : a ∈ S)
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
lemma shared (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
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

lemma pivot_cost (free : Free G S) (stable : Stable G S) (ha : a ∈ S) :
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

lemma old_block_add (free : Free G S) (stable : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) :
    a ∈ S.filter (G.Adj x) ∧
      ∀ z, G.Adj x z → G.Adj a z →
        ∃ b ∈ S.filter (G.Adj x), b ≠ a ∧ G.Adj a b ∧ ¬ G.Adj z b := by
  obtain ⟨out, rep⟩ := mem_filter.mp hx
  have xout := mem_compl.mp out
  obtain ⟨t,ht,sub,xt⟩ := blocked free (Subset.refl _) (stable x xout)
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

lemma two_weight_add (free : Free G S) (stable : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) : 2 ≤ weight G S x := by
  obtain ⟨ma, more⟩ := old_block_add free stable ha hx
  by_cases act : Active G x a
  · obtain ⟨_, z, xz, az⟩ := act
    obtain ⟨b,mb,ba,_⟩ := more z xz az
    have sub : ({a,b} : Finset (Fin n)) ⊆ S.filter (G.Adj x) :=
      insert_subset ma (singleton_subset_iff.mpr mb)
    exact (card_pair ba.symm).ge.trans ((card_le_card sub).trans (weight_lower G S x))
  · exact le_trans (Nat.succ_le_succ (card_pos.mpr ⟨_,ma⟩)) (lone_lower ma act)


end Weighted151.P65

namespace Weighted151
open Finset SimpleGraph P65
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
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

end Block151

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

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
lemma stableCap65 {n b : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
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

lemma starCap65 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro t ht sub
  have all (x : Fin n) (hx : x ∈ t) := (mem_filter.mp (sub hx)).2
  have cl : G.IsClique (↑(insert v t) : Set (Fin n)) := by
    rw [coe_insert]
    exact ht.1.1.insert (fun x hx _ => all x hx)
  have hv : v ∈ t := ht.1.2 cl (subset_insert v t) (mem_insert_self v t)
  exact G.irrefl (all _ hv)
end Weighted151.P65

/- Private charges across two incident stars. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
noncomputable def charge {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) : ℕ :=
  if ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧ ∀ b ∈ S, G.Adj y b → b = a then 1 else 0
end Weighted151.P65

/- Equality in the weighted pivot count forces a private lone mate at every pivot. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y a : Fin n}

/-- At equality every pivot carries two units, and every positive contribution
occurs at only one pivot. -/
lemma exact_count (free : Free G S) (stable : Stable G S)
    (tight : 2 * S.card ≤ ∑ x ∈ Sᶜ, (4 - weight G S x)) :
    (∀ a ∈ S, (∑ x ∈ Q G S a, (4 - weight G S x)) = 2) ∧
    (∀ x, weight G S x < 4 → ∀ a ∈ S, x ∈ Q G S a →
      ∀ b ∈ S, x ∈ Q G S b → a = b) := by
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then 4 - weight G S x else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      4 - weight G S x ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
      simpa [f, rep] using le
    · exact (Nat.sub_eq_zero_of_le (le_of_not_gt low)).le.trans (Nat.zero_le _)
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Sᶜ, f x a) ≤ 2 := by
    simpa only [Q, sum_filter, f] using pivot_cost free stable ha
  have total : (∑ _a ∈ S, 2) ≤ ∑ x ∈ Sᶜ, (4 - weight G S x) := by
    simpa [mul_comm] using tight
  constructor
  · intro a ha
    have bound := total.trans (sum_le_sum row)
    rw [sum_comm (s := Sᶜ)] at bound
    have eq : (∑ x ∈ Sᶜ, f x a) = 2 := by
      by_contra ne
      exact bound.not_gt (sum_lt_sum col ⟨a, ha, (col a ha).lt_of_ne ne⟩)
    simpa only [Q, sum_filter, f] using eq
  intro x low a ha xa b hb xb
  by_contra ab
  have bound := (sum_le_sum col).trans total
  rw [sum_comm (s := S)] at bound
  apply bound.not_gt
  apply sum_lt_sum row
  refine ⟨x,(mem_filter.mp xa).1,?_⟩
  have sub : ({a,b} : Finset (Fin n)) ⊆ S :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  apply lt_of_lt_of_le _ (sum_le_sum_of_subset sub (f := f x))
  rw [sum_pair ab]
  simp only [f, if_pos (mem_filter.mp xa).2, if_pos (mem_filter.mp xb).2]
  omega

/-- If a light replacement shares its pivot, it has three active neighbours
and can also replace the other endpoint of its original blocking triangle. -/
lemma exact_shared (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (low : weight G S x < 4)
    (hy : y ∈ Q G S a) (xy : x ≠ y) :
    ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨ma, old⟩ := old_block free stable ha hx
  have xa := (mem_filter.mp ma).2
  have ya := (mem_filter.mp (old_block free stable ha hy).1).2
  obtain ⟨edge, new⟩ := joined stable ha hx hy xy
  obtain ⟨b,mb,ba,ab,_⟩ := old y edge ya.symm
  obtain ⟨c,mc,ca,_,ac⟩ := new a xa ya
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans (by omega))
  refine ⟨b, (mem_filter.mp mb).1, ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm

/-- A saturated pivot gets its two units from a single vertex, whose only
neighbour in the free set is the pivot itself, by a lone edge. -/
lemma exact_mate (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S)
    (tight : 2 * S.card ≤ ∑ x ∈ Sᶜ, (4 - weight G S x))
    (a : Fin n) (ha : a ∈ S) :
    ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧ ∀ b ∈ S, G.Adj y b → b = a := by
  obtain ⟨cost, unique⟩ := exact_count free stable tight
  have pay := cost a ha
  have light : ∃ x ∈ Q G S a, weight G S x < 4 := by
    by_contra! none
    rw [sum_eq_zero (fun x hx => Nat.sub_eq_zero_of_le (none x hx))] at pay
    contradiction
  obtain ⟨x,hx,low⟩ := light
  have singleton : Q G S a = {x} := by
    ext y
    rw [mem_singleton]
    refine ⟨?_, fun h => h.symm ▸ hx⟩
    intro hy
    by_contra yx
    obtain ⟨b,hb,ab,xb⟩ := exact_shared free stable ha hx low hy (Ne.symm yx)
    exact ab (unique x low a ha hx b hb xb)
  rw [singleton, sum_singleton] at pay
  obtain ⟨ma,old⟩ := old_block free stable ha hx
  have lower := weight_lower G S x
  have lone : ¬ Active G x a := by
    rintro ⟨_, z, xz, az⟩
    obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
    apply ba.symm
    apply unique x low a ha hx b (mem_filter.mp mb).1
    refine mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩
    by_contra bad
    obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
    have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
    have := (triple ma mb mc ba.symm ca.symm cb.symm).1
    omega
  refine ⟨x, mem_compl.mp (mem_filter.mp hx).1, (mem_filter.mp ma).2, lone, ?_⟩
  have := lone_lower ma lone
  have small : (S.filter (G.Adj x)).card ≤ 1 := by omega
  exact fun b hb xb => card_le_one.mp small b (mem_filter.mpr ⟨hb, xb⟩) a ma

end Weighted151.P65

/- A pivot lacking a private lone mate saves one unit in the total deficit. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- Count the deficit twice. A replacement with two or more possible pivots
charges its deficit once at each of them. A light replacement with only one
pivot charges twice there, and no other replacement can use that pivot. -/
lemma save (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (sub : P ⊆ S) :
    (∑ x ∈ Sᶜ, (4 - weight G S x)) + P.card ≤ 2*S.card + ∑ a ∈ P, charge G S a := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Q G S a, cost x a) ≤ 2 + 2 * charge G S a := by
    by_cases special : ∃ x ∈ Q G S a, weight G S x < 4 ∧ ¬ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    · obtain ⟨x,hx,low,only⟩ := special
      have singleton : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        refine ⟨?_,fun h => h.symm ▸ hx⟩
        intro hy
        by_contra yx
        exact only (exact_shared free stable ha hx low hy (Ne.symm yx))
      rw [singleton, sum_singleton]
      simp only [cost, if_neg only]
      have lower := two_weight free stable ha hx
      by_cases small : weight G S x ≤ 2
      · obtain ⟨ma,old⟩ := old_block free stable ha hx
        have bound := weight_lower G S x
        have lone : ¬ Active G x a := by
          rintro ⟨_,z,xz,az⟩
          obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
          apply only
          refine ⟨b,(mem_filter.mp mb).1,ba.symm,mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩⟩
          by_contra bad
          obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
          have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
          have := (triple ma mb mc ba.symm ca.symm cb.symm).1
          omega
        have one : charge G S a = 1 := by
          unfold charge
          apply if_pos
          refine ⟨x,mem_compl.mp (mem_filter.mp hx).1,(mem_filter.mp ma).2,lone,?_⟩
          have := lone_lower ma lone
          have few : (S.filter (G.Adj x)).card ≤ 1 := by omega
          exact fun b hb xb => card_le_one.mp few b (mem_filter.mpr ⟨hb, xb⟩) a ma
        omega
      · omega
    · apply le_trans _ ((pivot_cost free stable ha).trans (Nat.le_add_right _ _))
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · have more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
          by_contra none
          exact special ⟨x,hx,low,none⟩
        simp only [cost, if_pos more, le_refl]
      · simp [cost, Nat.sub_eq_zero_of_le (le_of_not_gt low)]
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤
      2 * S.card + 2 * ∑ a ∈ S, charge G S a := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ a ∈ S, (2 + 2 * charge G S a) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, mul_comm S.card]
  have split : (∑ a ∈ S \ P, charge G S a) + (∑ a ∈ P, charge G S a) =
      ∑ a ∈ S, charge G S a := sum_sdiff sub
  have rest : (∑ a ∈ S \ P, charge G S a) ≤ S.card - P.card := by
    calc
      _ ≤ ∑ _a ∈ S \ P, (1 : ℕ) := by
        apply sum_le_sum
        intro a _
        unfold charge
        split <;> omega
      _ = _ := by simp [card_sdiff_of_subset sub]
  have := card_le_card sub
  omega

end Weighted151.P65

/- Partners for pure anchors in an equality star. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}
def Private (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s u : Fin n) : Prop :=
  u ∉ S ∧ G.Adj u s ∧ ¬ Active G u s ∧ ∀ b ∈ S, G.Adj u b → b = s
def Pure (G : SimpleGraph (Fin n)) (s : Fin n) : Prop := ∀ b, ¬ Active G s b
def Row (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s t x : Fin n) : Prop :=
  x ∉ S ∧ G.Adj x s ∧ G.Adj x t ∧
    ∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → G.Adj t b
def Partner (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s t : Fin n) : Prop :=
  t ∈ S ∧ s ≠ t ∧ ∃ x, Row G S s t x
noncomputable def partners (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (s : Fin n) :=
  S.filter (Partner G S s)
end Weighted151.P65

/- Find a vertex by averaging capped active degrees and transposed private charges. -/

namespace SignedCore151
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

lemma focus61 (G J : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel J.Adj]
    (triangle : ¬ J.CliqueFree 3)
    (hall : J.edgeFinset.card ≤ (J.cliqueFinset 3).card) :
    ∃ v : Fin n, let P := univ.filter (J.Adj v)
                 let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
                 let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
                 let R := ∑ x ∈ P, min 9 (univ.filter (Weighted151.Active G x)).card
                 let L := 3*P.card + 2*D + P.card*min 9 (univ.filter (Weighted151.Active G v)).card
                 let U := M + 2*P.card*(univ.filter (G.Adj v)).card + R
                 let t := ∑ x ∈ P, Weighted151.P65.charge G (univ.filter (G.Adj v)) x
                 let r := ∑ x ∈ P, Weighted151.P65.charge G (univ.filter (G.Adj x)) v
                 P.Nonempty ∧ L + t ≤ U + r := by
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
  let g := fun x => min 9 (univ.filter (Weighted151.Active G x)).card
  let R := fun v => ∑ x ∈ N v, g x
  let t := fun v => ∑ x ∈ N v, Weighted151.P65.charge G (univ.filter (G.Adj v)) x
  let r := fun v => ∑ x ∈ N v, Weighted151.P65.charge G (univ.filter (G.Adj x)) v
  have tr : ∑ v, t v = ∑ v, r v := by
    unfold t r N
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp_rw [show ∀ v, J.Adj v x ↔ J.Adj x v from fun v => J.adj_comm v x]
  let a := fun v => 3*q v + 2*D v + q v*g v + t v
  let b := fun v => M v + 2*q v*d v + R v + r v
  have all : ∑ v, a v ≤ ∑ v, b v := by
    have dd : ∑ v, D v = ∑ v, q v*d v := swap d
    have rr : ∑ v, R v = ∑ v, q v*g v := swap g
    unfold a b
    simp only [sum_add_distrib, mul_assoc, ← mul_sum]
    rw [dd,rr,tr]
    rw [← mul_sum] at enough
    omega
  by_contra! none
  have strict (v : Fin n) (hv : (N v).Nonempty) : b v < a v :=
    lt_of_not_ge (fun h => none v ⟨hv,h⟩)
  have le (v : Fin n) (_ : v ∈ univ) : b v ≤ a v := by
    by_cases e : (N v).Nonempty
    · exact (strict v e).le
    simp [a,b,M,q,R,t,r,not_nonempty_iff_eq_empty.mp e]
  apply all.not_gt
  apply sum_lt_sum le
  unfold CliqueFree at triangle
  push Not at triangle
  obtain ⟨T,hT⟩ := triangle
  obtain ⟨i,j,k,ij,_⟩ := is3Clique_iff.mp hT
  exact ⟨i,mem_univ _,strict i ⟨j,mem_filter.mpr ⟨mem_univ _,ij⟩⟩⟩
end SignedCore151
open Finset SimpleGraph
open scoped Classical

theorem focus_obstruction61 : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
    (¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
    ∃ J : SimpleGraph (Fin n), J ≤ G ∧
      (let good := fun K : SimpleGraph (Fin n) =>
          ∃ F : SimpleGraph (Fin n), F ≤ K ∧ F.CliqueFree 3 ∧
            ∀ t, G.IsBigMaximalClique t → K.IsClique (t : Set (Fin n)) →
              ∃ x ∈ t, ∃ y ∈ t, F.Adj x y
       ¬ good J ∧ ∀ K : SimpleGraph (Fin n), K < J → good K) ∧
      (∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z) ∧
      (∀ x y, J.Adj x y → 8 ≤ (univ.filter (J.Adj x)).card) ∧
      ∃ v : Fin n,
        let P := univ.filter (J.Adj v)
        let q := P.card
        let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
        let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
        let R := ∑ x ∈ P, min 9 (univ.filter (Weighted151.Active G x)).card
        let L := 3*q + 2*D + q*min 9 (univ.filter (Weighted151.Active G v)).card
        let U := M + 2*q*(univ.filter (G.Adj v)).card + R
        let t := ∑ x ∈ P, Weighted151.P65.charge G (univ.filter (G.Adj v)) x
        let r := ∑ x ∈ P, Weighted151.P65.charge G (univ.filter (G.Adj x)) v
        P.Nonempty ∧ L + t ≤ U + r := by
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
  refine ⟨J,sub,⟨fail,least⟩,act,?_,SignedCore151.focus61 G J tri hall⟩
  intro x y xy
  exact (many x y xy).trans (card_le_card (filter_subset _ _))

namespace Weighted151

open Finset SimpleGraph
open scoped Classical

theorem weighted_exact65 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (free : Free G S) :
    4*n + (∑ x ∈ S, (univ.filter (Active G x)).card) + (∑ x ∈ S, (S.filter (G.Adj x)).card) +
      (∑ y ∈ Sᶜ, (weight G S y - 4)) = (∑ y ∈ Sᶜ, (4 - weight G S y)) +
        4*S.card + 2*(∑ x ∈ S, (univ.filter (G.Adj x)).card) := by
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
  have h := card_le_univ S
  rw [Fintype.card_fin] at h
  omega

/-- Keep an arbitrary total allowance for the weighted deficit outside a free set. -/
theorem weighted_slack65 {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (cost : ℕ)
    (bound : (∑ y ∈ Sᶜ, (4 - weight G S y)) ≤ cost) :
    4*n + (∑ x ∈ S, (univ.filter (Active G x)).card) + (∑ x ∈ S, (S.filter (G.Adj x)).card) +
      (∑ y ∈ Sᶜ, (weight G S y - 4)) ≤ cost +
        4*S.card + 2*(∑ x ∈ S, (univ.filter (G.Adj x)).card) := by
  rw [weighted_exact65 G S free]
  exact Nat.add_le_add_right (Nat.add_le_add_right bound _) _

end Weighted151

/- A free set which cannot grow by one vertex, under a global bound one larger. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x y z a c : Fin n}

/-- Adjacent replacements with a common remaining contact missing the pivot. -/
def together (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) :
    SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ ∃ c ∈ S.erase a, ¬ G.Adj a c ∧ G.Adj x c ∧ G.Adj y c
  symm := ⟨fun _ _ ⟨h,c,hc,ac,xc,yc⟩ => ⟨h.symm,c,hc,ac,yc,xc⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

/-- A contact missing the pivot forces a third neighbour whenever two
replacements meet. It is then the only possible common remaining contact. -/
lemma contact (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (hy : y ∈ Q G S a) (xy : G.Adj x y)
    (low : weight G S x ≤ 3) (hc : c ∈ S.erase a) (ac : ¬ G.Adj a c) (xc : G.Adj x c) :
    3 ≤ weight G S x ∧
      ∀ d ∈ S.erase a, G.Adj x d → (¬ G.Adj a d ∨ G.Adj y d) → d = c := by
  obtain ⟨ma,old⟩ := old_block_add free maxi ha hx
  have ya := (mem_filter.mp (old_block_add free maxi ha hy).1).2
  obtain ⟨b,mb,ba,ab,yb⟩ := old y xy ya.symm
  obtain ⟨ca,cs⟩ := mem_erase.mp hc
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨cs,xc⟩
  obtain ⟨size,cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have lower := weight_lower G S x
  refine ⟨size.trans lower, ?_⟩
  intro d hd xd alt
  obtain ⟨da,ds⟩ := mem_erase.mp hd
  have db : d ≠ b := by
    rintro rfl
    exact alt.elim (fun h => h ab) yb
  exact ((cover (lower.trans low) d (mem_filter.mpr ⟨ds,xd⟩)).resolve_left da).resolve_left db

/-- A free choice in the auxiliary graph may be combined with every
lighter replacement. -/
lemma combine (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) (ha : a ∈ S)
    {W T R : Finset (Fin n)} (good : Block151.Free (together G S a) W T)
    (useR : ∀ x ∈ R, x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ T)) :
    Free G (S.erase a ∪ R) := by
  intro t ht sub
  have out (u : Fin n) (h : u ∈ R) : u ∉ S :=
    mem_compl.mp (mem_filter.mp (useR u h).1).1
  obtain ⟨x,xt,xr⟩ : ∃ x ∈ t, x ∈ R := by
    by_contra! none
    exact free t ht (fun u hu => mem_of_mem_erase ((mem_union.mp (sub hu)).resolve_right (none u hu)))
  obtain ⟨y,yt,yr,xy⟩ : ∃ y ∈ t, y ∈ R ∧ x ≠ y := by
    by_contra! none
    apply (mem_filter.mp (useR x xr).1).2 t ht
    intro y hy
    rcases mem_union.mp (sub hy) with h|h
    · exact mem_insert_of_mem h
    exact mem_insert.mpr (.inl (none y hy h).symm)
  obtain ⟨c,ct,ac⟩ := misses ht a
  have hc : c ∈ S.erase a := by
    apply (mem_union.mp (sub ct)).resolve_right
    intro cr
    exact ac (mem_filter.mp (old_block_add free maxi ha (useR c cr).1).1).2.symm
  let U := t ∩ R
  have xu : x ∈ U := mem_inter.mpr ⟨xt,xr⟩
  have yu : y ∈ U := mem_inter.mpr ⟨yt,yr⟩
  have sz : 1 < U.card := one_lt_card.mpr ⟨x,xu,y,yu,xy⟩
  have near (u : Fin n) (hu : u ∈ U) : G.Adj u c :=
    ht.1.1 (mem_inter.mp hu).1 ct (fun e => out _ (mem_inter.mp hu).2 (e.symm ▸ mem_of_mem_erase hc))
  have adj (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ U) (ne : u ≠ v) : G.Adj u v :=
    ht.1.1 (mem_inter.mp hu).1 (mem_inter.mp hv).1 ne
  have inside : U ⊆ T := by
    intro u hu
    obtain ⟨v,hv,vu⟩ := exists_mem_ne sz u
    obtain ⟨hq,low,take⟩ := useR u (mem_inter.mp hu).2
    exact take (contact free maxi ha hq (useR v (mem_inter.mp hv).2).1
      (adj u hu v hv vu.symm) low hc ac (near u hu)).1
  have clique : (together G S a).IsClique (U : Set (Fin n)) :=
    fun u hu v hv ne => ⟨adj u hu v hv ne,c,hc,ac,near u hu,near v hv⟩
  obtain ⟨z,_,hits⟩ := good.2 U inside clique sz
  have uniq := (contact free maxi ha (useR x xr).1 (useR y yr).1
    (adj x xu y yu xy) (useR x xr).2.1 hc ac (near x xu)).2
  obtain ⟨_,d,hd,ad,zd,xd⟩ := hits x xu
  have zc : G.Adj z c := (uniq d hd xd (.inl ad)) ▸ zd
  obtain ⟨w,wt,zw⟩ := misses ht z
  apply zw
  rcases mem_union.mp (sub wt) with hw|hw
  · have ne (u : Fin n) (hu : u ∈ R) : u ≠ w :=
      fun e => out u hu (e.symm ▸ mem_of_mem_erase hw)
    rw [uniq w hw (ht.1.1 xt wt (ne x xr)) (.inr (ht.1.1 yt wt (ne y yr)))]
    exact zc
  exact (hits w (mem_inter.mpr ⟨wt,hw⟩)).1

/-- A pivot can cover at most five units of deficiency. -/
lemma slack_cost (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + 1) (ha : a ∈ S) :
    ∑ x ∈ Q G S a, (4 - weight G S x) ≤ 5 := by
  let C := (Q G S a).filter fun x => weight G S x = 2
  let W := (Q G S a).filter fun x => weight G S x = 3
  obtain ⟨T,good,pos,two,three,_⟩ := Block151.small (together G S a) W
  have useR (x : Fin n) (hx : x ∈ C ∪ T) :
      x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ T) := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨hq,e⟩ := mem_filter.mp h
      exact ⟨hq,by omega,fun t => by omega⟩
    obtain ⟨hq,e⟩ := mem_filter.mp (good.1 h)
    exact ⟨hq,by omega,fun _ => h⟩
  have sep : Disjoint (S.erase a) (C ∪ T) := by
    refine disjoint_left.mpr ?_
    intro x xs hx
    exact mem_compl.mp (mem_filter.mp (useR x hx).1).1 (mem_of_mem_erase xs)
  have apart : Disjoint C T := by
    refine disjoint_left.mpr ?_
    intro x xc xt
    have := (mem_filter.mp xc).2
    have := (mem_filter.mp (good.1 xt)).2
    omega
  have size := cap _ (combine free maxi ha good useR)
  rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
  have enough : C.card * 2 + W.card ≤ 5 := by omega
  calc
    ∑ x ∈ Q G S a, (4 - weight G S x)
        = ∑ x ∈ Q G S a, ((if weight G S x = 2 then 2 else 0) +
            if weight G S x = 3 then 1 else 0) := by
          refine sum_congr rfl ?_
          intro x hx
          have := two_weight_add free maxi ha hx
          split_ifs <;> omega
    _ = C.card * 2 + W.card := by
      rw [sum_add_distrib,← sum_filter,← sum_filter]
      simp only [sum_const,smul_eq_mul,mul_one,C,W]
    _ ≤ 5 := enough

/-- Total deficiency for an inclusion-maximal free set at most one short of
the largest free set. -/
lemma slack (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + 1) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ 5 * S.card := by
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then 4 - weight G S x else 0
  calc
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
        have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa [f, rep] using le
      · exact (Nat.sub_eq_zero_of_le (le_of_not_gt low)).le.trans (Nat.zero_le _)
    _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
    _ ≤ ∑ _a ∈ S, 5 := by
      apply sum_le_sum
      intro a ha
      simpa only [Q, sum_filter, f] using slack_cost free maxi cap ha
    _ = 5 * S.card := by simp [mul_comm]

end Weighted151.P65

/- Divide the deficit of a replacement between its possible pivots. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {a x y : Fin n}

/-- A light replacement incident to an auxiliary edge has weight three
and an alternative pivot. -/
lemma second_pivot (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (ha : a ∈ S) (hx : x ∈ Q G S a) (low : weight G S x ≤ 3) (hy : y ∈ Q G S a)
    (adj : (together G S a).Adj x y) :
    weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨xy,c,hc,ac,xc,_⟩ := adj
  obtain ⟨ma,old⟩ := old_block_add free maxi ha hx
  have ya := (mem_filter.mp (old_block_add free maxi ha hy).1).2
  obtain ⟨b,mb,ba,ab,_⟩ := old y xy ya.symm
  obtain ⟨ca,cs⟩ := mem_erase.mp hc
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨cs,xc⟩
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo, cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans (by omega))
  refine ⟨Nat.le_antisymm low (lo.trans (weight_lower G S x)), b, (mem_filter.mp mb).1, ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1, ?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm


/-- The extra vertices in C are isolated among the selected vertices. -/
lemma add_isolated {H : SimpleGraph (Fin n)} {C W T : Finset (Fin n)}
    (good : Block151.Free H W T)
    (no : ∀ x ∈ C, ∀ y ∈ C ∪ T, ¬ H.Adj x y) :
    Block151.Free H (C ∪ W) (C ∪ T) := by
  refine ⟨union_subset_union (Subset.refl _) good.1, ?_⟩
  intro U sub cl sz
  have inside : U ⊆ T := by
    intro x xu
    apply (mem_union.mp (sub xu)).resolve_left
    intro xc
    obtain ⟨y,yu,yx⟩ := exists_mem_ne sz x
    exact no x xc y (sub yu) (cl xu yu yx.symm)
  obtain ⟨z,zw,hits⟩ := good.2 U inside cl sz
  exact ⟨z,mem_union_right _ zw,hits⟩

/-- With slack at most two, the deficit per pivot is bounded by twice
the size of a largest allowed collection of simultaneous replacements. -/
lemma split_slack {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : ℕ) (small : h ≤ 2)
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + h) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ (2*(h+1)) * S.card := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _

  have col (a : Fin n) (ha : a ∈ S) : (∑ x ∈ Q G S a, cost x a) ≤ 4 * (h+1) := by
    let both := fun x => weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    let C := (Q G S a).filter fun x => weight G S x ≤ 3 ∧ ¬ both x
    let W := (Q G S a).filter both
    obtain ⟨T,good,pos,two,three,four⟩ := Block151.small (together G S a) W
    have usable (x : Fin n) (hx : x ∈ C ∪ T) : x ∈ Q G S a ∧ weight G S x ≤ 3 := by
      rcases mem_union.mp hx with h | h
      · obtain ⟨hq,lo,_⟩ := mem_filter.mp h
        exact ⟨hq,lo⟩
      obtain ⟨hq,eq,_⟩ := mem_filter.mp (good.1 h)
      exact ⟨hq,eq.le⟩
    have no (x : Fin n) (hx : x ∈ C) (y : Fin n) (hy : y ∈ C ∪ T) :
        ¬ (together G S a).Adj x y := by
      obtain ⟨hq,lo,none⟩ := mem_filter.mp hx
      exact fun adj => none (second_pivot free maxi ha hq lo (usable y hy).1 adj)
    have useR (x : Fin n) (hx : x ∈ C ∪ T) :
        x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ C ∪ T) :=
      ⟨(usable x hx).1,(usable x hx).2,fun _ => hx⟩
    have sep : Disjoint (S.erase a) (C ∪ T) := by
      refine disjoint_left.mpr ?_
      intro x xs hx
      exact mem_compl.mp (mem_filter.mp (usable x hx).1).1 (mem_of_mem_erase xs)
    have apart : Disjoint C T := by
      refine disjoint_left.mpr ?_
      intro x xc xt
      exact (mem_filter.mp xc).2.2 (mem_filter.mp (good.1 xt)).2
    have size := cap _ (combine free maxi ha (add_isolated good no) useR)
    rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
    have enough : C.card * 4 + W.card ≤ 4 * (h+1) := by omega
    calc
      (∑ x ∈ Q G S a, cost x a) ≤ ∑ x ∈ Q G S a,
          ((if weight G S x ≤ 3 ∧ ¬ both x then 4 else 0) +
            if both x then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have lower := two_weight_add free maxi ha hx
        by_cases m : both x
        · have e := m.1
          simp only [cost,if_pos m.2,if_pos m]
          omega
        by_cases light : weight G S x ≤ 3
        · rw [if_pos (And.intro light m)]
          unfold cost
          split <;> omega
        · have e : 4 - weight G S x = 0 := by omega
          simp [cost,e]
      _ = C.card * 4 + W.card := by
        rw [sum_add_distrib,← sum_filter,← sum_filter]
        simp only [sum_const,smul_eq_mul,mul_one,C,W]
      _ ≤ 4 * (h+1) := enough
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤ 2 * ((2*(h+1)) * S.card) := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ _a ∈ S, 4 * (h+1) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_const,smul_eq_mul]; ring
  omega

end Weighted151.P65

/- Forced lone edges between the mates of a pure anchor and a partner. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

lemma priv_Q {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (free : Free G S) (s u : Fin n) (priv : Private G S s u) : u ∈ Q G S s := by
  refine mem_filter.mpr ⟨mem_compl.mpr priv.1,?_⟩
  by_contra bad
  obtain ⟨T,ht,sub,ut⟩ := blocked free (erase_subset _ _) bad
  obtain ⟨b,bt,bu⟩ := exists_mem_ne ht.2 u
  obtain ⟨bs,hb⟩ := mem_erase.mp ((mem_insert.mp (sub bt)).resolve_left bu)
  exact bs (priv.2.2.2 b hb (ht.1.1 ut bt bu.symm))

end Weighted151.P65

/- Partner rows away from the star centre, including rows of weight five
with two lone contacts and at most one residual active contact. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

def Row62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s t x : Fin n) : Prop :=
  x ≠ v ∧ x ∉ S ∧ x ∉ Q G S s ∧ G.Adj x s ∧ G.Adj x t ∧
    ((¬ Active G x t ∧ (∃ A : Finset (Fin n), A.card ≤ 1 ∧
      ∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → b ∈ A ∧ Active G x b)) ∨
      (∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → G.Adj t b))

def Partner62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s t : Fin n) : Prop :=
  t ∈ S ∧ s ≠ t ∧ ∃ x, Row62 G v S s t x

noncomputable def partners62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s : Fin n) :=
  S.filter (Partner62 G v S s)

noncomputable def skipped62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n)) (s : Fin n) :=
  univ.filter fun x => G.Adj s x ∧ x ∉ S ∧ x ≠ v ∧ 5 ≤ weight G S x ∧
    ¬ (weight G S x = 5 ∧ ∃ b ∈ S, b ≠ s ∧ G.Adj x b ∧ ¬ Active G x b)

end Weighted151.P65

/- Sharpen the pivot budget by retaining empty and low-cost columns.
The estimate works even when S minus P contains non-pure vertices. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- A good anchor has at least one replacement of weight at most three. -/
def Good (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) : Prop :=
  ∃ x ∈ Q G S a, weight G S x ≤ 3

/-- An active light replacement that has a contact missing its anchor has
weight three and can replace a second anchor. -/
private lemma second62 {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {x a c : Fin n} (free : Free G S) (stable : Stable G S) (ha : a ∈ S)
    (hx : x ∈ Q G S a) (low : weight G S x ≤ 3) (act : Active G x a)
    (hc : c ∈ S) (ca : c ≠ a) (xc : G.Adj x c) (ac : ¬ G.Adj a c) :
    3 ≤ weight G S x ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
  obtain ⟨ma,old⟩ := old_block free stable ha hx
  obtain ⟨_,z,xz,az⟩ := act
  obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
  have mc : c ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hc,xc⟩
  have bc : b ≠ c := fun e => ac (e ▸ ab)
  obtain ⟨lo,cover⟩ := triple ma mb mc ba.symm ca.symm bc
  have all := cover ((weight_lower G S x).trans low)
  refine ⟨lo.trans (weight_lower G S x),b,(mem_filter.mp mb).1,ba.symm,
    mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩⟩
  by_contra bad
  obtain ⟨d,md,db,miss,more⟩ := failed free mb bad
  have dc : d = c := ((all d md).resolve_left
    (fun h => miss (h.symm ▸ ab.symm))).resolve_left db
  have active : Active G x d := by
    by_contra lone
    have := lone_lower md lone
    omega
  obtain ⟨e,me,eb,de⟩ := more active
  have ea : e = a := (all e me).resolve_right (fun h =>
    de.ne (dc.trans (h.resolve_left eb).symm))
  subst d
  subst e
  exact ac de.symm

/-- Count missed contributions at all anchors, separating the extra
allowance on S minus P. At equality every singleton replacement in P
is light and harmless. -/
lemma save62 (G : SimpleGraph (Fin n)) (S P : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (sub : P ⊆ S) :
    let L := S \ P
    let D := (∑ x ∈ Sᶜ, (4 - weight G S x)) + P.card +
      2 * (L.filter fun a => ¬ Good G S a).card +
      (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Q G S a = ∅).card
    let B := 2 * S.card + ∑ a ∈ P, charge G S a
    D ≤ B ∧ (B ≤ D → ∀ a ∈ P, ∀ x, Q G S a = {x} →
      weight G S x ≤ 3 ∧
      (¬ Active G x a ∨ ∀ b ∈ S, b ≠ a → G.Adj x b → G.Adj a b)) := by
  intro L D B
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (stable.1 x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _
  have col (a : Fin n) (ha : a ∈ S) :
      (∑ x ∈ Q G S a, cost x a) ≤ 2 + 2 * charge G S a := by
    by_cases special : ∃ x ∈ Q G S a, weight G S x < 4 ∧ ¬ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    · obtain ⟨x,hx,low,only⟩ := special
      have singleton : Q G S a = {x} := by
        ext y
        rw [mem_singleton]
        refine ⟨?_,fun h => h.symm ▸ hx⟩
        intro hy
        by_contra yx
        exact only (exact_shared free stable ha hx low hy (Ne.symm yx))
      rw [singleton, sum_singleton]
      simp only [cost, if_neg only]
      have lower := two_weight free stable ha hx
      by_cases small : weight G S x ≤ 2
      · obtain ⟨ma,old⟩ := old_block free stable ha hx
        have bound := weight_lower G S x
        have lone : ¬ Active G x a := by
          rintro ⟨_,z,xz,az⟩
          obtain ⟨b,mb,ba,ab,_⟩ := old z xz az
          apply only
          refine ⟨b,(mem_filter.mp mb).1,ba.symm,mem_filter.mpr ⟨(mem_filter.mp hx).1,?_⟩⟩
          by_contra bad
          obtain ⟨c,mc,cb,miss,_⟩ := failed free mb bad
          have ca : c ≠ a := fun h => miss (h.symm ▸ ab.symm)
          have := (triple ma mb mc ba.symm ca.symm cb.symm).1
          omega
        have one : charge G S a = 1 := by
          unfold charge
          apply if_pos
          refine ⟨x,mem_compl.mp (mem_filter.mp hx).1,(mem_filter.mp ma).2,lone,?_⟩
          have := lone_lower ma lone
          have few : (S.filter (G.Adj x)).card ≤ 1 := by omega
          exact fun b hb xb => card_le_one.mp few b (mem_filter.mpr ⟨hb, xb⟩) a ma
        omega
      · omega
    · apply le_trans _ ((pivot_cost free stable ha).trans (Nat.le_add_right _ _))
      apply sum_le_sum
      intro x hx
      by_cases low : weight G S x < 4
      · have more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b := by
          by_contra none
          exact special ⟨x,hx,low,none⟩
        simp only [cost, if_pos more, le_refl]
      · simp [cost, Nat.sub_eq_zero_of_le (le_of_not_gt low)]
  let pay := fun a => ∑ x ∈ Q G S a, cost x a
  have lower : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤ ∑ a ∈ S, pay a := by
    rw [mul_sum]
    simpa only [pay, Q, sum_filter, f] using (sum_le_sum row).trans_eq sum_comm
  have onP (a : Fin n) (ha : a ∈ P) :
      pay a + (if Q G S a = ∅ then 2 else 0) ≤ 2 + 2 * charge G S a := by
    split
    next empty => simp [pay, empty]
    next => simpa only [add_zero] using col a (sub ha)
  have onL (a : Fin n) (ha : a ∈ L) :
      pay a + (if ¬ Good G S a then 4 else 0) +
        (if Good G S a ∧ ¬ ∃ u, Private G S a u then 2 else 0) ≤ 4 := by
    by_cases good : Good G S a
    · have upper : pay a ≤ 2 + 2 * charge G S a := col a (mem_sdiff.mp ha).1
      by_cases mate : ∃ u, Private G S a u
      · have one : charge G S a = 1 := if_pos (show ∃ y ∉ S, G.Adj y a ∧ ¬ Active G y a ∧
            ∀ b ∈ S, G.Adj y b → b = a from mate)
        simp only [good, mate, not_true_eq_false, and_false, if_false]
        omega
      · have zero : charge G S a = 0 := by
          apply if_neg
          exact fun ⟨u,h⟩ => mate ⟨u,h⟩
        simp only [good, mate, not_true_eq_false, not_false_eq_true, and_self, if_true, if_false]
        omega
    · have zero : pay a = 0 := by
        apply sum_eq_zero
        intro x hx
        have high : 4 ≤ weight G S x := by
          by_contra h
          exact good ⟨x,hx,by omega⟩
        simp [cost,Nat.sub_eq_zero_of_le high]
      simp [good,zero]
  have lsum := sum_le_sum onL
  have psum := sum_le_sum onP
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum] at lsum psum
  have split : (∑ a ∈ L, pay a) + (∑ a ∈ P, pay a) = ∑ a ∈ S, pay a := sum_sdiff sub
  have cards : L.card + P.card = S.card := card_sdiff_add_card_eq_card sub
  constructor
  · unfold D B
    omega
  intro eq a ha x single
  have enough : 2 ≤ pay a := by
    by_contra low
    have strict : pay a + (if Q G S a = ∅ then 2 else 0) < 2 + 2 * charge G S a := by
      rw [if_neg (by simp [single])]
      omega
    have total := sum_lt_sum onP ⟨a,ha,strict⟩
    simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, ← mul_sum] at total
    unfold D B at eq
    omega
  unfold pay at enough
  rw [single, sum_singleton] at enough
  have low : weight G S x ≤ 3 := by
    unfold cost at enough
    split at enough <;> omega
  refine ⟨low,?_⟩
  by_cases act : Active G x a
  swap
  · exact Or.inl act
  right
  intro b hb ba xb
  by_contra ab
  have hx : x ∈ Q G S a := by simp [single]
  obtain ⟨high,more⟩ := second62 free stable (sub ha) hx low act hb ba xb ab
  simp only [cost, if_pos more] at enough
  omega

end Weighted151.P65

/- Counting partners for a pure anchor with any replacement. Rows with
two lone contacts are retained up to weight five. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)}
    {s t u v x y : Fin n}

private lemma separates62 (pure : Pure G s) (xs : G.Adj x s) (ys : G.Adj y s) :
    ¬ G.Adj x y := fun xy => pure x ⟨xs.symm, y, ys.symm, xy⟩

/-- Two lone contacts consume four units of weight. At most one more
contact survives, and that one must be active. -/
private lemma residual62 (ms : s ∈ S.filter (G.Adj x)) (mt : t ∈ S.filter (G.Adj x))
    (st : s ≠ t) (ls : ¬ Active G x s) (lt : ¬ Active G x t) (low : weight G S x ≤ 5) :
    ∃ A : Finset (Fin n), A.card ≤ 1 ∧
      ∀ b ∈ S, b ≠ s → b ≠ t → G.Adj x b → b ∈ A ∧ Active G x b := by
  let C := S.filter (G.Adj x)
  let A := S.filter (Active G x)
  have sub : ({s,t} : Finset (Fin n)) ⊆ C :=
    insert_subset ms (singleton_subset_iff.mpr mt)
  have incl : A ⊆ C \ {s,t} := by
    intro z hz
    obtain ⟨h,az⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,az.1⟩,?_⟩
    rw [mem_insert,mem_singleton]
    exact fun h => h.elim (fun e => ls (e ▸ az)) (fun e => lt (e ▸ az))
  have hi := card_le_card incl
  have count := card_sdiff_add_card_eq_card sub
  rw [card_pair st] at count
  change 2*C.card - A.card ≤ 5 at low
  refine ⟨A,by omega,?_⟩
  intro b hb bs bt xb
  have left : b ∈ C \ {s,t} := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb,xb⟩, by simp [bs,bt]⟩
  have pos := card_pos.mpr ⟨_,left⟩
  have eq : A = C \ {s,t} := eq_of_subset_of_card_le incl (by omega)
  have mem : b ∈ A := eq.symm ▸ left
  exact ⟨mem,(mem_filter.mp mem).2⟩

private lemma find_partner62 (free : Free G S) (stable : Stable G S)
    (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s)
    (xv : x ≠ v) (hx : x ∉ S) (xs : G.Adj x s) (xu : x ≠ u)
    (kept : x ∉ skipped62 G v S s) :
    ∃ t ∈ partners62 G v S s, Row62 G v S s t x := by
  have us := (mem_filter.mp (old_block free stable hs mate).1).2
  have no : x ∉ Q G S s := fun rep =>
    separates62 pure xs us (joined stable hs rep mate xu).1
  have ms : s ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨hs,xs⟩
  have lone : ¬ Active G x s := by
    rintro ⟨_,z,xz,sz⟩
    exact pure x ⟨xs.symm,z,sz,xz⟩
  have heavy (h : 5 ≤ weight G S x) : weight G S x = 5 ∧
      ∃ b ∈ S, b ≠ s ∧ G.Adj x b ∧ ¬ Active G x b := by
    by_contra absent
    exact kept (mem_filter.mpr ⟨mem_univ _,xs.symm,hx,xv,h,absent⟩)
  by_cases two : ∃ b ∈ S, b ≠ s ∧ G.Adj x b ∧ ¬ Active G x b
  · obtain ⟨t,ht,ts,xt,nt⟩ := two
    have low : weight G S x ≤ 5 := by
      by_cases h : 5 ≤ weight G S x
      · exact (heavy h).1.le
      omega
    have mt : t ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨ht,xt⟩
    have row : Row62 G v S s t x :=
      ⟨xv,hx,no,xs,xt,.inl ⟨nt,residual62 ms mt ts.symm lone nt low⟩⟩
    exact ⟨t,mem_filter.mpr ⟨ht,ht,ts.symm,x,row⟩,row⟩
  have low : weight G S x < 5 := lt_of_not_ge (fun h => two (heavy h).2)
  have bad : ¬ Free G (insert x (S.erase s)) :=
    fun f => no (mem_filter.mpr ⟨mem_compl.mpr hx,f⟩)
  obtain ⟨t,mt,ts,_,more⟩ := failed free ms bad
  obtain ⟨ht,xt⟩ := mem_filter.mp mt
  have act : Active G x t := by
    by_contra absent
    exact two ⟨t,ht,ts,xt,absent⟩
  obtain ⟨c,mc,cs,tc⟩ := more act
  have lower := lone_lower ms lone
  have cover := (triple ms mt mc ts.symm cs.symm tc.ne).2 (by omega)
  have row : Row62 G v S s t x := by
    refine ⟨xv,hx,no,xs,xt,.inr ?_⟩
    intro b hb bs bt xb
    have eq := ((cover b (mem_filter.mpr ⟨hb,xb⟩)).resolve_left bs).resolve_left bt
    exact eq.symm ▸ tc
  exact ⟨t,mem_filter.mpr ⟨ht,ht,ts.symm,x,row⟩,row⟩

/-- A blocker either extends by the other contact or would require two
distinct residual contacts. -/
private lemma insert_partner62 (pure : Pure G s) (row : Row62 G v S s t x)
    (free : Free G T) (sub : ∀ z ∈ T, G.Adj z s ∨ z ∈ (S.erase s).erase t) :
    Free G (insert x T) := by
  obtain ⟨_,_,_,xs,xt,prop⟩ := row
  by_contra bad
  obtain ⟨C,cl,incl,xc⟩ := blocked free (Subset.refl _) bad
  have keep (z : Fin n) (hz : z ∈ C) (zx : z ≠ x) :
      z ∈ S ∧ z ≠ s ∧ z ≠ t ∧ G.Adj x z := by
    have xz := cl.1.1 xc hz zx.symm
    rcases sub z ((mem_insert.mp (incl hz)).resolve_left zx) with zs | h
    · exact (separates62 pure xs zs xz).elim
    obtain ⟨zt,h⟩ := mem_erase.mp h
    obtain ⟨zs,mem⟩ := mem_erase.mp h
    exact ⟨mem,zs,zt,xz⟩
  obtain ⟨z,hz,miss⟩ := misses cl t
  have zx : z ≠ x := fun e => miss (e.symm ▸ xt.symm)
  obtain ⟨mem,zs,zt,xz⟩ := keep z hz zx
  rcases prop with ⟨_,A,small,active⟩ | all
  · obtain ⟨za,_,b,xb,zb⟩ := active z mem zs zt xz
    obtain ⟨w,hw,bw⟩ := misses cl b
    have wx : w ≠ x := fun e => bw (e.symm ▸ xb.symm)
    obtain ⟨m,ws,wt,xw⟩ := keep w hw wx
    have wa := (active w m ws wt xw).1
    have wz := card_le_one.mp small w wa z za
    exact bw (wz.symm ▸ zb.symm)
  exact miss (all z mem zs zt xz)

/-- Two rows with the same partner would give an improving exchange. -/
private lemma partner_unique62 (free : Free G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s) (us : G.Adj u s)
    (ht : t ∈ S) (st : s ≠ t) (rx : Row62 G v S s t x) (ry : Row62 G v S s t y) : x = y := by
  by_contra xy
  let R := (S.erase s).erase t
  have sub : R ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have fr : Free G R := fun C hc h => free C hc (h.trans sub)
  have fx : Free G (insert x R) := insert_partner62 pure rx fr (fun _ h => Or.inr h)
  have fy : Free G (insert y (insert x R)) := by
    apply insert_partner62 pure ry fx
    intro z hz
    rcases mem_insert.mp hz with rfl | h
    · exact Or.inl rx.2.2.2.1
    · exact Or.inr h
  have fu : Free G (insert u (insert y (insert x R))) := by
    by_contra bad
    obtain ⟨C,cl,incl,uc⟩ := blocked fy (Subset.refl _) bad
    apply (mem_filter.mp mate).2 C cl
    intro z hz
    rcases mem_insert.mp (incl hz) with e | h
    · exact mem_insert.mpr (.inl e)
    by_cases zu : z = u
    · exact mem_insert.mpr (.inl zu)
    have uz := cl.1.1 uc hz (Ne.symm zu)
    rcases mem_insert.mp h with rfl | h
    · exact (separates62 pure us ry.2.2.2.1 uz).elim
    rcases mem_insert.mp h with rfl | h
    · exact (separates62 pure us rx.2.2.2.1 uz).elim
    exact mem_insert_of_mem (mem_of_mem_erase h)
  have ux : u ≠ x := fun e => rx.2.2.1 (e ▸ mate)
  have uy : u ≠ y := fun e => ry.2.2.1 (e ▸ mate)
  have xo : x ∉ R := fun h => rx.2.1 (sub h)
  have yo : y ∉ insert x R := fun h =>
    ry.2.1 (sub ((mem_insert.mp h).resolve_left (Ne.symm xy)))
  have uo : u ∉ insert y (insert x R) := fun h =>
    mem_compl.mp (mem_filter.mp mate).1
      (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left uy)).resolve_left ux))
  have size : R.card + 1 = (S.erase s).card :=
    card_erase_add_one (mem_erase.mpr ⟨st.symm,ht⟩)
  have := card_erase_add_one hs
  have bound := cap _ fu
  rw [card_insert_of_notMem uo,card_insert_of_notMem yo,card_insert_of_notMem xo] at bound
  omega

/-- Apart from v, u and the skipped rows, every neighbour of s contributes
a distinct partner witnessed away from the centre. -/
lemma partner_count62 (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (free : Free G S) (stable : Stable G S)
    (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u : Fin n) (hs : s ∈ S) (pure : Pure G s) (mate : u ∈ Q G S s) :
    (univ.filter (G.Adj s)).card ≤ (partners62 G v S s).card + (skipped62 G v S s).card + 2 := by
  let N := univ.filter (G.Adj s)
  let X := (N \ {v,u}) \ skipped62 G v S s
  have vs : G.Adj v s := (mem_filter.mp (show s ∈ univ.filter (G.Adj v) from star ▸ hs)).2
  have us := (mem_filter.mp (old_block free stable hs mate).1).2
  have hits (x : Fin n) (hx : x ∈ X) :
      ∃ t ∈ partners62 G v S s, Row62 G v S s t x := by
    obtain ⟨h,keep⟩ := mem_sdiff.mp hx
    obtain ⟨xn,hx⟩ := mem_sdiff.mp h
    rw [mem_insert, mem_singleton, not_or] at hx
    have xs := (mem_filter.mp xn).2.symm
    have out : x ∉ S := by
      rw [star]
      exact fun h => separates62 pure vs xs (mem_filter.mp h).2
    exact find_partner62 free stable hs pure mate hx.1 out xs hx.2 keep
  have : Nonempty (Fin n) := ⟨v⟩
  choose! f hf using hits
  have inject : X.card ≤ (partners62 G v S s).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => (hf x hx).1
    intro x hx y hy eq
    obtain ⟨ht,st,_⟩ : Partner62 G v S s (f x) := (mem_filter.mp (hf x hx).1).2
    exact partner_unique62 free cap hs pure mate us ht st (hf x hx).2 (eq.symm ▸ (hf y hy).2)
  have small : ({v,u} : Finset (Fin n)).card ≤ 2 := by
    by_cases ne : v = u
    · simp [ne]
    · exact (card_pair ne).le
  have cover : N ⊆ (X ∪ skipped62 G v S s) ∪ {v,u} := by
    intro x hx
    by_cases h : x ∈ ({v,u} : Finset (Fin n))
    · exact mem_union_right _ h
    apply mem_union_left
    by_cases k : x ∈ skipped62 G v S s
    · exact mem_union_right _ k
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,h⟩,k⟩)
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_right inject _)) small))

end Weighted151.P65

/- A maximal clique forced by a partner, allowing an additional contact at the first mate. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- The two mates are adjacent, and an obstructing clique uses them both. -/
lemma force62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u t w : Fin n) (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (ht : Partner62 G v S s t) (mate : w ∈ Q G S t) :
    G.Adj u w ∧ ∃ T, G.IsBigMaximalClique T ∧ u ∈ T ∧ w ∈ T ∧
      T ⊆ insert u (insert w ((S.erase t).erase s)) := by
  obtain ⟨ts,st,x,_,xout,notmate,xs,xt,row⟩ := ht
  have wt := (mem_filter.mp (old_block free stable ts mate).1).2
  obtain ⟨wc,rep⟩ := mem_filter.mp mate
  have wout := mem_compl.mp wc
  have sw : ¬ G.Adj s w := fun h => pure w (internal_active G _ rep
    (mem_insert_of_mem (mem_erase.mpr ⟨st,hs⟩)) (mem_insert_self _ _) h)
  have us := (mem_filter.mp (old_block free stable hs um).1).2
  have uout := mem_compl.mp (mem_filter.mp um).1
  have xu : x ≠ u := fun e => notmate (e.symm ▸ um)
  have uw : u ≠ w := fun e => sw (e ▸ us.symm)
  have xw : x ≠ w := fun e => sw (e ▸ xs.symm)
  have miss : ¬ G.Adj x u := fun e => pure x ⟨xs.symm,u,us.symm,e⟩
  let B := (S.erase t).erase s
  have bs : B ⊆ S.erase t := erase_subset _ _
  have sub : B ⊆ S := bs.trans (erase_subset _ _)
  have no : ¬ Free G (insert x (insert u (insert w B))) := by
    intro yes
    have ub := cap _ yes
    have wB : w ∉ B := fun h => wout (sub h)
    have uB : u ∉ insert w B :=
      fun h => uout (sub ((mem_insert.mp h).resolve_left uw))
    have xB : x ∉ insert u (insert w B) :=
      fun h => xout (sub ((mem_insert.mp ((mem_insert.mp h).resolve_left xu)).resolve_left xw))
    have bc : B.card = S.card - 1 - 1 := by
      unfold B
      rw [card_erase_of_mem (mem_erase.mpr ⟨st,hs⟩),card_erase_of_mem ts]
    rw [card_insert_of_notMem xB,card_insert_of_notMem uB,card_insert_of_notMem wB,bc] at ub
    omega
  unfold Free at no
  push Not at no
  obtain ⟨T,cl,inside⟩ := no
  have nx : x ∉ T := by
    intro hx
    have rem (b : Fin n) (bt : b ∈ T) (bx : b ≠ x) :
        b = w ∨ b ∈ B := by
      have h := (mem_insert.mp (inside bt)).resolve_left bx
      have bu : b ≠ u := fun e => miss (cl.1.1 hx (e ▸ bt) xu)
      exact mem_insert.mp ((mem_insert.mp h).resolve_left bu)
    rcases row with ⟨alone,A,small,star⟩ | ext
    · have info (b : Fin n) (bt : b ∈ T) (bx : b ≠ x) : b ∈ A ∧ Active G x b := by
        have xb := cl.1.1 hx bt bx.symm
        have h := (rem b bt bx).resolve_left
          (fun e => alone ⟨xt,w,e ▸ xb,wt.symm⟩)
        exact star b (sub h) (mem_erase.mp h).1 (mem_erase.mp (bs h)).1 xb
      obtain ⟨b,bt,bx⟩ := exists_mem_ne cl.2 x
      obtain ⟨ba,_,z,xz,bz⟩ := info b bt bx
      obtain ⟨d,dt,zd⟩ := misses cl z
      have dx : d ≠ x := fun e => zd (e.symm ▸ xz.symm)
      exact zd ((card_le_one.mp small d (info d dt dx).1 b ba).symm ▸ bz.symm)
    obtain ⟨b,bt,tb⟩ := misses cl t
    have bx : b ≠ x := fun e => tb (e.symm ▸ xt.symm)
    have h := (rem b bt bx).resolve_left (fun e => tb (e.symm ▸ wt.symm))
    exact tb (ext b (sub h) (mem_erase.mp h).1 (mem_erase.mp (bs h)).1
      (cl.1.1 hx bt bx.symm))
  have ut : u ∈ T := by
    by_contra absent
    apply rep T cl
    intro b bt
    have h := (mem_insert.mp (inside bt)).resolve_left (fun e => nx (e ▸ bt))
    have h' := (mem_insert.mp h).resolve_left (fun e => absent (e ▸ bt))
    exact (mem_insert.mp h').elim (fun e => mem_insert.mpr (.inl e))
      (fun hb => mem_insert_of_mem (bs hb))
  have within : T ⊆ insert u (insert w B) := fun b bt =>
    (mem_insert.mp (inside bt)).resolve_left (fun e => nx (e ▸ bt))
  have win : w ∈ T := by
    by_contra absent
    apply (mem_filter.mp um).2 T cl
    intro b bt
    rcases mem_insert.mp (within bt) with h|h
    · exact mem_insert.mpr (.inl h)
    obtain ⟨ne,bm⟩ := mem_erase.mp ((mem_insert.mp h).resolve_left (fun e => absent (e ▸ bt)))
    exact mem_insert_of_mem (mem_erase.mpr ⟨ne,mem_of_mem_erase bm⟩)
  exact ⟨cl.1.1 ut win uw,T,cl,ut,win,within⟩

end Weighted151.P65

/- A triangle of mates is incompatible with two maximal cliques at a light mate. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
  {s u t w r z : Fin n}

/-- If a third mate sees both endpoints of a forced edge, it must miss
a remaining neighbour of the first endpoint. -/
lemma trace62 {T : Finset (Fin n)} (cl : G.IsBigMaximalClique T)
    (ut : u ∈ T) (wt : w ∈ T) (sub : T ⊆ insert u (insert w ((S.erase t).erase s)))
    (uz : G.Adj u z) (wz : G.Adj w z) :
    ∃ b ∈ S.filter (G.Adj u), b ≠ s ∧ G.Adj w b ∧ ¬ G.Adj z b := by
  obtain ⟨b,bt,zb⟩ := misses cl z
  have bu : b ≠ u := fun e => zb (e.symm ▸ uz.symm)
  have bw : b ≠ w := fun e => zb (e.symm ▸ wz.symm)
  have rem := (mem_insert.mp ((mem_insert.mp (sub bt)).resolve_left bu)).resolve_left bw
  obtain ⟨bs,bm⟩ := mem_erase.mp rem
  exact ⟨b,mem_filter.mpr ⟨mem_of_mem_erase bm,cl.1.1 ut bt bu.symm⟩,
    bs,cl.1.1 wt bt bw.symm,zb⟩

/-- Two pure anchors with a common supported partner cannot themselves be
partners if the first mate is light. The second mate need not be light. -/
lemma exclude62_pair {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S : Finset (Fin n))
    (free : Free G S) (stable : Stable G S) (cap : ∀ T, Free G T → T.card ≤ S.card)
    (s u t w r z : Fin n) (hs : s ∈ S) (pure : Pure G s) (um : u ∈ Q G S s)
    (light : weight G S u ≤ 3) (ht : t ∈ S) (also : Pure G t) (wm : w ∈ Q G S t)
    (sr : Partner62 G v S s r) (tr : Partner62 G v S t r) (zm : z ∈ Q G S r) :
    ¬ Partner62 G v S s t := by
  intro st
  obtain ⟨uw,A,acl,ua,wa,asub⟩ := force62 G v S free stable cap s u t w hs pure um st wm
  obtain ⟨uz,B,bcl,ub,zb,bsub⟩ := force62 G v S free stable cap s u r z hs pure um sr zm
  have wz := (force62 G v S free stable cap t w r z ht also wm tr zm).1
  obtain ⟨a,ma,as',wa',_⟩ := trace62 acl ua wa asub uz wz
  obtain ⟨b,mb,bs,_,wb⟩ := trace62 bcl ub zb bsub uw wz.symm
  have ms := (old_block free stable hs um).1
  have lone : ¬ Active G u s := by
    rintro ⟨us,d,ud,sd⟩
    exact pure u ⟨us.symm,d,sd,ud⟩
  have bound := lone_lower ms lone
  have ab : a ≠ b := fun e => wb (e ▸ wa')
  have three := (triple ms ma mb as'.symm bs.symm ab).1
  omega

end Weighted151.P65

/- Charge omitted partner rows to the excess above weight four. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- At weight five a second pure contact would retain the row. Above
weight five, every pure contact costs two units of weight. -/
lemma skip_row62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S T : Finset (Fin n)) (sub : T ⊆ S) (pure : ∀ s ∈ T, Pure G s)
    (x : Fin n) :
    let k := (T.filter fun s => x ∈ skipped62 G v S s).card
    let w := weight G S x
    (T.card ≤ 2 → k ≤ w - 4) ∧
    2*k ≤ 3*(w - 4) ∧
    (w - 4 < k → w = 6 ∧ 3 ≤ (T.filter (G.Adj x)).card) := by
  let D := T.filter fun s => x ∈ skipped62 G v S s
  let B := T.filter (G.Adj x)
  let A := S.filter (Active G x)
  have lone (s : Fin n) (hs : s ∈ T) : ¬ Active G x s := by
    rintro ⟨xs,y,xy,sy⟩
    exact pure s hs x ⟨xs.symm,y,sy,xy⟩
  have sep : Disjoint B A := by
    refine disjoint_left.mpr ?_
    intro s sb sa
    exact lone s (mem_filter.mp sb).1 (mem_filter.mp sa).2
  have inc : B ∪ A ⊆ S.filter (G.Adj x) := by
    intro s h
    rcases mem_union.mp h with hb|ha
    · obtain ⟨st,xs⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨sub st,xs⟩
    obtain ⟨ss,active⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ss,active.1⟩
  have twice : 2 * B.card ≤ weight G S x := by
    have count := card_le_card inc
    rw [card_union_of_disjoint sep] at count
    change 2 * B.card ≤ 2 * (S.filter (G.Adj x)).card - A.card
    omega
  have seen : D ⊆ B := by
    intro s h
    obtain ⟨st,skipped⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨st,(mem_filter.mp skipped).2.1.symm⟩
  have high : 1 ≤ D.card → 5 ≤ weight G S x := by
    intro pos
    obtain ⟨s,h⟩ := card_pos.mp pos
    exact (mem_filter.mp (mem_filter.mp h).2).2.2.2.2.1
  have five : weight G S x = 5 → D.card ≤ 1 := by
    intro eq
    by_contra! many
    obtain ⟨s,hs,t,ht,st⟩ := one_lt_card.mp many
    obtain ⟨tt,xt⟩ := mem_filter.mp (seen ht)
    have no := (mem_filter.mp (mem_filter.mp hs).2).2.2.2.2.2
    exact no ⟨eq,t,sub tt,st.symm,xt,lone t tt⟩
  have := card_le_card seen
  have := card_le_card (show D ⊆ T from filter_subset _ _)
  change (T.card ≤ 2 → D.card ≤ weight G S x - 4) ∧
    2 * D.card ≤ 3 * (weight G S x - 4) ∧
    (weight G S x - 4 < D.card → weight G S x = 6 ∧ 3 ≤ B.card)
  omega

/-- The two-anchor bound, the general bound, and the only possible
exception to charging one unit of excess per omission. -/
lemma skip62 {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S T : Finset (Fin n)) (sub : T ⊆ S) (pure : ∀ s ∈ T, Pure G s) :
    let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
    let m := ∑ s ∈ T, (skipped62 G v S s).card
    (T.card ≤ 2 → m ≤ E) ∧
    2*m ≤ 3*E ∧
    (E < m → ∃ x ∈ Sᶜ.erase v, weight G S x = 6 ∧ 3 ≤ (T.filter (G.Adj x)).card) := by
  have incl (s) (_ : s ∈ T) : skipped62 G v S s ⊆ Sᶜ.erase v := by
    intro x hx
    obtain ⟨_,out,ne,_⟩ := (mem_filter.mp hx).2
    exact mem_erase.mpr ⟨ne,mem_compl.mpr out⟩
  dsimp only
  rw [← Block151.flip_mem (skipped62 G v S) incl]
  have row := skip_row62 G v S T sub pure
  refine ⟨fun two => sum_le_sum (fun x _ => (row x).1 two),?_,?_⟩
  · rw [mul_sum,mul_sum]
    exact sum_le_sum fun x _ => (row x).2.1
  intro more
  by_contra absent
  apply more.not_ge
  refine sum_le_sum ?_
  intro x hx
  by_contra! bad
  exact absent ⟨x,hx,(row x).2.2 bad⟩

end Weighted151.P65

/- Transpose the private charges and reserve the unused allowance at
each anchor. Centres blocking an anchor cannot be its partners. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

noncomputable def blocked62 (G : SimpleGraph (Fin n)) (v : Fin n) (P : Finset (Fin n))
    (s : Fin n) : Finset (Fin n) :=
  P.filter fun x => ¬ G.Adj x s ∧ ∀ b, G.Adj x b → G.Adj s b → b = v

end Weighted151.P65

/- Weighted pivot counting with unrestricted slack. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

/-- Simultaneous replacements for arbitrary slack.
A replacement with two distinct pivots uses an active edge at each. -/
lemma universal_slack {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : ℕ)
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S))
    (cap : ∀ T, Free G T → T.card ≤ S.card + h) :
    ∑ x ∈ Sᶜ, (4 - weight G S x) ≤ (2*(h+1)) * S.card +
      ∑ a ∈ S, ((univ.filter (Active G a)).card - 9) := by
  let cost := fun (x a : Fin n) =>
    if ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b then 4 - weight G S x else 2 * (4 - weight G S x)
  let f := fun (x a : Fin n) =>
    if Free G (insert x (S.erase a)) then cost x a else 0
  have row (x : Fin n) (hx : x ∈ Sᶜ) :
      2 * (4 - weight G S x) ≤ ∑ a ∈ S, f x a := by
    by_cases low : weight G S x < 4
    · obtain ⟨a,ha,rep⟩ := replace free (maxi x (mem_compl.mp hx)) low
      by_cases more : ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
      · obtain ⟨b,hb,ab,xb⟩ := more
        have pair : ({a,b} : Finset (Fin n)) ⊆ S :=
          insert_subset ha (singleton_subset_iff.mpr hb)
        apply le_trans _ (sum_le_sum_of_subset pair (f := f x))
        rw [sum_pair ab]
        have lo (u : Fin n) : 4 - weight G S x ≤ cost x u := by
          unfold cost
          split <;> omega
        simp only [f, if_pos rep, if_pos (mem_filter.mp xb).2]
        rw [two_mul]
        exact Nat.add_le_add (lo a) (lo b)
      · have le := single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) ha
        simpa only [f, if_pos rep, cost, if_neg more] using le
    · rw [Nat.sub_eq_zero_of_le (le_of_not_gt low),mul_zero]
      exact Nat.zero_le _

  have col (a : Fin n) (ha : a ∈ S) : (∑ x ∈ Q G S a, cost x a) ≤
      4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := by
    let both := fun x => weight G S x = 3 ∧ ∃ b ∈ S, a ≠ b ∧ x ∈ Q G S b
    let C := (Q G S a).filter fun x => weight G S x ≤ 3 ∧ ¬ both x
    let W := (Q G S a).filter both
    obtain ⟨T,good,pos,two,three,four⟩ := Block151.small (together G S a) W
    have usable (x : Fin n) (hx : x ∈ C ∪ T) : x ∈ Q G S a ∧ weight G S x ≤ 3 := by
      rcases mem_union.mp hx with h | h
      · obtain ⟨hq,lo,_⟩ := mem_filter.mp h
        exact ⟨hq,lo⟩
      obtain ⟨hq,eq,_⟩ := mem_filter.mp (good.1 h)
      exact ⟨hq,eq.le⟩
    have no (x : Fin n) (hx : x ∈ C) (y : Fin n) (hy : y ∈ C ∪ T) :
        ¬ (together G S a).Adj x y := by
      obtain ⟨hq,lo,none⟩ := mem_filter.mp hx
      exact fun adj => none (second_pivot free maxi ha hq lo (usable y hy).1 adj)
    have useR (x : Fin n) (hx : x ∈ C ∪ T) :
        x ∈ Q G S a ∧ weight G S x ≤ 3 ∧ (3 ≤ weight G S x → x ∈ C ∪ T) :=
      ⟨(usable x hx).1,(usable x hx).2,fun _ => hx⟩
    have sep : Disjoint (S.erase a) (C ∪ T) := by
      refine disjoint_left.mpr ?_
      intro x xs hx
      exact mem_compl.mp (mem_filter.mp (usable x hx).1).1 (mem_of_mem_erase xs)
    have apart : Disjoint C T := by
      refine disjoint_left.mpr ?_
      intro x xc xt
      exact (mem_filter.mp xc).2.2 (mem_filter.mp (good.1 xt)).2
    have size := cap _ (combine free maxi ha (add_isolated good no) useR)
    rw [card_union_of_disjoint sep,card_union_of_disjoint apart,card_erase_of_mem ha] at size
    have bound : W.card ≤ (univ.filter (Active G a)).card := by
      apply card_le_card
      intro x hx
      obtain ⟨hq,_,b,_,ab,xb⟩ := mem_filter.mp hx
      have xa := (mem_filter.mp (old_block_add free maxi ha hq).1).2
      exact mem_filter.mpr ⟨mem_univ _, internal_active G _ (mem_filter.mp xb).2
        (mem_insert_of_mem (mem_erase.mpr ⟨ab,ha⟩)) (mem_insert_self _ _) xa.symm⟩
    have enough : C.card * 4 + W.card ≤
      4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := by omega
    calc
      (∑ x ∈ Q G S a, cost x a) ≤ ∑ x ∈ Q G S a,
          ((if weight G S x ≤ 3 ∧ ¬ both x then 4 else 0) +
            if both x then 1 else 0) := by
        apply sum_le_sum
        intro x hx
        have lower := two_weight_add free maxi ha hx
        by_cases m : both x
        · have e := m.1
          simp only [cost,if_pos m.2,if_pos m]
          omega
        by_cases light : weight G S x ≤ 3
        · rw [if_pos (And.intro light m)]
          unfold cost
          split <;> omega
        · have e : 4 - weight G S x = 0 := by omega
          simp [cost,e]
      _ = C.card * 4 + W.card := by
        rw [sum_add_distrib,← sum_filter,← sum_filter]
        simp only [sum_const,smul_eq_mul,mul_one,C,W]
      _ ≤ 4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9) := enough
  have total : 2 * (∑ x ∈ Sᶜ, (4 - weight G S x)) ≤
      2 * ((2*(h+1)) * S.card + ∑ a ∈ S, ((univ.filter (Active G a)).card - 9)) := by
    calc
      _ ≤ ∑ x ∈ Sᶜ, ∑ a ∈ S, f x a := by rw [mul_sum]; exact sum_le_sum row
      _ = ∑ a ∈ S, ∑ x ∈ Sᶜ, f x a := sum_comm
      _ ≤ ∑ a ∈ S, (4 * (h+1) + 2 * ((univ.filter (Active G a)).card - 9)) := by
        apply sum_le_sum
        intro a ha
        simpa only [Q, sum_filter, f] using col a ha
      _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]; ring
  omega

end Weighted151.P65

/- Private mates and the bound on the number of centres per mate for an arbitrary free-set cap. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

/-- A unique active contact with a neighbourhood implies room for another vertex. -/
lemma private_deficit_general {n b : ℕ} (G : SimpleGraph (Fin n))
    (cap : ∀ T, Free G T → T.card ≤ b)
    (v a y : Fin n) (vy : ¬ G.Adj v y)
    (act : Active G v a)
    (one : ∀ b, G.Adj v b → G.Adj y b → b = a) :
    (univ.filter (G.Adj y)).card < b := by
  let N := univ.filter (G.Adj y)
  have nv : v ∉ N := fun h => vy (mem_filter.mp h).2.symm
  have fr : Free G (insert v N) := by
    intro t ht sub
    have vt : v ∈ t := by
      by_contra h
      exact starCap65 G y t ht fun x hx => (mem_insert.mp (sub hx)).resolve_left
        (fun e => h (e ▸ hx))
    have incl : ∀ x ∈ t, x = v ∨ x = a := by
      intro x hx
      rcases mem_insert.mp (sub hx) with e|h
      · exact .inl e
      refine .inr (one x (ht.1.1 vt hx ?_) (mem_filter.mp h).2)
      exact fun e => nv (e.symm ▸ h)
    obtain ⟨_,z,vz,az⟩ := act
    have cl : G.IsClique (↑(insert z t) : Set (Fin n)) := by
      rw [coe_insert]
      refine ht.1.1.insert fun x hx _ => ?_
      rcases incl x hx with e|e
      · exact e.symm ▸ vz.symm
      · exact e.symm ▸ az.symm
    have zt : z ∈ t := ht.1.2 cl (subset_insert z t) (mem_insert_self z t)
    exact (incl z zt).elim vz.ne.symm az.ne.symm
  have ub := cap _ fr
  rw [card_insert_of_notMem nv] at ub
  exact ub

/-- All centres using the same mate at one anchor can replace that anchor
simultaneously in the neighbourhood of the mate. -/
lemma same_centres_general {n b : ℕ} {G : SimpleGraph (Fin n)}
    (cap : ∀ T, Free G T → T.card ≤ b)
    {v y : Fin n} (yv : G.Adj y v) (C : Finset (Fin n))
    (centres : ∀ x ∈ C, Active G x v ∧ ¬ G.Adj x y ∧
      ∀ b, G.Adj x b → G.Adj y b → b = v) :
    C.card ≤ 2 * (b - (univ.filter (G.Adj y)).card) := by
  by_cases empty : C = ∅
  · simp [empty]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨act,miss,only⟩ := centres x hx
  have low := private_deficit_general G cap x v y miss act only
  let N := univ.filter (G.Adj y)
  have vin : v ∈ N := mem_filter.mpr ⟨mem_univ _,yv⟩
  have apart (u : Fin n) (hu : u ∈ C) : u ∉ N :=
    fun h => (centres u hu).2.1 (mem_filter.mp h).2.symm
  have sep : Disjoint C (N.erase v) :=
    disjoint_left.mpr (fun u hu h => apart u hu (mem_of_mem_erase h))
  have free : Free G (C ∪ N.erase v) := by
    intro t ht incl
    by_cases inside : t ⊆ N
    · exact starCap65 G y t ht inside
    obtain ⟨u,ut,un⟩ := not_subset.mp inside
    have uc := (mem_union.mp (incl ut)).resolve_right (fun h => un (mem_of_mem_erase h))
    apply starCap65 G v t ht
    intro b hb
    rcases mem_union.mp (incl hb) with h|h
    · exact mem_filter.mpr ⟨mem_univ _,(centres b h).1.1.symm⟩
    obtain ⟨bv,bn⟩ := mem_erase.mp h
    have ub : u ≠ b := fun e => un (e.symm ▸ bn)
    exact (bv ((centres u uc).2.2 b (ht.1.1 ut hb ub) (mem_filter.mp bn).2)).elim
  have size := cap _ free
  rw [card_union_of_disjoint sep,card_erase_of_mem vin] at size
  change N.card < b at low
  change C.card ≤ 2 * (b - N.card)
  omega

/-- Transpose the charge count at an anchor from its centres to its mates. -/
lemma traffic_general {n b : ℕ} (G J : SimpleGraph (Fin n)) (sub : J ≤ G)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (act : ∀ x y, J.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) (v : Fin n) :
    (∑ x ∈ univ.filter (J.Adj v), charge G (univ.filter (G.Adj x)) v) ≤
      2 * ∑ y ∈ (univ.filter (G.Adj v)) \ (univ.filter (J.Adj v)),
        (b - (univ.filter (G.Adj y)).card) := by
  let P := univ.filter (J.Adj v)
  let E := univ.filter (G.Adj v) \ P
  let R := fun x y => y ∉ univ.filter (G.Adj x) ∧
    ∀ b ∈ univ.filter (G.Adj x), G.Adj y b → b = v
  calc
    (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v)
        ≤ ∑ x ∈ P, (E.filter (R x)).card := by
      apply sum_le_sum
      intro x _
      unfold charge
      split
      · rename_i has
        obtain ⟨y,out,yv,lone,only⟩ := has
        have no : y ∉ P := by
          intro h
          exact lone ⟨yv,act y v (mem_filter.mp h).2.symm⟩
        have ye : y ∈ E := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,yv.symm⟩,no⟩
        exact card_pos.mpr ⟨y,mem_filter.mpr ⟨ye,out,only⟩⟩
      exact Nat.zero_le _
    _ = ∑ y ∈ E, (P.filter fun x => R x y).card := (Block151.flip_count E P R).symm
    _ ≤ 2 * ∑ y ∈ E, (b - (univ.filter (G.Adj y)).card) := by
      rw [mul_sum]
      apply sum_le_sum
      intro y hy
      have yv := (mem_filter.mp (mem_sdiff.mp hy).1).2.symm
      apply same_centres_general cap yv
      intro x hx
      obtain ⟨xp,out,only⟩ := mem_filter.mp hx
      have xv := (mem_filter.mp xp).2.symm
      exact ⟨⟨sub xv,act x v xv⟩,fun h => out (mem_filter.mpr ⟨mem_univ _,h⟩),
        fun b h => only b (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end Weighted151.P65

/- Use the averaged obstruction with just its support and score bounds. -/
open Finset SimpleGraph
open scoped Classical

theorem focus_obstruction_high : ∀ {n : ℕ} (G : SimpleGraph (Fin n)),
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
        let R := ∑ x ∈ P, min 9 (univ.filter (Weighted151.Active G x)).card
        let L := 3*q + 2*D + q*min 9 (univ.filter (Weighted151.Active G v)).card
        let U := M + 2*q*(univ.filter (G.Adj v)).card + R
        let t := ∑ x ∈ P, Weighted151.P65.charge G (univ.filter (G.Adj v)) x
        let r := ∑ x ∈ P, Weighted151.P65.charge G (univ.filter (G.Adj x)) v
        P.Nonempty ∧ L + t ≤ U + r := by
  intro n G nh
  obtain ⟨J,sub,_,active,many,v,ne,score⟩ := focus_obstruction61 G nh
  exact ⟨J,sub,active,many,v,ne,score⟩

/- Arithmetic of the high-threshold bound and its near-equality case. -/
namespace Weighted151.P65

lemma high_arith {n b k h q d a : ℕ}
    (kh : k + h = b) (dk : d ≤ k) (qa : q ≤ a) (qh : 8 ≤ q)
    (ineq : 4*n + 2*q + q*min 9 a + 2*d + 2*b*q + (if d=b then q else 0) ≤
      2*(h+1)*k + 4*k + 2*b*k + 4 + 2*q*d) :
    4*n + 84 ≤ 2*b*b + 4*b ∧ (2*b*b + 4*b < 4*n + 90 → d=b ∧ q=8 ∧ a=8) := by
  have rhs : 2*(h+1)*k + 4*k + 2*b*k + (2*h*h + 6*h) = 2*b*b + 6*b := by
    rw [← kh]
    ring
  obtain ⟨δ,hd⟩ := Nat.exists_eq_add_of_le (show d ≤ b by omega)
  have penalty : 2*b + 2*q*d + 14*δ ≤ 2*d + 2*b*q := by
    rw [hd]
    nlinarith only [Nat.mul_le_mul_left δ qh]
  have base := Nat.mul_le_mul_left q (show 8 ≤ min 9 a by omega)
  by_cases full : d = b
  · rw [if_pos full] at ineq
    refine ⟨by omega,?_⟩
    intro close
    have small : a ≤ 8 := by
      by_contra! large
      rw [min_eq_left large] at ineq
      omega
    exact ⟨full,by omega,by omega⟩
  rw [if_neg full] at ineq
  omega

end Weighted151.P65

/- A variable bound for a charged obstruction, without a limit on the order or degrees. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

/-- The centre is either an exterior surplus row or contributes its full
degree to the internal sum. -/
lemma centre_allowance {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S : Finset (Fin n)) (free : Free G S) (incl : univ.filter (G.Adj v) ⊆ S) :
    let N := univ.filter (G.Adj v)
    let A := univ.filter (Active G v)
    2*N.card ≤ 4 + A.card + (∑ y ∈ Sᶜ, (weight G S y - 4)) +
      ∑ x ∈ S \ N, (S.filter (G.Adj x)).card := by
  intro N A
  have aa : A ⊆ N := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have one : S.filter (G.Adj v) = N := by
    ext x
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
      fun h => mem_filter.mpr ⟨incl h,(mem_filter.mp h).2⟩⟩
  by_cases inside : v ∈ S
  · have sub : N ⊆ A := fun x hx =>
      mem_filter.mpr ⟨mem_univ _,internal_active G S free inside (incl hx) (mem_filter.mp hx).2⟩
    have h := card_le_card sub
    have vn : v ∉ N := fun hv => G.irrefl (mem_filter.mp hv).2
    have add := single_le_sum (s := S \ N) (f := fun x => (S.filter (G.Adj x)).card)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨inside,vn⟩)
    rw [one] at add
    omega
  · have two : S.filter (Active G v) = A := by
      ext x
      exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨incl (aa h),(mem_filter.mp h).2⟩⟩
    have cost := single_le_sum (s := Sᶜ) (f := fun y => weight G S y - 4)
      (fun _ _ => Nat.zero_le _) (mem_compl.mpr inside)
    have wv : weight G S v = 2*N.card - A.card := by unfold weight; rw [one,two]
    omega

lemma cap_allowance {n b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (P : Finset (Fin n)) (pn : P ⊆ univ.filter (G.Adj v))
    (S : Finset (Fin n)) (incl : univ.filter (G.Adj v) ⊆ S)
    (free : Free G S) (maxi : ∀ x ∉ S, ¬ Free G (insert x S)) :
    let h := b - S.card
    let t := ∑ a ∈ P, charge G (univ.filter (G.Adj v)) a
    let bonus := if (univ.filter (G.Adj v)).card = b then P.card else 0
    (∑ x ∈ Sᶜ, (4 - weight G S x)) + bonus ≤
      2*(h+1)*S.card + (∑ a ∈ S, ((univ.filter (Active G a)).card - 9)) + t := by
  intro h t bonus
  have hi := cap _ free
  have lo := card_le_card incl
  dsimp only [bonus]
  split
  · rename_i eq
    have full : S.card = b := by omega
    have same := eq_of_subset_of_card_le incl (by omega)
    have savep := save G S P free (stableCap65 cap full) (pn.trans incl)
    have hc : h = 0 := by unfold h; omega
    have tc : t = ∑ a ∈ P, charge G S a := by unfold t; rw [same]
    rw [hc,tc]
    omega
  · have d := universal_slack G S h free maxi (fun T f => by
      have := cap T f
      unfold h
      omega)
    omega


end Weighted151.P65

/- Charging the capped active degree to a maximal free extension. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 1400000 in
lemma boundHigh {n b : ℕ} (G J : SimpleGraph (Fin n))
    (sub : J ≤ G) (cap : ∀ T, Free G T → T.card ≤ b)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (active : ∀ x y, J.Adj x y → ∃ z, J.Adj x z ∧ J.Adj y z)
    (v : Fin n) (P : Finset (Fin n)) (hp : P = univ.filter (J.Adj v))
    (hq : 8 ≤ P.card)
    (score :
      let q := P.card
      let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
      let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
      let R := ∑ x ∈ P, min 9 (univ.filter (Active G x)).card
      let L := 3*q + 2*D + q*min 9 (univ.filter (Active G v)).card
      let U := M + 2*q*(univ.filter (G.Adj v)).card + R
      let t := ∑ x ∈ P, charge G (univ.filter (G.Adj v)) x
      let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
      L + t ≤ U + r) :
    4*n+84 ≤ 2*b*b+4*b ∧ (2*b*b+4*b < 4*n+90 →
      (univ.filter (G.Adj v)).card = b ∧ P.card=8 ∧ P = univ.filter (Active G v)) := by
  let N := univ.filter (G.Adj v)
  let A := univ.filter (Active G v)
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let g := fun x => min 9 (p x)
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let R := ∑ x ∈ P, g x
  let D := ∑ x ∈ P, d x
  let t := ∑ x ∈ P, charge G N x
  let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
  have act (x y : Fin n) (xy : J.Adj x y) : ∃ z, G.Adj x z ∧ G.Adj y z := by
    obtain ⟨z,xz,yz⟩ := active x y xy
    exact ⟨z,sub xz,sub yz⟩
  have hv (x) (hx : x ∈ P) : J.Adj v x := (mem_filter.mp (hp ▸ hx : x ∈ univ.filter (J.Adj v))).2
  have PA : P ⊆ A := by
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,sub (hv x hx),act _ _ (hv x hx)⟩
  have ofA : A ⊆ N := fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have PN := PA.trans ofA
  have freeN : Free G N := starCap65 G v
  let pool := univ.filter (fun T : Finset (Fin n) => N ⊆ T ∧ Free G T)
  have init : N ∈ pool := mem_filter.mpr ⟨mem_univ _,Subset.refl _,freeN⟩
  obtain ⟨S,hS,big⟩ := exists_max_image pool Finset.card ⟨N,init⟩
  obtain ⟨NS,fr⟩ := (mem_filter.mp hS).2
  have maximal : ∀ x ∉ S, ¬ Free G (insert x S) := by
    intro x hx f
    have inpool : insert x S ∈ pool :=
      mem_filter.mpr ⟨mem_univ _,NS.trans (subset_insert x S),f⟩
    have bound := big _ inpool
    rw [card_insert_of_notMem hx] at bound
    omega
  let i := fun x => (S.filter (G.Adj x)).card
  have PS := PN.trans NS
  have Rbound : R + A.card ≤ (∑ x ∈ S, g x) + P.card := by
    have core : R ≤ ∑ x ∈ P, g x := sum_le_sum fun _ _ => le_rfl
    have extra : (A \ P).card ≤ ∑ x ∈ S \ P, g x := by
      calc
        (A \ P).card = ∑ _x ∈ A \ P, 1 := by simp
        _ ≤ ∑ x ∈ A \ P, g x := by
          apply sum_le_sum
          intro x hx
          obtain ⟨vx,z,vz,xz⟩ := (mem_filter.mp (mem_sdiff.mp hx).1).2
          exact le_min (by decide) (card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,vx.symm,z,xz,vz⟩⟩)
        _ ≤ _ := sum_le_sum_of_subset (sdiff_subset_sdiff (ofA.trans NS) (Subset.refl _))
    have split : (∑ x ∈ S \ P, g x) + (∑ x ∈ P, g x) = ∑ x ∈ S, g x := sum_sdiff PS
    have card := card_sdiff_add_card_eq_card PA
    omega
  have paid : r ≤ 2 * ∑ y ∈ N \ P, (b - d y) := by
    have bound := traffic_general G J sub cap act v
    rw [← hp] at bound
    exact bound
  have Dbound : 2*(∑ x ∈ S, d x) + 2*b*P.card + r ≤ 2*D + 2*b*S.card := by
    have paidS : r ≤ 2 * ∑ y ∈ S \ P, (b - d y) :=
      paid.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset
        (sdiff_subset_sdiff NS (Subset.refl P))))
    have extra : (∑ x ∈ S \ P, d x) + (∑ x ∈ S \ P, (b - d x)) = (S \ P).card * b := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ S \ P, b :=
          sum_congr rfl (fun x _ => Nat.add_sub_of_le (deg x))
        _ = _ := by rw [sum_const,smul_eq_mul]
    have split : (∑ x ∈ S \ P, d x) + D = ∑ x ∈ S, d x := sum_sdiff PS
    have card := congrArg (fun z => z*b) (card_sdiff_add_card_eq_card PS)
    rw [add_mul] at card
    linarith only [extra,split,card,paidS]
  have Mbound : M ≤ ∑ x ∈ N, i x := by
    calc
      _ ≤ ∑ x ∈ P, i x := by
        refine sum_le_sum fun x _ => card_le_card ?_
        intro y hy
        exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1, sub (mem_filter.mp hy).2⟩
      _ ≤ _ := sum_le_sum_of_subset PN
  let h := b - S.card
  have total : S.card + h = b := Nat.add_sub_of_le (cap _ fr)
  have cost := cap_allowance G v cap P PN S NS fr maximal
  have surplus := centre_allowance G v S fr NS
  have si : (∑ x ∈ S \ N, i x) + (∑ x ∈ N, i x) = ∑ x ∈ S, i x := sum_sdiff NS
  have sg : (∑ x ∈ S, (p x - 9)) + (∑ x ∈ S, g x) = ∑ x ∈ S, p x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by unfold g; omega
  have w := weighted_exact65 G S fr
  change 4*n + (∑ x ∈ S, p x) + (∑ x ∈ S, i x) +
    (∑ y ∈ Sᶜ, (weight G S y - 4)) = (∑ y ∈ Sᶜ, (4 - weight G S y)) +
    4*S.card + 2*(∑ x ∈ S, d x) at w
  change 3*P.card + 2*D + P.card*min 9 A.card + t ≤
    M + 2*P.card*N.card + R + r at score
  change 2*N.card ≤ 4 + A.card + (∑ y ∈ Sᶜ, (weight G S y - 4)) +
      ∑ x ∈ S \ N, i x at surplus
  change (∑ x ∈ Sᶜ, (4 - weight G S x)) + (if N.card=b then P.card else 0) ≤
    2*(h+1)*S.card + (∑ a ∈ S, (p a - 9)) + t at cost
  obtain ⟨small,more⟩ := high_arith (n:=n) total (card_le_card NS) (card_le_card PA) hq
    (by omega)
  refine ⟨small,fun near => ?_⟩
  obtain ⟨size,q,pa⟩ := more near
  exact ⟨size,q,eq_of_subset_of_card_le PA (pa.trans q.symm).le⟩

end Weighted151.P65

/- The payment and exclusion inequalities for any free-set cap. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ}

noncomputable def feeHigh (b : ℕ) (G : SimpleGraph (Fin n)) (v : Fin n) (P : Finset (Fin n))
    (s : Fin n) : ℕ :=
  2 * (b - (univ.filter (G.Adj s)).card) - (blocked62 G v P s).card

lemma blocked_boundHigh {b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (cap : ∀ T, Free G T → T.card ≤ b) (s : Fin n) (hs : s ∈ S \ P) :
    (blocked62 G v P s).card ≤ 2 * (b - (univ.filter (G.Adj s)).card) ∧
    (blocked62 G v P s).card ≤ 1 + (b - (univ.filter (G.Adj s)).card) ∧
    Disjoint (blocked62 G v P s) (partners62 G v S s) := by
  let C := blocked62 G v P s
  let N := univ.filter (G.Adj s)
  have sv : G.Adj s v := (mem_filter.mp (show s ∈ univ.filter (G.Adj v)
    from star ▸ (mem_sdiff.mp hs).1)).2.symm
  have centres (x) (hx : x ∈ C) : Active G x v ∧ ¬ G.Adj x s ∧
      ∀ b, G.Adj x b → G.Adj s b → b = v := by
    obtain ⟨xp,rest⟩ := mem_filter.mp hx
    rw [hp] at xp
    obtain ⟨vx,z,vz,xz⟩ := (mem_filter.mp xp).2
    exact ⟨⟨vx.symm,z,xz,vz⟩,rest⟩
  have apart : Disjoint C (partners62 G v S s) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    obtain ⟨_,_,y,yv,_,_,ys,yx,_⟩ := (mem_filter.mp h).2
    exact yv ((centres x hx).2.2 y yx.symm ys.symm)
  refine ⟨same_centres_general cap sv C centres,?_,apart⟩
  have vin : v ∈ N := mem_filter.mpr ⟨mem_univ _,sv⟩
  have sep : Disjoint C (N.erase v) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    exact (centres x hx).2.1 (mem_filter.mp (mem_of_mem_erase h)).2.symm
  have free : Free G (C ∪ N.erase v) := by
    intro t ht incl
    by_cases inside : t ⊆ N
    · exact starCap65 G s t ht inside
    obtain ⟨u,ut,un⟩ := not_subset.mp inside
    have uc := (mem_union.mp (incl ut)).resolve_right (fun h => un (mem_of_mem_erase h))
    apply starCap65 G v t ht
    intro b hb
    rcases mem_union.mp (incl hb) with h|h
    · exact mem_filter.mpr ⟨mem_univ _,(centres b h).1.1.symm⟩
    obtain ⟨bv,bn⟩ := mem_erase.mp h
    have ub : u ≠ b := fun e => un (e.symm ▸ bn)
    exact (bv ((centres u uc).2.2 b (ht.1.1 ut hb ub) (mem_filter.mp bn).2)).elim
  have size := cap _ free
  rw [card_union_of_disjoint sep,card_erase_of_mem vin] at size
  change C.card ≤ 1 + (b - N.card)
  omega

lemma paymentHigh {b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (cap : ∀ T, Free G T → T.card ≤ b) :
    (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + (∑ s ∈ S \ P, feeHigh b G v P s) ≤
      2 * ∑ s ∈ S \ P, (b - (univ.filter (G.Adj s)).card) := by
  let R := fun x s => ¬ G.Adj x s ∧ ∀ b, G.Adj x b → G.Adj s b → b = v
  have transpose : (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) ≤
      ∑ s ∈ S \ P, (blocked62 G v P s).card := by
    calc
      _ ≤ ∑ x ∈ P, ((S \ P).filter (R x)).card := by
        apply sum_le_sum
        intro x _
        unfold charge
        split
        · rename_i has
          obtain ⟨s,out,sv,lone,only⟩ := has
          have h : s ∈ S := by
            rw [star]
            exact mem_filter.mpr ⟨mem_univ _,sv.symm⟩
          have no : s ∉ P := by
            rw [hp]
            intro m
            obtain ⟨_,z,vz,sz⟩ := (mem_filter.mp m).2
            exact lone ⟨sv,z,sz,vz⟩
          have rel : R x s :=
            ⟨fun xs => out (mem_filter.mpr ⟨mem_univ _,xs⟩),
              fun b xb => only b (mem_filter.mpr ⟨mem_univ _,xb⟩)⟩
          exact card_pos.mpr ⟨s,mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,no⟩,rel⟩⟩
        exact Nat.zero_le _
      _ = _ := (Block151.flip_count (S \ P) P R).symm
  refine (Nat.add_le_add_right transpose _).trans ?_
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun s hs =>
    (Nat.add_sub_of_le (blocked_boundHigh G v S P star hp cap s hs).1).le

end Weighted151.P65

/- Good pure anchors have a common partner with a mate. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

/-- The partner lists of two good anchors overlap in more entries than
the number of unsupported anchors. Thus the two anchors cannot themselves
be partners. -/
lemma commonHigh {n b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S P T : Finset (Fin n)) (hb : 13 ≤ b) (size : S.card = b) (sub : P ⊆ S) (q : P.card = 8)
    (free : Free G S) (stable : Stable G S) (cap : ∀ U, Free G U → U.card ≤ b)
    (eq : T = (S \ P).filter (Good G S)) (pure : ∀ s ∈ S \ P, Pure G s)
    (f : Fin n → ℕ)
    (budget :
      let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
      let K := (P.filter fun a => Q G S a = ∅).card
      2*(b - 8 - T.card) + K + E + (∑ s ∈ S \ P, f s) ≤ 4)
    (count : ∀ s ∈ T, b - 3 ≤ (partners62 G v S s).card + f s + (skipped62 G v S s).card) :
    (∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty) ∧
    (∀ s ∈ T, Disjoint (partners62 G v S s) T) := by
  let L := S \ P
  let K := P.filter fun a => Q G S a = ∅
  let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
  have ls : L.card = b - 8 := by
    unfold L
    rw [card_sdiff_of_subset sub,size,q]
  have tl : T ⊆ L := by rw [eq]; exact filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  have good (s) (st : s ∈ T) : Good G S s :=
    (mem_filter.mp (show s ∈ (S \ P).filter (Good G S) by rw [← eq]; exact st)).2
  have ps (s) : partners62 G v S s ⊆ S := filter_subset _ _
  have common (s) (st : s ∈ T) (t) (tt : t ∈ T) (ne : s ≠ t) :
      ∃ r, Partner62 G v S s r ∧ Partner62 G v S t r ∧ (Q G S r).Nonempty := by
    have pair : ({s,t} : Finset (Fin n)) ⊆ L :=
      insert_subset (tl st) (singleton_subset_iff.mpr (tl tt))
    have fees := sum_le_sum_of_subset pair (f := f)
    rw [sum_pair ne] at fees
    have omitBound : (skipped62 G v S s).card + (skipped62 G v S t).card ≤ E := by
      have inc : ({s,t} : Finset (Fin n)) ⊆ S := pair.trans sdiff_subset
      have h := (skip62 G v S {s,t} inc (fun a ha => pure a (pair ha))).1 (card_pair ne).le
      rw [sum_pair ne] at h
      exact h
    by_contra none
    have inc : partners62 G v S s ∩ partners62 G v S t ⊆ K ∪ (L \ T) := by
      intro a ha
      obtain ⟨sa,ta⟩ := mem_inter.mp ha
      have empty : Q G S a = ∅ := by
        apply not_nonempty_iff_eq_empty.mp
        exact fun has => none ⟨a,(mem_filter.mp sa).2,(mem_filter.mp ta).2,has⟩
      by_cases ap : a ∈ P
      · exact mem_union_left _ (mem_filter.mpr ⟨ap,empty⟩)
      refine mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ps s sa,ap⟩,?_⟩)
      intro at'
      obtain ⟨x,xa,_⟩ := good a at'
      exact not_nonempty_iff_eq_empty.mpr empty ⟨x,xa⟩
    have both := (card_le_card inc).trans (card_union_le _ _)
    rw [card_sdiff_of_subset tl] at both
    have either := card_le_card (union_subset (ps s) (ps t))
    have total := card_union_add_card_inter (partners62 G v S s) (partners62 G v S t)
    have left := count s st
    have right := count t tt
    change 2*(b - 8 - T.card) + K.card + E + (∑ a ∈ L, f a) ≤ 4 at budget
    have := card_le_card tl
    omega
  refine ⟨common,?_⟩
  intro s st
  refine disjoint_left.mpr ?_
  intro t tp tt
  have part := (mem_filter.mp tp).2
  obtain ⟨r,sr,tr,z,zm⟩ := common s st t tt part.2.1
  obtain ⟨u,um,light⟩ := good s st
  obtain ⟨w,wm,_⟩ := good t tt
  exact exclude62_pair G v S free stable (fun U h => (cap U h).trans_eq size.symm) s u t w r z
    (ts st) (pure s (tl st)) um light (ts tt) (pure t (tl tt)) wm sr tr zm part

end Weighted151.P65

/- Good anchors have many partners. Disjointness from the good set
improves the bound by retaining the blocked centres, at any cap. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

variable {n b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) (S P T : Finset (Fin n))
    (size : S.card = b) (star : S = univ.filter (G.Adj v))
    (hp : P = univ.filter (Active G v))
    (cap : ∀ U, Free G U → U.card ≤ b)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (good : T = (S \ P).filter (Good G S))
    (pure : ∀ s ∈ S \ P, Pure G s)

include size star hp cap deg good pure

/-- Retaining the degree deficit on the left lets us recover full
degree when the allowance for this anchor is exhausted. -/
private lemma spanHigh (s : Fin n) (st : s ∈ T) :
    (b - 3 ≤ (partners62 G v S s).card + feeHigh b G v P s + (skipped62 G v S s).card) ∧
    ((univ.filter (G.Adj s)).card ≤
      (partners62 G v S s).card + (skipped62 G v S s).card + 2) ∧
    (Disjoint (partners62 G v S s) T →
      T.card + (b - (univ.filter (G.Adj s)).card) ≤
        2 + feeHigh b G v P s + (skipped62 G v S s).card) := by
  have tl : T ⊆ S \ P := by rw [good]; exact filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  obtain ⟨u,mate,_⟩ : Good G S s := (mem_filter.mp (good ▸ st)).2
  have free : Free G S := by rw [star]; exact starCap65 G v
  have row := partner_count62 G v S star free (stableCap65 cap size)
    (fun U h => (cap U h).trans_eq size.symm) s u (ts st) (pure s (tl st)) mate
  obtain ⟨doubled,plus,sep⟩ := blocked_boundHigh G v S P star hp cap s (tl st)
  have ds := deg s
  unfold feeHigh
  refine ⟨by omega,row,?_⟩
  intro apart
  have inc : blocked62 G v P s ∪ partners62 G v S s ⊆ S \ T := by
    intro x hx
    rcases mem_union.mp hx with b|p
    · have xp := (mem_filter.mp b).1
      have xs : x ∈ S := by
        rw [star]
        rw [hp] at xp
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp xp).2.1⟩
      exact mem_sdiff.mpr ⟨xs,fun xt => (mem_sdiff.mp (tl xt)).2 xp⟩
    exact mem_sdiff.mpr ⟨(mem_filter.mp p).1,Finset.disjoint_left.mp apart p⟩
  have bound := card_le_card inc
  rw [card_union_of_disjoint sep,card_sdiff_of_subset ts] at bound
  have := card_le_card ts
  omega

lemma countHigh :
    ∀ s ∈ T, b - 3 ≤ (partners62 G v S s).card + feeHigh b G v P s + (skipped62 G v S s).card :=
  fun s st => (spanHigh G v S P T size star hp cap deg good pure s st).1

lemma limitHigh (apart : ∀ s ∈ T, Disjoint (partners62 G v S s) T) :
    ∀ s ∈ T, T.card ≤ 2 + feeHigh b G v P s + (skipped62 G v S s).card := by
  intro s st
  have := (spanHigh G v S P T size star hp cap deg good pure s st).2.2 (apart s st)
  omega

end Weighted151.P65

/- At cap thirteen and above the partner bound contradicts the four-unit budget. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

lemma totalsHigh {n b : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (S P T : Finset (Fin n)) (hb : 13 ≤ b)
    (good : T = (S \ P).filter (Good G S))
    (pure : ∀ s ∈ S \ P, Pure G s) (f : Fin n → ℕ)
    (budget :
      let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
      let K := (P.filter fun a => Q G S a = ∅).card
      2*(b - 8 - T.card) + K + E + (∑ s ∈ S \ P, f s) ≤ 4)
    (lower : ∀ s ∈ T, T.card ≤ 2 + f s + (skipped62 G v S s).card) : False := by
  let L := S \ P
  let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
  let K := (P.filter fun a => Q G S a = ∅).card
  change 2*(b - 8 - T.card) + K + E + (∑ s ∈ L, f s) ≤ 4 at budget
  have tl : T ⊆ L := by rw [good]; exact filter_subset _ _
  have ts : T ⊆ S := tl.trans sdiff_subset
  have total := sum_le_sum lower
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at total
  have spent := sum_le_sum_of_subset tl (f := f)
  have skip := (skip62 G v S T ts (fun s hs => pure s (tl hs))).2.1
  let m := ∑ s ∈ T, (skipped62 G v S s).card
  change 2*m ≤ 3*E at skip
  change T.card * T.card ≤ T.card * 2 + (∑ s ∈ T, f s) + m at total
  by_cases three : T.card = 3
  · rw [three] at total
    omega
  have four : 4 ≤ T.card := by omega
  have sq := Nat.mul_le_mul_left T.card four
  omega

end Weighted151.P65

/- Retaining the centre's excess at a full star of active degree eight. -/
namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

lemma tightHigh {n b : ℕ} (G J : SimpleGraph (Fin n)) (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (size : S.card = b)
    (hp : P = univ.filter (Active G v)) (q : P.card = 8)
    (pj : P = univ.filter (J.Adj v)) (sub : J ≤ G) (free : Free G S)
    (deg : ∀ x, (univ.filter (G.Adj x)).card ≤ b)
    (near : 2*b*b + 4*b < 4*n + 90)
    (score :
        let q := P.card
        let D := ∑ x ∈ P, (univ.filter (G.Adj x)).card
        let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
        let R := ∑ x ∈ P, min 9 (univ.filter (Active G x)).card
        let L := 3*q + 2*D + q*min 9 (univ.filter (Active G v)).card
        let U := M + 2*q*(univ.filter (G.Adj v)).card + R
        let t := ∑ x ∈ P, charge G (univ.filter (G.Adj v)) x
        let r := ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v
        L + t ≤ U + r) :
      2*b + (∑ x ∈ P, charge G S x) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) +
        2*(∑ x ∈ S \ P, (b - (univ.filter (G.Adj x)).card)) ≤
        12 + (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + ∑ y ∈ Sᶜ, (4 - weight G S y) := by
  let d := fun x => (univ.filter (G.Adj x)).card
  let p := fun x => (univ.filter (Active G x)).card
  let M := ∑ x ∈ P, (P.filter (J.Adj x)).card
  let D := ∑ x ∈ P, d x
  let R := ∑ x ∈ P, min 9 (p x)
  have PS : P ⊆ S := by
    rw [pj,star]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have core : R ≤ ∑ x ∈ P, p x := sum_le_sum fun _ _ => min_le_right _ _
  have psplit : (∑ x ∈ S \ P, p x) + (∑ x ∈ P, p x) = ∑ x ∈ S, p x := sum_sdiff PS
  let loss := ∑ y ∈ S \ P, (b - d y)
  have Dbound : (∑ x ∈ S, d x) + 8 * b + loss = D + b*b := by
    have others : (∑ x ∈ S \ P, d x) + loss = (S \ P).card * b := by
      unfold loss
      rw [← sum_add_distrib]
      calc
        _ = ∑ _x ∈ S \ P, b := sum_congr rfl fun x _ => Nat.add_sub_of_le (deg x)
        _ = _ := by simp
    have split : (∑ x ∈ S \ P, d x) + D = ∑ x ∈ S, d x := sum_sdiff PS
    have cards := card_sdiff_add_card_eq_card PS
    rw [size,q] at cards
    have scaled := congrArg (fun m => m * b) cards
    change ((S \ P).card + 8) * b = b*b at scaled
    rw [Nat.add_mul] at scaled
    omega
  have Mbound : M ≤ ∑ x ∈ S, (S.filter (G.Adj x)).card := by
    calc
      _ ≤ ∑ x ∈ P, (S.filter (G.Adj x)).card := by
        refine sum_le_sum fun x _ => card_le_card ?_
        intro y hy
        exact mem_filter.mpr ⟨PS (mem_filter.mp hy).1, sub (mem_filter.mp hy).2⟩
      _ ≤ _ := sum_le_sum_of_subset PS
  have out : v ∈ Sᶜ := by
    rw [star]
    exact mem_compl.mpr (fun h => G.irrefl (mem_filter.mp h).2)
  have wv : weight G S v = 2*b - 8 := by
    unfold weight
    have one : S.filter (G.Adj v) = S := by
      rw [star]
      exact filter_true_of_mem fun _ h => (mem_filter.mp h).2
    have two : S.filter (Active G v) = P := by
      ext y
      refine ⟨fun h => ?_,fun h => mem_filter.mpr ⟨PS h,?_⟩⟩
      · rw [hp]
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
      rw [hp] at h
      exact (mem_filter.mp h).2
    rw [one,two,size,q]
  have weighted := weighted_exact65 G S free
  rw [← sum_erase_add _ _ out,wv,size] at weighted
  change 3*P.card + 2*D + P.card*min 9 (univ.filter (Active G v)).card +
      (∑ x ∈ P, charge G (univ.filter (G.Adj v)) x) ≤
    M + 2*P.card*(univ.filter (G.Adj v)).card + R +
      ∑ x ∈ P, charge G (univ.filter (G.Adj x)) v at score
  rw [← hp,← star,q,size,show min 9 (8 : ℕ) = 8 from rfl] at score
  rw [Nat.mul_assoc] at near
  unfold p at psplit core
  unfold loss d at Dbound
  omega

end Weighted151.P65

/- The four units remaining after charging the active anchors and their private mates. -/

namespace Weighted151.P65
open Finset SimpleGraph
open scoped Classical

lemma budgetHigh {n b : ℕ} (G : SimpleGraph (Fin n)) (hb : 13 ≤ b)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (pos : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (v : Fin n) (S P : Finset (Fin n))
    (star : S = univ.filter (G.Adj v)) (hp : P = univ.filter (Active G v))
    (size : S.card = b) (q : P.card = 8)
    (money :
      2*b + (∑ x ∈ P, charge G S x) + (∑ y ∈ Sᶜ.erase v, (weight G S y - 4)) +
        (∑ x ∈ S \ P, (univ.filter (Active G x)).card) +
        2*(∑ x ∈ S \ P, (b - (univ.filter (G.Adj x)).card)) ≤
        12 + (∑ x ∈ P, charge G (univ.filter (G.Adj x)) v) + ∑ y ∈ Sᶜ, (4 - weight G S y)) :
    let L := S \ P
    let T := L.filter (Good G S)
    let E := ∑ x ∈ Sᶜ.erase v, (weight G S x - 4)
    let B := (L.filter fun a => Good G S a ∧ ¬ ∃ u, Private G S a u).card +
      (P.filter fun a => Q G S a = ∅).card
    (∀ s ∈ L, Pure G s) ∧
    2*(b - 8 - T.card) + B + E + (∑ s ∈ L, feeHigh b G v P s) ≤ 4 := by
  intro L T E B
  have sub : P ⊆ S := by
    rw [hp,star]
    exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have free : Free G S := by rw [star]; exact starCap65 G v
  obtain ⟨saved,_⟩ := save62 G S P free (stableCap65 cap size) sub
  have paid := paymentHigh G v S P star hp cap
  have cards : L.card + P.card = S.card := card_sdiff_add_card_eq_card sub
  have split : T.card + (L.filter fun a => ¬ Good G S a).card = L.card :=
    card_filter_add_card_filter_not (s := L) (Good G S)
  rw [show S \ P = L from rfl] at paid money saved
  have bound : 2*(b - 8 - T.card) + B + E + (∑ s ∈ L, feeHigh b G v P s) +
      (∑ s ∈ L, (univ.filter (Active G s)).card) ≤ 4 := by
    unfold B E
    have gap : 8 ≤ b := Nat.le_trans (by decide : 8 ≤ 13) hb
    rw [← Nat.sub_add_cancel gap] at size
    omega
  refine ⟨?_,by omega⟩
  · intro s sl b sb
    have enough := single_le_sum (s := L) (f := fun a => (univ.filter (Active G a)).card)
      (fun _ _ => Nat.zero_le _) sl
    have high : 0 < (univ.filter (Active G s)).card :=
      card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,sb⟩⟩
    have := pos s
    omega

end Weighted151.P65

/- Excluding the last six units at every higher threshold. -/
namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical

theorem higher {n b : ℕ} (G : SimpleGraph (Fin n)) (hb : 13 ≤ b)
    (cap : ∀ T, Free G T → T.card ≤ b)
    (pos : ∀ v, (univ.filter (Active G v)).card = 0 ∨ 5 ≤ (univ.filter (Active G v)).card)
    (nh : ¬ ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) :
    4*n + 90 ≤ 2*b*b + 4*b := by
  by_contra! near
  have deg (x) := cap _ (starCap65 G x)
  obtain ⟨J,sub,active,many,v,ne,score⟩ := focus_obstruction_high G nh
  let S := univ.filter (G.Adj v)
  let P := univ.filter (J.Adj v)
  let T := (S \ P).filter (Good G S)
  obtain ⟨u,hu⟩ := ne
  have qh := many v u (mem_filter.mp hu).2
  obtain ⟨size,q,hp⟩ := (boundHigh G J sub cap deg active v P rfl qh score).2 near
  have ps : P ⊆ S := fun _ h => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp h).2⟩
  have free := starCap65 G v
  have stable := stableCap65 cap size
  have money := tightHigh G J v S P rfl size hp q rfl sub free deg near score
  obtain ⟨pure,budget⟩ := budgetHigh G hb cap pos v S P rfl hp size q money
  let f := feeHigh b G v P
  have bound : 2*(b-8-T.card) + (P.filter fun a => Q G S a = ∅).card +
      (∑ x ∈ Sᶜ.erase v, (weight G S x-4)) + (∑ s ∈ S \ P, f s) ≤ 4 := by
    dsimp only [T,f]
    omega
  have count := countHigh G v S P T size rfl hp cap deg rfl pure
  have apart := (commonHigh G v S P T hb size ps q free stable cap rfl pure f bound count).2
  have lower := limitHigh G v S P T size rfl hp cap deg rfl pure apart
  exact totalsHigh G v S P T hb rfl pure f bound lower

end Weighted151.P65

/- A link on at most four nonisolated vertices has an independent set
meeting every maximal clique. The proof uses no enumeration. -/

namespace Weighted151.P65
open SimpleGraph Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {a b : Fin n}

private lemma link_pair (ab : ¬ G.Adj a b) :
    G.IsIndepSet (({a,b} : Finset (Fin n)) : Set (Fin n)) := by
  intro x hx y hy _ xy
  simp only [mem_coe,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact G.irrefl xy | exact ab xy | exact ab xy.symm

/-- In a nonempty link with no isolated vertices, either a vertex sees
everything else, or the link can be split into two independent sets. -/
private lemma link_four (few : A.card ≤ 4)
    (active : ∀ x ∈ A, ∃ y ∈ A, G.Adj x y) :
    ∃ B ⊆ A, G.IsIndepSet (B : Set (Fin n)) ∧
      (G.IsIndepSet ((A \ B : Finset (Fin n)) : Set (Fin n)) ∨
       ∃ z ∈ B, ∀ y ∈ A \ B, G.Adj z y) := by
  by_cases universal : ∃ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y
  · obtain ⟨x,hx,all⟩ := universal
    refine ⟨{x},singleton_subset_iff.mpr hx,?_,Or.inr ⟨x,mem_singleton_self _,?_⟩⟩
    · intro y hy z hz yz
      exact (yz ((mem_singleton.mp hy).trans (mem_singleton.mp hz).symm)).elim
    · intro y hy
      obtain ⟨m,h⟩ := mem_sdiff.mp hy
      exact all y m fun e => h (mem_singleton.mpr e.symm)
  obtain empty | ⟨a,ha⟩ := A.eq_empty_or_nonempty
  · subst A
    exact ⟨∅,Subset.refl _,by simp,Or.inl (by simp)⟩
  obtain ⟨b,hb,ab,miss⟩ : ∃ b ∈ A, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra! none
    exact universal ⟨a,ha,none⟩
  let R := A \ {a,b}
  have pair : ({a,b} : Finset (Fin n)) ⊆ A :=
    insert_subset ha (singleton_subset_iff.mpr hb)
  have short : R.card ≤ 2 := by
    unfold R
    rw [card_sdiff_of_subset pair, card_pair ab]
    omega
  by_cases edge : ∃ e ∈ R, ∃ f ∈ R, G.Adj e f
  swap
  · refine ⟨{a,b},pair,link_pair miss,Or.inl ?_⟩
    exact fun {e} he {f} hf _ ef => edge ⟨e,he,f,hf,ef⟩
  obtain ⟨e,he,f,hf,ef⟩ := edge
  have two {x y : Fin n} (hx : x ∈ R) (hy : y ∈ R) (xy : G.Adj x y) :
      R = {x,y} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    rwa [card_pair xy.ne]
  obtain ⟨c,hc,ac⟩ := active a ha
  have cr : c ∈ R := mem_sdiff.mpr ⟨hc,by
    rw [mem_insert,mem_singleton]
    exact fun h => h.elim ac.ne.symm (fun h => miss (h ▸ ac))⟩
  obtain ⟨d,dr,cd⟩ : ∃ d ∈ R, G.Adj c d := by
    have cc := cr
    rw [two he hf ef,mem_insert,mem_singleton] at cc
    rcases cc with h | h
    · exact ⟨f,hf,h.symm ▸ ef⟩
    · exact ⟨e,he,h.symm ▸ ef.symm⟩
  have hd := (mem_sdiff.mp dr).1
  have all (z : Fin n) (hz : z ∈ A) : z = a ∨ z = b ∨ z = c ∨ z = d := by
    by_cases h : z ∈ ({a,b} : Finset (Fin n))
    · rcases mem_insert.mp h with h | h
      · exact .inl h
      · exact .inr (.inl (mem_singleton.mp h))
    have zr : z ∈ R := mem_sdiff.mpr ⟨hz,h⟩
    rw [two cr dr cd,mem_insert,mem_singleton] at zr
    exact .inr (.inr zr)
  have bc : ¬ G.Adj b c := by
    intro bc
    apply universal
    refine ⟨c,hc,?_⟩
    intro z hz cz
    rcases all z hz with rfl | rfl | rfl | rfl
    · exact ac.symm
    · exact bc.symm
    · exact (cz rfl).elim
    · exact cd
  have bd : G.Adj b d := by
    obtain ⟨z,hz,bz⟩ := active b hb
    rcases all z hz with rfl | rfl | rfl | rfl
    · exact (miss bz.symm).elim
    · exact (G.irrefl bz).elim
    · exact (bc bz).elim
    · exact bz
  have ad : ¬ G.Adj a d := by
    intro ad
    apply universal
    refine ⟨d,hd,?_⟩
    intro z hz dz
    rcases all z hz with rfl | rfl | rfl | rfl
    · exact ad.symm
    · exact bd.symm
    · exact cd.symm
    · exact (dz rfl).elim
  refine ⟨{a,d},insert_subset ha (singleton_subset_iff.mpr hd),link_pair ad,Or.inl ?_⟩
  have rest : A \ {a,d} ⊆ ({b,c} : Finset (Fin n)) := by
    intro z hz
    obtain ⟨m,h⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton] at h ⊢
    rcases all z m with h' | h' | h' | h'
    · exact (h (.inl h')).elim
    · exact .inl h'
    · exact .inr h'
    · exact (h (.inr h')).elim
  exact fun {_} hx {_} hy h => link_pair bc (rest hx) (rest hy) h

/-- At most four active neighbours suffice for a local independent transversal.
Include all lone neighbours together with the side selected in the active link. -/
lemma small_active (G : SimpleGraph (Fin n)) (v : Fin n)
    (few : (univ.filter (Active G v)).card ≤ 4) :
    ∃ I : Finset (Fin n), I ⊆ univ.filter (G.Adj v) ∧
      G.IsIndepSet (I : Set (Fin n)) ∧
      ∀ t, G.IsBigMaximalClique t → v ∈ t → (t ∩ I).Nonempty := by
  let A := univ.filter (Active G v)
  have active (x : Fin n) (hx : x ∈ A) : ∃ y ∈ A, G.Adj x y := by
    obtain ⟨vx,y,vy,xy⟩ := (mem_filter.mp hx).2
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,vy,x,vx,xy.symm⟩,xy⟩
  obtain ⟨B,sub,ind,split⟩ := link_four few active
  let I := (univ.filter (G.Adj v)) \ (A \ B)
  have both {x y : Fin n} (hx : x ∈ I) (hy : y ∈ I) (xy : G.Adj x y) : x ∈ B := by
    obtain ⟨mx,nx⟩ := mem_sdiff.mp hx
    have vx := (mem_filter.mp mx).2
    have vy := (mem_filter.mp (mem_sdiff.mp hy).1).2
    by_contra out
    exact nx (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vx,y,vy,xy⟩,out⟩)
  refine ⟨I,sdiff_subset,?_,?_⟩
  · intro x hx y hy ne xy
    exact ind (both hx hy xy) (both hy hx xy.symm) ne xy
  intro t ht vt
  by_contra miss
  have rest {z : Fin n} (hz : z ∈ t) (zv : z ≠ v) : z ∈ A \ B := by
    by_contra no
    have vz := ht.1.1 vt hz zv.symm
    exact miss ⟨z,mem_inter.mpr ⟨hz,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,vz⟩,no⟩⟩⟩
  rcases split with other | ⟨z,hz,all⟩
  · obtain ⟨x,hx,xv⟩ := exists_mem_ne (show 1 < t.card from ht.2) v
    have xr := rest hx xv
    obtain ⟨_,z,vz,xz⟩ := (mem_filter.mp (mem_sdiff.mp xr).1).2
    obtain ⟨y,hy,zy⟩ := OMA.R_Erdos151_erdos_151_R3.escapes_neighbor G z t ht
    have yv : y ≠ v := fun e => zy (e.symm ▸ vz.symm)
    have xy : x ≠ y := fun e => zy (e ▸ xz.symm)
    exact other xr (rest hy yv) xy (ht.1.1 hx hy xy)
  · have vz := (mem_filter.mp (sub hz)).2.1
    obtain ⟨y,hy,zy⟩ := OMA.R_Erdos151_erdos_151_R3.escapes_neighbor G z t ht
    have yv : y ≠ v := fun e => zy (e.symm ▸ vz.symm)
    exact zy (all y (rest hy yv))

end Weighted151.P65

/- A singleton exchange rules out an independent transversal at a triangle vertex. -/
namespace Guard151
open Finset SimpleGraph
open scoped Classical

lemma noGuard {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 2 ≤ n)
    (exchange : ∀ C : Finset (Fin n), 2 * C.card ≤ n →
      (∃ v ∈ C, ∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
      let out := fun S : Finset (Fin n) => S ⊆ Cᶜ ∧
        ∀ t ⊆ S, G.IsClique (t : Set (Fin n)) → 2 ≤ t.card →
          ∃ z ∉ C, ∀ x ∈ t, G.Adj z x
      ∀ R : SimpleGraph (Fin n), R.CliqueFree 3 →
        (∀ v ∈ C, ∀ x ∉ C, ∀ y ∉ C, R.Adj v x → R.Adj v y → ¬ G.Adj x y) →
        ∃ S A : Finset (Fin n), out S ∧
          A ⊆ C ∧ A.Nonempty ∧ R.IsIndepSet (A : Set (Fin n)) ∧
          (∀ v ∈ A, ∀ x ∈ S, ¬ R.Adj v x) ∧
          n < S.card + A.card + G.cliqueTransversalNumber) :
    ∀ v, (∃ x y, G.Adj v x ∧ G.Adj v y ∧ G.Adj x y) →
      ¬ ∃ I : Finset (Fin n), I ⊆ univ.filter (G.Adj v) ∧
        G.IsIndepSet (I : Set (Fin n)) ∧
        ∀ t, G.IsBigMaximalClique t → v ∈ t → (t ∩ I).Nonempty := by
  rintro v triangle ⟨I,sub,ind,hit⟩
  have vi : v ∉ I := fun h => G.irrefl (mem_filter.mp (sub h)).2
  let R : SimpleGraph (Fin n) := {
    Adj := fun x y => (x = v ∧ y ∈ I) ∨ (y = v ∧ x ∈ I)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨by
      rintro x (⟨rfl,h⟩ | ⟨rfl,h⟩) <;> exact vi h⟩
  }
  have leaf {y} (e : R.Adj v y) : y ∈ I :=
    (e.resolve_right fun h => vi h.2).2
  have no {x y} (vx : R.Adj v x) (vy : R.Adj v y) (xy : R.Adj x y) : False :=
    xy.elim (fun h => vx.ne.symm h.1) (fun h => vy.ne.symm h.1)
  have tf : R.CliqueFree 3 := by
    intro t ht
    obtain ⟨x,y,z,xy,xz,yz,_⟩ := is3Clique_iff.mp ht
    rcases xy with ⟨hx,yi⟩ | ⟨hy,xi⟩
    · subst x
      exact no (x := y) (Or.inl ⟨rfl,yi⟩) xz yz
    · subst y
      exact no (x := x) (Or.inl ⟨rfl,xi⟩) yz xz
  have good : ∀ w ∈ ({v} : Finset (Fin n)), ∀ x ∉ ({v} : Finset (Fin n)),
      ∀ y ∉ ({v} : Finset (Fin n)), R.Adj w x → R.Adj w y → ¬ G.Adj x y := by
    intro w hw x _ y _ wx wy xy
    obtain rfl := mem_singleton.mp hw
    exact ind (leaf wx) (leaf wy) xy.ne xy
  obtain ⟨S,A,out,asub,ane,_,sep,large⟩ := exchange {v} (by simpa using hn)
    ⟨v,mem_singleton_self _,triangle⟩ R tf good
  have eq : A = {v} := eq_of_subset_of_card_le asub (by
    rw [card_singleton]
    exact card_pos.mpr ane)
  subst A
  have vo : v ∉ S := fun h => mem_compl.mp (out.1 h) (mem_singleton_self _)
  have cover : G.IsCliqueTransversal (insert v S)ᶜ := by
    intro t ht
    by_contra! miss
    have inside (x : Fin n) (hx : x ∈ t) : x ∈ insert v S :=
      not_not.mp (fun h => miss x hx (mem_compl.mpr h))
    by_cases vt : v ∈ t
    · obtain ⟨x,hx⟩ := hit t ht vt
      obtain ⟨xt,xi⟩ := mem_inter.mp hx
      have xs := (mem_insert.mp (inside x xt)).resolve_left (fun e => vi (e ▸ xi))
      exact sep v (mem_singleton_self _) x xs (Or.inl ⟨rfl,xi⟩)
    have ts : t ⊆ S := fun x hx =>
      (mem_insert.mp (inside x hx)).resolve_left (fun e => vt (e ▸ hx))
    obtain ⟨z,_,all⟩ := out.2 t ts ht.1.1 ht.2
    have bigger : G.IsClique (↑(insert z t) : Set (Fin n)) := by
      rw [coe_insert]
      exact ht.1.1.insert fun y hy _ => all y hy
    exact G.irrefl (all z (ht.1.2 bigger (subset_insert _ _) (mem_insert_self _ _)))
  have bound : G.cliqueTransversalNumber ≤ ((insert v S)ᶜ : Finset (Fin n)).card :=
    csInf_le' ⟨_,cover,rfl⟩
  have small := card_le_univ (insert v S)
  rw [card_compl,Fintype.card_fin,card_insert_of_notMem vo] at bound
  rw [Fintype.card_fin,card_insert_of_notMem vo] at small
  rw [card_singleton] at large
  omega

end Guard151


open scoped Classical
open Finset SimpleGraph Weighted151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H3_R1.H2 := by
  intro n b G hb hn cap ex nh
  have ng := Guard151.noGuard G hn ex
  apply Weighted151.P65.higher G hb cap _ nh
  intro v
  by_cases h : (univ.filter (Active G v)).card = 0
  · exact .inl h
  right
  by_contra! few
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨vx,y,vy,xy⟩ := (mem_filter.mp hx).2
  exact ng v ⟨x,y,vx,vy,xy⟩ (Weighted151.P65.small_active G v (by omega))
