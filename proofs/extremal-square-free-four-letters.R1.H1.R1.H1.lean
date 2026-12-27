import OMAReductions.R_extremal_square_free_four_letters_R1_H1_R1
import Mathlib

/-!
# The 46-letter prefix test for four-letter square-free words

Credit: @mjkang-estrella

The original problem of Grytczuk, Kordulewski and Niewiadomski is at
https://arxiv.org/abs/1910.06226 . The four-letter statement and first
reduction are by @nlhoahiep. The long-square counting method is due to
Hong and Zhang, https://arxiv.org/abs/2107.13123 , and to Hng and Rathke for five letters and
above, https://arxiv.org/abs/2608.10591 . The present test, its constants,
and the argument using it are by @qtyan0721 in
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/extremal-square-free-four-letters.R1.H1.R1.lean .
We establish this test alone.

Row i of the finite search uses bit i in each column. Two columns of bits
encode a letter. After appending all three letters different from the last,
we reject squares ending at the new position. To check possible insertions
we separately align the inserted letter in the two halves of a square.
The alignment fixes the letter to ban, and all remaining comparisons are
runs of equal letters to its left and right. Even an unfinished run is
counted as a match if there is no visible mismatch yet. We count the safe
letters with binary counters that saturate at 16.

The kernel checks every pruning operation. The schedule chooses which of
five sufficient tests to try at each length. An omitted test can only
leave more rows to check. At each stage the surviving rows are packed
by a sequence of shifts. The shift masks use the parallel suffix method
for compressing bits (Henry S. Warren, Jr., Hacker's Delight).
Each shift is separately checked for truncation and overlap. A few prefix
classes are checked separately to bound peak memory. The proof that every
prefix class is covered is at the end of the file.
-/

noncomputable section
namespace PrefixBatch
abbrev Col := ℕ × ℕ
abbrev Rows := List Col

def full (w : ℕ) := ((1:ℕ) <<< w) - 1

def bound : ℕ → ℕ → ℕ
  | 0, z => if z = 0 then 0 else 1
  | h+1, z =>
    let s := (1:ℕ) <<< h
    let y := z >>> s
    if y = 0 then bound h z else s + bound h y

def dup3 (w z : ℕ) := z ||| (z <<< w) ||| (z <<< (w+w))

def expand (w m : ℕ) (xs : Rows) : Rows :=
  let a := xs.getLast?.getD (0,0)
  let l := (m ||| (m <<< (w+w)))
  let r := ((m <<< w) ||| (m <<< (w+w)))
  xs.map (fun z => (dup3 w (m &&& z.1), dup3 w (m &&& z.2))) ++
    [(dup3 w (m &&& a.1) ^^^ l, dup3 w (m &&& a.2) ^^^ r)]

def scan (all : ℕ) : ℕ → ℕ → ℕ
  | 0, v => v
  | k+1, v =>
    let y := scan all k v
    y ^^^ ((y <<< ((1:ℕ) <<< k)) &&& all)

def step (s stay move z : ℕ) :=
  (stay &&& z) ||| ((move &&& z) >>> s)

def moveAll (s stay move : ℕ) (xs : Rows) : Rows :=
  xs.map fun z => (step s stay move z.1, step s stay move z.2)

def gather (bits all : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Rows → Option (ℕ × Rows)
  | 0, _, _, m, xs => some (m, xs)
  | k+1, s, a, m, xs =>
    if a = 0 then some (m,xs) else
    let p := scan all bits a
    let mv := m &&& p
    let stay := m ^^^ mv
    let t := mv >>> s
    if (t <<< s) = mv ∧ t &&& stay = 0 then
      gather bits all k (2*s) (a ^^^ (a &&& p)) (t ||| stay) (moveAll s stay mv xs)
    else none

def compact (w m : ℕ) (xs : Rows) :=
  let bits := bound 6 w
  let all := full w
  gather bits all bits 1 (((all ^^^ m) <<< 1) &&& all) m xs

def seed (t : ℕ) : ℕ → Rows
  | 0 => []
  | k+1 => seed t k ++ [((t >>> (2*k)) &&& 1, (t >>> (2*k+1)) &&& 1)]

def col (xs : Rows) (i : ℕ) : Col := (xs[i]?).getD (0,0)

def eqRaw (m : ℕ) (xs : Rows) (i j : ℕ) : ℕ :=
  let a := col xs i
  let b := col xs j
  m ^^^ (m &&& ((a.1 ^^^ b.1) ||| (a.2 ^^^ b.2)))


def force (i : ℕ) (f : ℕ → ℕ) := match i with
  | 0 => f 0
  | k+1 => f (k+1)

def eqv (m : ℕ) (xs : Rows) (i j : ℕ) :=
  force i (fun a => force j (fun b => eqRaw m xs a b))

def lastSq (m : ℕ) (xs : Rows) (n l : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (m) (fun k prevR =>
    eqv m xs (n-1-k) (n-1-k-l) &&& prevR)


def banned (m : ℕ) (xs : Rows) (n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (0) (fun l prevR =>
    lastSq m xs n (l+1) (l+1) ||| prevR)


abbrev Four := ℕ × ℕ × ℕ × ℕ
def absent : Four := (0,0,0,0)

def add (z : Four) (m : ℕ) (a : Col) : Four :=
  if m = 0 then z else
  let b := m &&& a.1
  let c := m ^^^ b
  let e := c &&& a.2
  let f := b &&& a.2
  (z.1 ||| (c ^^^ e), z.2.1 ||| (b ^^^ f), z.2.2.1 ||| e, z.2.2.2 ||| f)

/-- Match one of the positions on either side of the inserted letter. -/
def side (m : ℕ) (xs : Rows) (n p d : ℕ) :=
  if p+d < n then eqv m xs p (p+d) else m

/-- A square through the inserted letter matches some letters on its
left and the rest on its right. A missing comparison on the right is
conservatively treated as a match. -/
def ranges (m : ℕ) (xs : Rows) (n i j d e L : ℕ) : ℕ → ℕ × ℕ := Nat.rec (motive := fun _ => ℕ × ℕ) ((m,m)) (fun k prevR =>
    let z := prevR
    if z.2 = 0 then (0,0) else
    let a := z.1 &&& side m xs n (j+k) e
    let b := z.2 &&& (if L-k ≤ i then eqv m xs (i-(L-k)) (i-(L-k)+d) else 0)
    (a,a ||| b))


/-- Mask each letter by every possible square period up to h. -/
def restrictions (m : ℕ) (xs : Rows) (n p : ℕ) : ℕ → Four := Nat.rec (motive := fun _ => Four) (absent) (fun l prevR =>
    let prev := prevR
    let f := add prev (ranges m xs n p p l (l+1) l l).2 (col xs (p+l))
    if l < p then
      add f (ranges m xs n (p-(l+1)) (p-l) (l+1) l l l).2 (col xs (p-(l+1)))
    else f)


abbrev Cnt := ℕ × ℕ × ℕ × ℕ × ℕ

def inc (z : Cnt) (a : ℕ) : Cnt :=
  let v := z.1 &&& a
  let w := z.2.1 &&& v
  let x := z.2.2.1 &&& w
  let y := z.2.2.2.1 &&& x
  (z.1 ^^^ a, z.2.1 ^^^ v, z.2.2.1 ^^^ w, z.2.2.2.1 ^^^ x, z.2.2.2.2 ||| y)

def counts (m : ℕ) (xs : Rows) (n h : ℕ) : ℕ → Cnt := Nat.rec (motive := fun _ => Cnt) ((0,0,0,0,0)) (fun p prevR =>
    let z := restrictions m xs n p h
    inc (inc (inc (inc (prevR) (m ^^^ z.1)) (m ^^^ z.2.1))
      (m ^^^ z.2.2.1)) (m ^^^ z.2.2.2))


def enough (z : Cnt) (k : ℕ) : ℕ :=
  let a := z.1
  let b := z.2.1
  let c := z.2.2.1
  let d := z.2.2.2.1
  let e := z.2.2.2.2
  e ||| (d &&&
    (if k = 13 then c &&& (b ||| a) else if k = 12 then c else
     if k = 11 then c ||| (b &&& a) else if k = 10 then c ||| b else if k = 9 then c ||| b ||| a else 0))

def pass (m : ℕ) (xs : Rows) (n b q k : ℕ) :=
  if b ≤ 22 ∧ 1 ≤ q ∧ 2*b+q ≤ n+1 ∧ b+q ≤ 47 ∧ 9 ≤ k ∧ k ≤ 13 ∧ 7994 ≤ 2^k * q + 2*b then
    enough (counts m xs n (b+q-1) (b+1)) k
  else 0

def filterMask (schedule : ℕ) (m : ℕ) (xs : Rows) (n : ℕ) :=
  let v := m ^^^ banned m xs n (n/2)
  if n < 12 then v else
  let h := (n+1)/2
  let f := if schedule.testBit (5*n+0) then pass m xs n (n/2) 1 13 else 0
  let g := if schedule.testBit (5*n+1) then pass m xs n (h-1) 2 12 else 0
  let a := if schedule.testBit (5*n+2) then pass m xs n (h-2) 4 11 else 0
  let b := if schedule.testBit (5*n+3) then pass m xs n (h-4) 8 10 else 0
  let c := if schedule.testBit (5*n+4) then pass m xs n (h-8) 16 9 else 0
  v ^^^ (v &&& (f ||| g ||| a ||| b ||| c))

lemma ranges_succ (m : ℕ) (xs : Rows) (n i j d e L : ℕ) (k : ℕ) : ranges m xs n i j d e L (k+1) =
    (let z := ranges m xs n i j d e L k
    if z.2 = 0 then (0,0) else
    let a := z.1 &&& side m xs n (j+k) e
    let b := z.2 &&& (if L-k ≤ i then eqv m xs (i-(L-k)) (i-(L-k)+d) else 0)
    (a,a ||| b)) := by rfl

lemma restrictions_succ (m : ℕ) (xs : Rows) (n p : ℕ) (l : ℕ) : restrictions m xs n p (l+1) =
    (let prev := restrictions m xs n p l
    let f := add prev (ranges m xs n p p l (l+1) l l).2 (col xs (p+l))
    if l < p then
      add f (ranges m xs n (p-(l+1)) (p-l) (l+1) l l l).2 (col xs (p-(l+1)))
    else f) := by rfl

lemma counts_succ (m : ℕ) (xs : Rows) (n h : ℕ) (p : ℕ) : counts m xs n h (p+1) =
    (let z := restrictions m xs n p h
    inc (inc (inc (inc (counts m xs n h p) (m ^^^ z.1)) (m ^^^ z.2.1))
      (m ^^^ z.2.2.1)) (m ^^^ z.2.2.2)) := by rfl

lemma banned_succ (m : ℕ) (xs : Rows) (n : ℕ) (l : ℕ) : banned m xs n (l+1) =
    (lastSq m xs n (l+1) (l+1) ||| banned m xs n l) := by rfl

lemma lastSq_succ (m : ℕ) (xs : Rows) (n l : ℕ) (k : ℕ) : lastSq m xs n l (k+1) =
    (eqv m xs (n-1-k) (n-1-k-l) &&& lastSq m xs n l k) := by rfl

def sym (a b : Bool) : Fin 4 :=
  match a,b with
  | false,false => 0
  | true,false => 1
  | false,true => 2
  | true,true => 3

def get (i : ℕ) (z : Col) : Fin 4 := sym (z.1.testBit i) (z.2.testBit i)

def Stores (x : ℕ → Fin 4) (n i : ℕ) (xs : Rows) : Prop :=
  xs.length = n ∧ ∀ j < n, get i (col xs j) = x j

variable {x : ℕ → Fin 4} {xs ys : Rows} {n i j k s z m q a w : ℕ}

lemma col_map (f : Col → Col) (h : j < xs.length) :
    col (xs.map f) j = f (col xs j) := by
  simp [col, List.getElem?_eq_getElem h, List.getElem?_map]

lemma at_zero (h : z = 0) : z.testBit i = false := by simp [h]

lemma move_row {stay mv : ℕ}
    (hk : (mv >>> s) <<< s = mv)
    (hd : (mv >>> s) &&& stay = 0)
    (hm : m.testBit i = true) (he : stay = m ^^^ mv)
    (hs : Stores x n i xs) :
    ∃ j, ((mv >>> s) ||| stay).testBit j = true ∧
      Stores x n j (moveAll s stay mv xs) := by
  obtain ⟨hn, hc⟩ := hs
  cases hi : mv.testBit i with
  | false =>
    have ht : stay.testBit i = true := by rw [he, Nat.testBit_xor, hm, hi]; rfl
    have hv := at_zero (i := i) hd
    simp [Nat.testBit_and, ht] at hv
    refine ⟨i, by simp [ht], by simp [moveAll, hn], ?_⟩
    intro b hb
    rw [moveAll, col_map _ (by omega), ← hc b hb]
    simp [get, step, Nat.testBit_and, Nat.testBit_shiftRight,
      ht, hv]
  | true =>
    have hsi : s ≤ i := by
      have hh := congrArg (fun t : ℕ => t.testBit i) hk
      simp only [Nat.testBit_shiftLeft, hi, Bool.and_eq_true, decide_eq_true_eq] at hh
      exact hh.1
    have ht : (mv >>> s).testBit (i-s) = true := by
      rw [Nat.testBit_shiftRight, Nat.add_sub_of_le hsi, hi]
    have hv := at_zero (i := i-s) hd
    simp [Nat.testBit_and, ht] at hv
    refine ⟨i-s, by simp [ht], by simp [moveAll, hn], ?_⟩
    intro b hb
    rw [moveAll, col_map _ (by omega), ← hc b hb]
    simp [get, step, Nat.testBit_and, Nat.testBit_shiftRight,
      hv, Nat.add_sub_of_le hsi, hi]

lemma gather_row (bits all : ℕ)
    (hm : m.testBit i = true) (hs : Stores x n i xs)
    (hg : gather bits all k s a m xs = some (q,ys)) :
    ∃ j, q.testBit j = true ∧ Stores x n j ys := by
  induction k generalizing s a m xs i with
  | zero =>
    simp only [gather, Option.some.injEq, Prod.mk.injEq] at hg
    cases hg.1; cases hg.2
    exact ⟨i,hm,hs⟩
  | succ k ih =>
    rw [gather] at hg
    split at hg
    · simp only [Option.some.injEq, Prod.mk.injEq] at hg
      rw [← hg.1, ← hg.2]; exact ⟨i,hm,hs⟩
    · dsimp only at hg
      split at hg
      · rename_i good
        obtain ⟨j,hj,hst⟩ := move_row good.1 good.2 hm rfl hs
        exact ih hj hst hg
      · contradiction


lemma high_zero (h : m >>> w = 0) (hj : w ≤ j) : m.testBit j = false := by
  have hv := at_zero (i := j-w) h
  rwa [Nat.testBit_shiftRight, Nat.add_sub_of_le hj] at hv

lemma row_bound (hm : m.testBit i = true) (h : m >>> w = 0) : i < w := by
  by_contra! hi
  rw [high_zero h hi] at hm
  contradiction

lemma dup3_first (_h : m >>> w = 0) (hi : i < w) :
    (dup3 w m).testBit i = m.testBit i := by
  simp [dup3, Nat.testBit_shiftLeft, show ¬ i ≥ w by omega, show ¬ i ≥ w+w by omega]

lemma dup3_second (h : m >>> w = 0) (hi : i < w) :
    (dup3 w m).testBit (w+i) = m.testBit i := by
  simp [dup3, Nat.testBit_shiftLeft, show ¬ w+i ≥ w+w by omega,
    high_zero h (show w ≤ w+i by omega)]

lemma dup3_third (h : m >>> w = 0) (_hi : i < w) :
    (dup3 w m).testBit (w+w+i) = m.testBit i := by
  simp [dup3, Nat.testBit_shiftLeft, high_zero h (show w ≤ w+w+i by omega),
    high_zero h (show w ≤ w+i by omega), show w+w+i-w = w+i by omega]

lemma dup_sel (h : m >>> w = 0) (hm : m.testBit i = true)
    (r : i = j ∨ w+i = j ∨ w+w+i = j) (v : ℕ) :
    (dup3 w (m &&& v)).testBit j = v.testBit i := by
  have hh : (m &&& v) >>> w = 0 := by
    apply Nat.eq_of_testBit_eq
    intro u
    simp [high_zero h (show w ≤ w+u by omega)]
  have hi := row_bound hm h
  rcases r with r|r|r
  · rw [← r, dup3_first hh hi]
    simp [hm]
  · rw [← r, dup3_second hh hi]
    simp [hm]
  · rw [← r, dup3_third hh hi]
    simp [hm]

lemma select_flip (a b : Bool) (c : Fin 4) (h : c ≠ sym a b) :
    c = sym (!a) b ∨ c = sym a (!b) ∨ c = sym (!a) (!b) := by
  revert a b c
  decide

lemma pick_row (h : m >>> w = 0) (hm : m.testBit i = true) (a b : Bool) (c : Fin 4)
    (hne : c ≠ sym a b) :
    ∃ j, (dup3 w m).testBit j = true ∧ (i = j ∨ w+i = j ∨ w+w+i = j) ∧
      sym (a ^^ (m ||| (m <<< (w+w))).testBit j)
        (b ^^ ((m <<< w) ||| (m <<< (w+w))).testBit j) = c := by
  have hi := row_bound hm h
  rcases select_flip a b c hne with r|r|r
  · refine ⟨i, (dup3_first h hi).trans hm, .inl rfl, ?_⟩
    simp [Nat.testBit_shiftLeft, hm, r, show ¬ i ≥ w by omega, show ¬ i ≥ w+w by omega]
  · refine ⟨w+i, (dup3_second h hi).trans hm, .inr (.inl rfl), ?_⟩
    simp [Nat.testBit_shiftLeft, hm, r, show ¬ w+i ≥ w+w by omega, high_zero h (show w ≤ w+i by omega)]
  · refine ⟨w+w+i, (dup3_third h hi).trans hm, .inr (.inr rfl), ?_⟩
    simp [Nat.testBit_shiftLeft, hm, r]

lemma expand_row (hn : 0 < n) (hm : m.testBit i = true) (h : m >>> w = 0)
    (hs : Stores x n i xs) (hne : x n ≠ x (n-1)) :
    ∃ j, (dup3 w m).testBit j = true ∧ Stores x (n+1) j (expand w m xs) := by
  obtain ⟨hlen, hr⟩ := hs
  rw [← hr (n-1) (by omega)] at hne
  obtain ⟨j,hj,hij,he⟩ := pick_row h hm _ _ _ hne
  refine ⟨j,hj, by simp [expand,hlen], ?_⟩
  intro l hl
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hl) with rfl|hln
  · simpa [expand, col, get, List.getLast?_eq_getElem?, hlen,
      List.getElem?_append_right, Nat.testBit_xor, dup_sel h hm hij] using he
  · rw [← hr l hln]
    simp [expand, col, List.getElem?_append_left, hlen, hln, get, dup_sel h hm hij]

def Free (x : ℕ → Fin 4) : Prop :=
  ∀ i l : ℕ, 0 < l → i+2*l ≤ 46 → ¬ ∀ t < l, x (i+t) = x (i+l+t)

def put (x : ℕ → Fin 4) (p : ℕ) (c : Fin 4) (u : ℕ) :=
  if u < p then x u else if u = p then c else x (u-1)

def Safe (x : ℕ → Fin 4) (p h : ℕ) (c : Fin 4) : Prop :=
  ∀ i l : ℕ, 0 < l → l ≤ h → i ≤ p → p < i + 2*l →
    ∃ t : ℕ, t < l ∧ i+l+t ≤ 46 ∧ put x p c (i+t) ≠ put x p c (i+l+t)

open scoped Classical in
noncomputable def good (x : ℕ → Fin 4) (h k : ℕ) :=
  ((Finset.range k) ×ˢ (Finset.univ : Finset (Fin 4))).filter fun z => Safe x z.1 h z.2

def Wins (x : ℕ → Fin 4) : Prop :=
  ∃ b q : ℕ, b ≤ 22 ∧ 1 ≤ q ∧ b+q ≤ 47 ∧ 7994 ≤ 2^(good x (b+q-1) (b+1)).card * q + 2*b

variable {x : ℕ → Fin 4} {xs : Rows} {n i j k s z m p l h : ℕ}

theorem sym_inj (a b c d : Bool) : sym a b = sym c d ↔ a = c ∧ b = d := by
  revert a b c d; decide

theorem equal_bit (hs : Stores x n i xs) (hm : m.testBit i = true)
    (hj : j < n) (hk : k < n) :
    (eqv m xs j k).testBit i = true ↔ x j = x k := by
  rw [← hs.2 j hj, ← hs.2 k hk, get, get, sym_inj]
  have ee (a : ℕ) (f : ℕ → ℕ) : force a f = f a := by cases a <;> rfl
  simp only [eqv,ee,eqRaw, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_lor, hm]
  generalize (col xs j).1.testBit i = a
  generalize (col xs j).2.testBit i = b
  generalize (col xs k).1.testBit i = c
  generalize (col xs k).2.testBit i = d
  revert a b c d; decide

lemma last_eq (hs : Stores x n i xs) (hm : m.testBit i = true) (hl : 2*l ≤ n)
    (hk : k ≤ l) (ho : (lastSq m xs n l k).testBit i = true) :
    ∀ b < k, x (n-1-b) = x (n-1-b-l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [lastSq_succ, Nat.testBit_and, Bool.and_eq_true] at ho
    intro b hb
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl|hv
    · exact (equal_bit hs hm (by omega) (by omega)).mp ho.1
    · exact ih (by omega) ho.2 b hv

lemma free_row (hs : Stores x n i xs) (hm : m.testBit i = true) (hf : Free x)
    (hn : n ≤ 46) (hl : 2*l ≤ n) : (banned m xs n l).testBit i = false := by
  induction l with
  | zero => simp [banned]
  | succ l ih =>
    rw [banned_succ, Nat.testBit_lor, ih (by omega), Bool.or_false]
    by_contra! ho
    have hh := last_eq hs hm hl (le_refl _) (Bool.eq_true_of_not_eq_false ho)
    apply hf (n-2*(l+1)) (l+1) (by omega) (by omega)
    intro t ht
    have he := hh (l-t) (by omega)
    rw [show n-1-(l-t) = n-2*(l+1)+(l+1)+t by omega,
        show n-2*(l+1)+(l+1)+t-(l+1) = n-2*(l+1)+t by omega] at he
    exact he.symm

theorem ranges_match {d e L r : ℕ} (hm : m.testBit i = true) (hr : r ≤ k)
    (hright : ∀ t < r, (side m xs n (j+t) e).testBit i = true)
    (hleft : ∀ t, r ≤ t → t < k →
      L-t ≤ p ∧ (eqv m xs (p-(L-t)) (p-(L-t)+d)).testBit i = true) :
    (ranges m xs n p j d e L k).2.testBit i = true ∧
      (r = k → (ranges m xs n p j d e L k).1.testBit i = true) := by
  induction k generalizing r with
  | zero => simp [ranges,hm]
  | succ k ih =>
    let z := ranges m xs n p j d e L k
    rcases Nat.eq_or_lt_of_le hr with rfl|h
    · have ih' := ih (r := k) le_rfl (fun t ht => hright t (by omega))
        (by intros; omega)
      have hn : z.2 ≠ 0 := by intro h; have := at_zero (i := i) h; exact Bool.noConfusion (this.symm.trans ih'.1)
      rw [ranges_succ, if_neg hn]
      simp [Nat.testBit_and, hright k (by omega), ih'.2 rfl]
    · have ih' := ih (r := r) (by omega) hright (fun t hl ht => hleft t hl (by omega))
      have hn : z.2 ≠ 0 := by intro h; have := at_zero (i := i) h; exact Bool.noConfusion (this.symm.trans ih'.1)
      rw [ranges_succ, if_neg hn]
      obtain ⟨hl, hp⟩ := hleft k (by omega) (by omega)
      simp [Nat.testBit_and, hl, hp, ih'.1, h.ne]

variable {x : ℕ → Fin 4} {xs : Rows} {n i j k s z m p l h : ℕ}

def flag (z : Four) (c : Fin 4) :=
  if c = 0 then z.1 else if c = 1 then z.2.1 else if c = 2 then z.2.2.1 else z.2.2.2

lemma add_keeps {f : Four} (u : Col) (m : ℕ) (c : Fin 4)
    (h : (flag f c).testBit i = true) : (flag (add f m u) c).testBit i = true := by
  rw [add]
  split
  · exact h
  · fin_cases c <;> simp [flag] at h ⊢ <;> simp [h]

lemma add_get (f : Four) (u : Col) (hm : m.testBit i = true) :
    (flag (add f m u) (get i u)).testBit i = true := by
  have h : m ≠ 0 := by intro r; simp [r] at hm
  cases h₀ : u.1.testBit i <;> cases h₁ : u.2.testBit i <;>
    simp [add,h, get, flag, sym, h₀,h₁,hm]

def Covered (x : ℕ → Fin 4) (p : ℕ) (c : Fin 4) (a l : ℕ) :=
  ∀ t < l, a+l+t ≤ 46 → put x p c (a+t) = put x p c (a+l+t)

lemma right_match (hs : Stores x n i xs) (hm : m.testBit i = true)
    (hn : n ≤ 46) (h : p+l < n) (ha : j ≤ p) (ha' : p < j+(l+1))
    {c : Fin 4} (he : Covered x p c j (l+1)) :
    c = get i (col xs (p+l)) ∧
    (ranges m xs n p p l (l+1) l l).2.testBit i = true := by
  constructor
  · have h0 := he (p-j) (by omega) (by omega)
    simp only [show j+(p-j)=p by omega, show j+(l+1)+(p-j) = p+(l+1) by omega,
      put, lt_self_iff_false, ↓reduceIte, show ¬ p+(l+1) < p by omega, show p+(l+1) ≠ p by omega] at h0
    exact h0.trans (hs.2 _ h).symm
  · apply (ranges_match (r := j+l-p) hm (by omega) _ _).1
    · intro t ht
      rw [side]
      split
      · rename_i hi
        apply (equal_bit hs hm (by omega) (by omega)).mpr
        have h0 := he (p+1+t-j) (by omega) (by omega)
        rw [put, put, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h0
        convert h0 using 2 <;> omega
      · exact hm
    · intro t ht htl
      refine ⟨by omega, (equal_bit hs hm (by omega) (by omega)).mpr ?_⟩
      have h0 := he (p-(l-t)-j) (by omega) (by omega)
      rw [put, put, if_pos (by omega), if_neg (by omega), if_neg (by omega)] at h0
      convert h0 using 2 <;> omega

lemma left_match (hs : Stores x n i xs) (hm : m.testBit i = true)
    (hn : n ≤ 46) (h : p+l < n) (ha : j+(l+1) ≤ p) (ha' : p < j+2*(l+1))
    {c : Fin 4} (he : Covered x p c j (l+1)) :
    c = get i (col xs (p-(l+1))) ∧
    (ranges m xs n (p-(l+1)) (p-l) (l+1) l l l).2.testBit i = true := by
  constructor
  · have h0 := he (p-(j+(l+1))) (by omega) (by omega)
    rw [show j+(l+1)+(p-(j+(l+1)))=p by omega, put, put, if_pos (by omega),
      if_neg (by omega), if_pos rfl, show j+(p-(j+(l+1)))=p-(l+1) by omega] at h0
    exact h0.symm.trans (hs.2 _ (by omega)).symm
  · apply (ranges_match (r := j+2*l+1-p) hm (by omega) _ _).1
    · intro t ht
      rw [side]
      split
      · rename_i hi
        apply (equal_bit hs hm (by omega) (by omega)).mpr
        have h0 := he (p-l+t-j) (by omega) (by omega)
        rw [put, put, if_pos (by omega), if_neg (by omega), if_neg (by omega)] at h0
        convert h0 using 2 <;> omega
      · exact hm
    · intro t ht htl
      refine ⟨by omega, (equal_bit hs hm (by omega) (by omega)).mpr ?_⟩
      have h0 := he (p-(l+1)-(l-t)-j) (by omega) (by omega)
      rw [put, put, if_pos (by omega), if_pos (by omega)] at h0
      convert h0 using 2 <;> omega

lemma caught (hs : Stores x n i xs) (hm : m.testBit i = true)
    (hn : n ≤ 46) (hbnd : p+h ≤ n) (c : Fin 4)
    (hw : (flag (restrictions m xs n p h) c).testBit i = false) :
    Safe x p h c := by
  intro j l hl hlh hp hi
  by_contra! he
  have he' : Covered x p c j l := he
  have hb : (flag (restrictions m xs n p h) c).testBit i = true := by
    clear hw
    induction h with
    | zero => omega
    | succ q ih =>
      rw [restrictions_succ]
      by_cases hq : l ≤ q
      · have r := ih (by omega) (by omega)
        split <;> apply add_keeps
        · exact add_keeps _ _ _ r
        · exact r
      have hh : l = q+1 := by omega
      subst l
      split
      · rename_i hc
        by_cases hj : j+(q+1) ≤ p
        · obtain ⟨e,u⟩ := left_match hs hm hn (by omega) hj hi he'
          rw [e]
          exact add_get _ _ u
        · obtain ⟨e,u⟩ := right_match hs hm hn (by omega) hp (by omega) he'
          rw [e]
          exact add_keeps _ _ _ (add_get _ _ u)
      · obtain ⟨e,u⟩ := right_match hs hm hn (by omega) hp (by omega) he'
        rw [e]
        exact add_get _ _ u
  simp [hb] at hw

variable {x : ℕ → Fin 4} {xs : Rows} {n i j k s z m p l h : ℕ}

def weight (v : Cnt) (i : ℕ) :=
  (v.1.testBit i).toNat + 2*(v.2.1.testBit i).toNat + 4*(v.2.2.1.testBit i).toNat +
    8*(v.2.2.2.1.testBit i).toNat + 16*(v.2.2.2.2.testBit i).toNat

def level (v : Cnt) (i : ℕ) := min (weight v i) 16

lemma level_inc (a : ℕ) (v : Cnt) :
    level (inc v a) i ≤ level v i + (a.testBit i).toNat := by
  simp only [level, weight, inc, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_lor]
  generalize a.testBit i = A
  generalize v.1.testBit i = B
  generalize v.2.1.testBit i = C
  generalize v.2.2.1.testBit i = D
  generalize v.2.2.2.1.testBit i = E
  generalize v.2.2.2.2.testBit i = F
  revert A B C D E F
  decide +kernel

lemma level_enough (v : Cnt) (hk : 9 ≤ k) (hk' : k ≤ 13)
    (he : (enough v k).testBit i = true) : k ≤ level v i := by
  simp only [level, weight, enough] at *
  interval_cases k <;>
    simp [Nat.testBit_and] at he <;> revert he <;>
    generalize v.1.testBit i = B <;> generalize v.2.1.testBit i = C <;>
    generalize v.2.2.1.testBit i = D <;> generalize v.2.2.2.1.testBit i = E <;>
    generalize v.2.2.2.2.testBit i = F <;>
    revert B C D E F <;> decide +kernel

open Finset
open scoped Classical

lemma add_good (x : ℕ → Fin 4) (h p : ℕ) :
    (good x h (p+1)).card =
      (good x h p).card + ∑ c : Fin 4, if Safe x p h c then 1 else 0 := by
  simp only [good, card_eq_sum_ones, sum_filter, sum_product, sum_range_succ]

lemma level_bound (hs : Stores x n i xs) (hm : m.testBit i = true)
    (hn : n ≤ 46) (hp : k+h ≤ n+1) :
    level (counts m xs n h k) i ≤ (good x h k).card := by
  induction k with
  | zero => simp [counts,level,weight]
  | succ p ih =>
    have hj : p + h ≤ n := by omega
    specialize ih (by omega)
    let z := restrictions m xs n p h
    have each (c : Fin 4) :
        ((m ^^^ flag z c).testBit i).toNat ≤ if Safe x p h c then 1 else 0 := by
      rw [Nat.testBit_xor, hm]
      cases hb : (flag z c).testBit i
      · rw [if_pos (caught hs hm hn hj c hb)]; decide
      · exact Nat.zero_le _
    let initial := counts m xs n h p
    let u := inc initial (m ^^^ z.1)
    let v := inc u (m ^^^ z.2.1)
    let w := inc v (m ^^^ z.2.2.1)
    rw [counts_succ, add_good, Fin.sum_univ_four]
    change level (inc w (m ^^^ z.2.2.2)) i ≤ _
    have ih' : level initial i ≤ (good x h p).card := ih
    have au : level u i ≤ level initial i + ((m ^^^ flag z 0).testBit i).toNat := level_inc _ _
    have av : level v i ≤ level u i + ((m ^^^ flag z 1).testBit i).toNat := level_inc _ _
    have aw : level w i ≤ level v i + ((m ^^^ flag z 2).testBit i).toNat := level_inc _ _
    have ay : level (inc w (m ^^^ z.2.2.2)) i ≤ level w i +
        ((m ^^^ flag z 3).testBit i).toNat := level_inc _ _
    have e0 := each 0
    have e1 := each 1
    have e2 := each 2
    have e3 := each 3
    omega

lemma pass_win {b q : ℕ} (hs : Stores x n i xs) (hm : m.testBit i = true) (hn : n ≤ 46)
    (hpass : (pass m xs n b q k).testBit i = true) : Wins x := by
  rw [pass] at hpass
  split at hpass
  · rename_i ok
    obtain ⟨hb,hq,ht,hlo,hk,hk',hc⟩ := ok
    have he := level_enough _ hk hk' hpass
    have hcard := he.trans (level_bound hs hm hn (by omega))
    exact ⟨b,q,hb,hq,hlo,hc.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcard)) _)⟩
  · simp at hpass

lemma filter_live (schedule : ℕ) (hs : Stores x n i xs) (hm : m.testBit i = true) (hn : n ≤ 46)
    (hf : Free x) (hw : ¬ Wins x) : (filterMask schedule m xs n).testBit i = true := by
  have hp (b q k : ℕ) : (pass m xs n b q k).testBit i = false := by
    by_contra! hh
    exact hw (pass_win hs hm hn (Bool.eq_true_of_not_eq_false hh))
  have hb := free_row (l := n/2) hs hm hf hn (by omega)
  by_cases he : n < 12
  · simp [filterMask, he, hm, hb]
  have gate (a : Bool) (b q k : ℕ) :
      (if a then pass m xs n b q k else 0).testBit i = false := by
    cases a <;> simp [hp]
  simp [filterMask, he, gate, hm, hb]

abbrev Key := ℕ × ℕ

def pattern (t : ℕ) (i : ℕ) : Fin 4 :=
  sym (t.testBit (2*i)) (t.testBit (2*i+1))

def agrees (m : ℕ) (xs : Rows) (t : ℕ) : ℕ → ℕ
  | 0 => m
  | k+1 =>
    let a := col xs k
    let p := if t.testBit (2*k) then a.1 else m ^^^ a.1
    let q := if t.testBit (2*k+1) then a.2 else m ^^^ a.2
    p &&& q &&& agrees m xs t k

def dropKeys (m : ℕ) (xs : Rows) (n : ℕ) : List Key → ℕ
  | [] => 0
  | (j,t) :: ks =>
    (if j = n then agrees m xs t n else 0) ||| dropKeys m xs n ks

def advance (schedule : ℕ) (ks : List Key) (n z : ℕ) (xs : Rows) : Option (ℕ × Rows) :=
  let w := bound 24 z
  if z >>> w ≠ 0 then none else
    let m := dup3 w z
    let ys := expand w z xs
    let v := filterMask schedule m ys n
    compact (3*w) (v ^^^ (v &&& dropKeys m ys n ks)) ys

def walk (f : ℕ → ℕ → Rows → Option (ℕ × Rows)) : ℕ → ℕ → ℕ → Rows → Bool
  | 0, _, z, _ => z == 0
  | h+1, n, z, xs =>
    if z = 0 then true else
    match f (n+1) z xs with
    | none => false
    | some (q,ys) => walk f h (n+1) q ys

def checkKey (schedule : ℕ) (u : Key) (ks : List Key) :=
  walk (advance schedule ks) (46-u.1) u.1 1 (seed u.2 u.1)




variable {x : ℕ → Fin 4} {xs ys : Rows} {n i j k m q h : ℕ} {ks : List Key}

def Starts (x : ℕ → Fin 4) (u : Key) := ∀ b < u.1, x b = pattern u.2 b

lemma agrees_row {t : ℕ} (hs : Stores x n i xs) (hm : m.testBit i = true)
    (hk : k ≤ n) (ha : (agrees m xs t k).testBit i = true) :
    ∀ b < k, x b = pattern t b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [agrees, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_and, Bool.and_eq_true] at ha
    intro b hb
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl|hb'
    · rw [← hs.2 b (by omega), pattern, get, sym_inj]
      obtain ⟨⟨h₁,h₂⟩,_⟩ := ha
      cases c : t.testBit (2*b) <;> cases d : t.testBit (2*b+1) <;>
        simp [c,d,hm] at h₁ h₂ ⊢ <;> exact ⟨h₁,h₂⟩
    · exact ih (by omega) ha.2 b hb'

lemma excluded (hs : Stores x n i xs) (hm : m.testBit i = true)
    (hc : ∀ u ∈ ks, ¬ Starts x u) : (dropKeys m xs n ks).testBit i = false := by
  induction ks with
  | nil => simp [dropKeys]
  | cons u ks ih =>
    obtain ⟨j,t⟩ := u
    have h := ih (fun v hv => hc v (.tail _ hv))
    rw [dropKeys, Nat.testBit_lor, h, Bool.or_false]
    split
    · subst j
      by_contra! he
      exact hc (n,t) (.head _) (agrees_row hs hm le_rfl (Bool.eq_true_of_not_eq_false he))
    · simp

lemma compact_row (w : ℕ) (hm : m.testBit i = true) (hs : Stores x n i xs)
    (hc : compact w m xs = some (q,ys)) : ∃ j, q.testBit j = true ∧ Stores x n j ys := by
  unfold compact at hc
  exact gather_row _ _ hm hs hc

lemma live_next (schedule : ℕ) (hs : Stores x n i xs) (hm : m.testBit i = true)
    (hn : 0 < n) (ht : n < 46) (hf : Free x) (hw : ¬ Wins x)
    (hc : ∀ u ∈ ks, ¬ Starts x u) (had : advance schedule ks (n+1) m xs = some (q,ys)) :
    ∃ j, q.testBit j = true ∧ Stores x (n+1) j ys := by
  rw [advance] at had
  generalize bound 24 m = w at had
  dsimp only at had
  split at had
  · contradiction
  rename_i he
  have adj : x n ≠ x (n-1) := by
    intro hh
    apply hf (n-1) 1 (by decide) (by omega)
    intro b hb
    rw [show b = 0 by omega, Nat.add_zero, Nat.add_zero, Nat.sub_add_cancel hn]
    exact hh.symm
  obtain ⟨j,hj,hy⟩ := expand_row hn hm (not_not.mp he) hs adj
  have hv := filter_live schedule hy hj ht hf hw
  have hz := excluded hy hj hc
  let mask := dup3 w m
  let u := expand w m xs
  let v := filterMask schedule mask u (n+1)
  have hl : (v ^^^ (v &&& dropKeys mask u (n+1) ks)).testBit j = true := by
    simp only [Nat.testBit_xor, Nat.testBit_and, v,mask,u,hv,hz]
    rfl
  exact compact_row (3*w) hl hy had

lemma walk_done (f : ℕ → ℕ → Rows → Option (ℕ × Rows))
    (hc : ∀ {n i m q : ℕ} {xs ys : Rows}, Stores x n i xs → m.testBit i = true →
      0 < n → n < 46 → f (n+1) m xs = some (q,ys) →
      ∃ j, q.testBit j = true ∧ Stores x (n+1) j ys) (hs : Stores x n i xs) (hm : m.testBit i = true)
    (hn : 0 < n) (ht : n+h ≤ 46) (hh : walk f h n m xs = true) : False := by
  induction h generalizing m xs i n with
  | zero =>
    rw [walk, beq_iff_eq] at hh
    simp [hh] at hm
  | succ h ih =>
    have em : m ≠ 0 := fun he => by simp [he] at hm
    rw [walk, if_neg em] at hh
    generalize had : f (n+1) m xs = v at hh
    cases v with
    | none => contradiction
    | some y =>
      obtain ⟨q,ys⟩ := y
      obtain ⟨j,hj,hy⟩ := hc hs hm hn (by omega) had
      exact ih hy hj (by omega) (by omega) hh

lemma seed_ok (t : ℕ) (h : ∀ b < n, x b = pattern t b) : Stores x n 0 (seed t n) := by
  induction n with
  | zero => simp [Stores,seed]
  | succ n ih =>
    obtain ⟨hlen,hr⟩ := ih (fun b hb => h b (by omega))
    refine ⟨by simp [seed,hlen], ?_⟩
    intro b hb
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hb) with rfl|hbn
    · rw [h _ hb]
      simp [seed, pattern, get, col, hlen]
    · rw [← hr _ hbn]
      simp [seed, col, List.getElem?_append_left, hlen, hbn]

def Closes (u : Key) := ∀ x, Free x → Starts x u → Wins x
lemma merge (schedule : ℕ) (u : Key) (ks : List Key) (hu : 0 < u.1 ∧ u.1 ≤ 46)
    (hh : checkKey schedule u ks = true) (hk : ∀ y ∈ ks, Closes y) : Closes u := by
  intro x hf hx
  by_contra hw
  have hc : ∀ v ∈ ks, ¬ Starts x v := fun v hv h => hw (hk v hv x hf h)
  have hh' : walk (advance schedule ks) (46 - u.1) u.1 1 (seed u.2 u.1) = true := hh
  have hs : Stores x u.1 0 (seed u.2 u.1) := seed_ok u.2 hx
  apply walk_done (advance schedule ks) _ hs (m:=1) (h:=46-u.1) (by decide) hu.1 (by omega) hh'
  intro n i m q xs ys hv hm hn ht had
  exact live_next schedule hv hm hn ht hf hw hc had

def seeds : List Key :=
  [(5,132),(5,388),(5,900),(5,292),(5,548),(5,804),(5,100),(5,868),
    (5,228),(5,484),(5,740)]

def code (a b c d u : Fin 4) : Fin 4 :=
  if u = a then 0 else if u = b then 1 else if u = (if c = a then d else c) then 2 else 3

lemma code_inj (a b c d : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (hac : a = c → b ≠ d) : Function.Injective (code a b c d) := by
  suffices h : ∀ a b c d u v : Fin 4, a ≠ b → b ≠ c → c ≠ d → (a = c → b ≠ d) →
      code a b c d u = code a b c d v → u = v by
    exact fun u v => h a b c d u v hab hbc hcd hac
  decide +kernel

def fits (a b c d e : Fin 4) (p : Key) : Bool :=
  let f := code a b c d
  p.1 == 5 && f a == pattern p.2 0 && f b == pattern p.2 1 &&
    f c == pattern p.2 2 && f d == pattern p.2 3 && f e == pattern p.2 4

set_option maxHeartbeats 1000000 in
lemma classify (a b c d e : Fin 4)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hde : d ≠ e)
    (hac : a = c → b ≠ d) (hbd : b = d → c ≠ e) :
    seeds.any (fits a b c d e) = true := by
  revert a b c d e
  decide +kernel

variable {x : ℕ → Fin 4}

theorem uncode (f : Fin 4 ≃ Fin 4) (hw : Wins (f ∘ x)) : Wins x := by
  classical
  obtain ⟨b,q,hb,hq,ht,h⟩ := hw
  refine ⟨b,q,hb,hq,ht,h.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_)) _)⟩
  apply Finset.card_le_card_of_injOn (fun p => (p.1, f.symm p.2))
  · rintro ⟨p,c⟩ he
    simp only [good, Finset.mem_coe, Finset.mem_filter] at he ⊢
    refine ⟨by simpa using he.1, ?_⟩
    intro i l hl hh hi hi'
    obtain ⟨t,ht',hn,hd⟩ := he.2 i l hl hh hi hi'
    have heq (z : ℕ) : put (f ∘ x) p c z = f (put x p (f.symm c) z) := by
      simp [put, apply_ite f]
    exact ⟨t,ht',hn,fun he' => hd (by rw [heq,heq, he'])⟩
  · intro u hu v hv he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1 (f.symm.injective he.2)

theorem normalize (hs : ∀ p ∈ seeds, Closes p) (hf : Free x) : Wins x := by
  have adj (k : ℕ) (hk : k ≤ 3) : x k ≠ x (k+1) := by
    intro h
    apply hf k 1 (by decide) (by omega)
    intro t ht
    simpa [show t = 0 by omega] using h
  have gap (k : ℕ) (hk : k ≤ 1) : x k = x (k+2) → x (k+1) ≠ x (k+3) := by
    intro h h'
    apply hf k 2 (by decide) (by omega)
    intro t ht
    interval_cases t
    · simpa using h
    · exact h'
  have hinj := code_inj _ _ _ _ (adj 0 (by decide)) (adj 1 (by decide))
      (adj 2 (by decide)) (gap 0 (by decide))
  let f := Equiv.ofBijective _ (show Function.Bijective _ from ⟨hinj, Finite.surjective_of_injective hinj⟩)
  obtain ⟨p,hp,hmatch⟩ := List.any_eq_true.mp <| classify (x 0) (x 1) (x 2) (x 3) (x 4)
    (adj 0 (by decide)) (adj 1 (by decide)) (adj 2 (by decide)) (adj 3 (by decide))
    (gap 0 (by decide)) (gap 1 (by decide))
  apply uncode f
  apply hs p hp
  · intro i l hl hi he
    exact hf i l hl hi fun t ht => f.injective (he t ht)
  · simp only [fits, Bool.and_eq_true, beq_iff_eq] at hmatch
    obtain ⟨⟨⟨⟨⟨he,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩ := hmatch
    intro j hj
    rw [he] at hj
    interval_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4

set_option maxHeartbeats 2800000 in
private theorem certify
    (verify0 : checkKey 1300868606688278899601931272031260296571456061440 (9, 50308) [(11, 312452), (13, 13157508), (13, 4768900)] = true)
    (verify1 : checkKey 1224390533893567612472273846822386268614083777083471822848 (13, 13157508) [(19, 37661230212)] = true)
    (verify2 : checkKey 1068461500621691049661558494417299910398612773927311389151461376 (19, 37661230212) [(22, 12407167042692)] = true)
    (verify3 : checkKey 1362563022448741117148096073262986468450283502033698816 (15, 159696004) [] = true)
    (verify4 : checkKey 425224528559094898250392285256808559585126970500882207080448 (20, 213813609604) [(22, 6810883376260), (22, 15606976398468)] = true)
    (verify5 : checkKey 15723206541482014225118788658563140718504127234048 (6, 2436) [(12, 9025924)] = true)
    (verify6 : checkKey 1396797026031919265223240495178745310410481627899021492224 (19, 78593166468) [] = true)
    (verify7 : checkKey 39992832569308972119214971172440780398186885057876236492079104 (10, 543876) [] = true)
    (verify8 : checkKey 583800614918521766785210615551293191311591171162112 (14, 226804868) [] = true)
    (verify9 : checkKey 632775419186118327028602156564108357000733353495983292416 (19, 225695810692) [] = true)
    (verify10 : checkKey 19849782677312371233527677153608018750715638977105231872 (13, 4768900) [(17, 3360212100), (18, 42014917764), (18, 59194786948), (19, 213813609604)] = true)
    (verify11 : checkKey 583800614924141908904888712976414600538339003072512 (11, 312452) [(13, 8701060), (14, 226804868), (14, 25478276), (15, 159696004)] = true)
    (verify12 : checkKey 1482944718637395923681750634596010282849782008574377984 (7, 10084) [] = true)
    (verify13 : checkKey 12953552632965324491859171916698832414749784286018142208 (18, 61413297284) [] = true)
    (verify14 : checkKey 1489349704939234551366547579231436321639546459195401561259900928 (14, 210027652) [(15, 478463108), (16, 1283769476), (19, 225695810692)] = true)
    (verify15 : checkKey 31181677006299203685078815306808167267943667396294241080867553280 (19, 52823377028) [] = true)
    (verify16 : checkKey 16391402322894410025700418066010774441439907889020928 (13, 8701060) [(14, 210027652)] = true)
    (verify17 : checkKey 612139274296076523727475486839718321321447621446743359488 (22, 6810883376260) [] = true)
    (verify18 : checkKey 1390785211328765099531485941350908090011342602240 (6, 1156) [(9, 50308), (9, 115844), (10, 181380)] = true)
    (verify19 : checkKey 19849782566861824354471733538875223741034110335844352000 (18, 42014917764) [] = true)
    (verify20 : checkKey 29765584516477808116590928498270128162008628319554101051392 (11, 298116) [(15, 210013316)] = true)
    (verify21 : checkKey 485880005234215777715243533019295619599744886636544 (11, 902276) [] = true)
    (verify22 : checkKey 41935524404195723247822990578700907958049680822146962184326864699392 (17, 3360212100) [(23, 48691109479556), (23, 31098923435140), (24, 154244225746052)] = true)
    (verify23 : checkKey 612726105693572001995793520112297663369869084021387675303936 (22, 15606976398468) [] = true)
    (verify24 : checkKey 32724150617501633211271869892436237590560766134919687706927320900042752 (23, 48689033022596) [(28, 41425510609489028)] = true)
    (verify25 : checkKey 8604095050264686338410276238707731114287322628096 (5, 388) [(6, 2436)] = true)
    (verify26 : checkKey 693588306038213624992395699496358945799871308549324800 (18, 27053558916) [] = true)
    (verify27 : checkKey 1299441358995583667143748157897039915047417020416 (8, 35972) [(11, 298116)] = true)
    (verify28 : checkKey 48571392577060002067077687661947883737232198594462769741824 (23, 48691109479556) [(24, 119059853657220)] = true)
    (verify29 : checkKey 21629424191086919884483010517996213441805185108148224 (15, 830784644) [] = true)
    (verify30 : checkKey 1459836076471158054171569213071513537609240869641125888 (18, 59194786948) [] = true)
    (verify31 : checkKey 621008782254282920214313203767142634643054651311652864 (16, 1283769476) [(19, 52823377028)] = true)
    (verify32 : checkKey 21715564403805711542968067272294638958462073942626793331734563782656 (24, 154244225746052) [] = true)
    (verify33 : checkKey 1396055475558785438942536670041464550723091825891781640192 (12, 9025924) [] = true)
    (verify34 : checkKey 40772686728152263802116616662150309883536698259724072542336450560 (18, 35643493508) [(23, 48689033022596)] = true)
    (verify35 : checkKey 661461640345041443848378968059522934600590426112 (11, 3327108) [] = true)
    (verify36 : checkKey 28154215728632043243324202553616472095979775339301657842286592 (11, 2212996) [] = true)
    (verify37 : checkKey 12383047114478686502611803458247398609788081266491392 (9, 115844) [(10, 115844), (11, 902276)] = true)
    (verify38 : checkKey 38140207481535204453124362692731700206264863341179568128 (5, 132) [(6, 1156), (8, 35972), (10, 543876)] = true)
    (verify39 : checkKey 46448907420555404208341233104013018031565843644072605889069056 (23, 31098923435140) [(24, 171836411790468)] = true)
    (verify40 : checkKey 41310007701087470189743203041480775243965156786260884372932375085056 (15, 210013316) [(17, 9873689732), (18, 35643493508)] = true)
    (verify41 : checkKey 587242249852640239227622248192675174046930434309226496 (15, 478463108) [] = true)
    (verify42 : checkKey 18636267410585538002041982922307296368054698877386752 (14, 25478276) [(15, 830784644)] = true)
    (verify43 : checkKey 15721473794319826391524234586119987103600525689965510656 (5, 100) [] = true)
    (verify44 : checkKey 710239023726944755044907069270089510961276084879557132288 (17, 9873689732) [(18, 61413297284), (18, 27053558916), (19, 78593166468)] = true)
    (verify45 : checkKey 1234895223420244622021197025025349966878551817846784 (5, 292) [] = true)
    (verify46 : checkKey 18108137435982695028637216058381922080246581952512 (10, 115844) [(11, 2212996)] = true)
    (verify47 : checkKey 974225228710986733902755756034924038979496439038607360 (5, 548) [] = true)
    (verify48 : checkKey 1096770792834762455879745698290935091850802888704 (5, 900) [] = true)
    (verify49 : checkKey 44369711217772347721999243718597455866944352571992571904 (19, 213813609604) [(20, 213813609604)] = true)
    (verify50 : checkKey 1454642181303676493166294518460465160944159818154406500630528 (24, 171836411790468) [] = true)
    (verify51 : checkKey 1052907670238928924280803995375174510313609069708708291805184 (24, 119059853657220) [] = true)
    (verify52 : checkKey 18108137435983028637592556884256007706719387910144 (10, 181380) [(11, 3327108)] = true)
    (verify53 : checkKey 1126882498978894035113991922905099894714413788853869196975522271199232 (28, 41425510609489028) [] = true)
    (verify54 : checkKey 16398286233167209621357087309190589721033578174523954429952 (22, 12407167042692) [] = true)
    (verify55 : checkKey 36310934607171098878123961620039395125353165587742720 (5, 868) [(7, 10084)] = true)
    (verify56 : checkKey 36189847858108109888848324945881195653979051130880 (5, 740) [] = true)
    (verify57 : checkKey 1096483582265586746667022983213955276099337322496 (5, 484) [] = true)
    (verify58 : checkKey 17880261728319092851289103508342571008 (5, 228) [] = true)
    (verify59 : checkKey 524317426196586674134546726099236159488 (5, 804) [] = true) : ∀ p ∈ seeds, Closes p := by
  have prefix53 : Closes (28, 41425510609489028) :=
    merge _ _ _ (by decide) verify53 (by simp)

  have prefix32 : Closes (24, 154244225746052) :=
    merge _ _ _ (by decide) verify32 (by simp)

  have prefix50 : Closes (24, 171836411790468) :=
    merge _ _ _ (by decide) verify50 (by simp)

  have prefix51 : Closes (24, 119059853657220) :=
    merge _ _ _ (by decide) verify51 (by simp)

  have prefix24 : Closes (23, 48689033022596) :=
    merge _ _ _ (by decide) verify24 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix53)

  have prefix28 : Closes (23, 48691109479556) :=
    merge _ _ _ (by decide) verify28 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix51)

  have prefix39 : Closes (23, 31098923435140) :=
    merge _ _ _ (by decide) verify39 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix50)

  have prefix17 : Closes (22, 6810883376260) :=
    merge _ _ _ (by decide) verify17 (by simp)

  have prefix23 : Closes (22, 15606976398468) :=
    merge _ _ _ (by decide) verify23 (by simp)

  have prefix54 : Closes (22, 12407167042692) :=
    merge _ _ _ (by decide) verify54 (by simp)

  have prefix4 : Closes (20, 213813609604) :=
    merge _ _ _ (by decide) verify4 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact prefix17
      · exact prefix23)

  have prefix2 : Closes (19, 37661230212) :=
    merge _ _ _ (by decide) verify2 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix54)

  have prefix6 : Closes (19, 78593166468) :=
    merge _ _ _ (by decide) verify6 (by simp)

  have prefix9 : Closes (19, 225695810692) :=
    merge _ _ _ (by decide) verify9 (by simp)

  have prefix15 : Closes (19, 52823377028) :=
    merge _ _ _ (by decide) verify15 (by simp)

  have prefix49 : Closes (19, 213813609604) :=
    merge _ _ _ (by decide) verify49 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix4)

  have prefix13 : Closes (18, 61413297284) :=
    merge _ _ _ (by decide) verify13 (by simp)

  have prefix19 : Closes (18, 42014917764) :=
    merge _ _ _ (by decide) verify19 (by simp)

  have prefix26 : Closes (18, 27053558916) :=
    merge _ _ _ (by decide) verify26 (by simp)

  have prefix30 : Closes (18, 59194786948) :=
    merge _ _ _ (by decide) verify30 (by simp)

  have prefix34 : Closes (18, 35643493508) :=
    merge _ _ _ (by decide) verify34 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix24)

  have prefix22 : Closes (17, 3360212100) :=
    merge _ _ _ (by decide) verify22 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact prefix28
      · exact prefix39
      · exact prefix32)

  have prefix44 : Closes (17, 9873689732) :=
    merge _ _ _ (by decide) verify44 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact prefix13
      · exact prefix26
      · exact prefix6)

  have prefix31 : Closes (16, 1283769476) :=
    merge _ _ _ (by decide) verify31 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix15)

  have prefix3 : Closes (15, 159696004) :=
    merge _ _ _ (by decide) verify3 (by simp)

  have prefix29 : Closes (15, 830784644) :=
    merge _ _ _ (by decide) verify29 (by simp)

  have prefix40 : Closes (15, 210013316) :=
    merge _ _ _ (by decide) verify40 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact prefix44
      · exact prefix34)

  have prefix41 : Closes (15, 478463108) :=
    merge _ _ _ (by decide) verify41 (by simp)

  have prefix8 : Closes (14, 226804868) :=
    merge _ _ _ (by decide) verify8 (by simp)

  have prefix14 : Closes (14, 210027652) :=
    merge _ _ _ (by decide) verify14 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact prefix41
      · exact prefix31
      · exact prefix9)

  have prefix42 : Closes (14, 25478276) :=
    merge _ _ _ (by decide) verify42 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix29)

  have prefix1 : Closes (13, 13157508) :=
    merge _ _ _ (by decide) verify1 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix2)

  have prefix10 : Closes (13, 4768900) :=
    merge _ _ _ (by decide) verify10 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact prefix22
      · exact prefix19
      · exact prefix30
      · exact prefix49)

  have prefix16 : Closes (13, 8701060) :=
    merge _ _ _ (by decide) verify16 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix14)

  have prefix33 : Closes (12, 9025924) :=
    merge _ _ _ (by decide) verify33 (by simp)

  have prefix11 : Closes (11, 312452) :=
    merge _ _ _ (by decide) verify11 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact prefix16
      · exact prefix8
      · exact prefix42
      · exact prefix3)

  have prefix20 : Closes (11, 298116) :=
    merge _ _ _ (by decide) verify20 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix40)

  have prefix21 : Closes (11, 902276) :=
    merge _ _ _ (by decide) verify21 (by simp)

  have prefix35 : Closes (11, 3327108) :=
    merge _ _ _ (by decide) verify35 (by simp)

  have prefix36 : Closes (11, 2212996) :=
    merge _ _ _ (by decide) verify36 (by simp)

  have prefix7 : Closes (10, 543876) :=
    merge _ _ _ (by decide) verify7 (by simp)

  have prefix46 : Closes (10, 115844) :=
    merge _ _ _ (by decide) verify46 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix36)

  have prefix52 : Closes (10, 181380) :=
    merge _ _ _ (by decide) verify52 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix35)

  have prefix0 : Closes (9, 50308) :=
    merge _ _ _ (by decide) verify0 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact prefix11
      · exact prefix1
      · exact prefix10)

  have prefix37 : Closes (9, 115844) :=
    merge _ _ _ (by decide) verify37 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact prefix46
      · exact prefix21)

  have prefix27 : Closes (8, 35972) :=
    merge _ _ _ (by decide) verify27 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix20)

  have prefix12 : Closes (7, 10084) :=
    merge _ _ _ (by decide) verify12 (by simp)

  have prefix5 : Closes (6, 2436) :=
    merge _ _ _ (by decide) verify5 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix33)

  have prefix18 : Closes (6, 1156) :=
    merge _ _ _ (by decide) verify18 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact prefix0
      · exact prefix37
      · exact prefix52)

  have prefix25 : Closes (5, 388) :=
    merge _ _ _ (by decide) verify25 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix5)

  have prefix38 : Closes (5, 132) :=
    merge _ _ _ (by decide) verify38 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · exact prefix18
      · exact prefix27
      · exact prefix7)

  have prefix43 : Closes (5, 100) :=
    merge _ _ _ (by decide) verify43 (by simp)

  have prefix45 : Closes (5, 292) :=
    merge _ _ _ (by decide) verify45 (by simp)

  have prefix47 : Closes (5, 548) :=
    merge _ _ _ (by decide) verify47 (by simp)

  have prefix48 : Closes (5, 900) :=
    merge _ _ _ (by decide) verify48 (by simp)

  have prefix55 : Closes (5, 868) :=
    merge _ _ _ (by decide) verify55 (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst a
      exact prefix12)

  have prefix56 : Closes (5, 740) :=
    merge _ _ _ (by decide) verify56 (by simp)

  have prefix57 : Closes (5, 484) :=
    merge _ _ _ (by decide) verify57 (by simp)

  have prefix58 : Closes (5, 228) :=
    merge _ _ _ (by decide) verify58 (by simp)

  have prefix59 : Closes (5, 804) :=
    merge _ _ _ (by decide) verify59 (by simp)

  intro a ha
  simp only [seeds,List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prefix38
  · exact prefix25
  · exact prefix48
  · exact prefix45
  · exact prefix47
  · exact prefix59
  · exact prefix43
  · exact prefix55
  · exact prefix58
  · exact prefix57
  · exact prefix56

set_option maxHeartbeats 240000000 in
set_option maxRecDepth 16000 in
theorem allSeeds : ∀ p ∈ seeds, Closes p := by
  apply certify
  all_goals decide +kernel

theorem result (casesDone : ∀ p ∈ seeds, Closes p) :
    OMA.R_extremal_square_free_four_letters_R1_H1_R1.H1 := by
  classical
  intro w hf hw
  let x := fun i : ℕ => w[i]?.getD 0
  have at_x (i : ℕ) (hi : i < 46) : w[i]? = some (x i) := by
    simp [x, List.getElem?_eq_getElem (show i < w.length by omega)]
  have hfree : Free x := by
    intro i l hl ht he
    apply OMA.R_extremal_square_free_four_letters_R1_H1_R1.noeq hf i l hl (by omega)
    intro j hj hj'
    rw [at_x j (by omega), at_x (j+l) (by omega), ← Nat.add_sub_of_le hj]
    rw [show i+(j-i)+l = i+l+(j-i) by omega, he (j-i) (by omega)]
  obtain ⟨b,q,hb,hq,hh,hd⟩ := normalize casesDone hfree
  let T := good x (b+q-1) (b+1)
  have ht : T.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! ht
    have hz : T.card = 0 := by omega
    change 7994 ≤ 2 ^ T.card * q + 2*b at hd
    rw [hz, pow_zero, one_mul] at hd
    omega
  refine ⟨b,q,hb,hq,hh,T,ht,hd,?_⟩
  rintro ⟨p,c⟩ hm
  obtain ⟨hp,hs⟩ := Finset.mem_filter.mp hm
  have hp' : p < b+1 := Finset.mem_range.mp (Finset.mem_product.mp hp).1
  refine ⟨Nat.le_of_lt_succ hp', ?_⟩
  intro i l hl hh' hi hj
  obtain ⟨t,ht',he,hw'⟩ := hs i l hl (by omega) hi hj
  have at_put (u : ℕ) (hu : u ≤ 46) :
      (w.take p ++ c :: w.drop p)[u]? = some (put x p c u) := by
    rw [OMA.R_extremal_square_free_four_letters_R1.ins_get _ _ _ (by omega)]
    unfold put
    split_ifs
    · exact at_x _ (by omega)
    · rfl
    · exact at_x _ (by omega)
  refine ⟨t,ht',he,?_⟩
  rw [at_put _ (by omega), at_put _ he]
  exact fun h => hw' (Option.some.inj h)

end PrefixBatch

theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R1_H1_R1.H1 :=
  PrefixBatch.result PrefixBatch.allSeeds
