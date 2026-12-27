import OMAStatements.S_splay_sequential_constant
import Mathlib.Data.List.Range

-- Credit: @thatoneguy006
-- Source: https://arxiv.org/abs/2609.19746

/-!
# Sequential access in at most (581/117)n rotations

The statement and earlier 21/4 bound are due to @thatoneguy006.
This proof develops the red-run viewpoint of Kakimura and Terai
(arXiv:2609.19746). It charges the two child gaps as well as the
node's own run lengths. A change of a left-child tag at exposure
can only lower the fee one level up. The proof checks the actual
find and up operations. All finite checks use kernel reduction.
The fee search and formalization were assisted by OpenAI Codex.
-/

namespace ScanBound
open OMA.S_splay_sequential_constant
open Tree Fr

-- A tag reports a child's gap, coarsened to {0 or 1}, {2}, {at least 3}.
-- A hidden subtree receives tag zero. Each rotation costs 117 units.
abbrev Tag := Fin 3
def mark (v : ℕ) : Tag := ⟨min 2 (v-1), by omega⟩
def tag (v : ℕ) := mark (min v 6)

def pick (p : ℕ) (lo hi : ℤ) := if p = 0 then lo else hi
def row (v : ℕ) (a b c d e f g : ℤ) : ℤ :=
  match v with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g

-- Entries are shifted up by 390 to keep the table readable.
def entries (h v : ℕ) (l r : Tag) : ℤ :=
  let d := l.val
  let u := r.val
  let a := pick u
  let b := pick (u-1)
  let c := pick (d+u)
  let f := pick d
  let g := pick (d-1)
  let j := pick (d-1+u)
  match h with
  | 0 => row v 390 830 1084 850 (b 624 725) 624 624
  | 1 => row v 1172 1196 1075 (a 806 962) (b 728 744) 664 619
  | 2 => row v 1202 (c 855 960) (a 586 742) (b 508 524) 444 399 399
  | 3 => row v (a 896 1001) (c 314 641) (f (b 158 238) 347)
      (f (a 80 158) 267) (f (a 78 142) 222) (f 66 222) (f 0 222)
  | 4 => row v (a 625 952) (b 312 392) (j 156 234) (j 78 156) (g 78 80) (g 0 80) (g 0 80)
  | _ => row v (a 624 704) (c 312 390) (c 156 234) (c 78 156) 78 (f 0 78) (f 0 78)

def T (h v : ℕ) (d u : Tag) := entries (min h 6) (min v 6) d u - 390
def Q (h : ℕ) : ℤ := 39 * (h : ℤ) * h - 240 * h
def F (h v : ℕ) (d u : Tag) := Q h + T h v d u
def blackFee (h : ℕ) (d : Tag) : ℤ :=
  match h with | 0 => 117 | 1 => -89 | 2 => -549 | 3 => pick (d.val-1) (-876) (-775) | _ => -876
def B (h : ℕ) (d : Tag) := blackFee (min h 6) d

-- The first three inequalities handle exposure. The others terminate the
-- upward path at the black spine with one or two left frames still to go.
def small (i a : ℕ) (d e u : Tag) : Prop :=
  F 1 i 0 u ≤ 141 + F 0 (i+1) 0 u ∧
  B (i+1) (tag i) ≤ B (i+1) (tag (i+1)) ∧
  F (i+1) a (tag i) u ≤ F (i+1) a (tag (i+1)) u ∧
  B (i+2) e ≤ B (i+1) d ∧
  B i e + 234 ≤ F 0 (i+1) 0 e + B (i+1) (tag (i+1)) ∧
  B i e + B (i+a) u + 351 ≤
    F 0 (i+1) 0 e + F (i+1) a (tag (i+1)) u + B (i+a+1) (tag a) ∧
  B (i+2) e + B (i+a) u + 117 ≤ F (i+1) a d u + B (i+a+1) (tag a)

-- Cancel the quadratic terms before doing the finite part of the check.
def pairs (i a b : ℕ) (d e u y : Tag) : Prop :=
  468 + T i (a+b+2) e (tag (b+1)) + T (i+a) (b+1) u y ≤
    T 0 (i+1) 0 e + T (i+1) a (tag (i+1)) u + T (i+a+1) b (tag a) y +
    78 * (2 * (i : ℤ) + a + 1) - 480 ∧
  234 + T (i+2) (a+b) e (tag (b+1)) + T (i+a) (b+1) u y ≤
    T (i+1) a d u + T (i+a+1) b (tag a) y + 78 * (a : ℤ) - 78

set_option maxHeartbeats 10000000 in
theorem finiteSmall : ∀ i a : Fin 7, ∀ d e u : Tag, small i a d e u := by
  unfold small
  decide +kernel

set_option maxHeartbeats 50000000 in
theorem finitePairs : ∀ i a b : Fin 7, ∀ d e u y : Tag, pairs i a b d e u y := by
  unfold pairs
  decide +kernel

def clip (i : ℕ) : Fin 7 := ⟨min i 6, by omega⟩

theorem capAdd (i a : ℕ) : min (min i 6 + a) 6 = min (i + a) 6 := by omega
theorem capBoth (i a : ℕ) : min (i + min a 6) 6 = min (i+a) 6 := by omega
theorem capNext (i a b : ℕ) :
    min (min i 6 + min a 6 + b) 6 = min (i+a+b) 6 := by omega
theorem capOne (i : ℕ) : min (min i 6) 6 = min i 6 := by omega

theorem qclip (i : ℕ) : Q (min i 6 + 1) ≤ Q (i+1) := by
  by_cases he : i ≤ 6
  · rw [min_eq_left he]; omega
  have := Int.mul_nonneg (show 0 ≤ (i:ℤ)-6 by omega) (show 0 ≤ 39*(i:ℤ)+72 by omega)
  unfold Q
  grind

theorem smallAll (i a : ℕ) (d e u : Tag) : small i a d e u := by
  have h := finiteSmall (clip i) (clip a) d e u
  simp only [small, F, T, B, tag, clip, capOne, capBoth, capNext, capAdd] at h ⊢
  have hq := qclip i
  omega

theorem pairAll (i a b : ℕ) (d e u y : Tag) :
    468 + F i (a+b+2) e (tag (b+1)) + F (i+a) (b+1) u y ≤
      F 0 (i+1) 0 e + F (i+1) a (tag (i+1)) u + F (i+a+1) b (tag a) y ∧
    234 + F (i+2) (a+b) e (tag (b+1)) + F (i+a) (b+1) u y ≤
      F (i+1) a d u + F (i+a+1) b (tag a) y := by
  have h := finitePairs (clip i) (clip a) (clip b) d e u y
  simp only [pairs, F, T, tag, clip, capOne, capBoth, capNext, capAdd, Q] at h ⊢
  grind

-- Red t g d w encodes a partial exposure, right-run length, root tag and fee.
inductive Red : Tree → ℕ → Tag → ℤ → Prop
  | hide (t) : Red t 0 0 (581 * (t.keys.length : ℤ))
  | join {l r k h j a d e u v} (left : Red l h d u) (right : Red r j e v)
      (balance : h + a = j + 1) :
      Red (node l k r) (j+1) (tag a) (u + v + F h a d e)

-- The right spine of the unprocessed tree is black.
inductive Black : Tree → ℤ → Prop
  | empty : Black nil 0
  | join {l r k h d u v} (left : Red l h d u) (right : Black r v) :
      Black (node l k r) (u + v + B h d)

theorem initial (t : Tree) : ∃ w, Black t w ∧ w ≤ 581 * (t.keys.length : ℤ) := by
  induction t with
  | nil => exact ⟨0, .empty, by simp [Tree.keys]⟩
  | node l k r _ ih =>
    obtain ⟨w, hw, hb⟩ := ih
    refine ⟨_, .join (.hide l) hw, ?_⟩
    have : B 0 0 = 117 := by decide
    simp [Tree.keys]
    omega

theorem activate {t h d w} (hr : Red t h d w) (ne : t ≠ nil) :
    ∃ i u, Red t (i+1) d u ∧
      ((h = 0 ∧ d = 0 ∧ i = 0 ∧ u + 141 ≤ w) ∨ (h = i+1 ∧ u = w)) := by
  cases hr with
  | hide t =>
    cases t with
    | nil => contradiction
    | node l k r =>
      refine ⟨0, _, .join (.hide l) (.hide r) (a := 1) rfl, Or.inl ⟨rfl,rfl,rfl,?_⟩⟩
      have : F 0 1 0 0 = 440 := by decide
      simp [Tree.keys]
      omega
  | join l r eq => exact ⟨_, _, .join l r eq, Or.inr ⟨rfl,rfl⟩⟩

-- Stack p i d z records ancestor fees given the left child's run i+1 and tag d.
inductive Stack : List Fr → ℕ → Tag → ℤ → Prop
  | last {k r i d v} (right : Black r v) : Stack [L k r] i d (v + B (i+1) d)
  | push {k r i a d e v p z} (right : Red r (i+a) e v)
      (rest : Stack p (i+a) (tag a) z) :
      Stack (L k r :: p) i d (v + F (i+1) a d e + z)

def restKeys : List Fr → List ℕ
  | [] => []
  | L k r :: p => k :: (r.keys ++ restKeys p)
  | R _ _ :: p => restKeys p

-- The new root changes the gap of its parent. Only the next frame can see
-- the resulting tag change, and that frame cannot get more expensive.
theorem retag {p i z} (s : Stack p i (tag (i+1)) z) :
    ∃ y, Stack p i (tag i) y ∧ y ≤ z := by
  cases s with
  | last hr =>
    have hh := (smallAll i 0 0 0 0).2.1
    exact ⟨_, .last hr, by omega⟩
  | @push _ _ _ a _ e _ _ _ hr rest =>
    have hh := (smallAll i a 0 0 e).2.2.1
    exact ⟨_, .push hr rest, by omega⟩

theorem attach {l h d u r j e v a p z k} (hl : Red l h d u) (ne : l ≠ nil)
    (hr : Red r j e v) (eq : h+a = j+1) (s : Stack p j (tag a) z) :
    ∃ i w y, Red l (i+1) d w ∧ Stack (L k r :: p) i d y ∧ w+y ≤ u+v+F h a d e+z := by
  obtain ⟨i,w,hw,hh⟩ := activate hl ne
  rcases hh with ⟨rfl,rfl,rfl,hu⟩ | ⟨rfl,rfl⟩
  · have ha : a = j+1 := by omega
    subst a
    obtain ⟨z',s',le⟩ := retag s
    have hf := (smallAll j 0 0 0 e).1
    rw [← Nat.zero_add j] at hr
    conv at s' => arg 2; rw [← Nat.zero_add j]
    refine ⟨0,w,_,hw,.push hr s',?_⟩
    · simp; omega
  · have hj : j = i+a := by omega
    subst j
    exact ⟨i, _, _, hw, .push hr s, by omega⟩

theorem smaller {l : Tree} {x k : ℕ} {xs ys : List ℕ}
    (ne : l ≠ nil) (keys : l.keys ++ k :: ys = x :: xs)
    (sorted : (x :: xs).Pairwise (· < ·)) : x < k := by
  have hn : l.keys ≠ [] := by cases l <;> simp_all [Tree.keys]
  cases he : l.keys <;> grind [List.pairwise_cons]

-- Search goes to the least unprocessed key. q is either empty, or
-- the single extra frame above the unprocessed part.
theorem descend {x : ℕ} {xs : List ℕ} (q : List Fr)
    (sorted : (x :: xs).Pairwise (· < ·)) {t : Tree} {i d w p z}
    (ht : Red t (i+1) d w) (hs : Stack p i d z)
    (keys : t.keys ++ restKeys p = x :: xs) :
    ∃ r p' j e v y, t.find x (p ++ q) = some (nil,r,p' ++ q) ∧
      r.keys ++ restKeys p' = xs ∧ Red r j e v ∧ Stack p' j (tag (j+1)) y ∧
      v + F 0 (j+1) 0 e + y ≤ w+z := by
  induction t generalizing i d w p z with
  | nil => cases ht
  | node l k r ih _ =>
    cases ht with
    | @join _ _ _ h _ a _ e u v hl hr eq =>
      simp [Tree.keys] at keys
      by_cases ne : l = nil
      · subst l
        cases hl
        have ea : a = i+1 := by omega
        subst a
        simp [Tree.keys] at keys
        obtain ⟨rfl,hkeys⟩ := keys
        refine ⟨r,p,i,e,v,z,by simp [Tree.find], hkeys,hr,hs,?_⟩
        simp [Tree.keys]
      · have lt := smaller ne keys sorted
        obtain ⟨i',w',y,ht',hs',hb⟩ := attach (k := k) hl ne hr eq hs
        obtain ⟨r',p',j,e',v',z',hf,he,hr',hs'',hb'⟩ := ih ht' hs' keys
        refine ⟨r',p',j,e',v',z',?_,he,hr',hs'',by omega⟩
        simpa [Tree.find, Nat.ne_of_lt lt, lt] using hf

def Cap (q : List Fr) : Prop := q = [] ∨ ∃ l k, q = [R l k]

def Pays (res : Tree × ℕ) (x : ℕ) (xs : List ℕ) (budget : ℤ) : Prop :=
  ∃ l r d w, res = (node l x r, d) ∧ r.keys = xs ∧ Black r w ∧
    117 * (d : ℤ) + w ≤ budget

theorem Pays.weaken {res x xs b b'} (hp : Pays res x xs b) (le : b ≤ b') :
    Pays res x xs b' := by
  obtain ⟨l,r,d,w,a,h,g,f⟩ := hp
  exact ⟨l,r,d,w,a,h,g,by omega⟩

theorem stop {q r w} (hq : Cap q) (x c : ℕ) (hr : Black r w) :
    Pays (up x nil r q c) x r.keys (117 * (c : ℤ) + w + 117) := by
  rcases hq with rfl | ⟨l,k,rfl⟩
  · exact ⟨nil,r,c,w,rfl,rfl,hr,by omega⟩
  · exact ⟨node l k nil,r,c+1,w,rfl,rfl,hr,by omega⟩

-- At the lowest pair the accumulator is the minimum's old right child.
-- After any full red pair its run is one larger than the former input run.
def runLen (first : Bool) (i : ℕ) := if first then i else i+2
def credit (first : Bool) (i : ℕ) (e : Tag) : ℤ := if first then F 0 (i+1) 0 e else 234
def newGap (first : Bool) (a b : ℕ) := if first then a+b+2 else a+b

theorem ascend {q : List Fr} (hq : Cap q) (x c : ℕ) (first : Bool)
    {r w p i z d e} (hr : Red r (runLen first i) e w) (hs : Stack p i d z)
    (init : first = true → d = tag (i+1)) :
    Pays (up x nil r (p ++ q) c) x (r.keys ++ restKeys p)
      (117 * (c : ℤ) + w + credit first i e + z) := by
  cases hs
  case' last k s v h =>
    have hf := smallAll i 0 d e 0
    have hb := Black.join (k := k) hr h
    simp [restKeys]
    rcases hq with rfl | ⟨l,j,rfl⟩
    case' inl => refine ⟨nil,_,c+1,_,rfl,rfl,hb,?_⟩
    case' inr => refine ⟨node l j nil,_,c+2,_,rfl,rfl,hb,?_⟩
  case' push k s a f v p' z' hs rest =>
    cases rest
    case' last j t u ht =>
      have hb := Black.join (k := k) hr (Black.join (k := j) hs ht)
      have h := stop hq x (c+2) hb
      have hf := smallAll i a d e f
      simp [restKeys,up]
      apply h.weaken
    case' push j t b g u p'' z'' ht rest' =>
      have eq : runLen first i + newGap first a b = i+a+b+1+1 := by
        cases first <;> simp [runLen,newGap] <;> omega
      have h1 := Red.join (k := j) (a := b+1) hs ht (by omega)
      have h2 := Red.join (k := k) hr h1 eq
      have h := ascend hq x (c+2) false (i := i+a+b) h2 rest' (by simp)
      have hf := pairAll i a b d e f g
      simp [restKeys,up]
      simp [Tree.keys,credit] at h
      apply h.weaken
  all_goals cases first <;> simp_all [runLen,credit,newGap,small] <;> omega
termination_by p.length

theorem oneStep {x : ℕ} {xs : List ℕ} {t u : Tree} {w q}
    (sorted : (x :: xs).Pairwise (· < ·)) (keys : t.keys = x :: xs)
    (ht : Black t w) (hq : Cap q) (find : u.find x [] = t.find x q) :
    Pays (splay x u) x xs w := by
  cases ht with
  | empty => simp [Tree.keys] at keys
  | @join l r k h qd v y hl hr =>
    simp [Tree.keys] at keys
    by_cases ne : l = nil
    · subst l
      cases hl
      simp [Tree.keys] at keys
      obtain ⟨rfl,rfl⟩ := keys
      simp [splay,find,Tree.find]
      exact (stop hq k 0 hr).weaken (by simp [B,blackFee,Tree.keys])
    · have lt := smaller ne keys sorted
      obtain ⟨i,w',hu,hb⟩ := activate hl ne
      have hs := Stack.last (d := qd) (i := i) (k := k) hr
      obtain ⟨s,p,j,f,b,d,hf,he,hs',hp,hd⟩ := descend q sorted hu hs (by simpa [restKeys] using keys)
      have hal := ascend hq x 0 true (i := j) hs' hp (fun _ => rfl)
      rw [he] at hal
      simp at hf
      simp [splay,find,Tree.find,Nat.ne_of_lt lt,lt,hf]
      simp [credit] at hal
      have h0 : B (0+1) 0 ≤ 141 + B 0 0 := by decide
      apply hal.weaken
      rcases hb with ⟨rfl,rfl,rfl,_⟩ | ⟨rfl,rfl⟩ <;> omega

theorem scan (xs : List ℕ) (sorted : xs.Pairwise (· < ·)) {t u : Tree} {w q}
    (keys : t.keys = xs) (ht : Black t w) (hq : Cap q)
    (find : ∀ x ∈ xs, u.find x [] = t.find x q) :
    117 * (rot xs u : ℤ) ≤ w := by
  induction xs generalizing t u w q with
  | nil =>
    cases ht with
    | empty => simp [rot]
    | join => simp [Tree.keys] at keys
  | cons x xs ih =>
    obtain ⟨l,r,d,b,h,he,hr,hb⟩ := oneStep sorted keys ht hq (find x (by simp))
    obtain ⟨less,tail⟩ := List.pairwise_cons.mp sorted
    have next : ∀ y ∈ xs, (node l x r).find y [] = r.find y [R l x] := by
      intro y hy
      have lt := less y hy
      simp [Tree.find, Nat.ne_of_gt lt, Nat.not_lt_of_ge lt.le]
    have recBound := ih tail he hr (Or.inr ⟨l,x,rfl⟩) next
    rw [rot, h]
    simp only
    omega

theorem bound (n : ℕ) (t : Tree) (keys : t.keys = List.range n) :
    117 * rot (List.range n) t ≤ 581 * n := by
  obtain ⟨w,ht,hb⟩ := initial t
  have h := scan _ List.pairwise_lt_range keys ht (q := []) (u := t)
    (Or.inl rfl) (fun _ _ => rfl)
  rw [keys,List.length_range] at hb
  omega

end ScanBound

theorem OMA.solution : type_of% @OMA.S_splay_sequential_constant.main := by
  exact ⟨581, 117, 0, by decide, ScanBound.bound⟩
