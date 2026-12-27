import OMAReductions.R_oeis_a094087_R1_H1_R3_H2_R1

/-!
Credit: @mjkang-estrella

Richard Bean's conjecture on domination of square tori, https://oeis.org/A094087
Statement by Sudharsan Rajendiran, first reduction by @Hiphex.
The value 56 at side 16 is in the OEIS data. This certifies its lower bound,
the first finite case separated by @billylubanski at
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a094087.R1.H1.R3.H2.R1.lean .
See also the two-axis bound and its credits at
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a094087.R1.H1.R3.lean .

For any three successive row populations a,b,c we must have a + 3b + c ≥ 16.
Two potential functions on pairs exploit this inequality. The first forces
successive 3s on any board with at most 55 centers. The second charges
nonnegative costs to transitions, with a total budget of just five. The
kernel checks that all cyclic row profiles in this budget occur in the
table up to rotation and reflection. Each chosen orientation starts 4,3,3,4.

The two middle rows of such a block force both outer rows exactly. Enumerate
the middle rows up to a common column shift. Extend the block one row at a
time, adding only as many new bits to the forced mask as the profile permits.
At the seam enforce coverage in both directions. All bit operations and
finite searches below are checked by kernel reduction.
-/

open Finset
namespace Torus
abbrev Z := ZMod 16
abbrev Row := Finset Z

def Board (R : Z → Row) : Prop :=
  ∀ i j : Z, j ∈ R i ∨ j+1 ∈ R i ∨ j-1 ∈ R i ∨ j ∈ R (i-1) ∨ j ∈ R (i+1)

def shift (s : Row) (d : Z) : Row :=
  s.map (Equiv.addRight (-d)).toEmbedding

@[simp] lemma shifted {s : Row} {d j : Z} : j ∈ shift s d ↔ j+d ∈ s := by
  simp only [shift, mem_map, Equiv.coe_toEmbedding]
  exact ⟨by rintro ⟨x,h,rfl⟩; simpa, fun h => ⟨j+d,h,by simp⟩⟩

@[simp] lemma shift_card (s : Row) (d : Z) : (shift s d).card = s.card := card_map _

def gap (s t : Row) := (s ∪ (t ∪ (shift t 1 ∪ shift t (-1))))ᶜ

lemma sub {R : Z → Row} (h : Board R) (i : Z) :
    gap (R i) (R (i+1)) ⊆ R (i+2) := by
  intro j hj
  simp [gap, ← sub_eq_add_neg] at hj
  have hh := h (i+1) j
  rw [add_sub_cancel_right, show i+1+1=i+2 by ring] at hh
  tauto

lemma cover {R : Z → Row} (h : Board R) (i : Z) :
    16 ≤ (R i).card + 3*(R (i+1)).card + (R (i+2)).card := by
  let s := R i
  let t := R (i+1)
  have h1 := card_union_le (shift t 1) (shift t (-1))
  have h2 := card_union_le t (shift t 1 ∪ shift t (-1))
  have h3 := card_union_le s (t ∪ (shift t 1 ∪ shift t (-1)))
  have h4 : (gap s t).card ≤ (R (i+2)).card := card_le_card (sub h i)
  rw [gap, card_compl, ZMod.card] at h4
  rw [shift_card, shift_card] at h1
  change 16 ≤ s.card + 3*t.card + _
  omega

def cols (x : ℕ) : Row := univ.filter fun i : Z => x.testBit i.val
@[simp] lemma has {x : ℕ} {j : Z} : j ∈ cols x ↔ x.testBit j.val = true := by simp [cols]

def rot (x i : ℕ) : ℕ := (x >>> i ||| x <<< (16-i)) % 65536

lemma rot_cols (x : ℕ) (hx : x < 65536) (d : Z) :
    cols (rot x d.val) = shift (cols x) d := by
  ext j
  have hj := j.val_lt
  have hd := d.val_lt
  simp only [has, shifted, ZMod.val_add, rot, show (65536:ℕ) = 2^16 by decide,
    Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    decide_eq_true hj, Bool.true_and]
  by_cases h : j.val + d.val < 16
  · rw [Nat.mod_eq_of_lt h, decide_eq_false (show ¬j.val ≥ 16-d.val by omega)]
    simp [add_comm]
  · have he : x.testBit (d.val+j.val) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (n:=2) (by decide) (show 16 ≤ d.val+j.val by omega)))
    rw [he, decide_eq_true (show j.val ≥ 16-d.val by omega), Bool.true_and, Bool.false_or,
      show (j.val+d.val)%16 = j.val-(16-d.val) by omega]

def missing (x y : ℕ) :=
  65535 ^^^ (x ||| (y ||| (rot y 1 ||| rot y 15)))

lemma bounded {x y : ℕ} (hx : x < 65536) (hy : y < 65536) : missing x y < 65536 :=
  Nat.xor_lt_two_pow (n:=16) (by decide) (Nat.or_lt_two_pow hx (Nat.or_lt_two_pow hy
    (Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))))

lemma merge (x y : ℕ) : cols (x ||| y) = cols x ∪ cols y := by
  ext; simp [Nat.testBit_or]

lemma missing_eq (x y : ℕ) (hy : y < 65536) :
    cols (missing x y) = gap (cols x) (cols y) := by
  have hflip (a : ℕ) : cols (65535 ^^^ a) = (cols a)ᶜ := by
    ext i
    have ho : (65535:ℕ).testBit i.val = true := by
      have he : ∀ t : Fin 16, (65535:ℕ).testBit t = true := by decide
      exact he ⟨i.val, i.val_lt⟩
    simp [Nat.testBit_xor, ho]
  simp only [missing, hflip, merge, gap, ← rot_cols y hy, show (1:Z).val = 1 by decide,
    show (-1:Z).val = 15 by decide]

def choose : ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | 0, _+1 => []
  | n+1, k+1 => choose n (k+1) ++ (choose n k).map fun v => v ||| 2^n

lemma choose_rep (n : ℕ) (hn : n ≤ 16) (s : Row) (hs : ∀ i ∈ s, ZMod.val i < n) :
    ∃ x ∈ choose n s.card, x < 2^n ∧ cols x = s := by
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => (Nat.not_lt_zero _) (hs i hi)
    subst s
    exact ⟨0,by simp [choose],by decide,by ext; simp⟩
  | succ n ih =>
    have hh : (n : Z).val = n := (ZMod.val_natCast 16 n).trans (Nat.mod_eq_of_lt (by omega))
    have hl (i : Z) (hi : i ∈ s) (hne : i ≠ n) : i.val < n := by
      have hd : i.val ≠ n := fun e => hne (by rw [← e, ZMod.natCast_zmod_val])
      have := hs i hi
      omega
    by_cases h : (n : Z) ∈ s
    · obtain ⟨x,hx,hb,hc⟩ := ih (by omega) (s.erase n) (by
        intro i hi
        exact hl i (mem_erase.mp hi).2 (mem_erase.mp hi).1)
      refine ⟨x ||| 2^n, ?_, Nat.or_lt_two_pow (by rw [pow_succ]; omega) (by rw [pow_succ]; omega), ?_⟩
      · rw [← card_erase_add_one h]
        rw [choose]
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,hx,rfl⟩))
      · have he : cols (2^n) = {(n:Z)} := by
          ext i
          simp only [has, Nat.testBit_two_pow, decide_eq_true_eq, mem_singleton]
          exact ⟨fun e => by rw [e, ZMod.natCast_zmod_val], fun e => by rw [e,hh]⟩
        rw [merge,hc,he,union_singleton,insert_erase h]
    · obtain ⟨x,hx,hb,hc⟩ := ih (by omega) s (fun i hi => hl i hi (by rintro rfl; contradiction))
      refine ⟨x,?_,by rw [pow_succ]; omega,hc⟩
      generalize s.card = k at hx ⊢
      cases k with
      | zero => simpa [choose] using hx
      | succ k => rw [choose]; exact List.mem_append.mpr (.inl hx)

lemma rep (s : Row) : ∃ x ∈ choose 16 s.card, x < 65536 ∧ cols x = s :=
  choose_rep 16 le_rfl s fun i _ => i.val_lt

def cnt (x n : ℕ) := ∑ i ∈ range n, (x.testBit i).toNat
def small (x : ℕ) : ℕ := (95125173855764218123276304889944061997689682402263585766959741291920687686033329201817409157123347502415384089435969498586180241031507595463600295898153685276653211633572815512294064538494957912327413386667662218713394765509704508661031522276467630197481635010039778342554499416459730172574551513689147646224 >>> (4*x)) % 16
def size (x : ℕ) : ℕ := small (x % 256) + small (x >>> 8)

lemma small_count (x : ℕ) (h : x < 256) : small x = cnt x 8 := by
  have t : ∀ y : Fin 256, small y = cnt y 8 := by decide +kernel
  exact t ⟨x,h⟩

lemma size_card (x : ℕ) (hx : x < 65536) : size x = (cols x).card := by
  have hc : (cols x).card = cnt x 16 := by
    rw [cols, card_filter, cnt]
    refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt) ?_ ?_ ?_
    · intro i _ j _ e
      exact by simpa using congrArg (fun z : ℕ => (z : Z)) e
    · intro n hn
      exact ⟨n,mem_univ _,(ZMod.val_natCast 16 n).trans (Nat.mod_eq_of_lt (mem_range.mp hn))⟩
    · intro i _
      simp [Bool.toNat]
  have hu : x >>> 8 < 256 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [size, hc, small_count _ (Nat.mod_lt x (by decide)),small_count _ hu]
  change _ = cnt x (8+8)
  rw [cnt, cnt, cnt, sum_range_add]
  apply congrArg₂ Nat.add
  · refine sum_congr rfl ?_
    intro i hi
    rw [show (256:ℕ) = 2^8 by decide, Nat.testBit_mod_two_pow, decide_eq_true (mem_range.mp hi),
      Bool.true_and]
  · exact sum_congr rfl (fun i _ => by rw [Nat.testBit_shiftRight])

lemma unique {x y : ℕ} (hx : x < 65536) (hy : y < 65536) (he : cols x = cols y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16
  · have h : (i:Z) ∈ cols x ↔ (i:Z) ∈ cols y := by rw [he]
    rw [has, has, ZMod.val_natCast, Nat.mod_eq_of_lt hi] at h
    exact Bool.eq_iff_iff.mpr h
  · have ht := Nat.pow_le_pow_right (n:=2) (by decide) (show 16 ≤ i by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx ht),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy ht)]

def minimal (x : ℕ) := (List.range 16).all fun i => decide (x ≤ rot x i)

lemma rep_min (s : Row) : ∃ d : Z, ∃ x ∈ choose 16 s.card, x < 65536 ∧
    minimal x = true ∧ cols x = shift s d := by
  choose f hf using (fun d : Z => rep (shift s d))
  obtain ⟨d,_,hmin⟩ := exists_min_image univ f univ_nonempty
  refine ⟨d,f d,by simpa using (hf d).1,(hf d).2.1,List.all_eq_true.mpr ?_,(hf d).2.2⟩
  intro i hi
  have hr : rot (f d) i = f (d+i) := by
    refine unique (Nat.mod_lt _ (by decide)) (hf (d+i)).2.1 ?_
    have hv : (i:Z).val = i := (ZMod.val_natCast 16 i).trans (Nat.mod_eq_of_lt (List.mem_range.mp hi))
    rw [← show (i:Z).val = i from hv, rot_cols _ (hf d).2.1, (hf d).2.2,
      ZMod.natCast_zmod_val, (hf (d+i)).2.2]
    ext j
    simp [add_comm,add_left_comm]
  rw [hr]
  exact decide_eq_true (hmin _ (mem_univ _))

def trail (R : Z → Row) (i : Z) : ℕ → List ℕ
  | 0 => []
  | n+1 => (R i).card :: trail R (i+1) n

def walk (a b : ℕ) : List ℕ → ℕ → ℕ → Bool
  | [],x,y => !(missing x y ||| b == b)
  | k::ks,x,y =>
    let g := if ks.isEmpty then missing x y ||| a else missing x y
    let p := size g
    if k < p then true
    else if p == k then walk a b ks y g
    else (choose 16 (k-p)).all fun t => walk a b ks y (g ||| t)

lemma walk_bad {R : Z → Row} (h : Board R) (a b : ℕ) (ha : a < 65536) (hb : b < 65536)
    (n : ℕ) (i : Z) (x y : ℕ) (hx : x < 65536) (hy : y < 65536)
    (ex : cols x = R i) (ey : cols y = R (i+1))
    (ea : cols a ⊆ R (i+n+1)) (eb : cols b = R (i+n+2)) :
    walk a b (trail R (i+2) n) x y ≠ true := by
  induction n generalizing i x y with
  | zero =>
    have hs : cols (missing x y) ⊆ cols b := by
      rw [missing_eq _ _ hy, ex, ey, eb, Nat.cast_zero, add_zero]
      exact sub h i
    have he : (missing x y ||| b) = b :=
      unique (Nat.or_lt_two_pow (n:=16) (bounded hx hy) hb) hb (by rw [merge,union_eq_right.mpr hs])
    simp [trail, walk, he]
  | succ n ih =>
    let s := R (i+2)
    let g := if (trail R (i+2+1) n).isEmpty then missing x y ||| a else missing x y
    have bg : g < 65536 := by
      unfold g
      split
      · exact Nat.or_lt_two_pow (n:=16) (bounded hx hy) ha
      · exact bounded hx hy
    have hg : cols g ⊆ s := by
      have hs : cols (missing x y) ⊆ s := by rw [missing_eq _ _ hy,ex,ey]; exact sub h i
      unfold g
      split
      · rename_i ht
        cases n with
        | zero =>
          rw [merge]
          apply union_subset hs
          simpa [show i+1+1=i+2 by ring,s] using ea
        | succ n => simp [trail] at ht
      · exact hs
    have step (z : ℕ) (hz : z < 65536) (ez : cols z = s) :
        walk a b (trail R (i+2+1) n) y z ≠ true := by
      rw [show i+2+1=i+1+2 by ring]
      refine ih (i+1) y z hy hz ey (by rw [show i+1+1=i+2 by ring]; exact ez) ?_ ?_
      · rw [show i+1+n+1=i+(↑(n+1:ℕ))+1 by push_cast; ring]; exact ea
      · rw [show i+1+n+2=i+(↑(n+1:ℕ))+2 by push_cast; ring]; exact eb
    rw [trail,walk]
    change (if s.card < size g then true else if size g == s.card then
      walk a b (trail R (i+2+1) n) y g else (choose 16 (s.card-size g)).all
        fun t => walk a b (trail R (i+2+1) n) y (g ||| t)) ≠ true
    rw [size_card g bg,if_neg (not_lt.mpr (card_le_card hg))]
    split
    · rename_i he
      exact step g bg (eq_of_subset_of_card_le hg (eq_of_beq he).symm.le)
    · obtain ⟨t,ht,bt,et⟩ := rep (s \ cols g)
      rw [card_sdiff_of_subset hg] at ht
      intro hh
      apply step (g ||| t) (Nat.or_lt_two_pow (n:=16) bg bt)
      · rw [merge,et,union_sdiff_of_subset hg]
      · exact List.all_eq_true.mp hh t ht

def starts : List (ℕ × ℕ) :=
  ((choose 16 3).filter minimal).flatMap fun x =>
    ((choose 16 3).filter fun y =>
      (size (missing x y) == 4) && (size (missing y x) == 4)).map fun y => (x,y)

def test (ws : List ℕ) : Bool :=
  starts.all fun p =>
    let l := missing p.2 p.1
    let r := missing p.1 p.2
    walk (missing p.1 l) l ws p.2 r

lemma tight {R : Z → Row} (h : Board R) (i : Z) (hi : (R i).card = 3)
    (hj : (R (i+1)).card = 3) (hk : (R (i+2)).card = 4) :
    gap (R i) (R (i+1)) = R (i+2) := by
  let s := R i
  let t := R (i+1)
  apply eq_of_subset_of_card_le (sub h i)
  have h1 := card_union_le (shift t 1) (shift t (-1))
  have h2 := card_union_le t (shift t 1 ∪ shift t (-1))
  have h3 := card_union_le s (t ∪ (shift t 1 ∪ shift t (-1)))
  rw [shift_card, shift_card] at h1
  change _ ≤ (gap s t).card
  rw [gap,card_compl,ZMod.card]
  change s.card = 3 at hi
  change t.card = 3 at hj
  omega

lemma test_bad {R : Z → Row} (h : Board R) (i : Z)
    (hl : (R (i-1)).card = 4) (hx : (R i).card = 3)
    (hy : (R (i+1)).card = 3) (hr : (R (i+2)).card = 4) :
    test (trail R (i+3) 12) ≠ true := by
  obtain ⟨d,x,mx,bx,ex,cx⟩ := rep_min (R i)
  let S := fun j => shift (R j) d
  have hS : Board S := by
    intro a b
    simpa [S, sub_eq_add_neg,add_right_comm b d] using h a (b+d)
  obtain ⟨y,my,byy,cy⟩ := rep (S (i+1))
  have cr : cols (missing x y) = S (i+2) := by
    rw [missing_eq _ _ byy,cx,cy]
    exact tight hS i (by simp [S,hx]) (by simp [S,hy]) (by simp [S,hr])
  have cl : cols (missing y x) = S (i-1) := by
    let U := fun j => S (i+1-j)
    have hU : Board U := by
      intro a b
      have ht := hS (i+1-a) b
      rw [show i+1-a-1=i+1-(a+1) by ring,show i+1-a+1=i+1-(a-1) by ring] at ht
      unfold U
      tauto
    have ht := tight hU 0 (by simp [U,S,hy]) (by simp [U,S,hx])
      (by simp [U,S, show i+1-2=i-1 by ring,hl])
    rw [missing_eq _ _ bx,cy,cx]
    simpa [U,show i+1-2=i-1 by ring] using ht
  have hp : (x,y) ∈ starts := by
    rw [hx] at mx
    rw [show (S (i+1)).card = 3 by simp [S,hy]] at my
    exact List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨mx,ex⟩,List.mem_map.mpr
      ⟨y,List.mem_filter.mpr ⟨my,by
        simp [size_card _ (bounded bx byy), size_card _ (bounded byy bx), cr, cl, S,hr,hl]⟩,rfl⟩⟩
  have hl' : cols (missing x (missing y x)) ⊆ S (i+1+(12:ℕ)+1) := by
    rw [missing_eq _ _ (bounded byy bx),cx,cl]
    change gap (S i) (S (i-1)) ⊆ _
    intro j hj
    have he : i+1+(↑(12:ℕ):Z)+1=i-1-1 := by exact (by decide : ∀ a : Z, a+1+(↑(12:ℕ):Z)+1=a-1-1) i
    rw [he]
    have ht := hS (i-1) j
    rw [sub_add_cancel] at ht
    simp [gap, ← sub_eq_add_neg] at hj
    clear * - hj ht
    tauto
  have he : ∀ k n, trail S k n = trail R k n := by
    intro k n
    induction n generalizing k with
    | zero => rfl
    | succ n ih => rw [trail,trail,ih]; simp [S]
  intro hh
  have hh' := List.all_eq_true.mp hh (x,y) hp
  have hq := walk_bad hS _ _ (bounded bx (bounded byy bx)) (bounded byy bx) 12 (i+1) y _
    byy (bounded bx byy) cy (by rw [show i+1+1=i+2 by ring]; exact cr) hl'
    (by rw [show i+1+(↑(12:ℕ):Z)+2=i-1 by exact (by decide : ∀ a : Z, a+1+(↑(12:ℕ):Z)+2=a-1) i]; exact cl)
  rw [he,show i+1+2=i+3 by ring] at hq
  exact hq hh'


/-- One choice of origin and direction per cyclic row profile, following
the fixed initial four widths 4,3,3,4. -/
def book : List (List ℕ) := [
  [1,9,1,4,3,3,4,3,3,4,3,3],
  [2,6,2,4,2,6,2,4,3,3,4,3],
  [2,6,2,4,2,6,2,4,3,4,3,3],
  [2,6,2,4,3,3,4,3,3,4,3,3],
  [2,6,2,4,3,3,4,3,3,4,3,4],
  [2,6,2,4,3,3,4,3,3,4,4,3],
  [2,6,2,4,3,3,4,3,3,5,3,3],
  [2,6,2,4,3,3,4,3,4,2,6,2],
  [2,6,2,4,3,3,4,3,4,3,3,4],
  [2,6,2,4,3,3,4,3,4,3,4,3],
  [2,6,2,4,3,3,5,3,3,4,3,3],
  [2,6,2,4,3,4,2,6,2,4,3,3],
  [2,6,2,4,3,4,3,3,4,3,3,4],
  [2,6,2,4,3,4,3,3,4,3,4,3],
  [2,6,2,4,3,4,3,3,4,4,3,3],
  [2,6,2,4,3,4,3,4,3,3,4,3],
  [2,6,2,4,3,4,3,4,3,4,3,3],
  [2,6,2,4,3,4,4,3,3,4,3,3],
  [2,6,2,4,4,3,3,4,3,3,4,3],
  [2,6,2,4,4,3,3,4,3,4,3,3],
  [2,6,2,4,4,3,4,3,3,4,3,3],
  [3,3,4,2,6,2,5,3,3,4,3,3],
  [3,3,4,2,6,3,3,4,3,3,4,3],
  [3,3,4,2,6,3,3,4,3,4,3,3],
  [3,3,4,2,6,3,4,3,3,4,3,3],
  [3,3,4,2,7,2,4,3,3,4,3,3],
  [3,3,4,3,3,4,3,3,4,3,3,4],
  [3,3,4,3,3,4,3,3,4,3,3,5],
  [3,3,4,3,3,4,3,3,4,3,4,3],
  [3,3,4,3,3,4,3,3,4,3,4,4],
  [3,3,4,3,3,4,3,3,4,3,5,3],
  [3,3,4,3,3,4,3,3,4,4,3,4],
  [3,3,4,3,3,4,3,3,5,2,5,3],
  [3,3,4,3,3,4,3,3,5,3,3,4],
  [3,3,4,3,3,4,3,3,5,3,4,3],
  [3,3,4,3,3,4,3,4,2,6,2,4],
  [3,3,4,3,3,4,3,4,2,6,3,3],
  [3,3,4,3,3,4,3,4,3,3,4,3],
  [3,3,4,3,3,4,3,4,3,3,4,4],
  [3,3,4,3,3,4,3,4,3,3,5,3],
  [3,3,4,3,3,4,3,4,3,4,3,4],
  [3,3,4,3,3,4,3,4,3,4,4,3],
  [3,3,4,3,3,4,4,3,3,4,3,4],
  [3,3,4,3,3,4,4,3,3,4,4,3],
  [3,3,4,3,3,5,2,5,2,5,3,3],
  [3,3,4,3,3,5,2,5,3,3,4,3],
  [3,3,4,3,3,5,3,3,4,3,4,3],
  [3,3,4,3,4,2,6,2,4,3,4,3],
  [3,3,4,3,4,3,3,4,2,6,3,3],
  [3,3,4,3,4,3,3,4,3,3,4,3],
  [3,3,4,3,4,3,3,4,3,3,4,4],
  [3,3,4,3,4,3,3,4,3,3,5,3],
  [3,3,4,3,4,3,3,4,3,4,3,4],
  [3,3,4,3,4,3,3,4,3,4,4,3],
  [3,3,4,3,4,3,3,5,3,3,4,3],
  [3,3,4,3,4,3,4,3,3,4,3,4],
  [3,3,4,3,4,3,4,3,3,4,4,3],
  [3,3,4,3,4,3,4,3,4,3,4,3],
  [3,3,4,4,3,3,4,3,3,4,3,4],
  [3,3,4,4,3,3,4,3,3,5,3,3],
  [3,3,4,4,3,3,4,3,4,3,3,4],
  [3,3,4,4,3,3,4,3,4,3,4,3],
  [3,3,5,2,5,3,3,4,3,3,4,3],
  [3,3,5,3,3,4,3,3,4,3,4,3],
  [3,4,2,6,2,4,3,4,3,3,4,3],
  [3,4,3,3,4,3,3,4,3,3,5,3],
  [3,4,3,3,4,3,3,4,3,4,3,4],
  [3,4,3,3,4,3,3,4,4,3,3,4],
  [3,4,3,3,4,3,3,5,3,3,4,3],
  [3,4,3,3,4,3,4,3,3,4,3,4],
  [3,4,3,3,4,3,4,3,4,3,3,4],
  [3,4,3,3,4,3,4,3,4,3,4,3],
  [3,4,3,4,3,3,4,3,4,3,4,3]]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 12000 in
theorem tested : book.all test = true := by decide +kernel

def Occurs (s : List ℕ) : Prop := ∃ (R : Z → Row) (i : Z), Board R ∧ trail R i 16 = s

lemma trail_len (R : Z → Row) (i : Z) (n : ℕ) : (trail R i n).length = n := by
  induction n generalizing i <;> simp_all [trail]

lemma trail_get (R : Z → Row) (i : Z) (n k : ℕ) (h : k < (trail R i n).length) :
    (trail R i n)[k] = (R (i+k)).card := by
  induction n generalizing i k with
  | zero => simp [trail] at h
  | succ n ih =>
    cases k with
    | zero => simp [trail]
    | succ k =>
      simp only [trail,List.getElem_cons_succ]
      rw [ih, Nat.cast_succ, show i+1+k=i+((k:Z)+1) by ring]

lemma turning {s : List ℕ} (h : Occurs s) (n : ℕ) : Occurs (s.rotate n) := by
  obtain ⟨R,i,hR,rfl⟩ := h
  refine ⟨R,i+n,hR,List.ext_getElem (by simp [trail_len]) ?_⟩
  intro k h1 h2
  rw [List.getElem_rotate, trail_get, trail_get]
  congr 2
  rw [trail_len, ZMod.natCast_mod, Nat.cast_add]
  ring

lemma reflecting {s : List ℕ} (h : Occurs s) : Occurs s.reverse := by
  obtain ⟨R,i,hR,rfl⟩ := h
  let S := fun j => R (i+15-j)
  have hS : Board S := by
    intro a b
    have ht := hR (i+15-a) b
    rw [show i+15-a-1=i+15-(a+1) by ring,show i+15-a+1=i+15-(a-1) by ring] at ht
    unfold S
    tauto
  refine ⟨S,0,hS,List.ext_getElem (by simp [trail_len]) ?_⟩
  intro k h1 h2
  rw [List.getElem_reverse, trail_get, trail_get, zero_add]
  rw [trail_len] at h1
  unfold S
  congr 2
  rw [trail_len, show 16-1-k=15-k by omega,Nat.cast_sub (by omega)]
  push_cast
  ring

def listed : List ℕ → Bool
  | a::b::c::d::u => if a=4 ∧ b=3 ∧ c=3 ∧ d=4 then book.contains u else false
  | _ => false

lemma unlisted {s : List ℕ} (h : Occurs s) : listed s ≠ true := by
  obtain ⟨R,i,hR,rfl⟩ := h
  let v := trail R (i+1+1+1+1) 12
  change listed ((R i).card :: (R (i+1)).card :: (R (i+1+1)).card ::
    (R (i+1+1+1)).card :: v) ≠ true
  rw [listed]
  split
  · rename_i hh0
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hh0
    intro e
    have hh := List.all_eq_true.mp tested v (List.contains_iff_mem.mp e)
    have ht := test_bad hR (i+1) (by simpa using h₁) h₂ h₃
      (by rw [show i+1+2=i+1+1+1 by ring]; exact h₄)
    rw [show i+1+3=i+1+1+1+1 by ring] at ht
    exact ht hh
  · decide

def rejects (s : List ℕ) : Bool :=
  (List.range 16).any fun n => listed (s.rotate n) || listed (s.reverse.rotate n)

lemma possible {s : List ℕ} (h : Occurs s) : rejects s ≠ true := by
  intro e
  obtain ⟨n,_,hh⟩ := List.any_eq_true.mp e
  exact (Bool.or_eq_true_iff.mp hh).elim (unlisted (turning h n)) (unlisted (turning (reflecting h) n))
def charge (a b : ℕ) : ℕ := (625131628446430888336102179701187389214265025988562240260379442443107972564182748188727559147069706457033181240084407129602503232587439716902453938423134148112114068512073367013802303216971876516744041327346100875025300665099780053766349144379275999641325023734513874533322565561111178458148005386811359943631271720924726716721985637891259958547055285715913045591924913678478163851402877882650430761416433025530491021663990861342441472 >>> (5*(17*a+b))) % 32
def aux (a b : ℕ) : ℕ := (437690298060884925716313607889993253006896663377960536511232757239984038727042039759061296159810202619229272141834241999283806350198619371227511090254082550156446823474934371498619591914982337785249071285896430866505482306295924284136940600353931630448358001440822814568507036809018224512832712586877430289987162342786127418730713757564054059926466219342348058800694365936617107574545203108112562431105058851695011587413224081462427648 >>> (5*(17*a+b))) % 32

set_option maxHeartbeats 2000000 in
theorem charges (a b c : ℕ) (ha : a ≤ 16) (hb : b ≤ 16) (hc : c ≤ 16)
    (h : 16 ≤ a+3*b+c) :
    10 + charge b c ≤ 3*c + charge a b ∧
    ((b = 3 ∧ c = 3) ∨ 7 + aux b c ≤ 2*c + aux a b) := by
  have e : ∀ a b c : Fin 17, 16 ≤ a.val+3*b.val+c.val →
      10 + charge b c ≤ 3*c.val + charge a b ∧
      ((b.val = 3 ∧ c.val = 3) ∨ 7 + aux b c ≤ 2*c.val + aux a b) := by decide +kernel
  exact e ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ h

lemma le16 (s : Row) : s.card ≤ 16 := by simpa [ZMod.card] using card_le_univ s

lemma adjacent (R : Z → Row) (h : Board R) (hb : ∑ i, (R i).card ≤ 55) :
    ∃ i, (R i).card = 3 ∧ (R (i+1)).card = 3 := by
  by_contra! hn
  let f := fun i => (R i).card
  let q := fun i => aux (f i) (f (i+1))
  have he (i : Z) : 7 + q (i+1) ≤ 2*f (i+2) + q i := by
    have hh := (charges _ _ _ (le16 _) (le16 _) (le16 _) (cover h i)).2
    have hx : ¬ ((R (i+1)).card = 3 ∧ (R (i+2)).card = 3) := by
      rw [show i+2=i+1+1 by ring]
      exact fun ht => hn _ ht.1 ht.2
    simpa only [q, f, show i+1+1=i+2 by ring] using hh.resolve_left hx
  have hsum := sum_le_sum (s:=univ) (fun i _ => he i)
  have hs (g : Z → ℕ) (d : Z) : ∑ i, g (i+d) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight d) g
  rw [sum_add_distrib, sum_const, card_univ,ZMod.card,hs q, sum_add_distrib,← mul_sum, hs f] at hsum
  change ∑ i, f i ≤ 55 at hb
  norm_num at hsum
  omega

def check : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0,a,b,_,seen => !(a == 3 && b == 3) || rejects seen
  | n+1,a,b,k,seen =>
    (List.range 17).all fun c =>
      let lhs := 10 + charge b c
      let rhs := 3*c + charge a b
      if 16 ≤ a+3*b+c ∧ rhs ≤ lhs+k
      then check n b c (lhs+k-rhs) (seen ++ [c])
      else true

lemma lower {R : Z → Row} (h : Board R) (i : Z) (n : ℕ)
    (cl : (R (i+n)).card = 3) (cr : (R (i+n+1)).card = 3) :
    10*n + charge 3 3 ≤ 3*(trail R (i+2) n).sum + charge (R i).card (R (i+1)).card := by
  induction n generalizing i with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at cl cr
    simp [cl,cr,trail]
  | succ n ih =>
    rw [show i+↑(n+1:ℕ)=i+1+n by push_cast; ring] at cl cr
    have ht := ih (i+1) cl cr
    rw [show i+1+1=i+2 by ring] at ht
    have := (charges _ _ _ (le16 _) (le16 _) (le16 _) (cover h i)).1
    rw [trail,show i+2+1=i+1+2 by ring,List.sum_cons]
    omega

lemma check_sound {R : Z → Row} (h : Board R) (i : Z) (n k : ℕ) (seen : List ℕ)
    (cl : (R (i+n)).card = 3) (cr : (R (i+n+1)).card = 3)
    (occ : Occurs (seen ++ trail R (i+2) n))
    (budget : 3*(trail R (i+2) n).sum + charge (R i).card (R (i+1)).card ≤
      10*n + k + charge 3 3) :
    check n (R i).card (R (i+1)).card k seen ≠ true := by
  induction n generalizing i k seen with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at cl cr
    simp only [trail,List.append_nil] at occ
    simpa [check,cl,cr] using possible occ
  | succ n ih =>
    intro e
    let a := (R i).card
    let b := (R (i+1)).card
    let c := (R (i+2)).card
    rw [check] at e
    have hh := List.all_eq_true.mp e c (List.mem_range.mpr (Nat.lt_succ_of_le (le16 _)))
    have hcost : 10 + charge b c ≤ 3*c + charge a b :=
      (charges _ _ _ (le16 _) (le16 _) (le16 _) (cover h i)).1
    have e1 : i+↑(n+1:ℕ)=i+1+n := by push_cast; ring
    have e2 : i+2+1=i+1+2 := by ring
    rw [e1] at cl cr
    rw [trail,e2,List.sum_cons] at budget
    rw [trail,e2] at occ
    have bound : 3*c + charge a b ≤ 10 + charge b c + k := by
      have ht := lower h (i+1) n cl cr
      rw [show i+1+1=i+2 by ring] at ht
      unfold c b a
      omega
    rw [if_pos (And.intro (show 16 ≤ a+3*b+c from cover h i) bound)] at hh
    apply ih (i+1) (10+charge b c+k-(3*c+charge a b)) (seen ++ [c]) cl cr
    · simpa [c] using occ
    · rw [show i+1+1=i+2 by ring]
      unfold c b a at *
      omega
    · rw [show i+1+1=i+2 by ring]
      exact hh

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16000 in
lemma complete : check 16 3 3 5 [] = true := by decide +kernel

lemma trail_sum (R : Z → Row) (i : Z) : (trail R i 16).sum = ∑ j, (R j).card := by
  have ht (n : ℕ) (j : Z) :
      (trail R j n).sum = ∑ k ∈ range n, (R (j+k)).card := by
    induction n generalizing j with
    | zero => simp [trail]
    | succ n ih =>
      rw [trail,List.sum_cons,ih,sum_range_succ']
      simp [add_comm,add_left_comm]
  rw [ht,← Equiv.sum_comp (Equiv.addLeft i) (fun j => (R j).card)]
  refine sum_bij' (fun a _ => (a : Z)) (fun b _ => b.val)
    (fun _ _ => mem_univ _) (fun b _ => mem_range.mpr b.val_lt)
    (fun a ha => (ZMod.val_natCast 16 a).trans (Nat.mod_eq_of_lt (mem_range.mp ha)))
    (fun b _ => ZMod.natCast_zmod_val b) (fun _ _ => rfl)

lemma theorem16 (R : Z → Row) (h : Board R) : 56 ≤ ∑ j, (R j).card := by
  by_contra! hs
  obtain ⟨i,hi,hj⟩ := adjacent R h (by omega)
  have hh := check_sound h i 16 5 []
    (by simpa [show (16:Z) = 0 by decide] using hi) (by simpa [show (16:Z) = 0 by decide] using hj)
    (by exact ⟨R,i+2,h,rfl⟩)
    (by rw [trail_sum,hi,hj]; omega)
  rw [hi,hj] at hh
  exact hh complete

end Torus

open OMA.S_oeis_a094087 Torus

theorem OMA.solution : OMA.R_oeis_a094087_R1_H1_R3_H2_R1.H1 := by
  intro D hD
  let R (i : Z) : Row := univ.filter fun j => (i,j) ∈ D
  have hm (i j : Z) : j ∈ R i ↔ (i,j) ∈ D := by simp [R]
  have h : Board R := by
    intro i j
    simp only [hm]
    obtain ⟨⟨x,y⟩,hp,hp'⟩ := hD (i,j)
    simp only [Adj,Prod.mk.injEq] at hp'
    rcases hp' with (⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩) <;> tauto
  refine (theorem16 R h).trans ?_
  have e := sum_card_fiberwise_eq_card_filter D (univ : Finset Z) Prod.fst
  simp only [mem_univ,filter_true] at e
  refine le_trans (sum_le_sum (fun i _ => ?_)) e.le
  exact card_le_card_of_injOn (fun j => (i,j))
    (fun j hj => mem_filter.mpr ⟨(hm i j).mp hj,rfl⟩)
    (fun _ _ _ _ eq => (Prod.mk.inj eq).2)
