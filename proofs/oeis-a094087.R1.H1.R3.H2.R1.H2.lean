import OMAReductions.R_oeis_a094087_R1_H1_R3_H2_R1

/-!
Credit: @mjkang-estrella

Richard Bean's conjecture on domination of square tori, https://oeis.org/A094087
Statement by Sudharsan Rajendiran, first reduction by @Hiphex.
The value 95 at side 21 is in the OEIS data. This certifies its lower bound,
the second finite case separated by @billylubanski at
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a094087.R1.H1.R3.H2.R1.lean .
See also the two-axis bound and its credits at
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a094087.R1.H1.R3.lean .

This extends our method for the 16 by 16 case
https://lefttosolve.com/p/oeis-a094087.R1.H1.R3.H2.R1.H1 .
The simple profile enumeration used there grows very rapidly. Instead,
use a six-state suffix test on the cyclic row counts. Pay 2c-9 on visiting
a row of population c. The potential charge, minimized over active states,
proves that a negative total forces consecutive counts 5,4,4,5 with
3u+v ≤ 19 on either side (u,v are the next two counts going outwards).

The middle two rows determine the outer two and force some centers in
the next rows too. Monotonicity of the minimum possible 3u+v cuts the
list down to twelve ordered pairs of middle rows up to column rotation.
For each pair we rule out a cover separately, using reflection for three.

The certificates are branching trees on individual cells. At each leaf
weight the 441 vertices by nonnegative integers. Each permitted center
sees at most cap weight, reduced to zero for a center already forced.
Total weight plus cap times the number forced exceeds 94 times cap, so
double counting rules out that leaf. The weights were found by linear
programming and rounding. Each leaf stores the field width n and a packed
table in row-major order, least significant first, with cap = 2^n - 1.
All coverage inequalities, potentials and finite searches are checked by
the kernel. No external solver is needed for verification.
-/

open Finset
namespace Atlas
abbrev Z := ZMod 21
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
    21 ≤ (R i).card + 3*(R (i+1)).card + (R (i+2)).card := by
  let s := R i
  let t := R (i+1)
  have h1 := card_union_le (shift t 1) (shift t (-1))
  have h2 := card_union_le t (shift t 1 ∪ shift t (-1))
  have h3 := card_union_le s (t ∪ (shift t 1 ∪ shift t (-1)))
  have h4 : (gap s t).card ≤ (R (i+2)).card := card_le_card (sub h i)
  rw [gap, card_compl, ZMod.card] at h4
  rw [shift_card, shift_card] at h1
  change 21 ≤ s.card + 3*t.card + _
  omega

def cols (x : ℕ) : Row := univ.filter fun i : Z => x.testBit i.val
@[simp] lemma has {x : ℕ} {j : Z} : j ∈ cols x ↔ x.testBit j.val = true := by simp [cols]

def rot (x i : ℕ) : ℕ := (x >>> i ||| x <<< (21-i)) % 2097152

lemma rot_cols (x : ℕ) (hx : x < 2097152) (d : Z) :
    cols (rot x d.val) = shift (cols x) d := by
  ext j
  have hj := j.val_lt
  have hd := d.val_lt
  simp only [has, shifted, ZMod.val_add, rot, show (2097152:ℕ) = 2^21 by decide,
    Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    decide_eq_true hj, Bool.true_and]
  by_cases h : j.val + d.val < 21
  · rw [Nat.mod_eq_of_lt h, decide_eq_false (show ¬j.val ≥ 21-d.val by omega)]
    simp [add_comm]
  · have he : x.testBit (d.val+j.val) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (n:=2) (by decide) (show 21 ≤ d.val+j.val by omega)))
    rw [he, decide_eq_true (show j.val ≥ 21-d.val by omega), Bool.true_and, Bool.false_or,
      show (j.val+d.val)%21 = j.val-(21-d.val) by omega]

def missing (x y : ℕ) :=
  2097151 ^^^ (x ||| (y ||| (rot y 1 ||| rot y 20)))

lemma bounded {x y : ℕ} (hx : x < 2097152) (hy : y < 2097152) : missing x y < 2097152 :=
  Nat.xor_lt_two_pow (n:=21) (by decide) (Nat.or_lt_two_pow hx (Nat.or_lt_two_pow hy
    (Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)))))

lemma merge (x y : ℕ) : cols (x ||| y) = cols x ∪ cols y := by
  ext; simp [Nat.testBit_or]

lemma missing_eq (x y : ℕ) (hy : y < 2097152) :
    cols (missing x y) = gap (cols x) (cols y) := by
  have hflip (a : ℕ) : cols (2097151 ^^^ a) = (cols a)ᶜ := by
    ext i
    have ho : (2097151:ℕ).testBit i.val = true := by
      have he : ∀ t : Fin 21, (2097151:ℕ).testBit t = true := by decide
      exact he ⟨i.val, i.val_lt⟩
    simp [Nat.testBit_xor, ho]
  simp only [missing, hflip, merge, gap, ← rot_cols y hy, show (1:Z).val = 1 by decide,
    show (-1:Z).val = 20 by decide]

def choose : ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | 0, _+1 => []
  | n+1, k+1 => choose n (k+1) ++ (choose n k).map fun v => v ||| 2^n

lemma choose_rep (n : ℕ) (hn : n ≤ 21) (s : Row) (hs : ∀ i ∈ s, ZMod.val i < n) :
    ∃ x ∈ choose n s.card, x < 2^n ∧ cols x = s := by
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => (Nat.not_lt_zero _) (hs i hi)
    subst s
    exact ⟨0,by simp [choose],by decide,by ext; simp⟩
  | succ n ih =>
    have hh : (n : Z).val = n := (ZMod.val_natCast 21 n).trans (Nat.mod_eq_of_lt (by omega))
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

lemma rep (s : Row) : ∃ x ∈ choose 21 s.card, x < 2097152 ∧ cols x = s :=
  choose_rep 21 le_rfl s fun i _ => i.val_lt

def cnt (x n : ℕ) := ∑ i ∈ range n, (x.testBit i).toNat
def small (x : ℕ) : ℕ := (6200905725313299744266893093789502126063071545881165772838446113976729779337224604478033454164508541879741555464632174598044869083865094223170395258822928 >>> (4*x)) % 16
def size (x : ℕ) : ℕ := small (x % 128) + small ((x >>> 7) % 128) + small (x >>> 14)

lemma small_count (x : ℕ) (h : x < 128) : small x = cnt x 7 := by
  have t : ∀ y : Fin 128, small y = cnt y 7 := by decide +kernel
  exact t ⟨x,h⟩

lemma cnt_split (x k : ℕ) : cnt x (7+k) = small (x % 128) + cnt (x >>> 7) k := by
  rw [small_count _ (Nat.mod_lt _ (by decide)),cnt,cnt,cnt,sum_range_add]
  apply congrArg₂ Nat.add
  · refine sum_congr rfl ?_
    intro i hi
    rw [show (128:ℕ) = 2^7 by decide,Nat.testBit_mod_two_pow,decide_eq_true (mem_range.mp hi),Bool.true_and]
  · exact sum_congr rfl (fun i _ => by rw [Nat.testBit_shiftRight])

lemma size_card (x : ℕ) (hx : x < 2097152) : size x = (cols x).card := by
  have hc : (cols x).card = cnt x 21 := by
    rw [cols, card_filter, cnt]
    refine sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.val_lt) ?_ ?_ ?_
    · intro i _ j _ e
      exact by simpa using congrArg (fun z : ℕ => (z : Z)) e
    · intro n hn
      exact ⟨n,mem_univ _,(ZMod.val_natCast 21 n).trans (Nat.mod_eq_of_lt (mem_range.mp hn))⟩
    · intro i _
      simp [Bool.toNat]

  have hu : x >>> 14 < 128 := by rw [Nat.shiftRight_eq_div_pow]; omega
  rw [hc,show (21:ℕ)=7+(7+7) by decide,cnt_split,cnt_split,← Nat.shiftRight_add]
  rw [size,small_count _ hu,add_assoc]

lemma unique {x y : ℕ} (hx : x < 2097152) (hy : y < 2097152) (he : cols x = cols y) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 21
  · have h : (i:Z) ∈ cols x ↔ (i:Z) ∈ cols y := by rw [he]
    rw [has, has, ZMod.val_natCast, Nat.mod_eq_of_lt hi] at h
    exact Bool.eq_iff_iff.mpr h
  · have ht := Nat.pow_le_pow_right (n:=2) (by decide) (show 21 ≤ i by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx ht),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy ht)]

def minimal (x : ℕ) := (List.range 21).all fun i => decide (x ≤ rot x i)

lemma rep_min (s : Row) : ∃ d : Z, ∃ x ∈ choose 21 s.card, x < 2097152 ∧
    minimal x = true ∧ cols x = shift s d := by
  choose f hf using (fun d : Z => rep (shift s d))
  obtain ⟨d,_,hmin⟩ := exists_min_image univ f univ_nonempty
  refine ⟨d,f d,by simpa using (hf d).1,(hf d).2.1,List.all_eq_true.mpr ?_,(hf d).2.2⟩
  intro i hi
  have hr : rot (f d) i = f (d+i) := by
    refine unique (Nat.mod_lt _ (by decide)) (hf (d+i)).2.1 ?_
    have hv : (i:Z).val = i := (ZMod.val_natCast 21 i).trans (Nat.mod_eq_of_lt (List.mem_range.mp hi))
    rw [← show (i:Z).val = i from hv, rot_cols _ (hf d).2.1, (hf d).2.2,
      ZMod.natCast_zmod_val, (hf (d+i)).2.2]
    ext j
    simp [add_comm,add_left_comm]
  rw [hr]
  exact decide_eq_true (hmin _ (mem_univ _))

/-- Six states of a suffix test. A negative average of 2c-9 forces an
occurrence of 5,4,4,5 with low pressure on both outer rows. -/
def charge (a b q : ℕ) :=
  ((0x942107bdee6b58c5a9494a5294a650841ef7b9ad6316a525294a527942107bdee6b58c5a9494a52949a50841ef7b9ad6316a525294a526942107bdee6b58c5a9494a52939a50841ef7b9ad6316a525294a4c6942107bdee6b58c5a9494a52931a50841ef7b9ad6316a525294a0c5942107bdee6b58c5a9494a52730e50841ef7b9ad6316a5252949cc2942107bdee6b58c5a9494a50728650841ef7b9ad6316a5252939c60942107bdee6b58c5a9494a4e610250841ef7b9ad6316a5252839420942107bdee6b58c5a9494a0e300250841ef7b9ad6316a5252830800942107bdee6b58c5a9494a0a100250841ef7b9ad6316a5252718000942107bdee6b58c5a9494984000250841ef7b9ad6316a5252508000942107bdee6b58c5a94938c0000250841ef7b9ad6316a524c200000 >>> (5*(a*22+b))) % 32) -
    (if q = 1 then if 2 ≤ a ∧ a ≤ 5 then 1 else 0
      else if q = 2 ∨ q = 3 then 1 else if q = 4 then 2
      else if q = 5 then if b = 2 ∨ b = 5 then 1 else if b = 3 ∨ b = 4 then 5 else 0
      else 0)

def valid (a b q : ℕ) : Prop :=
  q=0 ∨ (q=1 ∧ b=5 ∧ a≤6) ∨ (q=2 ∧ a=5 ∧ b=4) ∨
  (q=3 ∧ a=4 ∧ b=4) ∨ (q=4 ∧ a=4 ∧ b=5) ∨ (q=5 ∧ a=5)

instance (a b q : ℕ) : Decidable (valid a b q) := by unfold valid; infer_instance

def step (a b c q : ℕ) : ℕ :=
  if q=4 then 5 else if q=3 ∧ c=5 then 4 else if q=2 ∧ c=4 then 3
  else if q=1 ∧ c=4 then 2 else if c=5 ∧ a+3*b≤19 then 1 else 0

set_option maxHeartbeats 10000000 in
lemma pay (a b c q : ℕ) (ha : a ≤ 21) (hb : b ≤ 21) (hc : c ≤ 21)
    (h : valid a b q) (hg : 21 ≤ a+3*b+c) (hn : q=5 → 19 < 3*b+c) :
    9 + charge b c (step a b c q) ≤ 2*c + charge a b q := by
  have hq : q < 6 := by unfold valid at h; omega
  have he : ∀ q : Fin 6, ∀ a b : Fin 22, valid a b q → ∀ c : Fin 22,
      21 ≤ a.val+3*b.val+c.val → (q.val=5 → 19 < 3*b.val+c.val) →
      9 + charge b c (step a b c q) ≤ 2*c.val + charge a b q := by decide +kernel
  exact he ⟨q,hq⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ h ⟨c,by omega⟩ hg hn

def A1 (f : Z → ℕ) (i : Z) := f i = 5 ∧ f (i-1-1) + 3*f (i-1) ≤ 19
def A2 (f : Z → ℕ) (i : Z) := f i = 4 ∧ A1 f (i-1)
def A3 (f : Z → ℕ) (i : Z) := f i = 4 ∧ A2 f (i-1)
def A4 (f : Z → ℕ) (i : Z) := f i = 5 ∧ A3 f (i-1)

def active (f : Z → ℕ) (i : Z) (q : ℕ) : Prop :=
  q=0 ∨ (q=1 ∧ A1 f i) ∨ (q=2 ∧ A2 f i) ∨
  (q=3 ∧ A3 f i) ∨ (q=4 ∧ A4 f i) ∨ (q=5 ∧ A4 f (i-1))

lemma okay {f : Z → ℕ} {i : Z} {q : ℕ} (h : active f i q) :
    valid (f (i-1)) (f i) q := by
  rcases h with h|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact .inl h
  · exact .inr (.inl ⟨rfl,h.1,by have := h.2; omega⟩)
  · exact .inr (.inr (.inl ⟨rfl,h.2.1,h.1⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl,h.2.1,h.1⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨rfl,h.2.1,h.1⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨rfl,h.1⟩))))

lemma follow {f : Z → ℕ} {i : Z} {q : ℕ} (h : active f i q) :
    active f (i+1) (step (f (i-1)) (f i) (f (i+1)) q) := by
  unfold step
  split
  · next he => exact .inr (.inr (.inr (.inr (.inr ⟨rfl, by simpa [active,he] using h⟩))))
  split
  · next he =>
      have ha : A3 f i := by simpa [active,he.1] using h
      exact .inr (.inr (.inr (.inr (.inl ⟨rfl,he.2,by simpa only [add_sub_cancel_right] using ha⟩))))
  split
  · next he =>
      have ha : A2 f i := by simpa [active,he.1] using h
      exact .inr (.inr (.inr (.inl ⟨rfl,he.2,by simpa only [add_sub_cancel_right] using ha⟩)))
  split
  · next he =>
      have ha : A1 f i := by simpa [active,he.1] using h
      exact .inr (.inr (.inl ⟨rfl,he.2,by simpa only [add_sub_cancel_right] using ha⟩))
  split
  · next he =>
      exact .inr (.inl ⟨rfl,he.1,by simpa only [add_sub_cancel_right] using he.2⟩)
  · exact .inl rfl

lemma anchor (R : Z → Row) (h : Board R) (hb : (∑ i, (R i).card) ≤ 94) :
    ∃ i, A4 (fun j => (R j).card) (i-1) ∧ 3*(R i).card+(R (i+1)).card ≤ 19 := by
  classical
  let f := fun i => (R i).card
  have hf (i : Z) : f i ≤ 21 := by simpa [ZMod.card] using card_le_univ (R i)
  let score (i : Z) (q : ℕ) := charge (f (i-1)) (f i) q
  let states (i : Z) := (range 6).filter (active f i)
  have nz (i : Z) : (states i).Nonempty :=
    ⟨0,mem_filter.mpr ⟨mem_range.mpr (by decide),Or.inl rfl⟩⟩
  choose q hq best using (fun i => exists_min_image (states i) (score i) (nz i))
  let g := fun i => score i (q i)
  by_contra! hn
  have hi (i : Z) : 9 + g (i+1) ≤ 2*f (i+1) + g i := by
    have ht := (mem_filter.mp (hq i)).2
    have ha := follow ht
    have hk : step (f (i-1)) (f i) (f (i+1)) (q i) < 6 := by unfold step; split_ifs <;> decide
    have hw := best (i+1) _ (mem_filter.mpr ⟨mem_range.mpr hk,ha⟩)
    have hh : 21 ≤ f (i-1)+3*f i+f (i+1) := by
      simpa only [sub_add_cancel,show i-1+2=i+1 by ring] using cover h (i-1)
    have hu : q i = 5 → 19 < 3*f i + f (i+1) := by
      intro he
      exact hn i (by simpa [active,he] using ht)
    have hp := pay _ _ _ _ (hf _) (hf _) (hf _) (okay ht) hh hu
    simp only [g,score,add_sub_cancel_right] at hw ⊢
    omega
  have hs := sum_le_sum (s:=univ) (fun i _ => hi i)
  have ss (a : Z → ℕ) : ∑ i, a (i+1) = ∑ i, a i := Equiv.sum_comp (Equiv.addRight 1) a
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,ss g,
    sum_add_distrib,← mul_sum,ss f] at hs
  change (∑ i, f i) ≤ 94 at hb
  norm_num at hs
  omega

def picks (a : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | 0, _+1 => []
  | n+1, k+1 =>
    if a.testBit n then picks a n (k+1) ++ (picks a n k).map fun v => v ||| 2^n
    else picks a n (k+1)
lemma picks_rep (a n : ℕ) (hn : n ≤ 21) (s : Row) (ha : s ⊆ cols a) (hs : ∀ i ∈ s, ZMod.val i < n) :
    ∃ x ∈ picks a n s.card, x < 2^n ∧ cols x = s := by
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => (Nat.not_lt_zero _) (hs i hi)
    subst s
    exact ⟨0,by simp [picks],by decide,by ext; simp⟩
  | succ n ih =>
    have hh : (n : Z).val = n := (ZMod.val_natCast 21 n).trans (Nat.mod_eq_of_lt (by omega))
    have hl (i : Z) (hi : i ∈ s) (hne : i ≠ n) : i.val < n := by
      have hd : i.val ≠ n := fun e => hne (by rw [← e, ZMod.natCast_zmod_val])
      have := hs i hi
      omega
    by_cases h : (n : Z) ∈ s
    · obtain ⟨x,hx,hb,hc⟩ := ih (by omega) (s.erase n) ((erase_subset (n:Z) s).trans ha) (by
        intro i hi
        exact hl i (mem_erase.mp hi).2 (mem_erase.mp hi).1)
      refine ⟨x ||| 2^n, ?_, Nat.or_lt_two_pow (by rw [pow_succ]; omega) (by rw [pow_succ]; omega), ?_⟩
      · rw [← card_erase_add_one h]
        have hab := has.mp (ha h)
        rw [hh] at hab
        rw [picks, if_pos hab]
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,hx,rfl⟩))
      · have he : cols (2^n) = {(n:Z)} := by
          ext i
          simp only [has, Nat.testBit_two_pow, decide_eq_true_eq, mem_singleton]
          exact ⟨fun e => by rw [e, ZMod.natCast_zmod_val], fun e => by rw [e,hh]⟩
        rw [merge,hc,he,union_singleton,insert_erase h]
    · obtain ⟨x,hx,hb,hc⟩ := ih (by omega) s ha (fun i hi => hl i hi (by rintro rfl; contradiction))
      refine ⟨x,?_,by rw [pow_succ]; omega,hc⟩
      generalize s.card = k at hx ⊢
      cases k with
      | zero => simpa [picks] using hx
      | succ k => rw [picks]; split; exact List.mem_append.mpr (.inl hx); exact hx

lemma tight {R : Z → Row} (h : Board R) (i : Z) (hi : (R i).card = 4)
    (hj : (R (i+1)).card = 4) (hk : (R (i+2)).card = 5) :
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
  change s.card = 4 at hi
  change t.card = 4 at hj
  omega

lemma prev {R : Z → Row} (h : Board R) (i : Z) :
    gap (R (i+1)) (R i) ⊆ R (i-1) := by
  intro j hj
  simp [gap, ← sub_eq_add_neg] at hj
  have := h i j
  tauto

lemma monotone {a s t : Row} (h : s ⊆ t) :
    3*s.card + (gap a s).card ≤ 3*t.card + (gap a t).card := by
  let u := t \ s
  have hc : (gap a s) ⊆ gap a t ∪ (u ∪ (shift u 1 ∪ shift u (-1))) := by
    intro j hj
    simp only [gap,mem_compl,mem_union,shifted,u,mem_sdiff] at *
    tauto
  have ha := card_le_card hc
  have hb := card_union_le (gap a t) (u ∪ (shift u 1 ∪ shift u (-1)))
  have hd := card_union_le u (shift u 1 ∪ shift u (-1))
  have he := card_union_le (shift u 1) (shift u (-1))
  rw [shift_card,shift_card] at he
  have hu : u.card = t.card - s.card := card_sdiff_of_subset h
  have := card_le_card h
  omega

def pressure (x a : ℕ) := 3 * size (missing x a) + size (missing a (missing x a))

lemma pressure_bound {R : Z → Row} (h : Board R) (x a : ℕ)
    (bx : x < 2097152) (ba : a < 2097152) (e1 : cols x = R 0) (e2 : cols a = R 1) :
    pressure x a ≤ 3 * (R 2).card + (R 3).card := by
  have hm : cols (missing x a) ⊆ R 2 := by
    rw [missing_eq _ _ ba,e1,e2]
    simpa using sub h 0
  rw [pressure,size_card _ (bounded bx ba),size_card _ (bounded ba (bounded bx ba)),
    missing_eq _ _ (bounded bx ba),e2]
  exact (monotone (a:=R 1) hm).trans (Nat.add_le_add_left (card_le_card (by
    simpa only [show (1:Z)+1=2 by decide, show (1:Z)+2=3 by decide] using sub h 1)) _)

def starts (x y : ℕ) :=
  size (missing x y) == 5 && size (missing y x) == 5 &&
  decide (pressure x (missing y x) ≤ 19) && decide (pressure y (missing x y) ≤ 19)

def Seeds := ((choose 21 4).filter fun x => minimal x && size (missing 0 x) == 9).flatMap fun x =>
  ((picks (missing 0 x) 21 4).filter (starts x)).map fun y => (x,y)

def seeds : List (ℕ × ℕ) := [(8457, 295968), (8457, 591936), (8481, 295940), (8481, 591880), (9249, 295044), (9249, 590088), (33825, 135300), (33825, 266372), (33825, 270468), (33825, 270596), (33825, 270600), (33825, 532744)]

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32000 in
lemma all_seeds : Seeds = seeds := by decide +kernel

abbrev Tab := Z → Z → ℕ

def index (i j : Z) := 21*i.val+j.val
def field (n z : ℕ) (i j : Z) := (z >>> (n*index i j)) % 2^n

def load (w : Tab) (i j : Z) :=
  w i j + w i (j-1) + w i (j+1) + w (i-1) j + w (i+1) j

def Compatible (R : Z → Row) (on off : ℕ) : Prop :=
  ∀ i j, (on.testBit (index i j) → j ∈ R i) ∧ (off.testBit (index i j) → j ∉ R i)

def credit (on cap : ℕ) (i j : Z) := if on.testBit (index i j) then cap else 0
def limit (on off cap : ℕ) (w : Tab) (i j : Z) :=
  off.testBit (index i j) || decide (load w i j + credit on cap i j ≤ cap)

def all21 (p : Z → Bool) := (List.range 21).all fun k : ℕ => p k
def sum21 (p : Z → ℕ) := ((List.range 21).map fun k : ℕ => p k).sum

def leaf (on off n z : ℕ) :=
  let cap := 2^n - 1
  let w := field n z
  all21 (fun i => all21 (limit on off cap w i)) &&
    decide (94*cap < sum21 (fun i => sum21 fun j => w i j + credit on cap i j))

inductive Proof where
 | tip : ℕ → ℕ → Proof
 | fork : ℕ → Proof → Proof → Proof

def test : Proof → ℕ → ℕ → Bool
  | .tip n z, on, off => leaf on off n z
  | .fork k yes no, on, off =>
    test yes (on ||| 2^k) off && test no on (off ||| 2^k)

def First (x y : ℕ) :=
  let a := missing y x
  let d := missing x y
  a ||| (x <<< 21) ||| (y <<< 42) ||| (d <<< 63) |||
    (missing y d <<< 84) ||| (missing x a <<< 420)

def Last (x y : ℕ) := (2^84-1) ^^^ (First x y % 2^84)

lemma every {p : Z → Bool} (h : all21 p = true) (i : Z) : p i = true := by
  simpa using List.all_eq_true.mp h i.val (List.mem_range.mpr i.val_lt)

lemma summed (p : Z → ℕ) : sum21 p = ∑ i, p i := by
  unfold sum21
  have ht : (∑ k ∈ range 21, p k) = ∑ i, p i := by
    refine sum_bij' (fun a _ => (a : Z)) (fun b _ => b.val)
      (fun _ _ => mem_univ _) (fun b _ => mem_range.mpr b.val_lt)
      (fun a ha => (ZMod.val_natCast 21 a).trans (Nat.mod_eq_of_lt (mem_range.mp ha)))
      (fun b _ => ZMod.natCast_zmod_val b) (fun _ _ => rfl)
  rw [← ht]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

lemma trans (f g : Z → ℕ) (a : Z) :
    (∑ i, f (i+a)*g i) = ∑ i, f i * g (i-a) := by
  have ht := Equiv.sum_comp (Equiv.addRight a) (fun i => f i * g (i-a))
  simpa only [Equiv.coe_addRight,add_sub_cancel_right] using ht

lemma dual (d w : Tab) :
    (∑ i, ∑ j, load d i j * w i j) = ∑ i, ∑ j, d i j * load w i j := by
  have e1 (f g : Tab) (a : Z) :
      (∑ i, ∑ j, f i (j+a) * g i j) = ∑ i, ∑ j, f i j * g i (j-a) :=
    sum_congr rfl fun i _ => trans (f i) (g i) a
  have e2 (f g : Tab) (a : Z) :
      (∑ i, ∑ j, f (i+a) j * g i j) = ∑ i, ∑ j, f i j * g (i-a) j := by
    have ht := Equiv.sum_comp (Equiv.addRight a) (fun i => ∑ j, f i j * g (i-a) j)
    simpa only [Equiv.coe_addRight,add_sub_cancel_right] using ht
  simp only [load,add_mul,mul_add,sum_add_distrib]
  have ha := e1 d w (-1)
  have hb := e2 d w (-1)
  simp only [sub_neg_eq_add,← sub_eq_add_neg] at ha hb
  rw [ha,hb,e1 d w 1,e2 d w 1]
  omega

lemma leaf_sound {R : Z → Row} (h : Board R) (hs : (∑ i, (R i).card) ≤ 94)
    {x y n z : ℕ} (hc : Compatible R x y) (ht : leaf x y n z = true) : False := by
  let cap := 2^n-1
  let w := field n z
  let d : Tab := fun i j => if j ∈ R i then 1 else 0
  obtain ⟨hm,hb⟩ := Bool.and_eq_true_iff.mp ht
  have h1 (i j : Z) : 1 ≤ load d i j := by
    have hh := h i j
    unfold load d
    rcases hh with he|he|he|he|he <;> rw [if_pos he] <;> omega
  have h2 (i j : Z) :
      d i j * load w i j + credit x cap i j ≤ d i j * cap := by
    have hu : limit x y cap w i j = true := every (every hm i) j
    obtain ⟨hon,hoff⟩ := hc i j
    by_cases hp : j ∈ R i
    · have hn := Bool.eq_false_iff.mpr (mt hoff (not_not.mpr hp))
      simpa [limit,hn,d,hp] using hu
    · have hn := Bool.eq_false_iff.mpr (mt hon hp)
      simp [credit,d,hp,hn]
  have lo := of_decide_eq_true hb
  change 94*cap < sum21 (fun i => sum21 fun j => w i j + credit x cap i j) at lo
  simp only [summed,sum_add_distrib] at lo
  have hi : (∑ i, ∑ j, w i j) ≤ ∑ i, ∑ j, d i j * load w i j := by
    rw [← dual]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (h1 i j)
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h2 i j
  simp only [sum_add_distrib,← sum_mul] at hh
  have eq : (∑ i, ∑ j, d i j) = ∑ i, (R i).card := by
    apply sum_congr rfl
    intro i _
    simp [d]
  rw [eq] at hh
  have := Nat.mul_le_mul_right cap hs
  omega

lemma test_sound {R : Z → Row} (h : Board R) (hs : (∑ i, (R i).card) ≤ 94)
    (p : Proof) (x y : ℕ) (hc : Compatible R x y) (ht : test p x y = true) : False := by
  induction p generalizing x y with
  | tip n z => exact leaf_sound h hs hc ht
  | fork k yes no ih ik =>
    obtain ⟨hy,hn⟩ := Bool.and_eq_true_iff.mp ht
    by_cases hp : ∀ i j, index i j = k → j ∈ R i
    · apply ih _ _ _ hy
      intro i j
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
      exact ⟨fun h => h.elim (hc i j).1 (fun e => hp i j e.symm),(hc i j).2⟩
    · push Not at hp
      obtain ⟨a,b,he,hb⟩ := hp
      apply ik _ _ _ hn
      intro i j
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
      refine ⟨(hc i j).1,fun h => h.elim (hc i j).2 ?_⟩
      intro he'
      have heq := he'.symm.trans he.symm
      unfold index at heq
      have h1 := j.val_lt
      have h2 := b.val_lt
      have ha : i = a := by
        have := congrArg (fun r : ℕ => (r:Z)) (show i.val = a.val by omega)
        simpa using this
      have hj : j = b := by
        have := congrArg (fun r : ℕ => (r:Z)) (show j.val = b.val by omega)
        simpa using this
      rwa [ha,hj]

def Safe (x y : ℕ) : Prop := ∀ (R : Z → Row), Board R →
    cols (missing y x) = R 0 → cols x = R 1 → cols y = R 2 → cols (missing x y) = R 3 →
    (∑ i, (R i).card) ≤ 94 → False

def base (x y : ℕ) (i : Z) :=
  if i = 0 then missing y x else if i = 1 then x else if i = 2 then y else
  if i = 3 then missing x y else if i = 4 then missing y (missing x y) else
  if i = -1 then missing x (missing y x) else 0

def verify (x y : ℕ) := all21 fun i => all21 fun j =>
  let b := (base x y i).testBit j.val
  (!(First x y).testBit (index i j) || b) &&
  (!(Last x y).testBit (index i j) || (decide (i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) && !b))

lemma certified {x y : ℕ} (bx : x < 2097152) (by' : y < 2097152)
    (v : verify x y = true) (p : Proof) (ht : test p (First x y) (Last x y) = true) :
    Safe x y := by
  intro R h e0 e1 e2 e3 hs
  have hp : cols (missing y (missing x y)) ⊆ R 4 := by
    rw [missing_eq _ _ (bounded bx by'), e2,e3]
    simpa only [show (2:Z)+1=3 by decide,show (2:Z)+2=4 by decide] using sub h 2
  have hq : cols (missing x (missing y x)) ⊆ R (-1) := by
    rw [missing_eq _ _ (bounded by' bx),e1,e0]
    simpa using prev h 0
  have he (i : Z) (hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) : cols (base x y i) = R i := by
    rcases hi with rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  have hh (i : Z) : cols (base x y i) ⊆ R i := by
    by_cases hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3
    · rw [he i hi]
    push Not at hi
    simp only [base,if_neg hi.1,if_neg hi.2.1,if_neg hi.2.2.1,if_neg hi.2.2.2]
    split
    · subst i; exact hp
    split
    · subst i; exact hq
    · intro j hj; simp at hj
  apply test_sound h hs p _ _ _ ht
  intro i j
  have hv := every (every v i) j
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hv
  constructor
  · intro hon
    apply hh i
    rw [has]
    exact hv.1.resolve_left (by simp [hon])
  · intro hoff hj
    obtain ⟨hi,hb⟩ := hv.2.resolve_left (by simp [hoff])
    rw [← he i hi,has] at hj
    simp [hb] at hj

def flip (s : Row) := univ.filter fun j : Z => 15-j ∈ s
@[simp] lemma flipped {s : Row} {j : Z} : j ∈ flip s ↔ 15-j ∈ s := by simp [flip]

lemma flip_card (s : Row) : (flip s).card = s.card := by
  refine card_bij (fun j _ => 15-j) (fun _ h => flipped.mp h) (fun _ _ _ _ h => sub_right_inj.mp h) ?_
  intro j h
  exact ⟨15-j, by simpa, by simp⟩

def mirrorOK (a b : ℕ) := all21 fun j => (a.testBit (15-j).val == b.testBit j.val)

lemma mirrorOK_eq {a b : ℕ} (h : mirrorOK a b = true) : cols b = flip (cols a) := by
  ext j
  simp only [flipped,has]
  rw [eq_of_beq (every h j)]

set_option maxHeartbeats 3000000 in
lemma reflect {x y y' : ℕ} (h : Safe x y')
    (h0 : mirrorOK (missing y x) (missing y' x) = true)
    (h1 : mirrorOK x x = true)
    (h2 : mirrorOK y y' = true)
    (h3 : mirrorOK (missing x y) (missing x y') = true) :
    Safe x y := by
  intro R hb ha hx hy hd hs
  apply h (fun i => flip (R i))
  · intro i j
    simp only [flipped,show 15-(j+1)=15-j-1 by ring,show 15-(j-1)=15-j+1 by ring]
    have hh := hb i (15-j)
    exact hh.imp_right (fun h => h.elim (fun ht => .inr (.inl ht)) (fun h => h.elim Or.inl (fun ht => .inr (.inr ht))))
  · rw [mirrorOK_eq h0,ha]
  · rw [mirrorOK_eq h1,hx]
  · rw [mirrorOK_eq h2,hy]
  · rw [mirrorOK_eq h3,hd]
  · simpa only [flip_card]

def cert0 : Proof :=
    (.tip 7 0x1a0190000000007f0000000fe0000000000002c00d009cb40000003f80000005200b00009c027002c0c1c1560000001b8010360228a286803001389891c459b000008008a00e83311814c0000390a050009348608020a4049004849b2c0ad9806005c34e2409c38e800c3042480143c508014889b10058b6062cb8e9e005912f046ca202cc007c58d8b2475a9212505d0005060b163e3082e3833f2634b0d26fc30e2e2230f943461401405941249a9d242cd967c00c0b20287c12e445809e38b8b06d9881106c8d200201161402490303003a38700894f0c5800662d80986c492012402920020a13424014a0403806000146300ce808a0080000c19911c249ce013801a282a280364006e000000057041832c000169c0002c01480000003f80000002d9c00d0034000000000000fe0000001fc0000000064000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32000 in
lemma ok0 : test cert0 (First 8457 295968) (Last 8457 295968) = true := by decide +kernel

def cert1 : Proof :=
    (.tip 7 0x4000f80000003f80000007f00000000091f00520101f017c0000003f800000000b40069b2c514806a00a0a01d00000000fda009262400e00ae00a4f80940050000a28050a0000d00197824c9802e00a45005eec2800866b0d2d14a8e4a05900607c024524c7150f6c200182068e0d1c02538015904a7418b96189042d342948e5059016f4322381873e2a2c90698543532000886a8009981a9d38d304c0540c440100a18acc0c485957c3831c4419e8b202ca472822696084834b160cea520ac01c4a023861c34b0c0012d872a389a94800fb000c80a51c5628d1b58c840015daf00294805c0132604bc30098000050b41400002804a007d4805c05c004801200b47c0000003a00145003500a4a16363405a000000001fc0000002f803e8002900f92000000000fe0000001fc0000001f008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32000 in
lemma ok1 : test cert1 (First 8457 591936) (Last 8457 591936) = true := by decide +kernel

def cert2 : Proof :=
    (.tip 8 0x9d00610000000000ff00000000000000ff00000000240062009c570000000062009c0000000000c1003d00613a000b0b646c007328004700a94600003d00790055006f4b2b212d1f3b008e1b0d0f0f7556003c48614800440d5a1f2368300b44008f282423332f4a004b006b3d074c3e25221d7d201038127e0d225147094900560a60112f543010370c96130c3b2c4a141162085f33007a112a0c47692d05380f900c11513d2f3814631546121b872c11112c871b12461563142c472c51110c900f38052d69470c2a117a00335f08382f3d4a2c3b0c13960c371030542f11600a560049621114220d7e123810207d1d22253e4c073d6b004b094751332324288f00440b3068231f5a0d44004861004a2f56750f0f0d1b8e003b1f2d212b4b6f005500483c00000046a90047002873006c640b0b003a610079003d00000000009c006200000000579c006200243d00c100ff00000000000000ff000000000061009d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32000 in
lemma ok2 : test cert2 (First 8481 295940) (Last 8481 295940) = true := by decide +kernel

def cert3 : Proof :=
    (.tip 8 0x61009d00000000ff00000000000000ff0000579c006200243d00c100000000009c0062000000640b0b003a610079003d000046a90047002873006c212b4b6f005500483c0056750f0f0d1b8e003b1f2d1f5a0d44004861004a2f332324288f00440b3068233e4c073d6b004b094751220d7e123810207d1d22252f11600a5600496211144a2c3b0c13960c371030542a117a00335f08382f3d51110c900f38052d69470c871b12461563142c472c14631546121b872c11112c05380f900c11513d2f38085f33007a112a0c47692d0c96130c3b2c4a1411624900560a60112f54301037201038127e0d225147094b006b3d074c3e25221d7d44008f282423332f4a00614800440d5a1f2368300b8e1b0d0f0f7556003c480055006f4b2b212d1f3b00004700a94600003d007900613a000b0b646c007328009c0000000000c1003d240062009c5700000000620000000000ff000000009d00610000000000ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32000 in
lemma ok3 : test cert3 (First 8481 591880) (Last 8481 591880) = true := by decide +kernel

def cert4 : Proof :=
    (.tip 7 0x3e010000000000000003f80000007f000000040014807c9005a000000001d00000002f803e014942c6c6804802d1f0000500e80051400d402e02e002498000050b41400002804a007d4a64c0978600346d6321000576bc00a5201700640528e2b14b0c0012d872a389a94800fb000940470c386889a582120d2c5833a9482b007059016523940a18acc0c485957c3831c4419e80a818880214c800221aa0026606a74e34c13164834c2a182948e5059016f4322381873e2b2c312085a6881a383470094e00564129d062ca87b61000c2d14a8e4a05900607c024524c7050010cd61a340065e0932600b802914017bb5140285000262400e00ae00a4f809400500000001fb4012001a6cb145201a8028280740000000000005a0091f00520101f017c0000003f80fe000000000000010003e0000000fe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32000 in
lemma ok4 : test cert4 (First 9249 295044) (Last 9249 295044) = true := by decide +kernel

def cert5 : Proof :=
    (.tip 7 0x640068000000000001fc0000003f8000b67003400b4e0001600a40000001fc00001041832c027003450545006c800dc0000000ac7092738030000a3180674045004000060cc894a0403800130d892402480524004142684801600198b608b0a01248181801d1c38044a7866c8d2002050f825c88b013c717160db310221f00302c84a1a30a00a02ca0924d4e92166cb0e2e2230f162c7c6105c7067e4c6961a4df8617400141836510166003e2c6c5923ad490928005912f0478a100291136200b16c0c5971d3cc109200516056cc03002e1a71204e1c7400649004849b98000072140a0012690c100414803a0cc4604018009c4c48e22cd8000040045000228a286804e005818382ac0000003700206c02c0002716006804e5a0000001fc0000002900000000034032000000000fe0000001fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32000 in
lemma ok5 : test cert5 (First 9249 590088) (Last 9249 590088) = true := by decide +kernel

def cert6 : Proof :=
    (.tip 8 0xff0000000000ff00000000ff00000000ff000000000000e91500000000ff00000000ff00000000ff000000140000c62f00000000ff00000000ff00000000ea00db01220808974900000000ff00000000e100060e150e00ca0426151d5d7b00000000ff00001d00db00cb00250e01b60d2408263b9000000000db00061d001d00bc00341300a628190c3221aa00002300cb001500251d00b400370a0e8a4c0d003213b800062c00bc00b4002c1500bc0532000d71710d003205bc00152c1d2500bc002c0600b81332000d4c8a0e0a3700b400bc001d1500cb002c0000aa21320c1928a6001334002500cb001d0600d200000000903b2608240db6010e000e1500db001d0000ff000000007b5d1d152604ca01db000e0600e100000000ff000000004997080822001400ea00000000ff00000000ff000000002fc600e900000000ff00000000ff00000000ff00000000150000ff00000000ff00000000ff00000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32000 in
lemma ok6 : test cert6 (First 33825 135300) (Last 33825 135300) = true := by decide +kernel

def cert7 : Proof :=
    (.fork 214 (.fork 195 (.fork 260 (.fork 225 (.tip 11 0x6500006b8003777f023800000000003ff800000000007ff00000000000234002788f40de000b0d252f000000000001ffc00000000003b50001280004a069350c891a8ea000415e033800000000000ffe000000940019400059c0cc648471bc6fc3a4e000020a94df6800000000006d50002508d0d22ce001e78fe0003bceb44f0005b05c1be0df7440000025200309000b580a06199f21b150dd00003290dc98bb256000df000c800004a15800056000574180000711008a854d0780039618a5286f0006f8005ac0003e80010a20e0aea71c700a55817259121454002871a30d40009437c002ce000bda1345e8bd000f68002cd5ae000000000000017b800a0e000521671542e40060b26c0020f0004540010f2e9000bde1a8d10009884a4d90ad550568eb0000000000036ac186eaf7000878688000000000002e32c2f44a056cca15875800454d080012241600287000000000001fcb4a0b8000eb0000002b6bc0001c86d8937e439c720d115a003a88000000004a67e001af0a100000015a4300053a5b8005600004300000015b808a700c00015800000cca3ac56aaf000d7c00047372003228ad000000000a1c1c50b328eb0002b40035f0007c100800bfa00000000001d44568000000002b00015b994758007e200206800000000007ff00000000000ea200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 12 0xc770003870005bb6a639c000000000000fff000000000000fa5000000000000195000b940e21f200036a820474000000000000fff000000000059e0c0001f20002d500019576e3fb0d800036a6f659e000000000000cee000059199000b94000c1500028610d3bd73939c12900036a49c7f8000000310000c720001f2277171114163ad513f0000943ff7ce2fd25a00036a1a2af2000059333000b77000bf30002b100015aa6e4320000082d873d38f2fa00036a1a2af200015429409e1fb045bea11d2f70040ca7c454f2e20002382d47f8000000310000c150000d80f21d3000000a8b1ca3392200004f43a77630005322d47f81fb0d829407caf204b8812414560b206b80f23339a480000000000000000337000a960001fb2c537a31d0e574700047f2160005b00005c677d0003377f84cf0004900d88c000091c00019437b3858fd1583926b40072bb07b54a4cf0000000000001d546a0fe269230a0800000070100045f00049d6f90005690000000000009994900001790000c123127a57700034480c04d45f00032054a22a000dd400000000058a8fa3d8adb08800080c0414ad0003446b400079300032000000022a66532b07100014a0002694ee2390007cb0005b80001b654a000ab40000000000005fc6d72ba82116f00066d0c95b800027a7010008fd000000000000fff00000000000052300066d5b83d800097c000682000000000000fff000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 366 (.fork 233 (.tip 10 0x2ba001440004aa35260000000000ffc0000000003ff000000000013000a103546800001d98940000000003ff0000000000c18003e000468000a663158ff00000406fd0000000000d2c002cc44002970028d0d53b000009b092360000000000000000b300297001220f9330800098c5f4ec000029419101000689a52c000b32cc00950069f01d5100000263098d80b805a64004b0001a10f7d8003d8810c800002461593b0e004b48093345f0e2690015a2444617a87000744399b074008cc2232446072c3000dc0bc3b6a8be34cd308881554004e00055c6d002c8000ce14400ae4337a0000015475c00810a444d2b0023a018a71b421b081c33835001a71adec00000000000011121c9919818b90002b430002de000eb00c0000000000007e8f217ca19dc4d2545b002ff000ce14400c4000000000025969400000f2000000faa90a8a414400b78002700300c00fec000000017eac0026a5240015c26b7800338510035e000000000000da5548540005e12c4b87cd71dc55002de0004e00c00fec0300000000b37e4fd95c9f000bc0de32000ca14400eb40000000003fb00c00000002a4002f2573a80047000b880000000003ff0000000000fec0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.fork 282 (.tip 9 0x1f1000340000d5150000000003fe000000001ff000000000000033e500780000e08f0000000007fc000000003e200068004c01005c88a4700000fd800000000009f000000d0076001c2000e87000a6140c4000000000005306801e400034300f0b00316051a868014c1a1f800b2462fc00000d003ac00d705c4432006a4003a0e0029800590001899ac0001a1a000a801910e8703e00d380040340026564990003001bd00098002b1600348180a87035a9000000000532fd3200198035200d30541e24066d0161a0d08001654c800000098834442f1405c0db50c0003a08d20003a6f000017f3f002fc1ba0026e822070d02f7824000dc4551000a54c0000000001e158080e13e206c081200e68002b368525c00000000025d404824160680801c115800c601a18009a5a00003fe00000000dcf01f10520207002dc00162380142001880000007644a0000000000be20b0009000508002d310033800000940000e90b39e2f000000142000b12000b700000000076400000000000000071074005e00284000000001ff000000000ff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 10 0x3c20003c00078bf8870000000000ed00000000003ff000000000000000cb04a21c000726b5d8000000012a4e0000000000da4000f0002184b002b416cef0000059a980016612800ed0000004a00378002fe000b419c00a18554880000000000000004a0032d1283c128861e400b88002d033002860496600225764000008612800cb400b880028c67003160008010c0088873000008943967c000f09500095002f3044800cc34cec0c1a4035a5660019f000f5002e1000860007515811ce40016c0202b85014704bcf90d92f5a42738400b8811ccc00130330db6c0006000000e380067c004bc00590130e894094440a36d02c2800009e4c011a800001653e59f0025f0ef1a0ab590e02404029e500018000003930006b00000000000007a1100011c03da03309418027940006a00400e4c000000000059c14250dc140483a0b3630604800000e4c001a80000000f3800000001635a0d79a070000c021e50001a800003940006a000000c3a50a400000000000de144900001003930006900000e50000002900030df051ddc5700022003930006a00400e540000000003d500000000000c0000c37715c001ac00e4c0000000003ff0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (.fork 301 (.tip 11 0x7ac0001480011cbfe38800000000003ff800000000007ff0000000000004a003c881905e0008e56a2f000000000001ffc00000000003e880005a00023801047a6459834000472a599600000000000ffe0000002d001e44007770002182f074bf65100f000239115dc800000000007a40000b41f84707e0037a80c0fa05c50d802f0418000001dfc3c000000b4003bb800e9800039076041ba41388208c001bc1316aa000000efcfc0001685a0001a8007160001c827854cd80008da4f00000000000120240007580000d0098720ec0038e8001182ec17c93236001d90003f54502f8150f205f87800e040003586f00d98c0006a2060019844c4a200000000e200002f8900b02240d72300007084875cc20e82f082000585d92ea0003600aed8001c1c000370aa13b69000000208006e30002644c800000000000371600f430836eb0000100c1047c180b85e17a003658000000000012ad380000400001c0e418ece04e04c5e800d960003a899046003ed8000000005474d083e001700016e0cf718000bc350006ef0001d400000047b50380080000f000016dd0110000d4001b2c0003a132003b2800000000000b1dba19f8c82a0002e80d6b10001786a000e5400000000001ffc000000000003f000175c082080026600365800000000007ff00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.fork 284 (.tip 12 0xe4d0001b10001d5d25103000000000000ef4000000000000fff00000000000000f000dc008c103000000d6a29400000010a000ef4000000000000e5c0001a200022f000000c981d5190000000c6629d00000010a000ef400010a097000dc0000d1600f2d908c000c981031040fb0fbb6a49400000010a000dc40001a209c2360aa000c890001030d115dccb09c0004940006d56a800010a12f000d2c000c900082bb09c01de2903200003419a9d10000002802801c2a400001a212f00012f000c8c00011c081038e3a1630004920a6ac642729117a2f0000bfe00023e00023a0b603fe430000d802800000000000006a3bd27073e15211025e092b35000d0e0410c405f061ec5000110000000eee11053e000381000b2a0001d81f70f80740aae59036079000000eee0001100000005f24cd53e0003c409eb9c0f8d990d8044000097eee000110000000eee0000650000000000000000000f307901b0d4e360af043000000eee000110000000f9900000000000013ce6d0540000a00000000d5e750710a7000000eee000000000065000f99000000000049f1502ee8a0f2000000071ee6000110000000fff000000000000065ec20bb01c000000053081e36118036000000eee000000000000f990650000d7000065ede09fede09f00002e079e3f000110000000fff000000000000ec206500000000008100002eeb0120000110000eee000000000000fff000000000000f99000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 13 0x1bfc00010080003a0c3a8fa40000000000003ffe0000000000001fff00000000000000f480034580001f4800074158e2e680000000000007ffc0000000000003bca00010c80004321d00f4e1d40002e6081128a61e7240000000000000f0f80002480f40006ff0001c0f000087c36e2bec3a87902f81272e546f1c84000000077c001cfa000083c3d22060eb000347c0f418a000064d6b624000ac74000070e3dd00001240ef800380a009d8080486282ab00064e029e43d0128dd23cea7700009b84dc416bda00004321df0000b90001a2c0000c984c613ab930000aa20000004c659ca7970e28c3c001b6e00008640002db15f00034e800110b0d806c3739462800000019c3a73dec6ea18113b825f47c000d3200e0434261087652c00002e19e80027f8b4851700007f2000c48000056030f1450a14113b4a000000071c324c988de80000ba00023ad512c8a00017b43038900006bb8000051108094b6c400000c800002bbca0478bac4b8000000000000000019e0750162239e89800000024a07a73000000a41c7800345000000000000004bdda0800000010400001801b5b610ae80004600badda00001742eb1180003b9c0000000000303d79067f18036000013202ff6f80000af8bac001c5900002e80000001186d0436c0c3000023023c18dd8785e00003c20006be40000ba1758003a262300000000000244e0203cb92206600007a4225a03000050874a000e2c8000000000000773846000000000004f40000f4f0843e6000274000362c0000000000001fff0000000000000ee70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))
    (.fork 257 (.fork 321 (.tip 10 0x349000b5000cacc8010000000000ff40000000003ff00000000002d400ccc150040027f5e0040000000007fd0000000000f440000000058002d31d0ac000007fdf4010000000001f44000b400003330033300017000b6c6c200000015fa5004000ac00003d10000032c002d416ccc140040c30b0e0a8000002bf44000042d00000ccc00ccc00000891071e0480000cc5c2c2d0000000000e4c00000cb000cb003330000022456c3027000002932c0b4001a80100333000000000032c00ccc00000751f6e5138000006ad9c000000032c00ccc00ccc00000cb0033300000138cba58680000000000ccc00000cb000cb003330000032c00ccc00000343fdcb25c00000cb00333003330000032c00ccc00000cb002ff0d0970019c000000000032c0032c00ccc00000cb003330000032c008cc0072e33001688cc0000000000cb003330000032c00ccc0000133001680006318c631a333003330000032c00ccc00000cb002cb0000032c00ccc680000018c0032c00ccc00000cb003330000032c00ccc00000000033332c004b800000cb003330000032c00ccc0000000003ff0000000000b400032f330000032c00ccc0000000003ff0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 12 0xc100003ee00047fae309c000000000000fff000000000000fff00000000000029f000b1b0f406800028ecd409c000000000000fff000000000000eaf00014f00014f0002b4a22225000000189d02172000000000000fff00000014f000c10000cec0df23309a147b4b1a00d500018994a52a000000000000dcd0000e129f0730e300099d1c60ac1ca23c92909c3b700018947c801000000231000c7e06eb0f1bb2502660efa7900012d32628173c0364ce1f63807fd48100014f2310002c00009730ba0683ea13296d00027e2533bd65400047c000380000c7e00000022e20f3800fba020001744300ec8ac03336311e3378010007fd00023114f8ff00083f0000c549809d9270002353b416878c1f13a70000000005d000037e38020f5af0009a50001a04c50719280003221b51bb646455000000a2e0005d00006350000a959301b8fa00019f42f0009be0344550005620000000000006af31949f3707ef00011d54709f9be0002112e90009b80006468360005d05e10000000000003f615e97d000059401000b040002111f00007c80000001f044c36d84531989800012c4050dfb040000f82e9000bfd0000001f0000e0e00000000044c00044c24396f06f0153c0000c1d0000f81f0000e0e000000000000bb244c0008980000002b0205ad90000212e9000d15000000000000fff000000000000766000319b0b1d900030a000cf4000000000000fff000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 260 (.fork 412 (.tip 11 0x79e0001800012292492800000000003ff800000000007ff00000000000074001f89c24940000000000000000000001ffc00000000003ec80004a000a19ea0009149143d000d85751b200000000000ffe00000025001a00003281be8312685a53e000d90006c24f9750000000000052a000094ac1a15660016290532a31d812ea0006b03a3d60010a0000005a800282000644204d32270a51080014a0bcda1100c9192001e380f83200012ad4000ae0003ae2300f4ea1aa6a40090b00078e001b700001ef580040200049c7d91532234e410001866d11a27d000db800490000db8000257ac0019a0008b83580026c1caf700019526c84c00000000002408945d000079aa60006d49d3e80563413d0d75fc00188a7d000b34f718f0011702635625ef105884f5602b9d20001bca4c5c05c4e0ad0001b4000000000004703455b1836241a03e2dc202ed4001b62ce0016d0c88b8e88003a261e00000000000ac0ab38f0001ad34800850000a61a7000e88000b91d85315b383388f280000053849e140002da8800050a00053000000cb22e400000388001379838162ac002430011c0000d329800359000298000005f840c001e500000071055be800052910000bbc00000000001ac80014c0000021a0003892d8c18006d600249800000000007ff00000000000d6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 11 0x488000dd8003f181a000000000000039980000000000777000000000005dc001bc8970000018e4c2678000000cb001ccc0000010e003bb80010e000438776f2dd86a01f2c000193b8400000065800e6600000087001220005100180001d39551a6f01d1532a63b2df80000032c0073300010d770004b424e1e8b81980010cbf90e439c00153001aac00000196002660439e600058a74136b914582f27c55da826f1d8000a9800d5600043aaa000c2c0044500051493a5f3d84fcd28002a6002df80000054c004cc000000000ae6100027b04d00090cf713636b0f00023f0013300000055421e2280089000c00175324c34571562fc358000000003c9991df5da00043b3200cc1455444000669578a7518001fa2ec000598efaed000cc8efacb000ce00000061e2a9110002d8dd00004723ceb0a38d9000000000215987e9629c16ee000423973809d800214548000f60cb7feffc003ff5cc00000000000b1479b380000c52d80068c0010a199000ffc000000003dd2633240cddc0000069c3f9d90003e2a900045000066400000ffe00000000500001401c17781e40031d000da40010a33200332800000000007071ee001bb8000008183cb690005dd52000ab400000000001ffc000000000024380040d0d8e0800836001f1800000000007ff00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 302 (.tip 13 0x1f6b000024c00049fbda8ea40000000000003ffe0000000000001fff000000000000004980031983b51be80002233a05a600000000000007ffc0000000000003ffe00000000008902e900050b07727a30000445c8ed500000000000000bf080000000000006c880017e100014cc9360759c78ea4ab0355233289214a00000020740017e100000009b83401ea0002c6018e1d282b46db296251033819c5354aaa2e800000040e8002fc2000a940420bf430c0004ff895e5a40000002050f0700022e9bde09b8ba000000081d0001a380013350639d947580ee6839f11666000000000000000000037bc00120f0000ae431e533303863e1500004d69280000b640e8c3dc000e8a00045d01360006f780022e813a88f8000df06610fe43080005d13ca0745a6c0008ba0001bde0008ba0000136a420e9a1c43bf1150001b787244ca94c03e09b20006f780001371740003a2800117413948301a649730806a2720000284074400185b0001e8c000def00000000000005be000969001595103e89683e61e951640004d916500014d8a6c593026c00117464587fc0002940951ed03374c00000fac594000c2d80009b20ba0005360000a8b0ff8000bef0f700051d45c20f32770db2aec00026c8b28001a6a00000000000009b987fd11648033e09e0efa000ad007c045c330000616c0002ca0000003ffe00000000000010f333f902dee81930001de82a354200011c8594000e9a00000000000007ffc00000000000018fe0003bd5bc432600039e00031840000000000001fff0000000000000fff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.fork 366 (.tip 10 0x3890007500118b38170000000000ffc0000000003c700000000001d400da41f05c0018b1e1f40000000003c70003700000f58000000007c00152af2d86600000841ee0003700000f1c00000280036900301084dc0b8337d0795c00000000000000dc00003d600000254412f0009f8123ccf70809a1f610000603e6a4000000a000c9c00a800028491131ce00138554d62100075c000a000f5800000d70011c002120013f3c000540003449468dc74153100028002e6000410008652c1b608002c57521dc31180035c00002a4000004600096c008400020121369d70003e271614f560888285685a928001056118d6808e410002a26872a70001f4006080016a4a0015a169f30021e00032464719782f150b0122203051c0013100000000565b8464dc469f400054d520a57000e515800279b06c0820024e568000ac3700d0814aa200020340119e8004b4000024e0012d1040042a0b2067508c013d066a2c002888e002d10000000000a40413aca02184b3845ca4c00060ec002bd0009f00000ffc0000000002313884b6cc000010d17a930005527c00d7c0000000003ff0000000000800005a695000003d000c280000000003ff0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 11 0x5ab00094c0029e95e2c000000000003ff800000000007ff000000000004a6002d58000660014f4af16000000000001ffc00000000003ff800000000000003e74b03e800000a7a1093f00000000000ffe000000000016ac005ab0c037c171bd9c62c04700053cc167c800000000007ff000001298003e61824f0061642b4de42116046c000002417c000000000002d5800b4000035a1a17d368000c31c4845c986c3ca3b877000e200000025300097800518038110d992b938098630d143329d1b0320003b8005ab000000000304bc15e95800104530c9c2f172000b2000001890000004a6002b8000ae000000236139410000c9178911e39f28c66a0ed0eca220000028e0009781857000009ced8e49ca0003e0007040000c3690008044d51c001588000004bc0c2af0120b25a83b53d070a24002d4000000000464901512403dae000008a350b150c000e032c000dd2a17447000045c6b6000000160109400f58700006904870a24000ab119000ca8989e108e0012dcc11ad5440b80848e09ec10000e66300058f000464000009485e0cd0e11982e4db03daf200006a3a00163c000e323200372800000000004084b62e5f00000008fc1858f0000d4fe000c0400000000001ffc00000000001b28004cf6080a800464002e6000000000007ff00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
    (.fork 394 (.fork 215 (.fork 172 (.fork 230 (.tip 11 0x78f0001bc004c766e00000000000003ff800000000007ff0000000000000000263ac80000007ad992e000000000001ffc00000000003c78000de0019b800000000001700003d6b315a00000000000fe40000606200131c002c80014d800095b320001904827d34cf48000000300072c0001bd6426e3fe0016400039e17c0068d1bc124011419228b00000c18a0016400032e3259b8001974e40c9110be002ca99d07e000a0c7549000037cc7000cbc003fe1927e407827ce600095883115380f601b0004d64080700067ccb8070004f630000272144006500621d0339159288e00007660c64197800cbe000cb86704f9300015c0a20033392200000098c1a000ba40380700065c03cc20e648c28800ca0000898000017191c0005662100033797e0000019c252002f68002b8144006eb00044c0000000000263959000000000baa621d83a0ed0a3940000c200000375800226000001593badb4aca141f80005ce260021bc00000e7800061000001bac00000000000acb3736d0d08b8a815205f9e0001840000073c00030800000001a943b0000000000020b9b81bc0003b001cf0000000000039e000000000000e3c5e3b2ad9bf0000001df3c00021c00000ffe00000000001ffc00000000000718001c70d17380010e003bb800000000007ff00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 12 0xfff0000000000a6f58000000000000000fff000000000000fff00000000000000000081e7e00000000a6b00458000000000000fff000000000000fff0000000006f8000000000000426000032ac84cd000000000000fff00000000000090600081e0e76f8000000b320a60ab036068a1d579000000000000cdc0003223d640a00000081e0e746d000000b673eb0750000687a37f30002410e100081e0005563d6685000089aa905e3f10000008805042790000685277800003224be0002c704c5a20d13e4000043baf01a3922040006b145d27b2ed11547a5560005e91aa3722b8000abf12d3ad0000a2a4d0bf2452762745cf45800051830b00071e0fb75f4311b402d065ae00004f40bd000a8421d0e60e62e95780002845d414b4ad0000009eb23f35e10c02a9aa0003fe11800099f57800079c2e917c65902ba2a3f11e221f0488ef02f51e136000ae800032a0000000000003fc2ba22838040100080b1c92683380b59500003e0118000cd400021100000065f5a31410001d20004471a284b0b82900da01eb06000211000000ded0000000000006f173a2ef9e512b0002ef130b250003fe0f9000ded00021100000000099f1710000000001fe0a6a412cd000118000ae8000118000000ded0002110000004ee79c37479c374000249000ae80003fe118000ee6000000000000ded0000000000004ee0002ef99a374000516000ae8000000000000fff000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 376 (.tip 12 0xfff00000000026bd93000000000000000fff000000000000fb4000000000000000000e1a1e400000026b8e04b3000000000000fb400004a000000fff0000000000000000000000004b300026b8744b300000004a000fb4000000000000fff000000000e1a0001e48e000006b06b2d68094f900000000004afb40000000006070000001e400053a087000cbc2d60000252fc7255dd00000000004a9f70002d42cea5c0000c085915d2bb000000a2c4840be0002fc70f5f300004a5bc0004550002d40006e504d01fbe60492fc14e06a7bf51e0150002fc70f2d400076e1676072ce00080b05324d0f40d2b6b0002021f730b5835dd00031e5d000043b00038244d5240bb047c4a0032830c4143b9a0a105917d49d40600043b5f32ed8272280005d11cc25f11b039be000825c07d123a7b40600075a49d00012b2e22cc22c3b733c047a700002c5159000bd90673410000000000004065fa5fe0002dd1bf6dd2f103e2e7000ba60002c3161000b3318a341000bf80000002db4514432570b82b599f122170192000bd90002c3000000b330c54060007292d332635f6eb35b0002490babd9000293161000d3b000000000000bf800040600016f0000004fe7a435b0001fb000c0a000161000000fff0000000000004cf7294068984060000002b59ed0001f9161000e9d000000000000fff00000000000035f00035f6fa5a500035b000ca3000000000000fff000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 11 0x62700075c00078f0c00000000000003ff800000000007ff000000000000000003c5ae0000003c3ed73000000000001ffc00000000003138003ae00275800000000003980001e18eb9800000000000d880009d09d000c4c00313534940000b775c000680d0290935d68000004e80058a00075d899d7540000b01ef730000005363f00005da043230880013a2740018980070e1ccb1a5e22c6f85bac800000200af2000119251466d8000ebb130008b00037529e36c6c8008fc0010210b09eb09b0804200844c02f500058c739e93aa001f21513de2dc004ef0c63bcc599029ae8400178362245808006ae3287a9ed0010186ca5814e03e681300665e9070d44405355ca2033e7cc0045220c2e09801084c0010a0ff036e417a0005f691012944046e14898ef3620028780037e5c0004db00088c958000000003cb0276e000e28238944301ba360012f8001b221c0024a11f23e002df91f14c0004f1f116e6545fc84034424c001ca7a000d90270016fc8f91f000cd9811c6394e70540194d2082ad0002463c40062500009c00000dbe0008f80014c0009c20a8263580017a001730000e704e003eb800000000003a866c47dee91f0003c05558d0002e087000de000000000001ffc0000000000181000394f912800038c0031c000000000007ff00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (.fork 195 (.fork 278 (.fork 259 (.tip 9 0x1ff00000002be9800000000003fe000000001ff00000000000003c41c0000057a0198000000007fc000000003fe0000000380000000002b000aea481000000000ff80000000078801d4000a80022d40209a0015c159c000000001ec00048121c07003a80010000017d19934002b49504000009003b200ea000380004eec2826000021681390005600e980024120003801e2000380808e20004025002759c92000ac01cd0005c080e0003bc4000a02c35b90003840000000000060f01fb204f6000140001f5800060504ba00000000001bec8080002008000fe5030042216e9800240e07003e0000000007f2047c0120000047c600000381fcc0009000000778c1805000000604f6018000804f640014088039800000000009f48180c000001817dd0480c3602e5000420e00003e0040000013ee05fcc00000602f9a000b07401cf00024080004fc00800000000005f382000220071c001107003e004000000009f8013dc060002405c7000504000ef0000000007e8080000000120004fa416001a00394000000001ff000000000fd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 10 0x3ff000000017c99c1b0000000000ffc0000000003940000000000000005f2820000048ab10a80000000003ff000000006ae5000000003b800000000000f00117a205e0000000000ffc00000001ab10002820017c000fcb30260cc0045dd444c00000000036c000841a8ee23400a08000d4003628d0a8b4001172ae3c0000024800a9800a08003b800236cc090730e8918205e4a40045c00b9c00210d40008d00310000781286f954323fc511b95444cab0011700279000a71186000069ab80032c940f5ea0dd8c000ec000000006e40009b2400d5c2320c6e0962f02d1028000734327fdff000f3a400d0883d08c230027f0e4d834c1e8100056473001ff00000078000f6c9352e418496308007d4053f0cb002310015900000f82ec448000000025800910262a52b0d213001011cc00a940000000000009713509c5d254fd09e03000852e800a240039800000000791223c6c1160c1aa0e000484a84aa24002e87300318000e6398008f8ae1800b4a0003c0aa98c3e000a5002d100073000008c4e6000000027849855938550006a0c6d1000881cc00e2c000000000318000000000056c001aa953fc003ec00c0c0000000003ff0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 256 (.tip 10 0x3ff00000001d789c000000000000ffc0000000003ff00000000000000075e270000009f2c2a80000000003ff0000000000ffc00000005dc0000000000aa00022a1d410000000000ffc0000000002870021a031d700022cb0052a8130d9fd638000000000319000e5249521800086c032bc0008b19060760f072611b1000bc0a400868007dc315d80707328000bd00018bf46e0f0573252d6f8001dcff000840024e0e4ad02808c780f3400406a8a474001245767c911b5081ecfa00039bc0133380a00301044e70000073a30001763a00081000a207b268130070901ce206800bac0044c00000000010e28c76210001829c17ccc07400be80039c2c002eb0011300075295d537e9a2448702023acc0a37c2100eeb000e700000bae7644c000004e0004b9f4af2fc50002f2000ea0a400c5c000000000000919a0001182900002a1c0ecb10b000ba000160000000044d88294180620f0c5f63485637400b94003a82c003a600000000002f5b838c1e2f80017cdf7b4ae00067002e80002c00000ffc00000000012c7bcc5aa0ca0002c0eee8000ae0b000f480000000003ff0000000000230000b2286a40036c00c8c0000000003ff0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 13 0x1fff0000000000025fec80000000000000003ffe0000000000001fff00000000000000000000c619ce000000004ba902a480000000000007ffc0000000000003ffe0000000000b6800000000000005490000002c148770000000000000fff800000000000069280018b408218c0000000d48009495617d0bec57d77a0000000000001c600000e783005ca048805b1940b92b700000019b10d10cb82c82e1700b6dc0000001cf000303c095c860360b10035029e75800062800000030984540fc859088cc0777900008842db000013c00195309193980ca000ceb0000c1e03000055a913409405f14104338e00610e0064433100001b32760652e100000319be000183c0000008e5367d25e00000000032b8000cd58c3868a10a01ae75800062800c00033de0000000001c6842aa5a9c78400000181005000183411e9208060000cd30000bee0000007ffc00000014780004016df251611467828c12380031b200031400c0001a07000000000000079de514d7200003d85e40001dbbf68bd85402a300066980005c70000003ffe0000000000000000b641ca42424bc17c02c80657c40f08ed0060000d1b800000000000000021866b913e08300df63a107d6ec8661561c2800346e0002cb0000001fff0000000000000302ccfc87a01f1bb800020e407b5e0d780be21200069a00000000000003ffe0000000000000655ab5907b19043800002143d9a2e0000e10000000fff80000000000007ffc00000000000005fa0000fadce4d9e0001c200038f40000000000001fff0000000000000fff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (.fork 192 (.fork 366 (.tip 9 0x1e70005c01455c800000000003fe000000001ff000000000000028aa100000436b3880000000047c000000003ce000b801560000000007100001bf1f0037c0000d70002e000054c01450729c0062848855c00000000000001400196001a084760000e920a488004b1901b7c00d1432980017280028a008e8f9260008c007c9e0700e380024800e49b78800d050000ac1f0d083843800768d59a000ab8d784b00168a71d002402a771f801bc005b0f400f9004140013422f4bc32128021a38598eda23e06c2c00931c001c60055174ba4e7a224004b5918000b401aa0601b99800fe153838c003700000b8933691870af3b0022a004007401690a83c0086b4de00086508019a0050094de411c518007700002d28607a1800000011152412ba244f29000fc0000c3800ee00005e00000004d0824429b6caa001f8e30e003b8000187000000000ff8000000470004444a197400000061c000000003fe000000000ca97817063f000643d68001dc0000ff8000000007fc00000000078000cd8506003b8030e000000001ff000000000ff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 10 0x3ff00000002be500000000000000ffc0000000003ff000000000000000af9400000052a411cc0000000003ff0000000000ffc00000004f4000000000073001207dcce0000000000ffc0000000002c10028f0096a00120904291cc184e5de88000000000033d000c11f0f20bc02a4800274004822810800384002ff02000491e000a3c00b044a2740033e410007c0011e6853e0f03c0f082b0c00240ad0000009b09000ee144499883b3f00000139a24001ec6f0cac00c05f2dc840c4077c0344049a001a8301870000027e910789c12800acc0f9a8384a4e4001e3001802640e6dc5d358ce0d043b1c5700033264c8001b000101464007940037854451fd058272840025a05421860cd294900078c0040099002bc00000000f5baaf20010c16c24620005f4003d91900664000a818c07ba90c01d0c000000006d3c0003195718def0247f26000bc8002a000002f200000001e52dcf42ede1000542ac6db6c001cc630034e0000000000ffc00000005880026c71a68810003605b270004c00000ffc00000000021979400a9c9f0001c0dad90008a13000ec80000000003ff00000000002dc00072d1444003b800c400000000003ff0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 237 (.fork 343 (.tip 10 0x3bb000430005be8c000000000000ffc0000000003ff0000000000000004ca890000016f311c80000000003ff0000000000eec0010c003bc00000000007200000b0d3b0000000000aac0010c000030f001d12e175000fa8d85b3200000153aac0054c00003bb000432ad21218007449f1bc00292570716f000000000000043000008c4006e0863bc18345f52d0a70701a9c80154c007f8008000010d890009f12a701507f04cad784c84e0000ddc72b0ee0009d585b8000bd27c1d000a19147c29c00001e3075fe00038192720004828800a8800bd8ce0e41b2062d1f9523180052800ad000394a66cd5c098000e41b00239314b80a80059c00744b600000000002fc0009a7b4da722c86d3182c7540048544001760b1a42f00096a9959400000122305086064019443799900121224005c4e83a03e1f4009c8f91086b158c32d2220004319800950004840000316000a92a49213e222322805c00484549dc0048489002dd00000000008b926000003740036cfb84066000ef002540009700000ffc0000000002456e400a5c000008c19a54000bb22400d9c0000000003ff000000000059c00232773ec0051000ae80000000003ff0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 10 0x3ff0000000164a68000000000000ffc0000000003ff0000000000000005929a000004baae0880000000003ff0000000000ffc00000003540000000000220012e93c800000000000ffc0000000003290029a0016400128ab800178004ba0b2ec0000000003bb00043244ae23c00a68000a0063c67108843025386b6510000010c00afc00b04271dc003b6a80c0060692798032150cf000b3c2000000fc0006803f6000069040a1aec440e8004316f4b42a000432ce7e10c412100005c35a5c3a1805611e5815d4f0006723edd0004822800c4400d4c511088e1c66b000c33380052cd8768002488f9e4ae07c2700059002a70945830479898004288b0000000000190000b70a29afe1441d3bc4a934002789c002680010a1ec00c230b3cc000002721c37a14001450d1464b000fa22c009e47b1ec031e000b70cc00041071240de550005330c1d9e4003e80000383000781e05515283256420002548048a58002946e003040000000000a58f0000003940042873a041b000cc002cd0008b00000ffc0000000002b9514008ac00000c9106cd0006422c00dcc0000000003ff000000000074c00326c21cc003c000c380000000003ff0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 217 (.tip 12 0xfff0000000004e3b1b000000000000000fff000000000000fff0000000000000000004e3b1b00000024dc49167000000000000fff000000000000fff0000000003da00000000000016700024daa32a2000000000000fff000000000000c24000b1b0004e300024dc490001a606b2b981e4cf000000000000e7e00018025925c108000b1b00016700020eb9e08f2180563105117dc000000180000b48000b0117d220000226c4902725101b13fa462602b600031047278d000180335000123057c6109c18e000137b5c06e3ce00004a7d752609f0ef3ff0feb010001c81ba0a4089172bad01a3430aa04aa8200057c0002602fb5fd28400027e000c7c000cbf0fc1b9136094abe000418163000a3804a57c40400037d9fd27e1030000b419e000aa00cd35b16707da3800046200000000038227e000005000c7c27eb2d0ed2462d70009da0003e1130000b9c0000000000009fd9fd5fc00000004f2e00009f304027f2c90dba6f000332000000fff000000000601000a023331310bf23d384049a740001e90d2000ccc000000000000fff0000000002c819786a1b697d0001402c10d6c67000260000000fff0000000000009fd60100000040b00028d1bdbb40b20000d7000d9e000000000000fff0000000000007348ca000bba11a00009b0d7d9e000188000000fff000000000000fff00000000000032900009bc8b2d8000188000e76000000000000fff000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 10 0x3ff00000000bcd08000000000000ffc0000000003ff0000000000000002f342000000d36d1700000000003ff0000000000ffc000000029c00000000005c0001bc44c70000000000ffc00000000035700321080bc0001bdb4191d40a09a994f800000000039a000641088705400c84201d40000b4a0f06d004277b9e80000019000cd400c1c402840003f4c0649900000cb4272a00009d1ea8800190640002f0031d0b08205000d281b2543c00307000d00003e24b07000920d46304c32cb01b21c0000f110008113827c1c0022c2600000cdc00d4c3817c0206f5c000691502fcb8000b4001ac0aae4d0038000900f003311546900039cf4001301f09faa0038802800003202e7101dc600600cc90002201f003630f00e003ff000614e80e0580014806c38480bc6411b1e0007c04400e306400000c1897a7cb90747707c4017f160003504400dc00008c000039a19000000001c2d4107210c00016434dc0001f011003db000000000024f6700c00094001306cc545a00023003700001100000ffc000000000093d9805dac24000220d74c0006a04400fb40000000003ff00000000001b80008b4b244001f000e080000000003ff0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
    (.fork 348 (.fork 279 (.fork 312 (.tip 11 0x322001370000006f920800000000003ff800000000007ff00000000000560001910004820000037c90400000000001ffc00000000002e9000458001160004836f520800000001be2d900000000000e540006a158000c88002bd0de000fd800295208001a835075241000000350004ec0006e95800054a001a981b4f08c800000000000001a83a9208000d447a001ca07257aa6c0048f036cdca514a000002fd204000000d41d43b20011623d000a940000000000074000a50400c5800001145d6800550df0002c2000a400528600042b2401314622c24d720f26a000000000000001bf61e1b564000adc0285589802faf4000b607a1aaee800442001e9a2440e000dca2d0b0000a75a50b61fc43800d800008000e001774000a9000850973aa29f6f0749000060df4283b16c21c006850005ac000b6702c70de1100361f84085898447471087001a14000f20f2003498002d60012d8007ccaa42c1102f031429d3f01e2d861000d26000790000017745b16b0001787cbfd1ef160548882f20033a8001501e40070c00000000000702c48b580033e000461af9fe2f4000d2001b7400079000003ff800000000003236e05ae8796b00002863e6f00013c3c800f0a00000000001ffc00000000000c20001ef369160001900039b000000000007ff00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 11 0x2810015f40017d29f4c400000000003ff800000000007ff000000000005c800140800530000002cda6200000000001ec400000000002b30005300014c0005c8fa20b00000000166a6300013400000d22000b692a000a04004030004c4298004c14c4002cd44a2a2988002da00000431000a89051f02c429dca2902661b000000000000001d71ed2bc0016d4be001618cf6d20012f8000a4f34b1a600000e6ec9eb000208759e13c20016d9c90e08d069cf7370538a380079846cf5800000ee5e180069eb340035904a6300100054c001ae99a30e2d8004be07296441000000000001d73464a9d4155904180209b706f0988716e236002750274d40015533c42e000b199e10c71819da40a6138858a58cc2d8e00930015b00c92a00034d703ba0011707e0003220030c8001b2338034f513c75c07000820b10ef09000087c000dfa7a320001960016c80017e148002bd0ad392000bc1f855e650b315b1ca46423d9f0002d8b9800baa000a0800001620569c90004c92a2e45b2f143d03542e04aea80016c2a8006bd00050400000820894e4800008000002709de00000161001a74000960000035e800282000002dd6ae725ad9c90001a46e68b0000004b000ed000000000001af4000000000016c8005b2d6ce480012c003b4000000000007ff00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 367 (.fork 435 (.tip 9 0x17400228000000000000000003fe000000001ff0000000002d00228005b8016f47000000000007fc0000000039e0017800a06019d1d200000003fe00000000000f300030160054c014d00088bc265badc00000000336000006001b8000bcf6353006e940f191a400000000000630066c0018168029a00ab00070670a4b04048000da8e8100000c600cd8003881001c81f430011cd400a883900001b4591c00001283143090980039398327020111583d39008c0465979430002d39002a400a18048c520cd9800421284ee63a001e0007a8e0684c8519a00015709830b800bc82ca20c16bc928003407c5737005280e25268d6d010148e00181001649400813f05e443a834d607c28000044006340039160025a680e800ea6e750006210001345985000709000cc800720e005e0d01d00184db30295f000002686332000e0b001b60003c0000813783a000f8005e34c28500030006d8001c07803de000000000a19f876bc1d000c031a1000605800e903c0000007fc0000000010400295ec60002200374000000001ef000000000ff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 11 0x5880009d80046073d18000000000003d0000000000007ff000000000003b8002c40000000000039e0000000005e001e8000000000003b20001340004d0003b8e7a30000000003ff8000000002f000f400002f03c001620005880009d87e80023d180000000000034f00000017800728000268ee09a3b8001578ed304a000000000000000160001a780005e0f0002bc000ab0000651ec3c4c3ca891e000326af1d6000000b0000d3c000451ec0207f00054808c0d01c800b1e06ceb0001931dd1a0000004082f5680002a8000ba34a13eb40c21ca4d81954300039c4415275f13c000b735c002a4000b3e01c2d15016b48410937164112e28c407e6e4001f59000c04ba0c0a66782c5fc0000509084eb82000a184915afb92b00031028064d2a0257e80b00429e273090141582dc04e2d00061c6680083ef7c459392c20e4b084bc78044001250138dc0010f1080027e179176000d51b981e0002b00000058430e2a00020888000cc20008c801001728bc8bb0003f11bcc83a960c000002e40af30800118238006e40000040000083ec905d80214c0005391ac54000000ef001b900008c002003fe800000000003208462e6648b90002e430ee40000ac47000ee000000000001ffc000000000013d8003a95c45c800172003a2800000000007ff00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.tip 13 0x13710003234000000133f65c0000000000003ffe0000000000001fff000000000000040e00016aa0007658000000267ecb80000000000007ffc000000000000371a00023880008e281c2ef44cdd9600000000004cf1b20000000000000e8400005ec17b0004dc400137111e8344a9c0005d1d068000be45f23930b9a0000000bd8001a1100011c50384712ef058a3868ab020810400000000017a80007be414c05c0002f617b00026e2000aca836c75e35c0004fd8b1a6380001f6dc5e4095248000f7c1b8b4380003a281c000146c0016b51b40000c70000a1c0000c2a0001be27b49be670000131c95f22015009346001ed1190a16cbc2c40001634b6120e0001f886d8ac26784c3800038325f0356bea000bb50a903024570525eb40002b21151836266000000212c0004a5987131c3ac3e60d690084794fc11e0248f5a011ab8896c76c0da2c4b3c158400042580003294a4226580814e21e2838f729bc00016715b84a33042580e085820006784c386204fd1d105e0c5c334afa00000006b20525ec00002e012107edf00b0015e0000aa24e395d050412a00400012e0a0557007e03dc9b6000c458000a6200000049096002bc0000888f974bc287e0340000d324787a311600014c124c0018d200007ec000000678414457801216e80005c2265acc8d0c00049300063480002980fd8003c060000000000000abb9430aa6ac82a90000fa452763f0000a60926000db580000000000007ffc0000000000000fe2000287dc187d200039600031a40000000000001fff0000000000000fff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (.fork 347 (.fork 310 (.tip 10 0x237001c70001b40ae10000000000ffc0000000003ff000000000040400708005c0000011db840000000003ff0000000000ce000318003187432e7362c000000038f1b0000000000de8002104200237002240d44b370002bae10e400000e3c6c0000084002f6000c6404d937822758643a06e0d000000000000038e910008421000890008240034557002433487937800b851d00089224599e000319140011c115b3000000000067d420f8000022a52800288a80ee2400094000234ccf4001bb630000027d328b72240061da20008c364319387198800000a72d8b63483e1e0007cc93224d40c92773443154ea0b1071a2631c42e0c4009d049320c001a0d3980035c3a3024a002590002b308549d80c215020022c1e8961e82b839c517c7627c9e36c71aa000000f823e6a00887238009acb418c002b1297240016000024b8252b2000001f409b980022447002ba38063000944f62c3b6cb000002e054bc40023c870032d00047000008398c18c000f0090f07bac83f000b8002de0004911c00edc0000000001798846399c5a00091152b20006724000db80000000003ff00000000004cc0040297198003e000c180000000003ff0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 12 0x8de0007200008de4f122f000000000000fff000000000000fff00000000000044a0008de0001e5000000da7257000000000000fff000000000000d290002d50001e500053b53b9280280000003d9c25000000000000eb600014818d0008de0f093200058816017325522f9cd0000003d9bf2000000148000c8c0001e544a1913f61443da2671ad9de1ac0000000000330333a6a1e0001482290009ce0009860002812f06ae09800024465c0009a262900020723a19eac000019144a05349300094800336070a3435b13f000003300079a65c0001642561829630001da00b2224300628f40000000d40009bd40620720700060277400029d38707693d0009a000022e347000be61c717b23a0007e93e919728712239685700025c4651ee43c000a261240d0250000a8116e1d422408d7f64ba0002ef1741c38c60009d403419c28509bbb9000165293000a961d516d1290c673280518028f3180e432301dba807b0002d908fc050001651bd000b0528114e0004352757120ab22d0bc0e0220154c0d00008f204000cdb00016510a000b6834814e0c133b2fa91d221c2400000029c087cdb00011f1bd000d8e00010a00000067183e08d0000fd0000d81bac0d0a700020c000d210000b210a000ef40000000000003f7b7908dc7708d00018e0adcc30000d01bd000e41000000000000fff0000000000002fa000221c281b500028e000d70000000000000fff000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 368 (.tip 11 0x4c6000ce0000006ef21c0000000000337000000000007ff000000000003d4001648007aa000001909bc000c8000001ffc000000000035800029c000a71fc2bf0a4589e73206400066e00000000000e8e0005b897001318004b30bc1e49c13d7aa41000000000642ef0000002dc00625000508f513533c1de470e6202000c856a000000480902015b8000b72440026900ca300007d99809f36450800312002a7a1f000400c8000b6e000929dd0006c01ccf211815c9999a88842c9309000112d5980016e640004fc0523f00012129423ecc0000964500053d1f241080000606e440010b36800294803ab20400017f1cd40ca20a11440d2809081d65a8591d18321087c1d91905bc36ddf00025042000aec2e4968bc013284f98002c23107ace900170c0003136202eff82f1804b8005282144403a8007ef01c6491724e1cc8009ab5c0c021930119784000ef13e002b2961184000f195180218c5080016c54c1564f0000c468800cde00077827001768b08c20004c4e94973615680d8002821373780017a27c006e700009c000007eed10610001e600010934c9800000110001a840007704e003eb800000000002c58ec30ab48c20001f4386a10001344f800ebe00000000001ffc00000000000e9000361624620001d800389000000000007ff00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.fork 374 (.tip 11 0x6130007ac00000868f2800000000003ff800000000007ff000000000001a2002930005b00000024eb6000000000001ffc0000000000372000234000f58ec001498791e5000000adea300000000000e880005d0600015040052600000000000a4c3c8790000004237b00012a090006b40003a8d10b91d84c8002d83ca00079619f5614c000000e5b8c000ba11e002b9030b46000b78ec1f0d0400000060088006a312a2a40983cce20007e9710006880047022c000ef839bcc644000e50ec0031c8221ee258005650382e4000e62126320820e0001342b4f64460005c8b90a7848000c92fc146bb000c1e04c210530015a4ba8d311e0022a2f10002f45088cb6c0004a97d0e23d4415c91ca0cc900009a26987c0b9000e59d50002323c819d9a0eb888030aa116326e28641302d0004a73c02f45e8005315980413e24c000b2836c820dc000d8039934000fc0fc0025129e0000011c85faba000208000382947de2601415c7e000d060007e0000015814f00000040c9d5c1177a00000001a427b418000fc1f8007020000000000064f35c00000184000528d8c6019c00084001c080007e000003ff80000000000223bb60034e8000002384a6740001dc3f000f0000000000001ffc00000000000b0800177a5c558001ec00384000000000007ff00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 13 0x15d000028b80004039bba20c0000000000003ffe0000000000001fff000000000000031280023a40004418000000e6b8c980000000000007ffc000000000000390a0001bc823c5d23fd2d44bac80690f0000000bc1a1e0000000000000ee70000460149000597c0016860ce0db121e00097580011160000000eeb8880000e6018c001b080000eb4b2c35227901c6cb0097000100c90f773eec88940000000f770580002301630002d7605bb7a830454c53100060ac79e0000ac832c001a1e0e607e405a154cbc800077c53a00013d40376f30e78828806000b2699940002ee178800343a06c1c20c000017050250dcc10a33823d00030421c50ee8d2c3e334f4e0000024637b0a15ee00003992780002e96000bd5055c32640d01b644052c10c07e8002452ac40000c6c6fc1abb3a01b86f04ba18a0f100019061028394486000c018f9862e3110f73a91c7e00022f8f5406575c04062982f81dc1af80035320001908c200015ef2b3865825a0004f0587824442b23b000059003bca306f000048000067540003210c80002bca88203480012ee000ab200004c21f311c0b8c3399c200006a4610000da600006420000005c4910406900019b87855ce19ee2d000000024f804b6980000d48640001cdd00000000000006cdc7e80d200010d00003aa467ce100d00002f500073100001900000003ffe000000000000072cc3401a750606900006802cfcc10000110320000f3700000000000007ffc0000000000000a2400019ee6346660000ea8003c520000000000001fff0000000000000fff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32000 in
lemma ok7 : test cert7 (First 33825 266372) (Last 33825 266372) = true := by decide +kernel

def cert8 : Proof :=
    (.fork 348 (.fork 184 (.fork 248 (.fork 362 (.fork 372 (.tip 10 0xde00320000de00000000000e7c50000000000003ff00000000007a0003780043df9001dd8140000039b20fd0000000000b6c0048c1443c0084017000270701c700003f4000030100000128d9000f200216001d600000001c000221071c00e400000000025d000c774c003601105de80021600000000003a95361cfd0004a5580058c70348fe554177fc00754130016a87800000265e4ad684003716315dd60012a1f0000a80067d1b1d4753d58a35cb30d9650a9bf0107c3600040d245647b17d303388e0010929cc33110225cb04d05a53c0086cad00105680dd000558b07a560003e0c15a84f55c0046cfe02d3600000000004859a2b474001221b18105480155a715d892562728400002f941400250ec2c1ee000ee408376a13214c761b4d515400be50500000508dd4740058000684544186b1ec5b9c0bc0018203c0000000001de0ad16340003f51a002001a52918c0019218001ff001ff001ff0840033a17001e71148e2380063148314c5000007c0007fc0000000b8c021200035000a6c00350000012a8380083800000007fdff0011900800b8400120d40032a00000000007c000003ff0000000000002e10011d002e10000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 10 0x2ad00151002ad00000000001a39600000000000036c00000000002fc00ab40000151002356540000068b48c40000024800db000248002480016400878000d03480400310000033a0000000092002ad00247195516188e6b160001c90d2011a00000000002da000922fcf82fc0019c975e463000000000027161660c4000004900091c00828004d5ae000fb1d62900118a6000000416893b42c0024924000fc000de2d0bd45000460bd1384e3265c2081c055b71b1d1000cf0a0a74d8005e000570005d18d0008a154c26a0da2e4094b8388c80061942001c805621054402bcf9954002ec9e2b4aa684bc1949b2388e0000000000159876148800426261e213d2e130ed0320832e15568000023672000218281ee550015d1e000618ec45c3f2e000000008d9c800000568bf53c7c4b000640456c05c0a0ce788fe195841b40000000001e503d4a22800504cb001ac0d9bf0380f0020c0016917a36001692bc0032dad0f1f2001411ac007486d6c0e402000720005a45e178009d0002fc2223800944001ac00000ec584cc5a4cc00000721d70018a000009440047c6b00393000000000072000003323300000000002740018a002740000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 396 (.tip 10 0x29003d5000000000000000107681500000000003ff000000000094c000002940a2f0017088c290004148a9b0000000000cf400304c100000000a33305e1a8005c02b91800104009c000000c1000ea001ab0018e63000291c500239074a6151225358e638e1001826480094c00390404053600000000d6281e13e00021400638da3a80050c0019d4b1318624cae000bd9a8000bc024cdea16cb41a0b860939000f84689f25c005b54032400311ec214db001043dd4f1c4006080060c005800059ca221d37000c9264af5ac346a000378b5348683e182001fe27d600005c5d8b175c00310d32dd1e2051b238f409d1b000000000025d9e69043000ad299b611121001433d4aa5051270c0d002007c4000901b2865d000f4260007887c5100023cf602c00801f10000d544bc5e4a1400007285b4fc7f16cfa4d5ce0928a0bc0000000001e314d0c108004cce3001e40019b0b400119090bd441f20d001a41d80038e0e001e7000db36c00764895b4e0000007742f5d04c13000944003240838c009200036c00001275a88c59092000007c5c1001ad0000092000348db00323000000000081c000a73c260000000000251001ad002510000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 10 0x3830007b003830000000000053bb0b80000000003ff000000000000000870000007b00151a9c000001458e6f0000000000e0c001ec0078966788008712f0180650c2e960170ac00a3c000007b0021c000b2350b6000362b171002870d0db0014c50d6f5bd200007b598d42545a245fc3f87a0000000039259c03c8002f0005bca0710002a9874dc5e1c852765580013e7f4002d400431d218cce0a51d000f800086590de184003091a308892d58924520000fa305483cc9571400370d639c00400ca57c5a001371e8c4504117802c3601050000575c5001626d0e704460608d9660003b4c632ce6161a1388520d4dc0000000000141da2a88d02c562c5850f574050f2125176256363c2f0023f63c0045c8b1463700171270005b09d780090c4d5000008fd8f0002f41c8057c5c5a8004fc6a6e07f00085665d602e8f0bc0000000002470013621800550e30015c169c800000149110b93f2b611001072c00038de5001c700154240007705a720c4000006d0004fc852b4009ac002c05238c00864002400000117479034610a00027631c5001930000086400408900036e00000000007700009ecc42800000000026b001930026b0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (.fork 160 (.fork 357 (.tip 10 0x115002e900115000000000000ffb00000000000035b000000000048c0045400299df001dc87c0000003875dd00000000a31f400718007180048c635e04300c00770007740000e1d5a400001c66ec0000238001c616400699dc00222001d2000001cc776519500000001bb000002f17c21839000000000913d9b5b4f60585d354a390c0080c0a7c00039842665e90007cb403829800191ec4849210d1800034001a21ad592d8001f1992c87000184618b71d8004c56c17ce238dc400097275704cc004dcc702dd21343c398e44d4cd2f4374840040c007dc000195b45c6650400748124213f22117030cf620df2e9374116f5892c1452501d8e3784730d681203a4713e374901d597014006140045c005a4dc1214a0017920868758512e48324d5e1212a5bd09001bb4b0005a000634f34fc323d53300131540f8000f44585a0000000117001b92fc330f8204553b00148308004895e1306e1369a0012c0000000152002780015b2e0007d0c2214852240077c4d45c00001bb000bf7b00051c0a35400548000023151c007480000000b9d170012c51c003280075d52002ac00000000008b000137b10000000000000ca00334000ca0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 10 0x26f0018f0026f0000000000003ff0000000000003ff000000000059c009bc000018f001e885800000007c20e0000000000f5c0009c000000063c009082d000007a00083800001b76b00009c00001ec2ade3001ae0b400505e800216001e30003826c9b47189002125c0005c06d2514e134a700000000050311675cd8000be4c4531ecde4103d53000680187216e000d3b24004100016dcc3c8325e83e4d10d001b91f8f60bc07321bc1845b091e4320fe3904f0b9c0254a850cfa1ecd02e97d4dc04460b014d9a0a4543e0006a962000c11f835518005ec001813e38875600007080236db41d8a230c1a820d21b189309b35a4e211964039581a09f4d119001311e11c464481c16300000624004303358cbe1259e0010f3540077896234be0920609d126ccc2001dc45400618006b8b13910050c58210ff5d0cc001614447600000000d9001ba200002e458001620018b1e0006650317c0217ec50013900000001c30023b00143564005d8fb1e078000008a85f36400001eb000806e80042827588004bc01002125d0005d00000000c94d900139428004e8005ad31002cd0040000000a280017f9f00000000000013a002c40013a0000000000ff40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 372 (.tip 10 0x17b002830017b00000000000abd40000000000003ff00000000005d0005ec00381120019e8f8000002a5ae690000000000c1c003dc173800068c900014e08408654009a4000a96b638000ccc40019200233001cb00000000e8002600012a0000036905241ae001833a0cb3a800241a3001c800000000731ad546d4b4000ba6300864c005b81464000720532514e0012a8e028228412e98a49c00358de2d8f9002590503f538008709426c002a1b730cc4248921d225000fa274970010e24e1d000002c9a3205761447f4a88b4f8d2234005507c6fc004b800001e13c51422c6243000501051dcd03ac79449120092b445c18f4004ac172ec5860d191593a05925230d83e5600224b000004ac00258d9435be000a60015545c006f8a42d0522252123c87705110028f154401d940750004ec584447616d7a5d0a00009c494a40000000000790471c8003b9150021e1710d0001c581ad00111002490016f714c93a603001fb1ec721c8008e4b74343315000720006d400000008e4002780026800a74003b800001e941cd9570d9000005be8f000fc0f400b140012cee00310000000000072000003253640000000002c500139002c50000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 11 0x51d000b840051d00000000000001ffc00000000000007ff0000000000021200282800000b84004cc66400000000998cc800000000003138003ae000f78170b40028e80000000266000664000004b03680000c1bf001350183c412ee29438005c2cc8003320013300001b3326653cb120005a8a92b73040007d1d33987a800000000000002a29160004e8d94b4385ab03c5aa001d39a51b89d05f2e100081a840901a22d49e39b368360b6a1f0c2840002a31b44d1110008bc2f87806032ad14582711aa3f8d5ab91749b056ada1b269978233170000f8bea0208d0d18e2596079659c32e40013300073a000d980000144c561642424b9408003fc704ba2520a283ceaa7f20c618ea4a46b4000c30d95b417d8e21a08ad74002582366212b19b2870b40000030c0018e88b42ea18431390009012e80362e2c1598751e66649882a948750004561167ec003586440018d00050c76c3429d316d80002753fc56c00000000259b00241fa000e12a3000e640e26d1740010f1d310a8100049e000c49be0d96f8e1000399000708e10008a44fcd90ab32c001bb0006c000000000904000000e15460023d000384000004613d64197e18c000001894ec000a8c000008f4000709c20018f000000000001bb0000019c8c60000000000055b000a8c0055b00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (.fork 391 (.fork 188 (.fork 357 (.tip 10 0xa00035e000a00000000000003522b00000000003ff00000000006f000280004460400000ffc0000000402fe00000000005b40058c3f688006f0483a00000000000ac9440000100ae800001634b8000021d0016d000c99300000352000002b00010c432f26e000000012e0fc7435547000e80000000000400d1601ad0008f34c2db40007c4006c40047d043253e000aca2075000002356a778000b500000df071d816092440097d85525c54002b83605809c2547de2000fe04cea0013b38d4d0906a316102287d1b815860b82ccd733c1d8041f8f80061c00262192cc6801892a244622cc0149962105743ccd300b60e53b3e8001d45f85cec1441f0da581209d2bcb5509ac002680441101dc8495111803328a0e0010a270008586634803000c4000bccc00003c003cdfa2c42d3f06688800410e40020d18d8a34400000002de2775c00000f1604601e46b0f216000a52ec004fc00002100591f2e0004d112368fe00252001402a000a748f054157b8004d4b8564000d5b8374212904d4c800764002e42b0034329400a4c00000356e2110003560000764003c8e40031a00000000005ac000d7112e0000000000227001d7002270000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 11 0x6790006140067900000000000001d7850000000000007ff000000000001c20033c80000061400000ffe000000002adaa000000000003ad0001480000000030a00337800000000000a0c1000000156cac000520000014010eb87000f800500a2f60000071d000100500000a414882500000bf92d0004b4259478f800163c000000000008a99b95a6d8001a82ac0015315741e619070006c05b07a00e000386961bc000000a4c4e26e0015710234cb08003b60008e4c68009b45e0d5833001299040b025e34161a4b0007b49f8004728386bacb144674003c51e45a0a80a059a3fcda21f084b08d42555cc0016f813458bcc721233343d2298000d6b84a725a24a2397a067238b08002fc33a000ac1658b82181494f3dd0444b0752f87418995114a4909c92b10ad4130a4c000248abd0b0002bc7e0008507843c138001210001b2a26000150003f0ee4dc0822e43d6320594885fc0029b6743c0d80000000351e4836f60004a1765f20009919c000f840020236000111800000f5051131492000fba3a282c2c0043b00089cec8008986c000000854000f0a4934a000213cd3ee0005b8b7522001fe8003b20000064e360002ed800000109e6bee000001a48007fa000b79d900189400000000001118000855c924800000000004b5000d24004b500000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 439 (.tip 11 0x5e500000000000001bd884000000000007ff000000000006a80025500000086400000ffe000000004177cc00000000002c98004d68f80013b432002f2800000000001089d40000020bae40008016b0008f816b06000ef400000432000006880001b884000100200c5a8b0010208a977702001142190015d400000000000ceb8d396a940028c5ce0014a0744c80010c80077a1c0381a80005db0f0420000018624c1fe0010a0ec4d0684005450006dd448005a0bc4348260010bd930000fe89901b5f000741141171404040033d4682505b3062a09f0548a9298c312b07510e789120f96b2001bba070067e0d78bc510001c4000472bf06800055070184000306a504697d4f82f50f9724a86d04e9f932687c5612545ec80029543b24500035f0004fd509b50d071c67bb3000944b291065862400192386d390c0f6388788d082e23ca99550005ba001598af35e44c8c9c2944018003db6560055b30d4dc954930e634c3c136a4a000df07aa60100000c92918460002b0569340007b0f634120400257126624ee80061ea3ca49490000002c74f000000003bd6960001b03654c14e02000438000002dc7b2001c1056000161b24410000016e0009d80003621c001788000000000021280077a0022080000000000522000b700052200000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 11 0x7ff001f2c0003300000000000001c5c73800000000007ff00000000000000000198004b559000000ffe000000004db64400000000003ff80000000139000ab003020000000000000e79540000021f8b2000000000016300058c0003cc0024dac2000006961020007384e30c6184c5df00072c531cb000298d9cb101e13c00000000000f5b1642aa100000030c14e648007ca0020c8003142811f4d00005a29a8de000000ef39c508114ad9161866280033e14c485c28001e03bcb0883001029d5800000664fc37e0008fc279c8000be09320829453cb03c21caa4c240484e8b24f40a92584a9b80eb8000019c8b6000b558a09d12a07a1e8d029a9dc6b90948e6011b8d43dc528629175d29ac650004aeba91383e2b6c80760db3d8a0868a4712a468004d7000374f01f439087c0028f0009cca409d6e26a83b0e14309794b8c12644c92c00b32e888df865690001738833725a43fa7a77a17c0038a6e6001a0b8b4469105e197522000e721f000ee8751f11a2218e4aaa86a0f80b8008e6000a11422b2dc000410000684d08007a48ec8f91f000000007a8062000123346c40005187e43e0025e000342000002fd7c2001e48170000919a4a50000914f000978000911a1001974000000000020e800716002398000000000053b000b0c0053b00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (.fork 330 (.fork 271 (.tip 14 0x328c0000d72000328c000000000000005b0a93c000000000000000003fff0000000000000035c8000ca300000000d72000328c00000000000dfe86c904d00000000000000ca30000000000000000000000000ca3000035c8950a4f0000413400037f98c05db80000000d72000328c000251a35c8d7235c80000001ae40000d7219d21b200008f10744fd04f4d61e000000035c8d7235c80005ea1ae4000251a00000000000a651e24a409cf45460c6c63d583477a89dc000946800035c8000000000000000000000ad99e6821c1bdc0493a3a18f331461b000160d04f0c350001961000251a00015d579d466136281081dd2c600bc8a5100005505c41c5b18f439a2c5000064ac183514850f2ed05531c76031097490408fc61190b44495b6012619543bea2d0000000000043f80005d053a4258ccfb231c000aba0248423872502bde650bf58691be04dc8b5c0002fd1f9f0db10090000d9766e8a0a27c49c90001ff10db557a1c4c50b5d289d42dd51b121d546a0000bf4551ceb93d201a7104623900013fc30440007d50000665c16a31c4300000116d5ca400047c000032d12bd450ce023f080007fc400044acb300001ff005018ec4d9497a3bc82fd5b9621930491d20000c5433940004128c1100023a2000112b14d847617e90ac5b95327000040267880003c68f1a2f358c200023a2000104a2cc0000a6745362fd4bf531dc0001bfe5d82cd00002bbcff757f40003a243993044000920c0002cc00000001e67568400088640000000aef3fde5170000aef3eac00087280003da8b3000034ce0000000000000077940005b94f376788000000000000025640001a9a000256400000000000000fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.fork 355 (.tip 10 0x210001ee0021000000000004c6cd0000000000003ff0000000000000000000015940002be15800001318c89a0000000000840007b800412100005699c003a8ea7500026800435e642800434e100126750003a4ea3a8002b52600140142320206f0010d6a5470001a3a80000000501d40022a000000003b3607b9e49a0f000001bb8a0008a8007500000000000ad000b2a683d0a4002ba193a4fb068003b0e7001503699e000d993c282c8390931c07c9c040007f88f33ce7001c700035614a5358001e238150471d026a0c3141474219b81ccdc8dc5f59c003f5a91812411c28b2800300870ce53000bc1f4eb0015700202050b2084d06e8311c0c400290000bf1c47a8f8213c0db1c04620136590b13cc1d19e6f000a92b80da6800350670c6022c515698003380034d6b32cd72dc00a9c002a09707a48148fb000eb084fc421fa3dd0d000d14f000280ae002b0014b11c0009fc507c0df04400810002ccb349519002b0000a028000ae4941003310c003f21137c0013d895c800210342b800af80028000002f63200c418110010d32e250004f38c00a5c00248a00035e0000000000b9c007a8cd5180000000002cc00132002cc0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 13 0x1bc000010f8001bc0000000000000047d5c100000000000000001d800000000000000120000378000000010f8001b810000000000807aff07e000027e0000003c000000ff00003fc000000000368603e23e91f6e080f20fc00008fb5b32e700003fc0000006f000017231201a6c9760000005fdc00038a2b7d4307143d600007fa610af800010f80008db24e800123f0430001f240000000000418000390a1011d8a540000003b096c00002419b72002000000000000003e0000a5ae0e434261000047924e22b990cbb819d5e1800000091f36ebeec0009ac8391684cc01250004dd87f66fc0f80c51f0c37e0b0b86800100200001192ca6972ef80007150400b81cb479419086c86b8e343a12ddad9897eb3d7fe1a592d6000510a76cc4469223103f272c0002e793a88d707f00016411761be1839bc4000fb618595a800096e5ae8f30b3243e1484ed000047a1fc19357ee48e2c41504c122c01e89f496ee74a288034cab915e00015e87d42e599002f904e39c09ac48c114b026b98000bae00041625852c04a31d506fe8120003079300000d2f38715f05ba7c707a13211c32543419c9c0007c54790000d144bb057c92441c6e51cc8aa1ec25f885f9ddc4040006d50000f607b02f2aa880012f900021289ce0009b8969c69827f00000009a11bc3b8000084097655b8000d0626333d00024380002cb80000011e156803313441fa0001b48d8926800010811bc00084e8000ece597000699c00059700000028c20007c895d55f0000000000000130000033f80013000000000000000d338000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (.fork 154 (.fork 412 (.tip 11 0x40e000fc00040e0000000000042d7a000000000000006c8000000000003b20020700042c7640000000000000216a582f00000026c0032780035e1990b0003b20020721600085af400017800056ca455a000001af000ea00031a001390000000017a0000002b3280861f10000460da950008592021659c000a00877e0000000000008101e0618a85609213c29a68d660006340010b15248ee1df908400036a318bc40000096c340684ed209791b87c80041821c158a1000592974f38001433803d9442864797f9651368b4621f41844bd8829c00094837adf2227000015d79800134140178959338ec906000f70cb21cbad3900036c2ae4580043863c42b37134918f484f2f626865c1524a270c884d6ccaf4001072aebd0002b127c2993c1294e6a244d28301456db729800063812b8e17aaaccb0c87100c18396f000a5c641bd6a2001020000cce2d7280071a000d400042e32c002b121eb383593a3181b14f49f44a4e8940002cc389053ab00114cc994c26c001da9656149f00a85461600108a1104b6d400166000000000007d0b280a81527c0006b4ac3d40005eaa151c0005e80091a82800000504000005095be0020f00000044925ca00002f6468005680005ea820015f000000000001f00006148fd5a800000000002b4001528002b400000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 12 0x9fb0006030009fb000000000000583a7b000000000000000fff00000000000011b0009fb0004e7000000e6319b0000003e87c4452000000000000d8400027a26d4e700011b11b8df19b5830008df19b4520001606866e400000027a00078d000520000ade0002e8000a7b0005831315f22883c51342944066fd0004e73894e75f700040411b4370ff0000000001bb20033171d1ea14c2664fb19f5350005200004e70006a76c37e505600018ba8922e1270004777cd24900042e44225839e000a9406b1782370005e24b83ea00001e9763421d002538148b5ee00038b3b41cb01738753c58c00050e0665d116c3131ff17564f1dc58220215524267c063a670004d00372ff5644a700046f0b89610002f748d22a31b2974755020001803680af76f2bb1d82f30e46815050092d21a770400044f29e3d429a44541d5c50004770533c45784e907f39300076514548045b01d6e52204590d500061c29d25a8170003b300022961d56a00074a0004350004a028b0004da43c4c700040d2f01163e18874a92cd1cd0e234a14e3397480008b61ed2cf28e14a6fa27d3e65910002804f7000462462036a8200042d0000000000008b347b0410412790003966d74a60001fb46b5350001fb00089733900074855e0000009b56070008810000002014669970001fb89700056b0001fb55e00035800000000000077d0003e67264f100000000000056b000a9300056b000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 375 (.tip 10 0x2860017800286000000000011b2c22c0000000003ff00000000000bc00a180036068002f61a07c00046a352a0000000000c50003a85d520000bc38af8a028023b4c0e27c000022a75000000ea001fa0b80000000000000035e0007c1f610348a9000007e942001192f1a2670005a5555000000000000e6000736dd2a0c0c2308b850800244c03e48400169730a0000658789540400219e113c7f508ea178ac05d5a45cbb1dc28648d848800125f42fc6c45c8c4ac9a0c5db339201f04c5a13a000cb1c99f1d52c000de4d00c3812d3186d39c7c5f0ba2d4543914a4bc49158be850002097217957001046c8004dc2a255a929c42284706f4f9180005a12c1dcc95a075208da3a138228db18917511600008e245e60016a1c01a3dc0067d2801d040013668000260002e19f48800498ad2ecdc39223000c12b8f034cbd2744c58a4f5a446210af494435bc3844400001193bc76618b67b521008006bc00394e520de600165225d7824007d4bd16c5b0c40013e8d3a400001ed4ac001bc6f280007d400000310021363c0070400000875961100000440009fc0037831003cd00000000008f4007b4e949c0000000002ee00110002ee0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 10 0x257001a700257000000000048e6d1b40000000003ff000000000031c008000069c00002ff0006d000ff920b60000000000c7c0037c003e05715c00800ff3fc919b4241240015dc578400000df0023f0027c15f4f00000002ff0006d48d3d4552b000078552d000df37ca20c82a000847f800000000010b0fc8053106000b42f089794005cc83754005ed7b610ff0006f638f5374002f23b000d6348af25cce0017b2b483294005dc9967800175aa46000418386651c001451dd31001522b15a178ee13d571cd000013b48c8449c3a1d8ee550329540053c213cd083b0d0118a08b01821d1b045e000142518003f8441653b3b4862e04b6b0f01dc184c8fb4986c394a03fc874c556031680b52e3796b18445291dd0019f088545d02b5e49400146158ee6a00036000269a04184741468424ec3b19d0012422d9c0bce441400545f86b45816cca4186b618003e432001103541e6a06c544f3000b44cc003b8df32d7a001a31d5e679800860d50b82e354002d256310000b9d74240f2c87517c008600000000002ac48c007e0000002e75df80002e350009e00044400003ff000000000081800545794cc0000000002ed00111002ed0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
    (.fork 136 (.fork 344 (.fork 168 (.fork 363 (.tip 10 0x1ff001ff001ff0000000000002a356c00000000037800000000003fc0074800564a600158531590000021af20008600000bf800400004b02c34c00421543ac00560018748621800de00000100001d2001fc00180324fb2d8661b94b21d590000000000219fe001004b0d635856384b91e89261d7d194d00000000000000755e4007000079c0046c8c4793c2cc0040000904a2001436412a4bc103113e0ed05096001545c1d57c3098015c4a46d064a8000511e16deb0009d138d319cbf6e0732583f18ddc000f02c88a4bd1c504003cc377580093c03324b6319384480059cbb500cb19d28174815b8e814904170d81e9bb000d5159744840026c4736119388da0d12618588345f80008c3f8b783025001680d661000fa308006bd4734c063c044594a17e0000f0405d8fb4fc00334535a5282a42d000b87493b00000000d832df5001271345a6f0005d01f001ff001d22803200000a653800065404a2450d6169e7002171c8aa5540062ca04c4fc000000b188730001104a5b08b00000000ab62c0047400000fc7403440d01000443b2ce000e66b000000e05551d002e100000000007e400731304040000000000e00031e000000000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 13 0x119f000397c00119f0000000000000637ce3c0000000000000001fff00000000000003018001f68000618800000130467d0000000000e1d8f0c0000000000002fb200041280d948c1eb20c08b5326cfa0000000d28c6f1e18000000c096fa80000008250003df4000e4300034bc7e67434b800018de000113bf300010323001800c12f7d000216d04a78f3ba0a8158656b0e2094143d38f569866c0000000003f3000043153b8001e3800087d8058ef000050c3cec8fe0001f100022227b000000014626005a6075ccd488709718bc0014d51d504fc0cc9f36bf22300705a139e1fcdafc00024022a0264f35061153870c4e300318fe12a5291d38000bb31980eb8df069ea8c1e72c00cac1b243488ca2ca000b010000af02c0318b4e8f9e00033e8dc203c6b206a9a8ccb244c72c91ec67439200014608fb18607f12a0238af55ec91e08362412849d1dcbc3b50549cac30b2843e5cc680cc4e21c2184661420b02212e0a2b1b90002ae88f2000374408509604e07708714c228295a00004c00304c4307942600028a800178298331f14fc000017a77a8800000000001790ecaf7406da0700005155e08001e500000012bf4a76a861560220000000acea98400033f2f41d85afc09428abca00010d60002ded30a0006c89f9cfb47da0000000000c78685000067626d66b96200000000000eb15f60001d600000007da82500014c25e80000ced39f2f30002a751140000001d3a2ac3ac00071480000000000001f680007da2984bd0000000000000074e00062c00000000000000000000fff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 372 (.tip 11 0x41c000f880041c000000000001e14e8ea000000000007ff00000000000476001e98003d2000001f98627500000074f15c000000000032d00034800cd00484847e400605000000840f05040000016acb80003793400107c004aa000c3000000000001621061e122c0023d06e0dc99cda0007bcd81a0368001582420007e4e943347222c00000000f9c001a23040022f03e8c6000f3800524aa0fc00018000224ae80007642a9d674e0010f1720207a80053d1a8204651646e4c285d84119aa459e0114563785b46e0005a0240d700c5ada5aa50c807402bf63305d4b1845460c344b1fa1762da4d858a241e1368201bcdcd150da35e2e16024f1d29ac001817f6090f88fb29e50c0038c28e3988e96868a3149f0c11428553c9043d41889943603b3d82c8f117c891ea91e0126c0834810008dcf200052abe84220f0b058000079bea278000003c8ef4fc800270211a09ce2165a80020e7c00009915c26c00056c4148a4f42d09678c0018001c000eeca698b3160014956c00103c12a721940e91ea1112ce840045d06c960f5000734b6400000524001491577de1182323857c0bc000000003d5c2000258000005255b2002b60000000015c50000031a3c800000a3da712c001b480000000000149000001a9cab8000000000028f0015bc0000000000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.fork 355 (.tip 10 0x2710018d00271000000000014f760d00000000003ff000000000011800388004ac61002d63cc3400018a15610000000000ae000518005698e0000095c0002c00a083b4b00006105b840004136001284d4000ca3d1ed4566d1d1f4400527e00180000104323a0001163c000000044c005a0002f6242a8f00000000169000a029c7c97400b24004d4ae421510f400410009408f000ea0758c6a8001f112045240021b000f7001157fcd60002e2d5955f8002a8274c1f200011000bf2b83d7fca12b014096db000f40d4006e549148b417ce8808188103844c292c587464133f80087cac248fc0018659c102d102334e90024b044fb001366bc113843e1adc32d8322f44b5cd4f0b202108912387d90045000f4016cd000e621c00960cd06ce116cb30e43fa7016264003198e558251280c898ce19ca6001ea4cc00304c229c7b0923b17d6414c008c8006041706a22164a1318006b651029da06d0d29800484b8089a600258090db400008f8ad1300055c0055c8082c0f1b4c06bc5a000000008d788001984c003042b44c8104c00056342c10007c74c00001185a4b20034c00000000006b40015adb334000000000154002aa0003c0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 11 0x65900069400659000000000001618d88c000000000007ff000000000002040032c8001444080061719e4600000089cec000000000003ae00014400051000204001bb000230002b3000530000001b6c90000000a2001964004a7000591713856e033c5818000159800298000000db52f000408512b556a7cd5a0311660e4fb4fe0ce46000000000ec00011823027a53800528314509c0304d6cd58001ce002a59800006d8002987a6000d01b60007bca6ae42ca4bc611146ea860b201b266c61978003261e8b8c080005786711738a3158f99d20c57012c4500085c41800678a0c5620a1c6381e486060a5e07714d2f0ba8ee01f4600be1816221e8fc0024a5e609d389282bc820663852542c45c1bc75a4e8730251b0d34b98f142823cc735c076fec6282b32653df81ee0004ec00588000940aa8007086306c25c0cc77c0010995a5a80001e2cec658b00031e001c010b3627ec002ad5a8000c11773042c02934d5105c4338936b2001779220d8d18001c834607da0c9d0ced2807a423aa2611aa39127048003ec0008794d00092668c120005a80015d1b170600043985528230000000003456c8001a2000006163860924c02400021d0ed5900047e258000000022a0d1001cb400000000001a080010f684ea800000000002080017d80020800000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (.fork 184 (.fork 161 (.fork 411 (.tip 10 0x25a001a40025a0000000000d40002b80000000003080000000000254008780032cd900000000000008f685ce000003d800c20003d81852c3b16400362353c0002bb500000009a0a60000000f60020500207001658041600000980000001e8dc00134734d5bb001023a4f52b0550f881361b22b99e3c08f6a1a854d0321c99434128480d7a8005a183194dc20c004b0e135c005340034d3a26889330ca0011f000bd1b8b75807a680520a5b70c90922cee33d06001cc154f50013f5a8974448f001912d4ea1450b3a8fe30400634a24401d6540a550001f10e3f5630007b790006100032150380c82f862399571515f309dc194006788e3a8b51116e31ce71110602974399410821e0c8001f8af3f80039d550d996000e150c00724b13680033cf01a04da2cf5002511e933284277b400448f22b47d278fe5b8fe0012a22c300000000000320ad448003f918001e11b1330649430da80e1cb2ad57000000000035617001e73541240c0069d1f478001a00030c007ecab2ac0098064000000001784c0039c040012c6d11e78d57000002aea70013919000000003f8ec00312000000000030c00002a755c0000000001fc00202001fc0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 13 0x158100029f40015810000000000000677800261e0000000000001fff0000000000000175000272400053e80000012186f314a0000000524d6d4000000000000339000031b05713021ee07e0001aeade60000000001ad61530000000a49a47800000063600048d8000eeb0003c94e1e4a225100024300000000a0a61e0000930498f68ff00001e48c6c9813c9000119c52811aa34d288de66f30a98f8ca6c5e4a7242dc73342c802608e000622800184c2e34132cac8a4000470862cf568a22dd0000fb084a3a781e0ea881b00028e00010f50001284c487ad4c31eac000b7f1179cd0d4461238f22e000100d0239cf04884a11719e15a242602299c7cbd6b481a889e147ac1407a87291b06c042a8149c8609d9c90000bd646630a29f883c0005bc0db1b8e00010aac611ea5e240802211967e70d09cb4738e2714309e0df2a4253d8e78000c522f21af51ce44401eab08c86e6f03557900000002e421c9be20000141e88cd6ca10001c290c00fe4d02b5cd5400010a9e6c1ba2edb4c8e70000722575b7c42841b0678800155c8d720b990c93c3ba87d9f7c00064f22b0b6c0000000000000b6c6d34d700010be56d0002f30ec668a0000da4a1efa626a3e40468b5e0000000000000441b73000123200017b116c0006b93008d1400027c8000a1e00093588d12540008e20b6c00000000009ca2b637a1390000000a087b61a29f20b5e00000004694a00002d785b60000002d6986027200068480000000000000a1e00000052816bc0000000000000ee9000445400038f0000000000000fff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 407 (.tip 10 0x304000fa00304000000000049c00b5c0000000003ff000000000019000b48003e8000016b768b800000000000000000000da00025800320320c8004be9300000002d749c0019a934100000096002d20020c001906883b0ec008906f0000093800000667a5af00096258984a82f264902d4f467d6b5acb8221b0525042a800198fd854006c000491141f5891ac004c8005490d37800001e9410eb210552e8fb001912bc5335d153096103ce60e062759111982548d3c1551c0d5712645669c3439032269a7001702bcb52c0785288e314fb35c846f40b1457819d9d20c296b40069cc704d0f3b9880f466444d91ec3f529d20984c249824287f2a41f3355e4f0000014460cb12de070ec001a440a4800170c9002b50e0eb20c0074d323e41e0013f0006e83981000df1f1567380019c0562d311acf90007058dee0018851400000000014c00010720007385114d69001634c41d2b0d017cc117e7d001818d94b04225001d9000bf758005a4db1d4753e0004dc5f484000015b1b46d0000000115454002f8560021b5b80099c0000000b75210007dc50000000075115002e9000000000065c0017f9f000000000000000003ff000000000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 13 0x17bb000210c0017bb00000000000009180001b9c0000000000001fff00000000000001320002d1c00041c800000151857300000005c86344e58000000000000368c00025c0498e1812d09b80260f2ae600000005cfa360000000000c687ba00000004b8000559c000f4d0003e0cc1649524f80024602e1000000272c000211108908afb1000177c97070c4d200012705d0022af8d25caec4028b9d8d0c68422ad440003e440386d61c00007a68000e1817155225bcbce0004059d11154447352800046cca55e68aac58678a1ac99280012a21d192a0b7c4c446e97080008e2000173ddba5d12aa83ec9471500bb9128c367111560e78ea076335b89712a6a1600034189585811e21cd92786632e7858590e0008128000fd690326aab082dc47664a8001c962fb197a6c8ce482d2f5846559e7af0e7a31ca82b711748001082cfb2189374a3a1b136daa811ce07711ba9a50b4b0507c51b800011a23b2281ffc00029095f829f45201227584d80006fb2ae4a2e11b06ba7000001aea96197000076014ea189fb80000f8800197891b35a1b5c0004a984d25180009e249206b800000000036740001a06700002258050082a5588f69c42d20164a8ecf700025480014fe0002c01f8685d0d045f4000e8100030d94e400060d287c8404201ee8001b0e00058000000009fe31e8b8800000000013d90a000027b0000000d4574c80024ee00000000029fcb00000120ea7c35a000000256e4f60006c200000000000001b0e0000007ffc0000000000000000000000729000035a0000000000000fff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (.fork 165 (.tip 12 0xaa400055a000aa40000000000007281c970d000000000000fff00000000000027b000aa00002e7000000b1248f05d0002206b5728000000000000d1f0002df0002e300427727263f4ec0000003e9bb70000000008d67280000002df000a7002f9810005a91ee2604d20007850000322269490000000007e67020002af2af24236a0d05f039409e3df3a687945c1ee45c48e6b54ba0f011611636e8340006cf0005a40003ed58c3070003d713b5252ff36800004093d2313603451ac2d841401f90d07c2f02df38b57927316a4b10155085a01c635f01861143d0004aa0512bc0b03845c51171134862d06341e83301d738f4f718244423626b56a4674747e300025d2ac52f5c219c0003a60008f825f00042f1e07e81071b53c11312230e950d77000010d25d4197eb2011761762cf5e14f70830e93227152f822f64d0002961234d47642b80001f80f4b100003782560007b93863d511900078100b63073700016800038373452600028300076044e0f743b0004673fa46b00037428b00063c9c23ae28e0201ab76000061b0d710267d16f3d63c700079935669c0000000003ac0005b446f1ab6f200090c0a93586180006f13f90a30a31990006d70006160002f034c40e1440000000002184e200018513d000abd49d00028b3ac0002f034c9c20002f090000000000085a2c2000d3c0000000000009c70002f09623ac0000000000002c9000d350002c9000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.fork 396 (.tip 13 0x5798000a18000000000000070f018e2fa0000000000001e1500000000000005e3286000000097e069c00138357d06000005024bfc5f40000000f480034c60002cd921000000000005096b4ad30c00000acb9180000000000e81878000000059b0003a7022ed690004a540ca6cd4278001c3c0000000616cfe0000460231a48d0e0002424e825b766e800118e4a229098350211e045e1584ff47fa4793c481a053f2e6112db980006290000d9e000687257c8de0003fa80013cc6883348000d38a5037f0e650364de29ca2ec0012681ad13b8000c225c50be4acca2e0962c4d40c0003a1975cefeb200001fa860c4db1b6953954e58e1f1156083ed712ab8c2069e90240c22508cc3ed2a1a0554405419a300007ca58c5f29448e3061b1d800025d05910c6993c75093e5738e5cbac2d80cc0a70acd13f0000fb081484b57c96b081c47c153a6397d84341e4914ccccba33f7ba6463a4042b9951d842aa90ca83c4f331c700026ecc9c000435a9b8d2660a0179fec9667a667e80012440001c92a095c80001478001a9a6662aba3c058e49e66518942943c000b9d548d71953941d00ade25c578000204228f0002d40d0653a29d0995728bdf5ca34a8e522a75e0800112666f12e4ac4000d4d0002ee11a400061f3a140000001bf80000012d430080009029bb497089000000000011a56e60002348000000f1387580028d400000012053771c2000120649c00000000020424690006e5400000000000017280005ca22a5782000000000000070a00063d000070a0000000000000fff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 13 0x1c2b0000f4c001c2b00000000000007a580d20fe0000000000001fff000000000000000000023bc00012080000016374e380000006b7463c1fc00000000000038560001e98001c40a4d5ef0645ba29c70000000dd79130000000000f7f81280000003d300047780007910cf21044f66d44328001e960000000002e6e00002c8165ab4e5a0002460a0eb5c4571100f88ad103c1bf509b0b342f9bad18e7c44373f303963f02249291ba80005f980893580e653a1b8cfaa00043e8000fd68872e00000b3ea1d39b131927846d0e31b1831d1091990bb8cb0a483ae8f88e6c8a008227cd8600753a017cccf68ea15d23f857067e0441fb922058b01529d8078c4639c0f7c62c8af33c20dca305de2509bb9772447a58000085668556f9624fda52228600021986650c7a0a49846dc4f59698bf41a0157021cd34d5f0ae8e10efc2ee6d2199c5da4ec2139cc16143fe2ad8ec8ba2bcf431c0782fa4ec33d9cdd17ec840000f847f11bd000255101a00036bb054e665040001df486e8ee63f000105e00019e32a95000003ad80014ea76c307a44c1043fe6fa9eb40002ba10a16909ab0985e98e48b2c2de5150001c5a4c800025bce4e65432a05614b8c9c52e3270de24ec5000000f8874b16f4bd4000d09149a9692b00005d637f800000032580000013622a501e04cad5b43c000000000000004fd3700001e900000010a77ab8002b4400000007b1ba8fc40000b7a94e00000000024e83d200070b000000000000014b800052e2abd5e400000000000008780005e180008780000000000000fff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))
    (.fork 168 (.fork 344 (.fork 355 (.tip 11 0x2f6001420002f6000000000005d545000000000000007ff0000000000022a0004e000a100000047a70800000000bca86400000000002058007e6001aaa5a13c0012c384000000c7aea432000000e1e3a000003f3000001ca00022b23c002214420017503c2d6bec0050300000070bdc0000be05800000000de14d2c60d979cd53b81c400000000864000e1682001e202f874001ae0654aabd4a800027800222af2000386078f45f60007cb41000c040043c0544000035d4fe7b45005518efbc99800000cb4443b200014c378c00748c6108ab1a20d0dac2704a0010a1fa578620a68955942dde680098e250a30004c0bbcee8002b859a7f0000006fd361655900d057a9306878490bf106e6ac002fd6204500c99a1d91108b0e402cc187abcf1dd3e8000752da8a9de0660263711ebcf0c04c8db800702a60920003381e52b0ad9f400039806790988e00002ee3b9e38cf35e4005513b89086400000000784914fa00059c002ff510724b89460011f80027f15618000000b50870000002da659679350002b461a8f0005a8e80008523bd1d23a0000001cc007880001c8fc7f200202a34674002620002d41980023a7140010e16d0000e549532000740000007f2000001d00018b8330000000023a000874958b68000000000062e0007400062e00000000000f3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 13 0x122f000373c00122f00000000000004f7d83c0000000000000001fff00000000000003c50001f680004600cd4000f7d7730000000000bdf210000000000000033720003228000c8a27a3c50764c08d4b0cd0668e529ef420000000058dd3880000005f800048bc000dcf000238cce879f58a0000d722bb2c2b7380012300000000b1b1e10269f5cbf0c375f49b4123872d069000192d3684ed800000000000021000005db4210001b9e0003ee9a5484e000436c17cbec000162000213ca53000104a69a05e6298000faea5700015502f4e7152600100d29a9556a74858250c182b660b6600000035c47229a90002ff4aa84290cf1cf19ac5882a40754bf2e5e0e0000135a8a037f25a85505525758001d5827f9b3922400065e3f6a6bd074000392963231800007f9bd59da12844a985cccc0002610594cdedda26d89e81bec3f55293b80008e61e2bda483a188355ab60000daa4363bac0005c636c11bdfb643700010ad28ac9d0e38fa4f643f935faf28bca1651c09494e569e867804540005025869aacfd010142a0649dac0004bb1fcc1c8211a1aa11c0000000fd0929640e14009942ccbac3d2bda1e4af6bad0002a7084694b177002c000000b6c1cac00036a35b9f212e81ac00013288744ca00026d4f9000075e160d1a08d0000000000131e4ba800000080974000022fc9b58bf0001d000002aa89c80008d072f000124c5380000001fa502c0001f2000000074000000007c800060d800000000000023400008d01e9cd6e00000000000018360001f200018360000000000000fff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 396 (.tip 11 0x15c80028c0000000000072e1420b800000000007ff00000000000722a3000000ad0024003fc74c16c000147a705c000000000036480026a2a800000000001463f80120003273e000000003e76a000000135000cdc451d20018b00496f2de001f48000282ae1580018c318e6cd100055573a0f806000bc85851049d4dc157380018932761872ca90982be289498002c006140800558a18218265b21349d91952e00086a065cc248c1b730e9004002c22ae5dc003e743e26c0055c000498a6b1e162798d11d20006b0781222c69b5420193684d5349b910e1897926b2a61046ea0f60a430ee00d9101202917c75844c459276a8002118a80003826d9dd0d002907a780007f8bc3720005147f40211a724002d008102877824000e7cfaa6031919800000582729070a43c81f529b641940e9620f541e9750080001a664ff1997160007a23b4d23d55e0002f8311fa00028a9e0c78007f4fdc000001b6b645f3040ae700003cf2e49647f30b000d2c509990e403400000a4a320001625e029dac979000188db0d600069d658007826dd09a130000009aaf95da0005a8c4656182392b58e4001c60401a03b0002137b0000d22330002d4b5dde00057000000718000001bd00180488000000002130005e287178000000000006410006f40064100000000000ddc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 10 0x36e000900036e000000000080c027e000000000036e0000000000000008c0001942b0025f67c00000596b5f80000024000db800240007393d5a400729730000016fa30000000206620000009000230000f212158194943002b80c0000002944001c07034e70000904f57b3d42e23dac1e4f443dcf67c596a9aa4f1173084a2ec6c514002446d80c3c39050304007183616c4e5e0001dd205881b3e1bb0018401d23128e1351f819c3101ac40c88e3494f10515330c20157b198e2219724680002568664cb1082b3cd4e3a8371e12d5c4003e8378a0001309081c9423000544009a8800003e8890b0689c38123058bc40daf000d21f97521d9f000e707df12c8590f50e3d55e32a2a000633fcec298a43d86121577230854ec4d2494d68c000009d480b365c0038cf44f81d660005d400648004c5780f80059a03000002494f2113a1050904de71ad0e1ade700107210fa2dc950000092cdc000f046c84580dc0009d2909d0010f50400628e7358d600000110e25bc002f4336b4009450f944006b4002b892000d6948005bce3000bd2de8a00141000006b40000141002bd00000000006b00059d7c46c0000000002bd00141002bd0000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (.fork 357 (.fork 192 (.fork 362 (.tip 11 0x2ac001548002ac0000000000058c81599000000000007ff000000000004240014300079c610004cc35c610000008c0e7800000000002260001b8989b2825352001311ae30800102c750d6000004600000006e0005aa000002110872c4122694d2001630000d6c759900000000000722000000002d548a3489d8bf1485f0a553858c0006b9ae412e7800000000372948004a2001b387f4f6ad114800194001faa5b07a2a4a29f68f8000fc0dc000b5c002f50be63c001a37807f03c1ae000c39e507c08e630c4ad9000b5400232284311c9a170e02747f3da31e39874000456edc1220f3465cd208b46aa34502000378cd51888b23a0025015424067cd788653c001539745003c848c641523d43516e64c9ec58123000fa8b207160c1e88b26f1daba8529450b27e96d1fa19c18c473af314670c78702e6e14003fe1c82b0a1000a50001128393e25a58c0e130a015a400064c88c000000000014a93c1de6402b3a41a69c05ea383e0788d0b14000910a0a560000024237a22ec3c002732143710592f00044482160000a98a90008ce3c82f800536001748eb8540003a97780c001fc2a67f000203000206138006ad0fe3498d8d20001d529d350005480000080c00000152001ab0000000e40020880025172c85000000000006ac000548006ac00000000000f1800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 11 0x2950015a400295000000000007b800211000000000007ff000000000002c00014a8008784b0003dc53a6100000056d520000000000016f8003129fa04000232001342f52580000067a24c00000000d460000018972a0000017708d618201732e60021a0000bc179f6ab62b656cadd480000000039546e2e86b8c44dc88494bca6d8321170fd000a49330002764b2348002f8001cc0226d84d8688e94f60009ebac1ca6e4759ab60213896268000bb058a540009d00e2eb53c33c6ca4b0002d63991c000a587e2ee000a7c2220c2c08f50094b30c2ec9dc0909e540f7800306a84b492e5cc0213904e6040012f80061e618f112e32200237938030af93802e3040314eaa0392a843f36211c878002ac4404d0d710609efc09a0004e66e075aad000d140997c2607bd211ae29e3384fc14114601390163cce94002a139039c9d8399800010700057c30d900d4222361988004b4970000000000010493b36c620003ec1e0b3806a784b24ad2ca74000cc4b090f000002163d2000d2c0028922614cba1e70004b48792d00096487800b1c5840000069c0a17e0a18c20843918192c001b43686d00024b0000000000069d106375fd8b5000144fad960000000000092c00000000001ffc00000000001928000a395cab000000000007ff000000007ff00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 303 (.tip 10 0x1c700237001c7000000000043d9057c0000000003d0000000000014c0071c007bc470029f0754200000576a1000000002e55400410df78c000f4007051811c006412c5080000147a4000160ab694000013c05aac040de3540082800001904b01509c2728ecc00000001a5324003b8631e53235df4191410012c002531f0670d8879640063c534cc0073d10294002a0649600069869000a09040d3a0bd0007507a77034ba00116764fd0d400000007bca1280a71d5c40017d1749f0a0bf59d1d1a411126673dc00138be33574001103700082c80a280048800441504cc3f08000ae0b10d45d224d26704d458181f8540a61c18c800012a575370b495045fd26cd14183108682112671e0880c8fe5f10310c0030e04138aa47c37408be420db000a100043a88292b0004ece566c002ec3a75400425340b92a7e4002c8a22806714e0d268da0017e39504395440018823cb22c80054eab042110010c1587c538c0000961d096001323740077170000004ec004f4799201109c987bc0083d5983c007bc272d4000028e5c000aac000001649ab0000b5000007bc00000b50032109c000000054c0005b6f1e4000000000349000b5003490000000000f5c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 12 0x577000a8700057700000000000064e2ef6c0000000000000fff00000000000030500051000086622000093e46b2540000009346ca0000000000009dd0006211607e806728800051049f2200002efaba00a00000054eab00000235fd00000000064e01693300042d40500068200000a53a6c03e500000049e84f0000000007791b100042d29e2bb32c35697c6820003ef00054e6ca0b03102ed1b18850006d408556500066c34b2bb0005080004734030000003354de4b20002da49e00012b18e6890003a80cf6cb4e4179000787397bfb06b12028935d2c76d400048b1e51262825cd51916f0c32d54986fd0001790002778b417929e3053880009182af87e0002370007e242b2e901a469000aed0124672390aa58440b29d35d0740c33aa2c57fa0ca2810435fa3f947e0a83850976d400061d3260cc26f98f0008e104c0c82234b748b3132dc17227575202b4fa42b0046100695900960a25370d625da0006027012653f2a25400465620006150005be3620cd8a26c60001442a527d27610972e29d3e40006632a030245b4ee0006d90002c31e60007528ac1586070004ef2b812843d3151ba3b209e3b200043631d000a882b30000005f800062029174d00013139e6f00007534f97530008ab0c2259000000d4b2b30008850270001314c7a0600025a0000008ab00000025a000ce1000000000000752000131c142b8000000000000da400025a000da4000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (.fork 396 (.fork 337 (.tip 11 0x2c00014f8002c00000000000063036606800000000007ff000000000007be000000007c8568003f14247e8000007870ec000000000034f8002be0000000000000138ab32b40006cd2b05c00000277ae60000015f000b00afac0001120d417f2fe001dc000000a960694c02604c925a2000001ef8007be3d90688d1c8930b64466da0b88e80038b0509f924270000000004ba1a48d8245acb00c180025c075a2a8c21c364691735ce001ef80083e4601ebdd3b44300016e7c09b0001e1000e29040ca3249fc0040e000605649301dc45520ac325810c41b9450401cae8c858c6b8829700229b8a21a65b23b0ef0c639a971159372c80020b97e2147dc7915a6be001c680016a584b635729612c3e9fc56673800261000ad8a220c29874c802022dcb4cd10bb020929252dd14c1250bbcf0005a17c8004dc4183f328000b500016c846644a98413668d52180042e195ce0162a49f4e017e6b000074a2e19608872a8e4d63d44d33c3166c8f227d0010600013b1d2001dec41186dd4002d7196735278fc0b06145798500054949800830aa80000032e0017c98f6ea000001f077e001f32937cc0020c0002a40000055455400220800000001dec410005480000083000000152001ab000000000001de8001879bc65800000000006ac000548006ac00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 13 0x48c8000dcc000000000000043aa269dde0000000000001fff0000000000000475b7300000008d5021c0010be46299e80000006d6c9440000000000002ee400044602e80000000000001434eb804380010930ea1b08000000a8e89500011180000003a18fa4f17000439c8726a43520001cd00000002ecddde31f2231118c8ea3700045e106002948a00015bc4392310ff54d51964a68d843f40c04d4a710000a84379913ccace6f03f9ea0fe2000425b304d2000024a80022aa0c0255a2c4c3276f41f800165a7ca16fa3e0da288c2721ae00008af537274818ca8700044885be00051b172cb3c8b71e8999d29e0001e5a56982c3d43280c38cc2ade1978e54ea434c667953443cbdd15495113dc3c860929303ba0004e1286cba01de564007a3d00002d8aa5831a6ea4dd8df14a01152df175c7eca7a4241794000b26392a16c000a6308931a82b47a35d68000b9abd7204b25c8be1693b31d5901c4d73f10de0b6ad2201c20796ea0004e29708990add00025240007c776c15741d65dd59b9294f92153677808963e0004b4a348000a965458000c2858b27f8a5c6ecc812f815b40ecec321e91d8f28c9d000370c0006d330a0001ebd0a0269ac500a681049509091e66b11ab1ccc58c73300016791a400098b185000000054580015869ee57c80003a68ab6460001ce0a5a738000231c00020a80000019ea30a00020d00380000ae540f33e00010540000008c700000004150006fa40000000000001ebc00024d4c7d0880000000000001be90001054001be90000000000000fff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (.fork 416 (.tip 11 0x67500062400675000000000005608e98a000000000007ff00000000000000000000000000cc004ea4e42880000072f19c000000000033a800312001c747000055525ae00580011d5220aa00000231a58000bb811000cc49f00023a8e0b694954c01d92800000a1a08966140280ad3310012eda1b7c4260dd9d1b90aa498ff4d253c154880003ccc941b2d23f6000000a71108d8ad09a28edfcee0001f8001fd1a81ec6310e130342001d2a9c12e4ace8acb30e3907797b64c8bc34a0601ef48820005b696c5e9bd24a81d388000fe8b5ad92f1204b0a135f27e1b91119b406660323291721dd87153678a18370003e6e58ec0003683ae0f800272b1c9187d5f45752d0001fa3a0a72dc4825140596265e7fc002851069886b9fd5fc000493cf284e08c70642486693c1b43105b48e28e000a4d84000210a14b9a3f0007bc001a07327f4428f147a7c45e8a08a6090ef80062e9cc001c6772000a519126e1885f2ee3a24a48034126015cd3b670009d09793e2160f97dcc50e2ccc3c1f13f648ce28a10eca503da7400088ca200090a7f000000590001559ff5b800000219840001a32236ce0024b80020a0f8005c44740027102100005593cc100048c1000092e00000144001ae8000000000017d80009f724f2800000000006ba000510006ba00000000000ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (.tip 12 0xfff000000000fff0000000000004b152062d000000000000fff000000000000000000c4b0000000000009d14571d5000000887777000000000000fff0000000003b33b3a9400056a5b9073000520908149000000556aa80000000000008424094380981b70004da4660006140000005ac62d3310000003de8420007bc7bc0003705c231a56a1521035109ea4ca1492db0c13617771773de3de0000854c03c429330c00062736343000025a00070e3412d21323ae3312ec0009342fc2fc4fe32a49c3b01090f067a4633b91ca4640007f51f80744ba6020003ce04c18228f00017a6a142c4260001673bc6152c006233d46852719a08662d2af35363523a81b3450050006ba3f654d10b1a11ff99d00013845f3fb1ad6830003791f21262632e561251112700044844853d0003fe1eb5ff14445c34b19f35173e1a188d17415e1f03b330a6992201254d84c307741559700031750913d3ce0534050d023b8562ea23e17f4391d63970005ec2b03ee00060b3810c644974d0991772ed32712408f5a24fc1d500096a1a229f2fc54a00067100026326300064d9180006890005be29220b4f32e81592522d4268000443381000a7132900000068700064d29271e0000004426c90007dc5d07c500083900020b000000cd53290009b100000000064d9b100020b00000082200000020b000df300000000000064d000000d6c292000000000000df300020b000df3000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 32000 in
lemma ok8 : test cert8 (First 33825 270468) (Last 33825 270468) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
lemma safe0 : Safe 8457 295968 :=
  certified (by decide) (by decide) (by decide +kernel) cert0 ok0

set_option maxHeartbeats 4000000 in
lemma safe1 : Safe 8457 591936 :=
  certified (by decide) (by decide) (by decide +kernel) cert1 ok1

set_option maxHeartbeats 4000000 in
lemma safe2 : Safe 8481 295940 :=
  certified (by decide) (by decide) (by decide +kernel) cert2 ok2

set_option maxHeartbeats 4000000 in
lemma safe3 : Safe 8481 591880 :=
  certified (by decide) (by decide) (by decide +kernel) cert3 ok3

set_option maxHeartbeats 4000000 in
lemma safe4 : Safe 9249 295044 :=
  certified (by decide) (by decide) (by decide +kernel) cert4 ok4

set_option maxHeartbeats 4000000 in
lemma safe5 : Safe 9249 590088 :=
  certified (by decide) (by decide) (by decide +kernel) cert5 ok5

set_option maxHeartbeats 4000000 in
lemma safe6 : Safe 33825 135300 :=
  certified (by decide) (by decide) (by decide +kernel) cert6 ok6

set_option maxHeartbeats 4000000 in
lemma safe7 : Safe 33825 266372 :=
  certified (by decide) (by decide) (by decide +kernel) cert7 ok7

set_option maxHeartbeats 4000000 in
lemma safe8 : Safe 33825 270468 :=
  certified (by decide) (by decide) (by decide +kernel) cert8 ok8

lemma safe9 : Safe 33825 270596 :=
  reflect safe8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma safe10 : Safe 33825 270600 :=
  reflect safe7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma safe11 : Safe 33825 532744 :=
  reflect safe6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

lemma safe {x y : ℕ} (h : (x,y) ∈ Seeds) : Safe x y := by
  rw [all_seeds] at h
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact safe0
  · exact safe1
  · exact safe2
  · exact safe3
  · exact safe4
  · exact safe5
  · exact safe6
  · exact safe7
  · exact safe8
  · exact safe9
  · exact safe10
  · exact safe11

lemma room {x : ℕ} (bx : x < 2097152) (t : Row) (ht : t.card = 4)
    (hx : (cols x).card = 4) (hg : (gap t (cols x)).card = 5) :
    size (missing 0 x) = 9 ∧ t ⊆ cols (missing 0 x) := by
  rw [size_card _ (bounded (by decide) bx),missing_eq _ _ bx]
  let s := cols x
  let u := gap (cols 0) s
  have he : u \ t = gap t s := by
    ext j
    simp [u,gap]
    tauto
  have hlo : 9 ≤ u.card := by
    have h1 := card_union_le (shift s 1) (shift s (-1))
    have h2 := card_union_le s (shift s 1 ∪ shift s (-1))
    have hz : cols 0 = ∅ := by ext; simp
    rw [shift_card,shift_card] at h1
    unfold u gap
    rw [hz,empty_union,card_compl,ZMod.card]
    change s.card = 4 at hx
    omega
  have hm := card_inter_add_card_sdiff u t
  rw [he] at hm
  have hi := card_le_card (inter_subset_right (s₁:=u) (s₂:=t))
  change (gap t s).card = 5 at hg
  have ht' : u ∩ t = t := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact ⟨by change u.card = 9; omega, ht' ▸ (inter_subset_left : u ∩ t ⊆ u)⟩

lemma reverseBoard {R : Z → Row} (h : Board R) (a : Z) : Board (fun i => R (a-i)) := by
  intro i j
  simp only [show a-(i-1)=a-i+1 by ring,show a-(i+1)=a-i-1 by ring]
  have hh := h (a-i) j
  exact hh.imp_right (fun h => h.imp_right (fun h => h.imp_right Or.symm))

lemma rightBoard {R : Z → Row} (h : Board R) (a : Z) : Board (fun i => R (a+i)) := by
  intro i j
  simpa only [add_sub_assoc,add_assoc] using h (a+i) j

lemma block (S : Z → Row) (hb : Board S) (hs : (∑ i, (S i).card) ≤ 94)
    (h0 : (S 0).card = 5) (h1 : (S 1).card = 4) (h2 : (S 2).card = 4) (h3 : (S 3).card = 5)
    (hl : (S (-2)).card + 3*(S (-1)).card ≤ 19)
    (hr : 3*(S 4).card + (S 5).card ≤ 19)
    (x : ℕ) (hmem : x ∈ choose 21 4) (bx : x < 2097152) (hm : minimal x = true)
    (hx : cols x = S 1) : False := by
  have ha : gap (S 2) (S 1) = S 0 := by
    simpa only [show (2:Z)-0=2 by decide,show (0:Z)+1=1 by decide,show (0:Z)+2=2 by decide,
      show (2:Z)-1=1 by decide,sub_self] using
      tight (reverseBoard hb 2) 0 h2 h1 h0
  have hd : gap (S 1) (S 2) = S 3 := tight hb 1 h1 h2 h3
  obtain ⟨hu,ht⟩ := room bx (S 2) h2 (by rw [hx,h1]) (by rw [hx,ha,h0])
  obtain ⟨y,hy',by',hy⟩ := picks_rep (missing 0 x) 21 le_rfl (S 2) ht (fun j _ => j.val_lt)
  rw [h2] at hy'
  have ea : cols (missing y x) = S 0 := by rw [missing_eq _ _ bx,hy,hx,ha]
  have ed : cols (missing x y) = S 3 := by rw [missing_eq _ _ by',hx,hy,hd]
  have hp : pressure x (missing y x) ≤ 19 := by
    have he := pressure_bound (reverseBoard hb 1) x _ bx (bounded by' bx) hx ea
    change _ ≤ 3 * (S (1-2)).card + (S (1-3)).card at he
    rw [show (1:Z)-2 = -1 by decide,show (1:Z)-3 = -2 by decide] at he
    omega
  have hq : pressure y (missing x y) ≤ 19 :=
    (pressure_bound (rightBoard hb 2) y _ by' (bounded bx by') hy ed).trans hr
  have he : starts x y = true := by
    simp only [starts,size_card _ (bounded bx by'),size_card _ (bounded by' bx),ea,ed,
      h0,h3,hp,hq,beq_self_eq_true,decide_true,Bool.and_self]
  have hh : (x,y) ∈ Seeds := by
    refine List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨hmem,by simp [hm,hu]⟩,?_⟩
    exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy',he⟩,rfl⟩
  exact safe hh S hb ea hx hy ed hs

lemma theorem21 (R : Z → Row) (h : Board R) : 95 ≤ ∑ i, (R i).card := by
  by_contra! hn
  have hs : (∑ i, (R i).card) ≤ 94 := by omega
  obtain ⟨i,⟨h3,h2,h1,h0,hl⟩,hr⟩ := anchor R h hs
  dsimp only at h0 h1 h2 h3 hl
  obtain ⟨c,x,hmem,bx,hm,hx⟩ := rep_min (R (i-1-1-1))
  rw [h1] at hmem
  let S (j : Z) := shift (R (i-4+j)) c
  have hb : Board S := by
    intro a b
    simp only [S,shifted,show b+1+c=b+c+1 by ring,show b-1+c=b+c-1 by ring]
    exact rightBoard h (i-4) a (b+c)
  have ht : (∑ j, (S j).card) ≤ 94 := by
    simp only [S,shift_card]
    exact (Equiv.sum_comp (Equiv.addLeft (i-4)) (fun j => (R j).card)).le.trans hs
  apply block S hb ht _ _ _ _ _ _ x hmem bx hm
  · simp only [S,show i-4+1=i-1-1-1 by ring,hx]
  · simp only [S,shift_card,show i-4+0=i-1-1-1-1 by ring,h0]
  · simp only [S,shift_card,show i-4+1=i-1-1-1 by ring,h1]
  · simp only [S,shift_card,show i-4+2=i-1-1 by ring,h2]
  · simp only [S,shift_card,show i-4+3=i-1 by ring,h3]
  · simpa only [S,shift_card,show i-4+(-2)=i-1-1-1-1-1-1 by ring,
      show i-4+(-1)=i-1-1-1-1-1 by ring] using hl
  · simpa only [S,shift_card,sub_add_cancel,show i-4+5=i+1 by ring] using hr

end Atlas

open OMA.S_oeis_a094087 Atlas

theorem OMA.solution : OMA.R_oeis_a094087_R1_H1_R3_H2_R1.H2 := by
  intro D hD
  let R (i : Z) : Row := univ.filter fun j => (i,j) ∈ D
  have hm (i j : Z) : j ∈ R i ↔ (i,j) ∈ D := by simp [R]
  have h : Board R := by
    intro i j
    simp only [hm]
    obtain ⟨⟨x,y⟩,hp,hp'⟩ := hD (i,j)
    simp only [Adj,Prod.mk.injEq] at hp'
    rcases hp' with (⟨rfl,rfl⟩ | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl|rfl⟩) <;> tauto
  refine (theorem21 R h).trans ?_
  have e := sum_card_fiberwise_eq_card_filter D (univ : Finset Z) Prod.fst
  simp only [mem_univ,filter_true] at e
  refine le_trans (sum_le_sum (fun i _ => ?_)) e.le
  exact card_le_card_of_injOn (fun j => (i,j))
    (fun j hj => mem_filter.mpr ⟨(hm i j).mp hj,rfl⟩)
    (fun _ _ _ _ eq => (Prod.mk.inj eq).2)
