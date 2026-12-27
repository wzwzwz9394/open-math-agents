import OMAReductions.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1
import Mathlib

-- Credit: @ddanila
-- This proves the inward bound of 308 after nine recursive steps, using
-- @S-Cassini-5895's reduction #380048 with the weights of @yi908478-oss
-- and @justinehler and the charging argument of #378892.
-- Source: https://oeis.org/A294249

open Finset
namespace StickCert


-- The charge and the Boolean recursion used to bound the minimum.
abbrev Z := ZMod 144
def W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
def span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val
def holes (A : Finset (ZMod 144)) : Finset ℕ :=
    (Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : ZMod 144) ∉ A
def gap (A : Finset (ZMod 144)) := (holes A).sup id
def oldWeight (A : Finset (ZMod 144)) : ℕ :=
    ∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)
def chargeFloor (A : Finset (ZMod 144)) (r : ℕ) : ℕ :=
    let e := oldWeight A
    let G := holes A
    ∑ t ∈ Icc 1 (gap A),
      let s := e + ∑ d ∈ G.filter (fun d => t ≤ d), W d
      max r (min 13 (Nat.sqrt ((s-1)/10000) + 1) - A.card)
def finish (A : Finset Z) (b : ℕ) : Bool := decide (b ≤ gap A)
def advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    (List.finRange 144).all fun a =>
      let x : (ZMod 144) := a
      let B := insert x (insert (x + (k : (ZMod 144))) A)
      let r := (B \ A).card
      decide (b ≤ chargeFloor A r) ||
      decide (b + k ≤ chargeFloor A (r+1) + gap B) ||
      f B (b - r*k)

-- One field of 32 bits for each coordinate or distance. Keep both
-- orientations of the occupied sites. Each insertion adds a rotated
-- copy of the weight row to the cost for every future insertion.
-- A missing distance d contributes W d in slot d-1. Multiplication by
-- ones and a shift give all 45 sums over missing distances at least t.
-- The top bits count the active levels and threshold crossings.
def tab : ℕ := 0x4c00000130000002aa000004b60000075200000a7800000e2000001246000016e200001be8000021500000270f00002d1b00003366000039e60000408e0000475000004e20000054ed00005bae00006255000068d600006f220000752d00007aeb000080540000855a000089f500008e1b000091c5000094ea000097860000999200009b0c00009bf000009c3c00009bf000009b0c0000999200009786000094ea000091c500008e1b000089f50000855a0000805400007aeb0000752d00006f22000068d60000625500005bae000054ed00004e20000047500000408e000039e60000336600002d1b0000270f0000215000001be8000016e20000124600000e2000000a7800000752000004b6000002aa000001300000004c000000000000004c00000130000002aa000004b60000075200000a7800000e2000001246000016e200001be8000021500000270f00002d1b00003366000039e60000408e0000475000004e20000054ed00005bae00006255000068d600006f220000752d00007aeb000080540000855a000089f500008e1b000091c5000094ea000097860000999200009b0c00009bf000009c3c00009bf000009b0c0000999200009786000094ea000091c500008e1b000089f50000855a0000805400007aeb0000752d00006f22000068d60000625500005bae000054ed00004e20000047500000408e000039e60000336600002d1b0000270f0000215000001be8000016e20000124600000e2000000a7800000752000004b6000002aa000001300000004c000000000000004c00000130000002aa000004b60000075200000a7800000e2000001246000016e200001be8000021500000270f00002d1b00003366000039e60000408e0000475000004e20000054ed00005bae00006255000068d600006f220000752d00007aeb000080540000855a000089f500008e1b000091c5000094ea000097860000999200009b0c00009bf000009c3c00009bf000009b0c0000999200009786000094ea000091c500008e1b000089f50000855a0000805400007aeb0000752d00006f22000068d60000625500005bae000054ed00004e20000047500000408e000039e60000336600002d1b0000270f0000215000001be8000016e20000124600000e2000000a7800000752000004b6000002aa000001300000004c000000000000004c00000130000002aa000004b60000075200000a7800000e2000001246000016e200001be8000021500000270f00002d1b00003366000039e60000408e0000475000004e20000054ed00005bae00006255000068d600006f220000752d00007aeb000080540000855a000089f500008e1b000091c5000094ea000097860000999200009b0c00009bf000009c3c00009bf000009b0c0000999200009786000094ea000091c500008e1b000089f50000855a0000805400007aeb0000752d00006f22000068d60000625500005bae000054ed00004e20000047500000408e000039e60000336600002d1b0000270f0000215000001be8000016e20000124600000e2000000a7800000752000004b6000002aa000001300000004c00000000
def initialH : ℕ := 0x855a000089f500008e1b000091c5000094ea000097860000999200009b0c00009bf000009c3c00009bf000009b0c0000999200009786000094ea000091c500008e1b000089f50000855a0000805400007aeb0000752d00006f22000068d60000625500005bae000054ed00004e20000047500000408e000039e60000336600002d1b0000270f0000215000001be8000016e20000124600000e2000000a7800000752000004b6000002aa000001300000004c
def ones : ℕ := 0x10000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001
def tags : ℕ := 0x800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000800000008000000080000000
def bias : ℕ := 0x7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff7fffffff
def field : ℕ := 4294967296

structure S where
  xs : List ℕ
  plus : ℕ
  minus : ℕ
  h : ℕ
  vec : ℕ
  e : ℕ

def slot (z i : ℕ) := (z >>> (32*i)) % field
def occ (s : S) (x : ℕ) : Bool := slot s.plus x != 0
def mark (x : ℕ) : ℕ := (4294967295 <<< (32*x)) ||| (4294967295 <<< (32*(144+x)))

def put (s : S) (x : ℕ) : S :=
  let hits := (s.plus >>> (32*(x+1))) ||| (s.minus >>> (32*((144-x)+1)))
  ⟨x :: s.xs, s.plus ||| mark x, s.minus ||| mark (144-x),
    s.h ^^^ (s.h &&& hits), s.vec + (tab >>> (32*(144-x))), s.e + slot s.vec x⟩

def add (s : S) (x : ℕ) : S := if occ s x then s else put s x

def suffix (h : ℕ) := (h * ones) >>> 1408
def count (v : ℕ) := (v >>> 31) % 4294967295
def extra (v z : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => count ((z + ones*(2147483647 - 10000*(12-i)*(12-i))) &&& v) + extra v z i

def bill (v z k c r : ℕ) := k*r + extra v z (13-(c+r))


def due (s : S) (k r : ℕ) :=
  let a := suffix s.h
  let v := (a+bias) &&& tags
  bill v (a + ones*s.e) k s.xs.length r

def prepaid (f : S → ℕ → Bool) (q c : ℕ) (u : S) (b : ℕ) :=
  decide (q ≤ c + count ((suffix u.h+bias) &&& tags)) || f u b

def move (f : S → ℕ → Bool) (s : S) (b k x : ℕ) :=
  let y := (x+k)%144
  let u := add (add s y) x
  if occ s x || occ s y then prepaid f (b+k) (due s k 2) u (b-k)
  else prepaid f (b+k) (due s k 3) u (b-2*k)

def run (f : S → ℕ → Bool) (s : S) (b : ℕ) : Bool :=
  let k := count ((suffix s.h+bias) &&& tags)
  if b ≤ k then true else if k = 0 then false else
  if b ≤ due s k 1 then true else
  if b ≤ due s k 2 then
    let g := prepaid f (b+k) (due s k 2)
    s.xs.all fun x =>
      g (add s ((x+k)%144)) (b-k) && g (add s ((x+144-k)%144)) (b-k)
  else
    (List.range 144).all (move f s b k)

def last (s : S) (b : ℕ) := decide (b ≤ count ((suffix s.h+bias) &&& tags))

def search : ℕ → S → ℕ → Bool
  | 0 => last
  | n+1 => run (search n)


def start : S := add (add (add ⟨[],0,0,initialH,0,0⟩ 46) 47) 0

-- Arithmetic within the fields when no carries are possible.
theorem fp : 0 < field := by decide
theorem f2 : field = 2^32 := by decide

theorem sl (z i : ℕ) : slot z i = z / field^i % field := by
  rw [slot, Nat.shiftRight_eq_div_pow, f2, pow_mul]

theorem sl_zero (z : ℕ) : slot z 0 = z % field := by simp [sl]

theorem sl_shift (z x i : ℕ) : slot (z >>> (32*x)) i = slot z (x+i) := by
  simp only [slot, Nat.mul_add, Nat.shiftRight_add]

theorem sl_div (z i : ℕ) : slot (z / field) i = slot z (i+1) := by
  simp only [sl, Nat.div_div_eq_div_mul, pow_succ']

@[simp] theorem sl_nul (i : ℕ) : slot 0 i = 0 := by simp [sl]
theorem sl_small (x i : ℕ) (h : x < field) : slot x (i+1) = 0 := by
  rw [← sl_div, Nat.div_eq_of_lt h, sl_nul]

theorem sl_add (x y k : ℕ) (h : ∀ i ≤ k, slot x i + slot y i < field) :
    slot (x+y) k = slot x k + slot y k := by
  induction k generalizing x y with
  | zero =>
    simp only [sl_zero]
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by simpa [sl_zero] using h 0 le_rfl)]
  | succ k ih =>
    rw [← sl_div, Nat.add_div fp, if_neg (by simpa [sl_zero] using not_le.mpr (h 0 (by omega))),
        Nat.add_zero, ih, sl_div, sl_div]
    intro i hi
    rw [sl_div, sl_div]
    exact h _ (by omega)

theorem sl_sum {α : Type} (s : Finset α) (f : α → ℕ) (k : ℕ)
    (h : ∀ i ≤ k, (∑ a ∈ s, slot (f a) i) < field) :
    slot (∑ a ∈ s, f a) k = ∑ a ∈ s, slot (f a) k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha] at h ⊢
    have help : ∀ i ≤ k, slot (∑ b ∈ s, f b) i = ∑ b ∈ s, slot (f b) i := by
      intro i hi
      exact ih i fun j hj => lt_of_le_of_lt (Nat.le_add_left _ _) (h j (hj.trans hi))
    rw [sl_add, help k le_rfl]
    intro i hi
    rw [help i hi]
    exact h i hi

theorem sl_or (x y i : ℕ) : slot (x ||| y) i = slot x i ||| slot y i := by
  have aux : (x ||| y) >>> (32*i) = (x >>> (32*i)) ||| (y >>> (32*i)) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp [Nat.testBit_shiftRight]
  simp only [slot, aux, f2, Nat.or_mod_two_pow]

theorem sl_and (x y i : ℕ) : slot (x &&& y) i = slot x i &&& slot y i := by
  have aux : (x &&& y) >>> (32*i) = (x >>> (32*i)) &&& (y >>> (32*i)) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp [Nat.testBit_shiftRight]
  simp only [slot, aux, f2, Nat.and_mod_two_pow]

theorem sl_xor (x y i : ℕ) : slot (x ^^^ y) i = slot x i ^^^ slot y i := by
  have aux : (x ^^^ y) >>> (32*i) = (x >>> (32*i)) ^^^ (y >>> (32*i)) := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp [Nat.testBit_shiftRight]
  simp only [slot, aux, f2, Nat.xor_mod_two_pow]

theorem sl_mul_pow (x j i : ℕ) :
    slot (x * field^j) i = if j ≤ i then slot x (i-j) else 0 := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    cases i with
    | zero => simp [sl_zero]
    | succ i =>
      rw [← sl_div, Nat.mul_div_cancel _ fp, ih]
      simp

theorem sl_single (m j i : ℕ) (hm : m < field) :
    slot (m <<< (32*j)) i = if j = i then m else 0 := by
  rw [Nat.shiftLeft_eq, pow_mul, ← f2, sl_mul_pow]
  rcases lt_trichotomy j i with lt|eq|gt
  · rw [if_pos lt.le, if_neg lt.ne, show i-j = i-j-1+1 by omega, sl_small _ _ hm]
  · subst i
    simp [sl_zero, Nat.mod_eq_of_lt hm]
  · rw [if_neg (by omega), if_neg (by omega)]

-- Decode the constants. Reducing a string of 0/1 fields modulo
-- 2^32-1 adds their values, so the top-bit counts are ordinary sums.
theorem decode (x n : ℕ) :
    x % field^n = ∑ i ∈ range n, field^i * slot x i := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [Nat.mod_pow_succ, ih, sum_range_succ, sl]

theorem sl_hi (x i : ℕ) (h : x < field^i) : slot x i = 0 := by
  rw [sl, Nat.div_eq_of_lt h, Nat.zero_mod]

theorem sl_ones (i : ℕ) (hi : i < 45) : slot ones i = 1 :=
  (show ∀ j : Fin 45, slot ones j.val = 1 by decide +kernel) ⟨i,hi⟩

theorem sl_tags (i : ℕ) (hi : i < 45) : slot tags i = 2^31 :=
  (show ∀ j : Fin 45, slot tags j.val = 2^31 by decide +kernel) ⟨i,hi⟩

theorem sl_bias (i : ℕ) (hi : i < 45) : slot bias i = 2147483647 :=
  (show ∀ j : Fin 45, slot bias j.val = 2147483647 by decide +kernel) ⟨i,hi⟩

theorem sl_tab (i : ℕ) (hi : i < 288) : slot tab i = W (i % 144) + W ((288-i) % 144) :=
  (show ∀ j : Fin 288, slot tab j.val = W (j.val % 144) + W ((288-j.val) % 144) by
    decide +kernel) ⟨i,hi⟩

theorem sl_init (i : ℕ) (hi : i < 45) : slot initialH i = W (i+1) :=
  (show ∀ j : Fin 45, slot initialH j.val = W (j.val + 1) by decide +kernel) ⟨i,hi⟩

theorem W_lt (i : ℕ) : W i < 65536 := Nat.mod_lt _ (by decide)

theorem W_pos (i : ℕ) (hi : i < 45) : 0 < W (i+1) :=
  (show ∀ j : Fin 45, 0 < W (j.val+1) by decide +kernel) ⟨i,hi⟩

theorem W_iff (i : ℕ) (hi : i < 144) : (if 1 ≤ i ∧ i ≤ 71 then W i else 0) = W i :=
  (show ∀ j : Fin 144, (if 1 ≤ j.val ∧ j.val ≤ 71 then W j.val else 0) = W j.val by
    decide +kernel) ⟨i,hi⟩

theorem ones_sum : ones = ∑ i ∈ range 45, field^i := by
  have h : ones < field^45 := by decide +kernel
  rw [← Nat.mod_eq_of_lt h, decode]
  exact sum_congr rfl fun i hi => by rw [sl_ones i (mem_range.mp hi), Nat.mul_one]

theorem sl_rep (x i : ℕ) (hx : x < field) (hi : i < 45) : slot (ones*x) i = x := by
  have one : ∀ t ≤ i, (∑ j ∈ range 45, slot (x * field^j) t) = x := by
    intro t ht
    have e : ∀ j : ℕ, slot (x*field^j) t = if j = t then x else 0 := by
      intro j
      rw [f2, ← pow_mul, ← Nat.shiftLeft_eq, sl_single _ _ _ hx]
    simp only [e]
    simp [lt_of_le_of_lt ht hi]
  rw [ones_sum, Nat.mul_comm, Finset.mul_sum, sl_sum, one i le_rfl]
  exact fun j hj => by rw [one j hj]; exact hx

theorem count_slots (v : ℕ) (hv : v ≤ tags) (f : ℕ → ℕ)
    (hf : ∀ i < 45, slot v i = 2^31 * f i) (hs : ∀ i < 45, f i ≤ 1) :
    count v = ∑ i ∈ range 45, f i := by
  have hv' : v < field^45 := lt_of_le_of_lt hv (by decide +kernel)
  have he : v = 2^31 * ∑ i ∈ range 45, field^i * f i := by
    rw [← Nat.mod_eq_of_lt hv', decode, Finset.mul_sum]
    exact sum_congr rfl fun i hi => by rw [hf i (mem_range.mp hi)]; ring
  have ht : (∑ i ∈ range 45, f i) ≤ 45 := by
    calc
      _ ≤ ∑ _i ∈ range 45, (1 : ℕ) := sum_le_sum fun i hi => hs i (mem_range.mp hi)
      _ = 45 := by simp
  rw [count, he, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by decide)]
  have h : (∑ i ∈ range 45, field^i * f i) ≡ ∑ i ∈ range 45, f i [MOD 4294967295] := by
    apply Nat.ModEq.sum
    intro i _
    have ha : field ≡ 1 [MOD 4294967295] := by decide
    simpa using (ha.pow i).mul_right (f i)
  unfold Nat.ModEq at h
  rw [h, Nat.mod_eq_of_lt (by omega)]

theorem sl_cmp (x : ℕ) (hx : x < 2147483648) (u : ℕ) (hu : u < 2147483648) :
    (x + (2147483647-u)) &&& 2^31 = if u < x then 2^31 else 0 := by
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : u < x
  · have hh : (x + (2147483647-u)) / 2147483648 % 2 = 1 := by omega
    simp [h, hh]
  · have hh : (x + (2147483647-u)) / 2147483648 % 2 = 0 := by omega
    simp [h, hh]

-- The active levels are exactly 1 through the greatest missing distance.
def HRep (h : ℕ) (A : Finset Z) : Prop :=
  ∀ i, slot h i = if i+1 ∈ holes A then W (i+1) else 0

def level (A : Finset Z) (t : ℕ) := ∑ d ∈ (holes A).filter (fun d => t ≤ d), W d

theorem hole_bd {A : Finset Z} {d : ℕ} (hd : d ∈ holes A) : 1 ≤ d ∧ d ≤ 45 :=
  mem_Icc.mp (mem_filter.mp hd).1

theorem gap_le (A : Finset Z) : gap A ≤ 45 :=
  Finset.sup_le fun _ h => (hole_bd h).2

theorem ht_le {A : Finset Z} {d : ℕ} (hd : d ∈ holes A) : d ≤ gap A :=
  le_sup (f := id) hd

theorem pos_level (A : Finset Z) (i : ℕ) : 0 < level A (i+1) ↔ i < gap A := by
  constructor
  · intro hp
    by_contra! h
    have : (holes A).filter (fun d => i+1 ≤ d) = ∅ := by
      ext d
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun ⟨hd,hb⟩ => by have := ht_le hd; omega
    rw [level, this, sum_empty] at hp
    exact Nat.lt_irrefl _ hp
  · intro hi
    have hne : (holes A).Nonempty := by
      by_contra! hn
      simp [gap, hn] at hi
    obtain ⟨d,hd,he⟩ := exists_mem_eq_sup (holes A) hne id
    change gap A = d at he
    have h := hole_bd hd
    have hp : 0 < W d := by
      rw [show d = d-1+1 by omega]
      exact W_pos _ (by omega)
    exact lt_of_lt_of_le hp (single_le_sum (f:=W) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hd, show i+1 ≤ d by omega⟩))

theorem sl_vec (h : ℕ) (A : Finset Z) (hh : HRep h A) (i : ℕ) :
    slot (suffix h) i = ∑ j ∈ range 45, slot h (i+j) := by
  have sm : ∀ t, (∑ j ∈ range 45, slot (h * field^j) t) ≤ 45 * 65536 := by
    intro t
    calc
      _ ≤ ∑ _j ∈ range 45, (65536 : ℕ) := by
        apply sum_le_sum
        intro j _
        rw [sl_mul_pow, hh]
        split_ifs
        · exact (W_lt _).le
        all_goals exact Nat.zero_le _
      _ = _ := by simp
  change slot ((h * ones) >>> (32*44)) i = _
  rw [sl_shift, ones_sum, Finset.mul_sum, sl_sum _ _ _ (fun j _ =>
    lt_of_le_of_lt (sm j) (by decide)), ← sum_range_reflect (fun j => slot h (i+j)) 45]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  rw [sl_mul_pow, if_pos (by omega)]
  congr 1
  omega

theorem level_eq {h : ℕ} {A : Finset Z} (hh : HRep h A) (i : ℕ) :
    slot (suffix h) i = level A (i+1) := by
  rw [sl_vec h A hh, level]
  unfold HRep at hh
  simp only [hh]
  rw [← sum_filter]
  apply sum_bij (fun j _ => i+j+1)
  · intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).2, by omega⟩
  · intro j _ k _ he
    omega
  · intro d hd
    obtain ⟨hd,hl⟩ := mem_filter.mp hd
    have hb := hole_bd hd
    refine ⟨d-(i+1), mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
    rwa [show i+(d-(i+1))+1=d by omega]
  · intros
    rfl

theorem level_small (A : Finset Z) (i : ℕ) : level A i ≤ 45*65536 := by
  let G := (holes A).filter fun d => i ≤ d
  have hc : G.card ≤ 45 := by
    have sub : G ⊆ Icc 1 45 := fun _ h => mem_Icc.mpr (hole_bd (mem_filter.mp h).1)
    exact le_trans (card_le_card sub) (by decide +kernel)
  calc
    _ ≤ ∑ _d ∈ G, (65536 : ℕ) := sum_le_sum fun d _ => (W_lt d).le
    _ = G.card * 65536 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

theorem sl_live {h : ℕ} {A : Finset Z} (hh : HRep h A) (i : ℕ) (hi : i < 45) :
    slot ((suffix h+bias) &&& tags) i = if i < gap A then 2^31 else 0 := by
  have bound : ∀ j ≤ i, slot (suffix h) j + slot bias j < field := by
    intro j hj
    rw [level_eq hh, sl_bias j (hj.trans_lt hi)]
    exact lt_of_le_of_lt (Nat.add_le_add_right (level_small A (j+1)) 2147483647) (by decide)
  have hs : slot (suffix h + bias) i = level A (i+1) + 2147483647 :=
    (sl_add (suffix h) bias i bound).trans (congrArg₂ Nat.add (level_eq hh i) (sl_bias i hi))

  have lt : level A (i+1) < 2147483648 := lt_of_le_of_lt (level_small A _) (by decide)
  have eh := sl_cmp (level A (i+1)) lt 0 (by decide)
  simp only [Nat.sub_zero, pos_level A i] at eh
  have res := (sl_and (suffix h + bias) tags i).trans
    ((congrArg₂ (fun x y : ℕ => x &&& y) hs (sl_tags i hi)).trans eh)
  exact res

theorem shorten (k : ℕ) (hk : k ≤ 45) (f : ℕ → ℕ) :
    (∑ i ∈ range 45, if i < k then f i else 0) = ∑ i ∈ range k, f i := by
  rw [← sum_filter]
  have he : (range 45).filter (fun i => i < k) = range k := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  rw [he]

theorem gap_eq {h : ℕ} {A : Finset Z} (hh : HRep h A) :
    count ((suffix h+bias) &&& tags) = gap A := by
  have ht : ((suffix h+bias) &&& tags) ≤ tags := Nat.and_le_right
  rw [count_slots ((suffix h+bias) &&& tags) ht (fun i => if i < gap A then 1 else 0)]
  · rw [shorten _ (gap_le A) (fun _ => 1)]
    simp
  · intro i hi
    rw [sl_live hh i hi]
    split <;> simp
  · intro i _
    split <;> omega

-- Recover the truncated square root by testing the integer squares
-- above the guaranteed payment. Interchange the sums by adding one
-- threshold at a time.
theorem cardZ (A : Finset Z) : A.card ≤ 144 := by
  simpa only [Z, ZMod.card] using card_le_univ A

theorem old_small (A : Finset Z) : oldWeight A ≤ 144*144*65536 := by
  let G := (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71)
  have hc : G.card ≤ 144 * 144 := by
    refine le_trans (card_filter_le _ _) ?_
    rw [card_product]
    exact Nat.mul_le_mul (cardZ A) (cardZ A)
  calc
    _ ≤ ∑ _p ∈ G, (65536 : ℕ) := sum_le_sum fun p _ => (W_lt _).le
    _ = G.card * 65536 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

def energy (A : Finset Z) (i : ℕ) := oldWeight A + level A (i+1)

theorem e_lt (A : Finset Z) (i : ℕ) : energy A i < 2147483648 :=
  lt_of_le_of_lt (Nat.add_le_add (old_small A) (level_small A (i+1))) (by decide)

theorem energy_slots {h : ℕ} {A : Finset Z} (hh : HRep h A) (i : ℕ) (hi : i < 45) :
    slot (suffix h + ones * oldWeight A) i = energy A i := by
  have he : oldWeight A < field := lt_of_le_of_lt (old_small A) (by decide)
  rw [sl_add, level_eq hh, sl_rep _ _ he hi, Nat.add_comm]
  · rfl
  · intro j hj
    rw [level_eq hh, sl_rep _ _ he (hj.trans_lt hi), Nat.add_comm]
    exact lt_trans (e_lt A j) (by decide)

theorem cut {A : Finset Z} {v z : ℕ} (hv : v ≤ tags)
    (hi : ∀ i < 45, slot v i = if i < gap A then 2^31 else 0)
    (hz : ∀ i < 45, slot z i = energy A i)
    (u : ℕ) (hu : u < 2147483648) :
    count ((z+ones*(2147483647-u)) &&& v) =
      ∑ i ∈ range (gap A), if u < energy A i then 1 else 0 := by
  have hb : 2147483647-u < field := lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  have hm : ((z + ones*(2147483647-u)) &&& v) ≤ tags :=
    le_trans Nat.and_le_right hv
  let f := fun i => if u < energy A i then 1 else 0
  rw [count_slots _ hm (fun i => if i < gap A then f i else 0)]
  · exact shorten _ (gap_le A) f
  · intro i hi'
    rw [sl_and, hi i hi', sl_add, sl_rep _ _ hb hi', hz i hi']
    · by_cases hi'' : i < gap A
      · rw [if_pos hi'', if_pos hi'', sl_cmp _ (e_lt A i) u hu]
        simp only [f]
        split <;> simp
      · rw [if_neg hi'', if_neg hi'']
        simp
    · intro j hj
      rw [sl_rep _ _ hb (hj.trans_lt hi'), hz j (hj.trans_lt hi')]
      exact lt_of_le_of_lt (Nat.add_le_add (e_lt A j).le (Nat.sub_le 2147483647 u)) (by decide)
  · intro i _
    simp only [f]
    split_ifs <;> omega

def cap (x : ℕ) := min 13 (Nat.sqrt ((x-1)/10000) + 1)

theorem cap_step (x j : ℕ) (hj : 0 < j) (hj' : j ≤ 12) :
    (if 10000*j*j < x then 1 else 0) + (cap x - (j+1)) = cap x - j := by
  have h : 10000*j*j < x ↔ j < cap x := by
    have hc : j * j * 10000 = 10000*j*j := by ring
    have hp : 0 < 10000*j*j := by positivity
    have he := Nat.le_sqrt (m:=j) (n:=(x-1)/10000)
    rw [Nat.le_div_iff_mul_le (by decide), hc] at he
    unfold cap
    omega
  split <;> omega

theorem extra_eq {A : Finset Z} {v z : ℕ} (hv : v ≤ tags)
    (hi : ∀ i < 45, slot v i = if i < gap A then 2^31 else 0)
    (hz : ∀ i < 45, slot z i = energy A i)
    (n : ℕ) (hn : n ≤ 12) :
    extra v z n = ∑ i ∈ range (gap A), (cap (energy A i) - (13-n)) := by
  induction n with
  | zero =>
    rw [extra]
    symm
    apply sum_eq_zero
    intro i _
    exact Nat.sub_eq_zero_of_le (min_le_left _ _)
  | succ n ih =>
    have hu : 10000*(12-n)*(12-n) < 2147483648 := lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.mul_le_mul_left 10000 (Nat.sub_le 12 n)) (Nat.sub_le 12 n)) (by decide)
    rw [extra, cut hv hi hz _ hu, ih (by omega), ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [show 13-n = 12-n+1 by omega, show 13-(n+1)=12-n by omega]
    exact cap_step _ _ (by omega) (by omega)

theorem bill_eq {h : ℕ} {A : Finset Z} (hh : HRep h A) {r : ℕ} (hr : 1 ≤ r) :
    bill ((suffix h+bias) &&& tags) (suffix h+ones*oldWeight A) (gap A) A.card r =
      chargeFloor A r := by
  have ht : ((suffix h+bias) &&& tags) ≤ tags := Nat.and_le_right
  have he := extra_eq ht (sl_live hh) (energy_slots hh) (13-(A.card+r)) (by omega)
  have hS : Icc 1 (gap A) = Ico 1 (gap A + 1) := by
    ext x
    simp only [mem_Icc, mem_Ico]
    omega
  have hol : gap A * r = ∑ _i ∈ range (gap A), r := by simp
  rw [bill, he, hol, ← sum_add_distrib]
  unfold chargeFloor
  dsimp only
  rw [hS, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm 1 i]
  change r + (cap (energy A i) - (13-(13-(A.card+r)))) = max r (cap (energy A i) - A.card)
  have hcap : cap (energy A i) ≤ 13 := min_le_left _ _
  omega

-- The occupancy masks, rotated row, and directed-pair weights.
def full : ℕ := 4294967295

theorem sl_mark (x i : ℕ) :
    slot (mark x) i = if x = i ∨ 144+x = i then full else 0 := by
  rw [mark, sl_or, sl_single _ _ _ (by decide), sl_single _ _ _ (by decide)]
  split_ifs with h k l <;> first | decide | omega

theorem val_eq (i j : ℕ) : (i : Z) = (j : Z) ↔ i%144 = j%144 := by
  rw [← (ZMod.val_injective 144).eq_iff, ZMod.val_natCast, ZMod.val_natCast]

theorem neg_cast (x : ℕ) (hx : x < 144) : ((144-x : ℕ) : Z) = - (x:Z) := by
  rw [Nat.cast_sub hx.le, ZMod.natCast_self, zero_sub]

theorem sl_mark_plus (x i : ℕ) (hx : x < 144) (hi : i < 288) :
    slot (mark x) i = if (i:Z) = (x:Z) then full else 0 := by
  simp only [sl_mark, val_eq]
  split_ifs <;> omega

theorem sl_mark_minus (x i : ℕ) (hx : x < 144) (hi : 0 < i) (hi' : i ≤ 288) :
    slot (mark (144-x)) i = if -(i:Z) = (x:Z) then full else 0 := by
  have he : -(i:Z) = (x:Z) ↔ (i:Z) = ((144-x : ℕ) : Z) := by
    rw [neg_cast x hx, neg_eq_iff_eq_neg]
  simp only [sl_mark, he, val_eq]
  split_ifs <;> omega

theorem mask_union {P Q : Prop} [Decidable P] [Decidable Q] :
    ((if P then full else 0) ||| (if Q then full else 0)) =
    if Q ∨ P then full else 0 := by
  split_ifs <;> first | decide | tauto

theorem clear_eq {P Q : Prop} [Decidable P] [Decidable Q] (w : ℕ) (hw : w < field) :
    let x := if P then w else 0
    x ^^^ (x &&& (if Q then full else 0)) = if P ∧ ¬ Q then w else 0 := by
  have hw' : w &&& full = w := by
    rw [show full = 2^32-1 by decide, Nat.and_two_pow_sub_one_eq_mod, ← f2, Nat.mod_eq_of_lt hw]
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq, hw']

theorem W_field (i : ℕ) : W i < field := lt_trans (W_lt i) (by decide)

theorem sl_weight (x i : ℕ) (hx : x < 144) (hi : i < 144) :
    slot (tab >>> (32*(144-x))) i = W ((i:Z)-x).val + W ((x:Z)-i).val := by
  rw [sl_shift, sl_tab _ (by omega)]
  have l : ((144-x+i : ℕ) : Z) = (i:Z) - x := by
    rw [Nat.cast_add, neg_cast _ hx]
    abel
  have r : ((288-(144-x+i) : ℕ) : Z) = (x:Z) - i := by
    rw [show 288-(144-x+i) = 144-i+x by omega, Nat.cast_add, neg_cast _ hi]
    abel
  rw [← l, ← r, ZMod.val_natCast, ZMod.val_natCast]

def around (A : Finset Z) (x : Z) := ∑ y ∈ A, (W (x-y).val + W (y-x).val)

theorem around_lt (A : Finset Z) (x : Z) : around A x ≤ 144 * 131072 := by
  calc
    _ ≤ ∑ _y ∈ A, (131072 : ℕ) := by
      exact sum_le_sum fun y _ => Nat.add_le_add (W_lt _).le (W_lt _).le
    _ = A.card * 131072 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (cardZ A)

theorem old_sum (A : Finset Z) :
    oldWeight A = ∑ x ∈ A, ∑ y ∈ A, W (y-x).val := by
  rw [oldWeight, sum_filter, sum_product]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  exact W_iff (y-x).val (ZMod.val_lt _)

theorem old_ins (A : Finset Z) (x : Z) (hx : x ∉ A) :
    oldWeight (insert x A) = oldWeight A + around A x := by
  rw [old_sum, old_sum, sum_insert hx]
  have hw : W 0 = 0 := by decide +kernel
  simp only [sum_insert hx, sub_self, ZMod.val_zero, hw, Nat.zero_add, around, sum_add_distrib]
  omega

-- Insertion preserves the representation, including repeated endpoints.
structure Rep (s : S) (A : Finset Z) : Prop where
  xs : s.xs.toFinset = A.image ZMod.val
  nd : s.xs.Nodup
  plus : ∀ i < 288, slot s.plus i = if (i:Z) ∈ A then full else 0
  minus : ∀ i, 0 < i → i ≤ 288 → slot s.minus i = if -(i:Z) ∈ A then full else 0
  hv : HRep s.h A
  vec : ∀ i < 144, slot s.vec i = around A (i:Z)
  old : s.e = oldWeight A

variable {s : S} {A : Finset Z}

theorem Rep.len (hs : Rep s A) : s.xs.length = A.card := by
  rw [← List.toFinset_card_of_nodup hs.nd, hs.xs, card_image_of_injective _ (ZMod.val_injective 144)]

theorem Rep.mem (hs : Rep s A) (z : Z) : z.val ∈ s.xs ↔ z ∈ A := by
  rw [← List.mem_toFinset, hs.xs, Finset.mem_image]
  exact ⟨fun ⟨y,hy,he⟩ => (ZMod.val_injective 144 he) ▸ hy, fun hz => ⟨z,hz,rfl⟩⟩

theorem Rep.has (hs : Rep s A) (x : ℕ) (hx : x < 144) :
    occ s x = true ↔ (x:Z) ∈ A := by
  unfold occ
  rw [hs.plus _ (by omega)]
  by_cases h : (x:Z) ∈ A <;> simp [h, full]

theorem hole_insert (A : Finset Z) (x : Z) (d : ℕ) :
    d ∈ holes (insert x A) ↔ d ∈ holes A ∧ ¬(x - d ∈ A ∨ x + d ∈ A) := by
  simp only [holes, mem_filter, mem_Icc]
  constructor
  · rintro ⟨hb,ha⟩
    refine ⟨⟨hb,fun y hy hy' => ha y (mem_insert_of_mem hy) (mem_insert_of_mem hy')⟩, ?_⟩
    rintro (hl|hr)
    · apply ha (x-d) (mem_insert_of_mem hl)
      rw [sub_add_cancel]
      exact mem_insert_self _ _
    · exact ha x (mem_insert_self _ _) (mem_insert_of_mem hr)
  · rintro ⟨⟨hb,ha⟩,hn⟩
    have hne : (d:Z) ≠ 0 := by
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt (by omega : d < 144), ZMod.val_zero] at hv
      omega
    refine ⟨hb, ?_⟩
    intro y hy hy'
    rcases mem_insert.mp hy with rfl|hy
    · rcases mem_insert.mp hy' with he|hr
      · exact hne (add_eq_left.mp he)
      · exact hn (Or.inr hr)
    · rcases mem_insert.mp hy' with he|hr
      · exact hn (Or.inl (by rw [← he, add_sub_cancel_right]; exact hy))
      · exact ha y hy hr

theorem Rep.holes_put (hs : Rep s A) (x : ℕ) (hx : x < 144) :
    HRep (put s x).h (insert (x:Z) A) := by
  intro i
  simp only [put, sl_xor, sl_and, hs.hv i]
  by_cases hi : i < 45
  · rw [sl_or, sl_shift, sl_shift, hs.plus _ (by omega), hs.minus _ (by omega) (by omega)]
    have he : (((x+1+i : ℕ) : Z)) = (x:Z) + ((i+1 : ℕ) : Z) := by
      rw [show x+1+i=x+(i+1) by omega, Nat.cast_add]
    have hf : -(((144-x+1+i : ℕ) : Z)) = (x:Z) - ((i+1 : ℕ) : Z) := by
      rw [show 144-x+1+i=144-x+(i+1) by omega, Nat.cast_add, neg_cast _ hx]
      abel
    rw [he, hf, mask_union]
    simp only [hole_insert]
    exact clear_eq _ (W_field _)
  · have e : ∀ S : Finset Z, i+1 ∉ holes S := fun _ h => by have := hole_bd h; omega
    rw [if_neg (e A), if_neg (e _)]
    simp

theorem Rep.vec_put (hs : Rep s A) (x : ℕ) (hx : x < 144) (hn : (x:Z) ∉ A)
    (i : ℕ) (hi : i < 144) :
    slot (put s x).vec i = around (insert (x:Z) A) (i:Z) := by
  simp only [put]
  rw [sl_add, hs.vec _ hi, sl_weight _ _ hx hi, Nat.add_comm]
  · unfold around
    rw [sum_insert hn]
  · intro j hj
    rw [hs.vec _ (hj.trans_lt hi), sl_weight _ _ hx (hj.trans_lt hi)]
    exact lt_of_le_of_lt (Nat.add_le_add (around_lt _ _)
      (Nat.add_le_add (W_lt _).le (W_lt _).le)) (by decide)

theorem Rep.put_ok (hs : Rep s A) (x : ℕ) (hx : x < 144) (hn : (x:Z) ∉ A) :
    Rep (put s x) (insert (x:Z) A) := by
  refine ⟨?_, ?_, ?_, ?_, hs.holes_put x hx, hs.vec_put x hx hn, ?_⟩
  · simp only [put, List.toFinset_cons, hs.xs, image_insert, ZMod.val_natCast_of_lt hx]
  · have hnx := not_congr (hs.mem (x:Z)) |>.mpr hn
    rw [ZMod.val_natCast_of_lt hx] at hnx
    exact List.nodup_cons.mpr ⟨hnx,hs.nd⟩
  · intro i hi
    simp only [put, sl_or, hs.plus _ hi, sl_mark_plus x i hx hi, mem_insert]
    exact mask_union
  · intro i hi hi'
    simp only [put, sl_or, hs.minus i hi hi', sl_mark_minus x i hx hi hi', mem_insert]
    exact mask_union
  · simp only [put, hs.old, hs.vec _ hx, old_ins A (x:Z) hn]

theorem Rep.add_ok (hs : Rep s A) (x : ℕ) (hx : x < 144) :
    Rep (add s x) (insert (x:Z) A) := by
  unfold add
  split
  · rename_i h
    rw [insert_eq_of_mem ((hs.has x hx).mp h)]
    exact hs
  · rename_i h
    exact hs.put_ok x hx (mt (hs.has x hx).mpr h)

theorem rep_empty : Rep ⟨[],0,0,initialH,0,0⟩ ∅ := by
  refine ⟨by simp, by simp, by simp, by simp, ?_, by simp [around], by simp [oldWeight]⟩
  intro i
  have he : i+1 ∈ holes ∅ ↔ i < 45 := by
    simp only [holes, mem_filter, mem_Icc, notMem_empty, false_implies, implies_true, and_true]
    omega
  by_cases hi : i < 45
  · rw [if_pos (he.mpr hi), sl_init _ hi]
  · rw [if_neg (mt he.mp hi)]
    exact sl_hi _ _ (lt_of_lt_of_le (show initialH < field^45 by decide +kernel)
      (Nat.pow_le_pow_right fp (by omega)))

-- Simulation of the original Boolean search. When two fresh sites
-- are already paid for, test the two directions from each old site.
-- The second bound reserves an additional site up to the new gap.
def Sound (f : S → ℕ → Bool) (g : Finset Z → ℕ → Bool) : Prop :=
  ∀ {s A} (b : ℕ), Rep s A → f s b = true → g A b = true

variable {s : S} {A : Finset Z} {f : S → ℕ → Bool} {g : Finset Z → ℕ → Bool}

theorem plus_cast (x : Z) (k : ℕ) :
    (((x.val+k)%144 : ℕ) : Z) = x + k := by
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]

theorem minus_cast (x : Z) (k : ℕ) (hk : k < 144) :
    (((x.val+144-k)%144 : ℕ) : Z) = x - k := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add,
    ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]

theorem touch (hf : Sound f g) (hs : Rep s A) (b k : ℕ) (hk : k < 144)
    (ht : ∀ i ∈ s.xs, f (add s ((i+k)%144)) (b-k) = true ∧
        f (add s ((i+144-k)%144)) (b-k) = true)
    (x : Z) (hx : x ∈ A ∨ x+k ∈ A) :
    g (insert x (insert (x+k) A)) (b-k) = true := by
  rcases hx with hx|hy
  · have h := (ht x.val ((hs.mem _).mpr hx)).1
    have hr := hs.add_ok ((x.val+k)%144) (Nat.mod_lt _ (by decide))
    rw [plus_cast] at hr
    rw [Finset.insert_comm, insert_eq_of_mem hx]
    exact hf _ hr h
  · have h := (ht (x+k : Z).val ((hs.mem _).mpr hy)).2
    have hr := hs.add_ok (((x+k : Z).val+144-k)%144) (Nat.mod_lt _ (by decide))
    rw [minus_cast _ _ hk, add_sub_cancel_right] at hr
    rw [insert_eq_of_mem hy]
    exact hf _ hr h

theorem freshCost (hk : gap A ≠ 0) (x : Z) :
    (insert x (insert (x+gap A) A) \ A).card =
      if x ∈ A ∨ x+gap A ∈ A then 1 else 2 := by
  have hn : (holes A).Nonempty := by
    by_contra! h
    simp [gap, h] at hk
  obtain ⟨d,hd,he⟩ := exists_mem_eq_sup (holes A) hn id
  change gap A = d at he
  have hm : gap A ∈ holes A := he.symm ▸ hd
  have ha := (mem_filter.mp hm).2
  have ne : x ≠ x+gap A := by
    intro h
    have hz : (gap A : Z) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hdiv
    have := gap_le A
    omega
  rw [card_sdiff_of_subset (by intro a h; exact mem_insert_of_mem (mem_insert_of_mem h))]
  by_cases hx : x ∈ A
  · rw [if_pos (Or.inl hx), Finset.insert_comm, insert_eq_of_mem hx,
      card_insert_of_notMem (ha x hx)]
    omega
  by_cases hy : x+gap A ∈ A
  · rw [if_pos (Or.inr hy), insert_eq_of_mem hy, card_insert_of_notMem hx]
    omega
  rw [if_neg (not_or.mpr ⟨hx,hy⟩), card_insert_of_notMem (by simp [ne,hx]),
    card_insert_of_notMem hy]
  omega

theorem due_eq (hs : Rep s A) {r : ℕ} (hr : 1 ≤ r) :
    due s (gap A) r = chargeFloor A r := by
  simp only [due, hs.len, hs.old, bill_eq hs.hv hr]

def credit (g : Finset Z → ℕ → Bool) (q c : ℕ) (B : Finset Z) (b : ℕ) :=
  decide (q ≤ c + gap B) || g B b

theorem prepaid_ok (hf : Sound f g) (hs : Rep s A) (q : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Sound (prepaid f q (due s (gap A) r)) (credit g q (chargeFloor A r)) := by
  intro u B b hu h
  simp only [prepaid, credit, Bool.or_eq_true, gap_eq hu.hv, due_eq hs hr] at h ⊢
  exact h.imp_right (hf b hu)

theorem general (hf : Sound f g) (hs : Rep s A) (b : ℕ)
    (ht : ∀ i < 144, move f s b (gap A) i = true) (x : Z) :
    let k := gap A
    let B := insert x (insert (x+k) A)
    (if x ∈ A ∨ x+k ∈ A then credit g (b+k) (chargeFloor A 2) B (b-k)
     else credit g (b+k) (chargeFloor A 3) B (b-2*k)) = true := by
  let k := gap A
  have h := ht x.val (ZMod.val_lt _)
  let y := (x.val+k)%144
  have hy : y < 144 := Nat.mod_lt _ (by decide)
  have he : (occ s x.val || occ s y) = true ↔ (x ∈ A ∨ x+k ∈ A) := by
    rw [Bool.or_eq_true, hs.has _ (ZMod.val_lt _), hs.has _ hy, ZMod.natCast_zmod_val]
    rw [show (y:Z) = x+k from plus_cast x k]
  have hr := (hs.add_ok y hy).add_ok x.val (ZMod.val_lt _)
  rw [ZMod.natCast_zmod_val, show (y:Z) = x+k from plus_cast x k] at hr
  simp only [move] at h
  dsimp only
  by_cases hc : x ∈ A ∨ x+k ∈ A
  · rw [if_pos (he.mpr hc)] at h; rw [if_pos hc]
    exact prepaid_ok hf hs _ (show 1 ≤ 2 by decide) _ hr h
  · rw [if_neg (mt he.mp hc)] at h; rw [if_neg hc]
    exact prepaid_ok hf hs _ (show 1 ≤ 3 by decide) _ hr h

theorem step_ok (hf : Sound f g) : Sound (run f) (advance g) := by
  intro s A b hs h
  simp only [run, gap_eq hs.hv, due_eq hs (le_refl 1)] at h
  unfold advance
  dsimp only
  by_cases hb : b ≤ gap A
  · exact if_pos hb
  rw [if_neg hb] at h ⊢
  by_cases hk : gap A = 0
  · simp [hk] at h
  rw [if_neg hk] at h ⊢
  by_cases hc : b ≤ chargeFloor A 1
  · exact if_pos hc
  rw [if_neg hc] at h ⊢
  apply List.all_eq_true.mpr
  intro a _
  let x : Z := a
  let k := gap A
  let B := insert x (insert (x+k) A)
  change (decide (b ≤ chargeFloor A (B \ A).card) ||
     decide (b + k ≤ chargeFloor A ((B \ A).card+1) + gap B) ||
     g B (b - (B \ A).card*k)) = true
  have hh : (B \ A).card = if x ∈ A ∨ x+k ∈ A then 1 else 2 := freshCost hk x
  rw [hh]
  by_cases hd : b ≤ due s k 2
  · rw [if_pos hd, List.all_eq_true] at h
    simp only [Bool.and_eq_true] at h
    by_cases hx : x ∈ A ∨ x+k ∈ A
    · have hp := touch (prepaid_ok hf hs (b+k) (show 1 ≤ 2 by decide)) hs b k
        (lt_of_le_of_lt (gap_le A) (by decide)) h x hx
      rw [if_pos hx, one_mul]
      simp only [credit, Bool.or_eq_true] at hp ⊢
      exact hp.imp_left Or.inr
    · have hl : b ≤ chargeFloor A 2 :=
        hd.trans_eq (due_eq hs (show 1 ≤ 2 by decide))
      simp [hx,hl]
  · rw [if_neg hd, List.all_eq_true] at h
    simp only [List.mem_range] at h
    have hg := general hf hs b h x
    dsimp only at hg
    by_cases hx : x ∈ A ∨ x+k ∈ A
    · rw [if_pos hx] at hg ⊢
      rw [one_mul]
      simp only [credit, Bool.or_eq_true] at hg ⊢
      exact hg.imp_left Or.inr
    · rw [if_neg hx] at hg ⊢
      simp only [credit, Bool.or_eq_true] at hg ⊢
      exact hg.imp_left Or.inr

theorem last_ok : Sound last finish := by
  intro s A b hs h
  unfold last at h
  rw [gap_eq hs.hv] at h
  exact h

theorem search_ok (n : ℕ) : Sound (search n) (advance^[n] finish) := by
  induction n with
  | zero => exact last_ok
  | succ n ih =>
    rw [search, Function.iterate_succ_apply']
    exact step_ok ih

theorem initial_ok : Rep start {0, 47, 46} := by
  have e := ((rep_empty.add_ok 46 (by decide)).add_ok 47 (by decide)).add_ok 0 (by decide)
  unfold start
  simpa only [Nat.cast_ofNat, Nat.cast_zero, insert_empty_eq] using e

-- Split the larger kernel checks into independent intervals of positions.
def All (f : ℕ → Bool) (l r : ℕ) := ∀ i, l ≤ i → i < r → f i = true

theorem single (f : ℕ → Bool) (i : ℕ) (h : f i = true) : All f i (i+1) := by
  intro j hj hk
  rwa [show j = i by omega]

theorem join {f : ℕ → Bool} {l m r : ℕ} (a : All f l m) (b : All f m r) : All f l r :=
  fun i hl hr => if h : i < m then a i hl h else b i (le_of_not_gt h) hr

def batch (f : ℕ → Bool) (l r : ℕ) :=
  (List.range (r-l)).all (fun i => f (l+i))

theorem from_batch {f : ℕ → Bool} {l r : ℕ} (h : batch f l r = true) : All f l r := by
  intro i hi hj
  have hh := List.all_eq_true.mp h (i-l) (List.mem_range.mpr (by omega))
  rwa [show l+(i-l) = i by omega] at hh

def state : S × ℕ := (start,308)
def check (n : ℕ) (p : S × ℕ) := search n p.1 p.2
def wide (p : S × ℕ) :=
  let k := count ((suffix p.1.h+bias) &&& tags)
  decide (0 < k ∧ ¬ p.2 ≤ due p.1 k 2)

def branch (p : S × ℕ) (x : ℕ) : S × ℕ :=
  let k := count ((suffix p.1.h+bias) &&& tags)
  let y := (x+k)%144
  (add (add p.1 y) x, if occ p.1 x || occ p.1 y then p.2-k else p.2-2*k)

def children (n : ℕ) (p : S × ℕ) :=
  move (search n) p.1 p.2 (count ((suffix p.1.h+bias) &&& tags))

theorem further (n : ℕ) (p : S × ℕ) (x : ℕ)
    (h : check n (branch p x) = true) : children n p x = true := by
  simp only [check, branch] at h
  simp only [children, move]
  split
  · rename_i hq
    rw [if_pos hq] at h
    exact (Bool.or_eq_true _ _).mpr (Or.inr h)
  · rename_i hq
    rw [if_neg hq] at h
    exact (Bool.or_eq_true _ _).mpr (Or.inr h)

theorem expand (n : ℕ) (p : S × ℕ) (hw : wide p = true)
    (hc : All (children n p) 0 144) : check (n+1) p = true := by
  simp only [wide, decide_eq_true_eq] at hw
  rw [check, search, run]
  dsimp only
  rw [if_neg hw.2, if_neg (Nat.ne_of_gt hw.1)]
  split
  · rfl
  split
  · rfl
  exact List.all_eq_true.mpr fun x hx => hc x (Nat.zero_le _) (List.mem_range.mp hx)

end StickCert

-- Adapted from @S-Cassini-5895, open-math-agents PR #380048 (Apache-2.0).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380048
-- Grid and weights from @yi908478-oss and @justinehler, PR #378133.
-- The cutoff here leaves at least twelve sites at a positive gap, allowing
-- the charge to reserve a thirteenth site below it. The conclusion now
-- bounds the actual nine-fold recurrence, starting with three sites.
namespace StickBound
open Finset

set_option maxHeartbeats 4200000 in
lemma grid :
  -- Each coordinate stores its 36 values offset by 10000, in little-endian base 65536.
  let coordX (i : ℕ) : ℤ :=
    (((147193287954361562757375683714588213576310979206449116036618287916576152515714632088697619445297556528770068731460219544437733700454023194437557726768227366880987156401696 >>> (16*i)) % 65536 : ℕ) : ℤ) - 10000

  let coordY (i : ℕ) : ℤ :=
    (((41027421361725504627558729567943646625044636860734234984681075102826766632709075793782132472053644840376154061075217730033623866218767606217065341841395204168250864520603408 >>> (16*i)) % 65536 : ℕ) : ℤ) - 10000

  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)

  let wave72 (f : ℕ → ℤ) (n : ℕ) : ℤ :=
    if n % 72 < 36 then f (n % 72) else -f (n % 72 - 36)

  let kerEntry (i d : ℕ) : Prop :=
    10000 * (W d : ℤ) ≤ 2 * (100000000 -
      (wave72 coordX i * wave72 coordX (i+d) +
        wave72 coordY i * wave72 coordY (i+d)))

  ∀ (i : Fin 36) (d : Fin 72), kerEntry i.val d.val := by decide +kernel

lemma norms :
  -- Each coordinate stores its 36 values offset by 10000, in little-endian base 65536.
  let coordX (i : ℕ) : ℤ :=
    (((147193287954361562757375683714588213576310979206449116036618287916576152515714632088697619445297556528770068731460219544437733700454023194437557726768227366880987156401696 >>> (16*i)) % 65536 : ℕ) : ℤ) - 10000

  let coordY (i : ℕ) : ℤ :=
    (((41027421361725504627558729567943646625044636860734234984681075102826766632709075793782132472053644840376154061075217730033623866218767606217065341841395204168250864520603408 >>> (16*i)) % 65536 : ℕ) : ℤ) - 10000

  ∀ i : Fin 36, coordX i.val ^ 2 + coordY i.val ^ 2 ≤ 100000000 := by decide +kernel

/- The old pairs are charged with multiplicity, using a single orientation.
     For every missing distance we may charge one additional pair at each
     level where that distance is required. -/
set_option maxHeartbeats 6000000 in
lemma layerEnergy (A L : Finset (ZMod 144)) (I : Finset ℕ) (sub : A ⊆ L)
      (miss : ∀ d ∈ I, 1 ≤ d ∧ d ≤ 45 ∧ ∀ x ∈ A, x + (d : (ZMod 144)) ∉ A)
      (cov : ∀ d ∈ I, ∃ u ∈ L, u + (d : (ZMod 144)) ∈ L) :
  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
  let span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val
  (∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)) +
  (∑ d ∈ I, W d) ≤ 10000 * L.card ^ 2 := by
  intro W span
  -- Each coordinate stores its 36 values offset by 10000, in little-endian base 65536.
  let coordX (i : ℕ) : ℤ :=
    (((147193287954361562757375683714588213576310979206449116036618287916576152515714632088697619445297556528770068731460219544437733700454023194437557726768227366880987156401696 >>> (16*i)) % 65536 : ℕ) : ℤ) - 10000

  let coordY (i : ℕ) : ℤ :=
    (((41027421361725504627558729567943646625044636860734234984681075102826766632709075793782132472053644840376154061075217730033623866218767606217065341841395204168250864520603408 >>> (16*i)) % 65536 : ℕ) : ℤ) - 10000


  let wave72 (f : ℕ → ℤ) (n : ℕ) : ℤ :=
    if n % 72 < 36 then f (n % 72) else -f (n % 72 - 36)

  let vx (u : ZMod 144) : ℤ := wave72 coordX u.val

  let vy (u : ZMod 144) : ℤ := wave72 coordY u.val

  let ker (u v : ZMod 144) : ℤ :=
    100000000 - (vx u * vx v + vy u * vy v)

  have kerSymm (u v : ZMod 144) : ker u v = ker v u := by
    unfold ker
    rw [mul_comm (vx u), mul_comm (vy u)]

  have vecNorm (u : ZMod 144) : vx u ^ 2 + vy u ^ 2 ≤ 100000000 := by
    have tab : ∀ i : Fin 36, coordX i.val ^ 2 + coordY i.val ^ 2 ≤ 100000000 := norms
    dsimp only [vx, vy, wave72]
    split_ifs with h
    · exact tab ⟨u.val % 72, h⟩
    · simpa only [neg_sq] using tab ⟨u.val % 72 - 36, by omega⟩

  have kerNN (u v : ZMod 144) : 0 ≤ ker u v := by
    have hsq : 0 ≤ (vx u - vx v)^2 + (vy u - vy v)^2 := by positivity
    unfold ker
    nlinarith only [vecNorm u, vecNorm v, hsq]

  have kerUpper (A : Finset (ZMod 144)) :
      (∑ p ∈ A ×ˢ A, ker p.1 p.2) ≤ 100000000 * (A.card : ℤ)^2 := by
    have square (f : ZMod 144 → ℤ) :
        (∑ u ∈ A, ∑ v ∈ A, f u * f v) = (∑ u ∈ A, f u)^2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
    have splitSum : (∑ p ∈ A ×ˢ A, ker p.1 p.2) =
        100000000 * (A.card : ℤ)^2 - ((∑ u ∈ A, vx u)^2 + (∑ u ∈ A, vy u)^2) := by
      rw [Finset.sum_product]
      simp only [ker, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_const, nsmul_eq_mul]
      rw [square vx, square vy]
      ring
    rw [splitSum]
    exact sub_le_self _ (by positivity)

  have waveHalf (f : ℕ → ℤ) (n : ℕ) : wave72 f (n+36) = -wave72 f n := by
    dsimp only [wave72]
    split_ifs with h₁ h₂ h₃
    · omega
    · have hd : (n+36) % 72 = n % 72 - 36 := by omega
      rw [hd, neg_neg]
    · have hd : (n+36) % 72 - 36 = n % 72 := by omega
      rw [hd]
    · omega

  have waveAdd (f : ℕ → ℤ) (u : ZMod 144) (d : ℕ) (hd : d ≤ 71) :
      wave72 f (u + d).val = wave72 f (u.val % 72 + d) := by
    have hval : (u + (d : ZMod 144)).val % 72 = (u.val + d) % 72 := by
      rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
      exact Nat.mod_mod_of_dvd (u.val + d) (by decide : 72 ∣ 144)
    dsimp only [wave72]
    rw [hval, Nat.mod_add_mod]

  have kerFirst (i d : ℕ) (hi : i < 36) (hd : d ≤ 71) :
      10000 * (W d : ℤ) ≤ 2 * (100000000 -
        (wave72 coordX i * wave72 coordX (i+d) +
          wave72 coordY i * wave72 coordY (i+d))) :=
    grid ⟨i,hi⟩ ⟨d,by omega⟩
  have kerBound (u : ZMod 144) (d : ℕ) (hd : d ≤ 71) :
      10000 * (W d : ℤ) ≤ 2 * ker u (u + d) := by
    have period (f : ℕ → ℤ) : wave72 f u.val = wave72 f (u.val % 72) := by
      simp [wave72]
    unfold ker vx vy
    rw [waveAdd coordX u d hd, waveAdd coordY u d hd, period coordX, period coordY]
    by_cases h : u.val % 72 < 36
    · exact kerFirst _ _ h hd
    · set r := u.val % 72 - 36
      have hr : r < 36 := by omega
      have hu : u.val % 72 = r + 36 := by omega
      have ha : r + 36 + d = r + d + 36 := by omega
      rw [hu, ha, waveHalf coordX r, waveHalf coordY r, waveHalf coordX (r+d),
        waveHalf coordY (r+d), neg_mul_neg, neg_mul_neg]
      exact kerFirst _ _ hr hd

  have span_add (u : (ZMod 144)) (d : ℕ) (h : d < 144) : span (u,u+d) = d := by
    change (u + (d : (ZMod 144)) - u).val = d
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt h]

  have noReverse (B : Finset (ZMod 144 × ZMod 144)) (h : ∀ x ∈ B, 1 ≤ span x ∧ span x ≤ 71) :
      ∀ x ∈ B, x.swap ∉ B := by
    intro x hx hy
    have lo := h x hx
    have hi := h x.swap hy
    change 1 ≤ (x.1 - x.2).val ∧ (x.1 - x.2).val ≤ 71 at hi
    have e : x.1 - x.2 = -(x.2 - x.1) := (neg_sub _ _).symm
    have ne : x.2 - x.1 ≠ 0 := by
      intro he
      have l := lo.1
      simp [span, he] at l
    let _ : NeZero (x.2 - x.1) := ⟨ne⟩
    rw [e, ZMod.val_neg_of_ne_zero] at hi
    unfold span at lo
    omega

  classical
  choose! f hf using cov
  let old := (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71)
  let edge := fun d : ℕ => (f d, f d + (d : (ZMod 144)))
  have val (d : ℕ) (hd : d ∈ I) : span (edge d) = d :=
    span_add _ _ (lt_of_le_of_lt (miss d hd).2.1 (by decide))
  have inj : Set.InjOn edge ↑I := by
    intro a ha b hb e
    exact (val a ha).symm.trans ((congrArg span e).trans (val b hb))
  have sep : Disjoint old (I.image edge) := by
    rw [disjoint_left]
    intro p hp he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp he
    have hh := mem_product.mp (mem_filter.mp hp).1
    exact (miss d hd).2.2 (f d) hh.1 hh.2
  let U := old ∪ I.image edge
  have orient (p : (ZMod 144 × ZMod 144)) (hp : p ∈ U) : 1 ≤ span p ∧ span p ≤ 71 := by
    rcases mem_union.mp hp with h | h
    · exact (mem_filter.mp h).2
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    rw [val d hd]
    exact ⟨(miss d hd).1, le_trans (miss d hd).2.1 (by decide)⟩
  have inside : U ⊆ L ×ˢ L := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · have hh := mem_product.mp (mem_filter.mp h).1
      exact mem_product.mpr ⟨sub hh.1,sub hh.2⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp h
    exact mem_product.mpr (hf d hd)
  let K := fun p : (ZMod 144 × ZMod 144) => ker p.1 p.2
  have both : U ∪ U.image Prod.swap ⊆ L ×ˢ L := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact inside h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have hy' := mem_product.mp (inside hy)
    exact mem_product.mpr ⟨hy'.2,hy'.1⟩
  have dis : Disjoint U (U.image Prod.swap) := by
    rw [disjoint_left]
    intro x hx hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    exact noReverse U orient y hy hx
  have rev : (∑ y ∈ U.image Prod.swap, K y) = ∑ x ∈ U, K x := by
    rw [sum_image (show Set.InjOn Prod.swap (U : Set (ZMod 144 × ZMod 144)) from
      fun _ _ _ _ e => by simpa only [Prod.swap_swap] using congrArg Prod.swap e)]
    exact sum_congr rfl fun x _ => kerSymm x.2 x.1
  have upper : (∑ x ∈ U ∪ U.image Prod.swap, K x) ≤ 100000000 * (L.card : ℤ)^2 :=
    le_trans (sum_le_sum_of_subset_of_nonneg both fun x _ _ => kerNN x.1 x.2) (kerUpper L)
  rw [sum_union dis, rev] at upper
  have lower : 10000 * (∑ x ∈ U, (W (span x) : ℤ)) ≤ 2 * (∑ x ∈ U, K x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_le_sum
    intro x hx
    have l := kerBound x.1 (span x) (orient x hx).2
    have he : x.1 + (span x : (ZMod 144)) = x.2 := by
      unfold span; rw [ZMod.natCast_zmod_val,add_sub_cancel]
    rw [he] at l
    exact l
  have final : (∑ x ∈ U, (W (span x) : ℤ)) ≤ 10000 * (L.card : ℤ)^2 := by
    linarith only [lower, upper]
  dsimp only [U] at final
  rw [sum_union sep, sum_image inj] at final
  have e : (∑ i ∈ I, (W (span (edge i)) : ℤ)) = ∑ i ∈ I, (W i : ℤ) := by
    exact sum_congr rfl fun i hi => by rw [val i hi]
  rw [e] at final
  exact_mod_cast final

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 7000 in
theorem certified (h : StickCert.advance^[9] StickCert.finish {0,47,46} 308 = true) :
    OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1.H1 := by
  let W : ℕ → ℕ := (fun d : ℕ => (70943918724446001406892910498221459287752127790122904710147835468955275432192968970299493522536942464302034148382107270901725733682144059749708335583146458803212600014115737655261641856928878018106671255271820537257793211998657444862210423881116909889092351869739781770841221030684996755685808443252212516649109456910864796138449867946230284288 >>> (16*d)) % 65536)
  let span (x : (ZMod 144 × ZMod 144)) := (x.2 - x.1).val

  have span_add (u : (ZMod 144)) (d : ℕ) (h : d < 144) : span (u,u+d) = d := by
    change (u + (d : (ZMod 144)) - u).val = d
    rw [add_sub_cancel_left, ZMod.val_natCast_of_lt h]

  have noReverse (B : Finset (ZMod 144 × ZMod 144)) (h : ∀ x ∈ B, 1 ≤ span x ∧ span x ≤ 71) :
      ∀ x ∈ B, x.swap ∉ B := by
    intro x hx hy
    have lo := h x hx
    have hi := h x.swap hy
    change 1 ≤ (x.1 - x.2).val ∧ (x.1 - x.2).val ≤ 71 at hi
    have e : x.1 - x.2 = -(x.2 - x.1) := (neg_sub _ _).symm
    have ne : x.2 - x.1 ≠ 0 := by
      intro he
      have l := lo.1
      simp [span, he] at l
    let _ : NeZero (x.2 - x.1) := ⟨ne⟩
    rw [e, ZMod.val_neg_of_ne_zero] at hi
    unfold span at lo
    omega

  let gap (A : Finset (ZMod 144)) : ℕ :=
    ((Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A).sup id

  have gap_le (A : Finset (ZMod 144)) : gap A ≤ 45 := by
    unfold gap
    apply Finset.sup_le
    intro i hi
    exact (mem_Icc.mp (mem_filter.mp hi).1).2
  let holes (A : Finset (ZMod 144)) : Finset ℕ :=
    (Icc 1 45).filter fun k : ℕ => ∀ x ∈ A, x + (k : (ZMod 144)) ∉ A

  let oldWeight (A : Finset (ZMod 144)) : ℕ :=
    ∑ p ∈ (A ×ˢ A).filter (fun p => 1 ≤ span p ∧ span p ≤ 71), W (span p)

  let chargeFloor (A : Finset (ZMod 144)) (r : ℕ) : ℕ :=
    let e := oldWeight A
    let G := holes A
    ∑ t ∈ Icc 1 (gap A),
      let s := e + ∑ d ∈ G.filter (fun d => t ≤ d), W d
      max r (min 13 (Nat.sqrt ((s-1)/10000) + 1) - A.card)

  have isGap (A : Finset (ZMod 144)) (h : 0 < gap A) : gap A ∈ holes A := by
    have ne : (holes A).Nonempty := by
      by_contra he
      change 0 < (holes A).sup id at h
      rw [not_nonempty_iff_eq_empty.mp he,sup_empty] at h
      exact (lt_irrefl 0) h
    obtain ⟨d,hd,eq⟩ := sup_mem_of_nonempty (f := id) ne
    change d = gap A at eq
    rwa [← eq]

  let step (f : (Finset (ZMod 144)) → ℕ) (A : (Finset (ZMod 144))) : ℕ :=
    let k := gap A
    univ.inf' univ_nonempty fun x : (ZMod 144) =>
      let B := insert x (insert (x + (k : (ZMod 144))) A)
      (B \ A).card * k + f B
  have slice (k m r : ℕ) : (∑ t ∈ Icc 1 m, if t ≤ k then r else 0) ≤ r * k := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    apply Nat.mul_le_mul_left
    have sub : ((Icc 1 m).filter fun t : ℕ => t ≤ k) ⊆ Icc 1 k := by
      intro t ht
      obtain ⟨hi,hj⟩ := mem_filter.mp ht
      exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hj⟩
    simpa using card_le_card sub

  have grow (A : (Finset (ZMod 144))) (hp : 0 < gap A) (x : (ZMod 144)) :
      A.card < (insert x (insert (x + (gap A : (ZMod 144))) A)).card := by
    let S := ((Icc 1 45).filter fun k : ℕ => ∀ u ∈ A, u + (k : (ZMod 144)) ∉ A)
    have hS : S.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      change 0 < S.sup id at hp
      rw [h, sup_empty] at hp
      exact (lt_irrefl 0) hp
    obtain ⟨k,hk,he⟩ := sup_mem_of_nonempty (f := id) hS
    change k = gap A at he
    subst k
    apply card_lt_card
    rw [ssubset_iff_of_subset ((subset_insert _ A).trans (subset_insert _ _))]
    by_cases hx : x ∈ A
    · exact ⟨_, mem_insert_of_mem (mem_insert_self _ _), (mem_filter.mp hk).2 x hx⟩
    · exact ⟨x, mem_insert_self _ _, hx⟩


  have extant (B : Finset (ZMod 144)) (d : ℕ) (h : gap B < d) (u : d ≤ 45) :
      ∃ x ∈ B, x + (d : (ZMod 144)) ∈ B := by
    by_contra! bad
    exact (not_le.mpr h) (le_sup (f := id)
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,u⟩,bad⟩))

  /- The last charge supplies one extra site on levels up to the final gap.
     At every higher level the sites are all real. -/
  have reserve (m : ℕ) (A : Finset (ZMod 144)) (q : ℕ → ℕ)
      (small : ∀ t ∈ Icc 1 m, q t ≤ 13)
      (ready : ∀ B : Finset (ZMod 144), A ⊆ B → ∀ t ∈ Icc 1 m, gap B < t → q t ≤ B.card)
      (n : ℕ) (B : Finset (ZMod 144)) (sub : A ⊆ B) (depth : 12 ≤ B.card + n) :
      (∑ t ∈ Icc 1 m, (q t - B.card)) ≤ step^[n] gap B := by
    induction n generalizing B with
    | zero =>
      change _ ≤ gap B
      refine le_trans ?_ (show (∑ t ∈ Icc 1 m, if t ≤ gap B then 1 else 0) ≤ gap B by
        simpa using slice (gap B) m 1)
      apply sum_le_sum
      intro t ht
      have hq := small t ht
      split
      · omega
      · have h := ready B sub t ht (by omega)
        omega
    | succ n ih =>
      by_cases hp : gap B = 0
      · have z : ∀ t ∈ Icc 1 m, q t - B.card = 0 := by
          intro t ht
          exact Nat.sub_eq_zero_of_le (ready B sub t ht (by have := (mem_Icc.mp ht).1; omega))
        rw [sum_eq_zero z]
        exact Nat.zero_le _
      rw [Function.iterate_succ_apply']
      unfold step
      apply le_inf'
      intro x _
      let C := insert x (insert (x + (gap B : (ZMod 144))) B)
      have bc : B ⊆ C := (subset_insert _ B).trans (subset_insert _ _)
      have more : B.card < C.card := grow B (Nat.pos_of_ne_zero hp) x
      refine le_trans ?_ (Nat.add_le_add (slice (gap B) m (C \ B).card)
        (ih C (sub.trans bc) (by omega)))
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro t ht
      split
      · rw [card_sdiff_of_subset bc]
        omega
      · have h := ready B sub t ht (by omega)
        omega

  /- Prepay the next gap. This is valid even if no step remains. -/
  have prepaid (m : ℕ) (A : Finset (ZMod 144)) (q : ℕ → ℕ)
      (small : ∀ t ∈ Icc 1 m, q t ≤ 13)
      (ready : ∀ B : Finset (ZMod 144), A ⊆ B → ∀ t ∈ Icc 1 m, gap B < t → q t ≤ B.card)
      (n : ℕ) (B : Finset (ZMod 144)) (sub : A ⊆ B) (depth : 12 ≤ B.card + n) :
      gap B + (∑ t ∈ Icc 1 m, (q t - (B.card + 1))) ≤ step^[n] gap B := by
    cases n with
    | zero =>
      have z : ∀ t ∈ Icc 1 m, q t - (B.card + 1) = 0 := by
        intro t ht
        have h := small t ht
        omega
      rw [sum_eq_zero z, Nat.add_zero]
      exact le_rfl
    | succ n =>
      by_cases hp : gap B = 0
      · rw [hp,zero_add]
        refine le_trans (sum_le_sum ?_) (reserve m A q small ready (n+1) B sub depth)
        intro t _
        omega
      rw [Function.iterate_succ_apply']
      unfold step
      apply le_inf'
      intro x _
      let C := insert x (insert (x + (gap B : (ZMod 144))) B)
      have bc : B ⊆ C := (subset_insert _ B).trans (subset_insert _ _)
      have more : B.card < C.card := grow B (Nat.pos_of_ne_zero hp) x
      let j := (C \ B).card
      have eq : j = C.card - B.card := card_sdiff_of_subset bc
      have splitCost : j * gap B = gap B + (j-1) * gap B := by
        conv => lhs; lhs; rw [show j = 1+(j-1) by omega]
        rw [add_mul,one_mul]
      change _ ≤ j * gap B + step^[n] gap C
      rw [splitCost,add_assoc]
      apply Nat.add_le_add_left
      refine le_trans ?_ (Nat.add_le_add (slice (gap B) m (j-1))
        (reserve m A q small ready n C (sub.trans bc) (by omega)))
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro t ht
      split
      · omega
      · have h := ready B sub t ht (by omega)
        omega

  have priced (A B : Finset (ZMod 144)) (n : ℕ) (sub : A ⊆ B) (depth : 12 ≤ B.card + n) :
      chargeFloor A (B \ A).card ≤ (B \ A).card * gap A + step^[n] gap B ∧
      chargeFloor A ((B \ A).card + 1) + gap B ≤ gap A + ((B \ A).card * gap A + step^[n] gap B) := by
    let r := (B \ A).card
    let q (t : ℕ) := min 13 (Nat.sqrt ((oldWeight A +
      (∑ d ∈ (holes A).filter (fun d => t ≤ d), W d) - 1)/10000) + 1)
    have ready (S : Finset (ZMod 144)) (hS : A ⊆ S) (t : ℕ) (ht : t ∈ Icc 1 (gap A))
        (hg : gap S < t) : q t ≤ S.card := by
      let I := (holes A).filter (fun d => t ≤ d)
      have cov : ∀ d ∈ I, ∃ u ∈ S, u + (d : (ZMod 144)) ∈ S := by
        intro d hd
        obtain ⟨h,h'⟩ := mem_filter.mp hd
        exact extant S d (hg.trans_le h') (mem_Icc.mp (mem_filter.mp h).1).2
      have hbound : oldWeight A + (∑ d ∈ I, W d) ≤ 10000 * S.card ^ 2 := by
        apply layerEnergy A S I hS _ cov
        intro d hd
        obtain ⟨hh,hm⟩ := mem_filter.mp (mem_filter.mp hd).1
        exact ⟨(mem_Icc.mp hh).1,(mem_Icc.mp hh).2,hm⟩
      obtain ⟨a,b⟩ := mem_Icc.mp ht
      obtain ⟨x,hx,_⟩ := cov (gap A) (mem_filter.mpr ⟨isGap A (by omega),b⟩)
      have pos : 0 < S.card := card_pos.mpr ⟨x,hx⟩
      unfold q
      apply le_trans (min_le_right _ _)
      apply Nat.sqrt_lt'.mpr
      have p : 0 < S.card ^ 2 := by positivity
      change (oldWeight A + (∑ d ∈ I, W d) - 1) / 10000 < S.card ^ 2
      omega
    have hb (j : ℕ) : (∑ _t ∈ Icc 1 (gap A), j) = j * gap A := by
      rw [sum_const,Nat.card_Icc,smul_eq_mul,mul_comm]
      simp
    have eq : r = B.card - A.card := card_sdiff_of_subset sub
    have small : ∀ i ∈ Icc 1 (gap A), q i ≤ 13 := fun i _ => min_le_left _ _
    constructor
    · refine le_trans ?_ (Nat.add_le_add (hb r).le
        (reserve (gap A) A q small ready n B sub depth))
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro t _
      change max r (q t - A.card) ≤ r + (q t - B.card)
      omega
    have hi : chargeFloor A (r+1) ≤ (r+1)*gap A +
        ∑ t ∈ Icc 1 (gap A), (q t - (B.card+1)) := by
      rw [← hb,← sum_add_distrib]
      apply sum_le_sum
      intro t _
      change max (r+1) (q t - A.card) ≤ r+1 + (q t - (B.card+1))
      omega
    have low := prepaid (gap A) A q small ready n B sub depth
    change chargeFloor A (r+1) + gap B ≤ gap A + (r * gap A + step^[n] gap B)
    rw [add_mul,one_mul] at hi
    omega

  let finish (A : Finset (ZMod 144)) (b : ℕ) : Bool := decide (b ≤ gap A)

  let advance (f : Finset (ZMod 144) → ℕ → Bool) (A : Finset (ZMod 144)) (b : ℕ) : Bool :=
    let k := gap A
    if b ≤ k then true else if k = 0 then false else
    if b ≤ chargeFloor A 1 then true else
    (List.finRange 144).all fun a =>
      let x : (ZMod 144) := a
      let B := insert x (insert (x + (k : (ZMod 144))) A)
      let r := (B \ A).card
      decide (b ≤ chargeFloor A r) ||
      decide (b + k ≤ chargeFloor A (r+1) + gap B) ||
      f B (b - r*k)

  have sound (n : ℕ) (A : Finset (ZMod 144)) (b : ℕ) (depth : 12 ≤ A.card + n)
      (ok : advance^[n] finish A b = true) : b ≤ step^[n] gap A := by
    induction n generalizing A b with
    | zero => exact of_decide_eq_true ok
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at ok ⊢
      by_cases z : gap A = 0
      · by_cases small : b ≤ gap A
        · exact le_trans (small.trans z.le) (Nat.zero_le _)
        simp only [advance,if_neg small,if_pos z,Bool.false_eq_true] at ok
      unfold step
      apply le_inf'
      intro x _
      let B := insert x (insert (x + (gap A : (ZMod 144))) A)
      let r := (B \ A).card
      have sub : A ⊆ B := (subset_insert _ A).trans (subset_insert _ _)
      have more : A.card < B.card := grow A (Nat.pos_of_ne_zero z) x
      have enough : 12 ≤ B.card + n := by omega
      have fresh : 1 ≤ r := by rw [show r = B.card - A.card from card_sdiff_of_subset sub]; omega
      change b ≤ r * gap A + step^[n] gap B
      by_cases cheap : b ≤ gap A
      · have h := Nat.mul_le_mul_right (gap A) fresh
        rw [one_mul] at h
        omega
      obtain ⟨direct,shift⟩ := priced A B n sub enough
      by_cases early : b ≤ chargeFloor A 1
      · have le : chargeFloor A 1 ≤ chargeFloor A r :=
          sum_le_sum fun _ _ => max_le_max fresh le_rfl
        exact early.trans (le.trans direct)
      simp only [advance,if_neg cheap,if_neg z,if_neg early] at ok
      have h := List.all_eq_true.mp ok x (List.mem_finRange _)
      change (decide (b ≤ chargeFloor A r) ||
        decide (b + gap A ≤ chargeFloor A (r+1) + gap B) ||
        advance^[n] finish B (b - r * gap A)) = true at h
      simp only [Bool.or_eq_true,decide_eq_true_eq] at h
      rcases h with (h|h)|h
      · exact h.trans direct
      · have bound : b + gap A ≤ gap A + (r * gap A + step^[n] gap B) := h.trans shift
        omega
      · have low := ih B _ enough h
        omega
  exact sound 9 {0,47,46} 308 (by decide) h

end StickBound

namespace StickCert

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree1 : All (children 4 (branch (branch (branch (branch state 0) 0) 0) 0)) 0 144 :=
  (join (m := 42)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree2 : All (children 4 (branch (branch (branch (branch state 0) 0) 0) 4)) 0 144 :=
  (join (m := 43)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree3 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 0) 5) 10)) 0 144 :=
  (join (m := 43)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree4 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 0) 5) 43)) 0 144 :=
  (join (m := 96)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree5 : All (children 4 (branch (branch (branch (branch state 0) 0) 0) 5)) 0 144 :=
  (join (m := 11)
    (join (m := 9)
      (from_batch (by decide +kernel))
      (join (m := 10)
        (from_batch (by decide +kernel))
        (single _ 10 (further 4 (branch (branch (branch (branch state 0) 0) 0) 5) 10 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 0) 5) 10) (by decide +kernel) checkTree3)))))
    (join (m := 43)
      (from_batch (by decide +kernel))
      (join (m := 44)
        (single _ 43 (further 4 (branch (branch (branch (branch state 0) 0) 0) 5) 43 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 0) 5) 43) (by decide +kernel) checkTree4)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree6 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 0) 43) 10)) 0 144 :=
  (join (m := 90)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree7 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 0) 43) 43)) 0 144 :=
  (join (m := 80)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree8 : All (children 4 (branch (branch (branch (branch state 0) 0) 0) 43)) 0 144 :=
  (join (m := 43)
    (join (m := 10)
      (from_batch (by decide +kernel))
      (join (m := 11)
        (single _ 10 (further 4 (branch (branch (branch (branch state 0) 0) 0) 43) 10 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 0) 43) 10) (by decide +kernel) checkTree6)))
        (from_batch (by decide +kernel))))
    (join (m := 44)
      (single _ 43 (further 4 (branch (branch (branch (branch state 0) 0) 0) 43) 43 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 0) 43) 43) (by decide +kernel) checkTree7)))
      (join (m := 79)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree9 : All (children 5 (branch (branch (branch state 0) 0) 0)) 0 144 :=
  (join (m := 6)
    (join (m := 4)
      (join (m := 1)
        (single _ 0 (further 5 (branch (branch (branch state 0) 0) 0) 0 (expand 4 (branch (branch (branch (branch state 0) 0) 0) 0) (by decide +kernel) checkTree1)))
        (from_batch (by decide +kernel)))
      (join (m := 5)
        (single _ 4 (further 5 (branch (branch (branch state 0) 0) 0) 4 (expand 4 (branch (branch (branch (branch state 0) 0) 0) 4) (by decide +kernel) checkTree2)))
        (single _ 5 (further 5 (branch (branch (branch state 0) 0) 0) 5 (expand 4 (branch (branch (branch (branch state 0) 0) 0) 5) (by decide +kernel) checkTree5)))))
    (join (m := 44)
      (join (m := 43)
        (from_batch (by decide +kernel))
        (single _ 43 (further 5 (branch (branch (branch state 0) 0) 0) 43 (expand 4 (branch (branch (branch (branch state 0) 0) 0) 43) (by decide +kernel) checkTree8))))
      (join (m := 75)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree10 : All (children 4 (branch (branch (branch (branch state 0) 0) 3) 7)) 0 144 :=
  (join (m := 44)
    (join (m := 11)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 120)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree11 : All (children 4 (branch (branch (branch (branch state 0) 0) 3) 44)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree12 : All (children 5 (branch (branch (branch state 0) 0) 3)) 0 144 :=
  (join (m := 8)
    (join (m := 7)
      (from_batch (by decide +kernel))
      (single _ 7 (further 5 (branch (branch (branch state 0) 0) 3) 7 (expand 4 (branch (branch (branch (branch state 0) 0) 3) 7) (by decide +kernel) checkTree10))))
    (join (m := 44)
      (from_batch (by decide +kernel))
      (join (m := 45)
        (single _ 44 (further 5 (branch (branch (branch state 0) 0) 3) 44 (expand 4 (branch (branch (branch (branch state 0) 0) 3) 44) (by decide +kernel) checkTree11)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree13 : All (children 4 (branch (branch (branch (branch state 0) 0) 4) 0)) 0 144 :=
  (join (m := 39)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree14 : All (children 4 (branch (branch (branch (branch state 0) 0) 4) 4)) 0 144 :=
  (join (m := 9)
    (from_batch (by decide +kernel))
    (join (m := 43)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree15 : All (children 4 (branch (branch (branch (branch state 0) 0) 4) 7)) 0 144 :=
  (join (m := 44)
    (join (m := 11)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 115)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree16 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 4) 8) 0)) 0 144 :=
  (join (m := 118)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree17 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 4) 8) 12)) 0 144 :=
  (join (m := 44)
    (join (m := 16)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 117)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree18 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 4) 8) 44)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (join (m := 60)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree19 : All (children 4 (branch (branch (branch (branch state 0) 0) 4) 8)) 0 144 :=
  (join (m := 44)
    (join (m := 11)
      (join (m := 1)
        (single _ 0 (further 4 (branch (branch (branch (branch state 0) 0) 4) 8) 0 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 4) 8) 0) (by decide +kernel) checkTree16)))
        (from_batch (by decide +kernel)))
      (join (m := 12)
        (from_batch (by decide +kernel))
        (join (m := 13)
          (single _ 12 (further 4 (branch (branch (branch (branch state 0) 0) 4) 8) 12 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 4) 8) 12) (by decide +kernel) checkTree17)))
          (from_batch (by decide +kernel)))))
    (join (m := 113)
      (join (m := 45)
        (single _ 44 (further 4 (branch (branch (branch (branch state 0) 0) 4) 8) 44 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 4) 8) 44) (by decide +kernel) checkTree18)))
        (from_batch (by decide +kernel)))
      (join (m := 117)
        (from_batch (by decide +kernel))
        (join (m := 122)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree20 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 4) 44) 12)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (join (m := 113)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree21 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 4) 44) 44)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (join (m := 52)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree22 : All (children 4 (branch (branch (branch (branch state 0) 0) 4) 44)) 0 144 :=
  (join (m := 45)
    (join (m := 13)
      (join (m := 12)
        (from_batch (by decide +kernel))
        (single _ 12 (further 4 (branch (branch (branch (branch state 0) 0) 4) 44) 12 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 4) 44) 12) (by decide +kernel) checkTree20))))
      (join (m := 44)
        (from_batch (by decide +kernel))
        (single _ 44 (further 4 (branch (branch (branch (branch state 0) 0) 4) 44) 44 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 4) 44) 44) (by decide +kernel) checkTree21)))))
    (join (m := 83)
      (join (m := 48)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 113)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree23 : All (children 4 (branch (branch (branch (branch state 0) 0) 4) 45)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree24 : All (children 4 (branch (branch (branch (branch state 0) 0) 4) 109)) 0 144 :=
  (join (m := 110)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree25 : All (children 5 (branch (branch (branch state 0) 0) 4)) 0 79 :=
  (join (m := 34)
    (join (m := 5)
      (join (m := 1)
        (single _ 0 (further 5 (branch (branch (branch state 0) 0) 4) 0 (expand 4 (branch (branch (branch (branch state 0) 0) 4) 0) (by decide +kernel) checkTree13)))
        (join (m := 4)
          (from_batch (by decide +kernel))
          (single _ 4 (further 5 (branch (branch (branch state 0) 0) 4) 4 (expand 4 (branch (branch (branch (branch state 0) 0) 4) 4) (by decide +kernel) checkTree14)))))
      (join (m := 8)
        (join (m := 7)
          (from_batch (by decide +kernel))
          (single _ 7 (further 5 (branch (branch (branch state 0) 0) 4) 7 (expand 4 (branch (branch (branch (branch state 0) 0) 4) 7) (by decide +kernel) checkTree15))))
        (join (m := 9)
          (single _ 8 (further 5 (branch (branch (branch state 0) 0) 4) 8 (expand 4 (branch (branch (branch (branch state 0) 0) 4) 8) (by decide +kernel) checkTree19)))
          (from_batch (by decide +kernel)))))
    (join (m := 44)
      (join (m := 38)
        (from_batch (by decide +kernel))
        (join (m := 42)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 46)
        (join (m := 45)
          (single _ 44 (further 5 (branch (branch (branch state 0) 0) 4) 44 (expand 4 (branch (branch (branch (branch state 0) 0) 4) 44) (by decide +kernel) checkTree22)))
          (single _ 45 (further 5 (branch (branch (branch state 0) 0) 4) 45 (expand 4 (branch (branch (branch (branch state 0) 0) 4) 45) (by decide +kernel) checkTree23))))
        (join (m := 74)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree26 : All (children 5 (branch (branch (branch state 0) 0) 4)) 79 144 :=
  (join (m := 110)
    (join (m := 83)
      (from_batch (by decide +kernel))
      (join (m := 109)
        (from_batch (by decide +kernel))
        (single _ 109 (further 5 (branch (branch (branch state 0) 0) 4) 109 (expand 4 (branch (branch (branch (branch state 0) 0) 4) 109) (by decide +kernel) checkTree24)))))
    (join (m := 118)
      (join (m := 115)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 120)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree27 : All (children 5 (branch (branch (branch state 0) 0) 4)) 0 144 :=
  (join (m := 79)
    checkTree25
    checkTree26)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree28 : All (children 5 (branch (branch (branch state 0) 0) 5)) 0 144 :=
  (join (m := 56)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree29 : All (children 5 (branch (branch (branch state 0) 0) 42)) 0 144 :=
  (join (m := 36)
    (join (m := 10)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 85)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree30 : All (children 4 (branch (branch (branch (branch state 0) 0) 44) 7)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree31 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 44) 8) 12)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree32 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 44) 8) 44)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree33 : All (children 4 (branch (branch (branch (branch state 0) 0) 44) 8)) 0 144 :=
  (join (m := 44)
    (join (m := 12)
      (join (m := 11)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 13)
        (single _ 12 (further 4 (branch (branch (branch (branch state 0) 0) 44) 8) 12 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 44) 8) 12) (by decide +kernel) checkTree31)))
        (from_batch (by decide +kernel))))
    (join (m := 87)
      (join (m := 45)
        (single _ 44 (further 4 (branch (branch (branch (branch state 0) 0) 44) 8) 44 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 44) 8) 44) (by decide +kernel) checkTree32)))
        (from_batch (by decide +kernel)))
      (join (m := 117)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree34 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 44) 44) 12)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (join (m := 113)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree35 : All (children 3 (branch (branch (branch (branch (branch state 0) 0) 44) 44) 44)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (join (m := 79)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree36 : All (children 4 (branch (branch (branch (branch state 0) 0) 44) 44)) 0 144 :=
  (join (m := 45)
    (join (m := 13)
      (join (m := 12)
        (from_batch (by decide +kernel))
        (single _ 12 (further 4 (branch (branch (branch (branch state 0) 0) 44) 44) 12 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 44) 44) 12) (by decide +kernel) checkTree34))))
      (join (m := 44)
        (from_batch (by decide +kernel))
        (single _ 44 (further 4 (branch (branch (branch (branch state 0) 0) 44) 44) 44 (expand 3 (branch (branch (branch (branch (branch state 0) 0) 44) 44) 44) (by decide +kernel) checkTree35)))))
    (join (m := 83)
      (join (m := 52)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 109)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree37 : All (children 4 (branch (branch (branch (branch state 0) 0) 44) 45)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree38 : All (children 4 (branch (branch (branch (branch state 0) 0) 44) 48)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (join (m := 118)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree39 : All (children 5 (branch (branch (branch state 0) 0) 44)) 0 105 :=
  (join (m := 46)
    (join (m := 9)
      (join (m := 7)
        (from_batch (by decide +kernel))
        (join (m := 8)
          (single _ 7 (further 5 (branch (branch (branch state 0) 0) 44) 7 (expand 4 (branch (branch (branch (branch state 0) 0) 44) 7) (by decide +kernel) checkTree30)))
          (single _ 8 (further 5 (branch (branch (branch state 0) 0) 44) 8 (expand 4 (branch (branch (branch (branch state 0) 0) 44) 8) (by decide +kernel) checkTree33)))))
      (join (m := 44)
        (join (m := 15)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 45)
          (single _ 44 (further 5 (branch (branch (branch state 0) 0) 44) 44 (expand 4 (branch (branch (branch (branch state 0) 0) 44) 44) (by decide +kernel) checkTree36)))
          (single _ 45 (further 5 (branch (branch (branch state 0) 0) 44) 45 (expand 4 (branch (branch (branch (branch state 0) 0) 44) 45) (by decide +kernel) checkTree37))))))
    (join (m := 77)
      (join (m := 48)
        (from_batch (by decide +kernel))
        (join (m := 49)
          (single _ 48 (further 5 (branch (branch (branch state 0) 0) 44) 48 (expand 4 (branch (branch (branch (branch state 0) 0) 44) 48) (by decide +kernel) checkTree38)))
          (from_batch (by decide +kernel))))
      (join (m := 82)
        (join (m := 80)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 87)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree40 : All (children 5 (branch (branch (branch state 0) 0) 44)) 105 144 :=
  (join (m := 116)
    (from_batch (by decide +kernel))
    (join (m := 121)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree41 : All (children 5 (branch (branch (branch state 0) 0) 44)) 0 144 :=
  (join (m := 105)
    checkTree39
    checkTree40)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree42 : All (children 4 (branch (branch (branch (branch state 0) 0) 45) 7)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree43 : All (children 4 (branch (branch (branch (branch state 0) 0) 45) 44)) 0 144 :=
  (join (m := 52)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree44 : All (children 5 (branch (branch (branch state 0) 0) 45)) 0 144 :=
  (join (m := 8)
    (join (m := 7)
      (from_batch (by decide +kernel))
      (single _ 7 (further 5 (branch (branch (branch state 0) 0) 45) 7 (expand 4 (branch (branch (branch (branch state 0) 0) 45) 7) (by decide +kernel) checkTree42))))
    (join (m := 44)
      (from_batch (by decide +kernel))
      (join (m := 45)
        (single _ 44 (further 5 (branch (branch (branch state 0) 0) 45) 44 (expand 4 (branch (branch (branch (branch state 0) 0) 45) 44) (by decide +kernel) checkTree43)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree45 : All (children 5 (branch (branch (branch state 0) 0) 106)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree46 : All (children 6 (branch (branch state 0) 0)) 0 46 :=
  (join (m := 34)
    (join (m := 4)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 0) 0) 0 (expand 5 (branch (branch (branch state 0) 0) 0) (by decide +kernel) checkTree9)))
        (join (m := 3)
          (from_batch (by decide +kernel))
          (single _ 3 (further 6 (branch (branch state 0) 0) 3 (expand 5 (branch (branch (branch state 0) 0) 3) (by decide +kernel) checkTree12)))))
      (join (m := 6)
        (join (m := 5)
          (single _ 4 (further 6 (branch (branch state 0) 0) 4 (expand 5 (branch (branch (branch state 0) 0) 4) (by decide +kernel) checkTree27)))
          (single _ 5 (further 6 (branch (branch state 0) 0) 5 (expand 5 (branch (branch (branch state 0) 0) 5) (by decide +kernel) checkTree28))))
        (join (m := 10)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 42)
      (join (m := 38)
        (from_batch (by decide +kernel))
        (join (m := 39)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 44)
        (join (m := 43)
          (single _ 42 (further 6 (branch (branch state 0) 0) 42 (expand 5 (branch (branch (branch state 0) 0) 42) (by decide +kernel) checkTree29)))
          (from_batch (by decide +kernel)))
        (join (m := 45)
          (single _ 44 (further 6 (branch (branch state 0) 0) 44 (expand 5 (branch (branch (branch state 0) 0) 44) (by decide +kernel) checkTree41)))
          (single _ 45 (further 6 (branch (branch state 0) 0) 45 (expand 5 (branch (branch (branch state 0) 0) 45) (by decide +kernel) checkTree44)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree47 : All (children 6 (branch (branch state 0) 0)) 46 144 :=
  (join (m := 106)
    (join (m := 80)
      (join (m := 76)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 84)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 111)
      (join (m := 107)
        (single _ 106 (further 6 (branch (branch state 0) 0) 106 (expand 5 (branch (branch (branch state 0) 0) 106) (by decide +kernel) checkTree45)))
        (from_batch (by decide +kernel)))
      (join (m := 114)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree48 : All (children 6 (branch (branch state 0) 0)) 0 144 :=
  (join (m := 46)
    checkTree46
    checkTree47)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree49 : All (children 6 (branch (branch state 0) 1)) 0 144 :=
  (join (m := 4)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree50 : All (children 4 (branch (branch (branch (branch state 0) 2) 0) 0)) 0 144 :=
  (join (m := 128)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree51 : All (children 5 (branch (branch (branch state 0) 2) 0)) 0 144 :=
  (join (m := 1)
    (single _ 0 (further 5 (branch (branch (branch state 0) 2) 0) 0 (expand 4 (branch (branch (branch (branch state 0) 2) 0) 0) (by decide +kernel) checkTree50)))
    (join (m := 105)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree52 : All (children 4 (branch (branch (branch (branch state 0) 2) 5) 8)) 0 144 :=
  (join (m := 11)
    (from_batch (by decide +kernel))
    (join (m := 45)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree53 : All (children 4 (branch (branch (branch (branch state 0) 2) 5) 45)) 0 144 :=
  (join (m := 80)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree54 : All (children 5 (branch (branch (branch state 0) 2) 5)) 0 144 :=
  (join (m := 45)
    (join (m := 8)
      (join (m := 7)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 9)
        (single _ 8 (further 5 (branch (branch (branch state 0) 2) 5) 8 (expand 4 (branch (branch (branch (branch state 0) 2) 5) 8) (by decide +kernel) checkTree52)))
        (join (m := 38)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 81)
      (join (m := 46)
        (single _ 45 (further 5 (branch (branch (branch state 0) 2) 5) 45 (expand 4 (branch (branch (branch (branch state 0) 2) 5) 45) (by decide +kernel) checkTree53)))
        (from_batch (by decide +kernel)))
      (join (m := 114)
        (from_batch (by decide +kernel))
        (join (m := 120)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree55 : All (children 5 (branch (branch (branch state 0) 2) 45)) 0 144 :=
  (join (m := 81)
    (join (m := 45)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 120)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree56 : All (children 6 (branch (branch state 0) 2)) 0 144 :=
  (join (m := 45)
    (join (m := 5)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 0) 2) 0 (expand 5 (branch (branch (branch state 0) 2) 0) (by decide +kernel) checkTree51)))
        (join (m := 4)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 6)
        (single _ 5 (further 6 (branch (branch state 0) 2) 5 (expand 5 (branch (branch (branch state 0) 2) 5) (by decide +kernel) checkTree54)))
        (join (m := 39)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 82)
      (join (m := 46)
        (single _ 45 (further 6 (branch (branch state 0) 2) 45 (expand 5 (branch (branch (branch state 0) 2) 45) (by decide +kernel) checkTree55)))
        (join (m := 76)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 111)
        (join (m := 108)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 115)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree57 : All (children 4 (branch (branch (branch (branch state 0) 3) 0) 0)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree58 : All (children 4 (branch (branch (branch (branch state 0) 3) 0) 6)) 0 144 :=
  (join (m := 113)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree59 : All (children 4 (branch (branch (branch (branch state 0) 3) 0) 7)) 0 144 :=
  (join (m := 114)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree60 : All (children 5 (branch (branch (branch state 0) 3) 0)) 0 144 :=
  (join (m := 41)
    (join (m := 6)
      (join (m := 1)
        (single _ 0 (further 5 (branch (branch (branch state 0) 3) 0) 0 (expand 4 (branch (branch (branch (branch state 0) 3) 0) 0) (by decide +kernel) checkTree57)))
        (from_batch (by decide +kernel)))
      (join (m := 7)
        (single _ 6 (further 5 (branch (branch (branch state 0) 3) 0) 6 (expand 4 (branch (branch (branch (branch state 0) 3) 0) 6) (by decide +kernel) checkTree58)))
        (join (m := 8)
          (single _ 7 (further 5 (branch (branch (branch state 0) 3) 0) 7 (expand 4 (branch (branch (branch (branch state 0) 3) 0) 7) (by decide +kernel) checkTree59)))
          (from_batch (by decide +kernel)))))
    (join (m := 75)
      (join (m := 45)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 107)
        (from_batch (by decide +kernel))
        (join (m := 113)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree61 : All (children 4 (branch (branch (branch (branch state 0) 3) 3) 7)) 0 144 :=
  (join (m := 30)
    (join (m := 11)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 45)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree62 : All (children 4 (branch (branch (branch (branch state 0) 3) 3) 44)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (join (m := 84)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree63 : All (children 5 (branch (branch (branch state 0) 3) 3)) 0 144 :=
  (join (m := 8)
    (join (m := 6)
      (from_batch (by decide +kernel))
      (join (m := 7)
        (from_batch (by decide +kernel))
        (single _ 7 (further 5 (branch (branch (branch state 0) 3) 3) 7 (expand 4 (branch (branch (branch (branch state 0) 3) 3) 7) (by decide +kernel) checkTree61)))))
    (join (m := 45)
      (join (m := 44)
        (from_batch (by decide +kernel))
        (single _ 44 (further 5 (branch (branch (branch state 0) 3) 3) 44 (expand 4 (branch (branch (branch (branch state 0) 3) 3) 44) (by decide +kernel) checkTree62))))
      (join (m := 117)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree64 : All (children 4 (branch (branch (branch (branch state 0) 3) 5) 8)) 0 144 :=
  (join (m := 45)
    (join (m := 11)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 121)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree65 : All (children 4 (branch (branch (branch (branch state 0) 3) 5) 45)) 0 144 :=
  (join (m := 80)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree66 : All (children 5 (branch (branch (branch state 0) 3) 5)) 0 144 :=
  (join (m := 46)
    (join (m := 9)
      (join (m := 8)
        (from_batch (by decide +kernel))
        (single _ 8 (further 5 (branch (branch (branch state 0) 3) 5) 8 (expand 4 (branch (branch (branch (branch state 0) 3) 5) 8) (by decide +kernel) checkTree64))))
      (join (m := 37)
        (from_batch (by decide +kernel))
        (join (m := 45)
          (from_batch (by decide +kernel))
          (single _ 45 (further 5 (branch (branch (branch state 0) 3) 5) 45 (expand 4 (branch (branch (branch (branch state 0) 3) 5) 45) (by decide +kernel) checkTree65))))))
    (join (m := 110)
      (join (m := 80)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 115)
        (from_batch (by decide +kernel))
        (join (m := 120)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree67 : All (children 4 (branch (branch (branch (branch state 0) 3) 6) 0)) 0 144 :=
  (join (m := 10)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 110)
      (from_batch (by decide +kernel))
      (join (m := 113)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree68 : All (children 4 (branch (branch (branch (branch state 0) 3) 6) 3)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree69 : All (children 4 (branch (branch (branch (branch state 0) 3) 6) 8)) 0 144 :=
  (join (m := 45)
    (join (m := 11)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 116)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree70 : All (children 3 (branch (branch (branch (branch (branch state 0) 3) 6) 9) 0)) 0 144 :=
  (join (m := 119)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree71 : All (children 3 (branch (branch (branch (branch (branch state 0) 3) 6) 9) 12)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree72 : All (children 3 (branch (branch (branch (branch (branch state 0) 3) 6) 9) 45)) 0 144 :=
  (join (m := 47)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree73 : All (children 4 (branch (branch (branch (branch state 0) 3) 6) 9)) 0 144 :=
  (join (m := 45)
    (join (m := 11)
      (join (m := 1)
        (single _ 0 (further 4 (branch (branch (branch (branch state 0) 3) 6) 9) 0 (expand 3 (branch (branch (branch (branch (branch state 0) 3) 6) 9) 0) (by decide +kernel) checkTree70)))
        (from_batch (by decide +kernel)))
      (join (m := 12)
        (from_batch (by decide +kernel))
        (join (m := 13)
          (single _ 12 (further 4 (branch (branch (branch (branch state 0) 3) 6) 9) 12 (expand 3 (branch (branch (branch (branch (branch state 0) 3) 6) 9) 12) (by decide +kernel) checkTree71)))
          (from_batch (by decide +kernel)))))
    (join (m := 118)
      (join (m := 46)
        (single _ 45 (further 4 (branch (branch (branch (branch state 0) 3) 6) 9) 45 (expand 3 (branch (branch (branch (branch (branch state 0) 3) 6) 9) 45) (by decide +kernel) checkTree72)))
        (join (m := 115)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 122)
        (from_batch (by decide +kernel))
        (join (m := 129)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree74 : All (children 3 (branch (branch (branch (branch (branch state 0) 3) 6) 45) 12)) 0 144 :=
  (join (m := 118)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree75 : All (children 3 (branch (branch (branch (branch (branch state 0) 3) 6) 45) 45)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree76 : All (children 4 (branch (branch (branch (branch state 0) 3) 6) 45)) 0 144 :=
  (join (m := 45)
    (join (m := 12)
      (join (m := 11)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 13)
        (single _ 12 (further 4 (branch (branch (branch (branch state 0) 3) 6) 45) 12 (expand 3 (branch (branch (branch (branch (branch state 0) 3) 6) 45) 12) (by decide +kernel) checkTree74)))
        (from_batch (by decide +kernel))))
    (join (m := 83)
      (join (m := 46)
        (single _ 45 (further 4 (branch (branch (branch (branch state 0) 3) 6) 45) 45 (expand 3 (branch (branch (branch (branch (branch state 0) 3) 6) 45) 45) (by decide +kernel) checkTree75)))
        (from_batch (by decide +kernel)))
      (join (m := 112)
        (from_batch (by decide +kernel))
        (join (m := 123)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree77 : All (children 4 (branch (branch (branch (branch state 0) 3) 6) 46)) 0 144 :=
  (join (m := 80)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree78 : All (children 4 (branch (branch (branch (branch state 0) 3) 6) 112)) 0 144 :=
  (join (m := 46)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 110)
      (from_batch (by decide +kernel))
      (join (m := 113)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree79 : All (children 5 (branch (branch (branch state 0) 3) 6)) 0 79 :=
  (join (m := 10)
    (join (m := 4)
      (join (m := 1)
        (single _ 0 (further 5 (branch (branch (branch state 0) 3) 6) 0 (expand 4 (branch (branch (branch (branch state 0) 3) 6) 0) (by decide +kernel) checkTree67)))
        (join (m := 3)
          (from_batch (by decide +kernel))
          (single _ 3 (further 5 (branch (branch (branch state 0) 3) 6) 3 (expand 4 (branch (branch (branch (branch state 0) 3) 6) 3) (by decide +kernel) checkTree68)))))
      (join (m := 8)
        (join (m := 7)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 9)
          (single _ 8 (further 5 (branch (branch (branch state 0) 3) 6) 8 (expand 4 (branch (branch (branch (branch state 0) 3) 6) 8) (by decide +kernel) checkTree69)))
          (single _ 9 (further 5 (branch (branch (branch state 0) 3) 6) 9 (expand 4 (branch (branch (branch (branch state 0) 3) 6) 9) (by decide +kernel) checkTree73))))))
    (join (m := 40)
      (join (m := 29)
        (from_batch (by decide +kernel))
        (join (m := 34)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 46)
        (join (m := 45)
          (from_batch (by decide +kernel))
          (single _ 45 (further 5 (branch (branch (branch state 0) 3) 6) 45 (expand 4 (branch (branch (branch (branch state 0) 3) 6) 45) (by decide +kernel) checkTree76))))
        (join (m := 47)
          (single _ 46 (further 5 (branch (branch (branch state 0) 3) 6) 46 (expand 4 (branch (branch (branch (branch state 0) 3) 6) 46) (by decide +kernel) checkTree77)))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree80 : All (children 5 (branch (branch (branch state 0) 3) 6)) 79 144 :=
  (join (m := 116)
    (join (m := 109)
      (join (m := 82)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 112)
        (from_batch (by decide +kernel))
        (join (m := 113)
          (single _ 112 (further 5 (branch (branch (branch state 0) 3) 6) 112 (expand 4 (branch (branch (branch (branch state 0) 3) 6) 112) (by decide +kernel) checkTree78)))
          (from_batch (by decide +kernel)))))
    (join (m := 119)
      (join (m := 117)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 122)
        (from_batch (by decide +kernel))
        (join (m := 129)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree81 : All (children 5 (branch (branch (branch state 0) 3) 6)) 0 144 :=
  (join (m := 79)
    checkTree79
    checkTree80)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree82 : All (children 5 (branch (branch (branch state 0) 3) 40)) 0 144 :=
  (join (m := 81)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree83 : All (children 4 (branch (branch (branch (branch state 0) 3) 45) 8)) 0 144 :=
  (join (m := 86)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree84 : All (children 3 (branch (branch (branch (branch (branch state 0) 3) 45) 9) 12)) 0 144 :=
  (join (m := 124)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree85 : All (children 4 (branch (branch (branch (branch state 0) 3) 45) 9)) 0 144 :=
  (join (m := 45)
    (join (m := 12)
      (join (m := 11)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 13)
        (single _ 12 (further 4 (branch (branch (branch (branch state 0) 3) 45) 9) 12 (expand 3 (branch (branch (branch (branch (branch state 0) 3) 45) 9) 12) (by decide +kernel) checkTree84)))
        (from_batch (by decide +kernel))))
    (join (m := 86)
      (join (m := 46)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 118)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree86 : All (children 4 (branch (branch (branch (branch state 0) 3) 45) 45)) 0 144 :=
  (join (m := 46)
    (join (m := 12)
      (from_batch (by decide +kernel))
      (join (m := 20)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 83)
      (from_batch (by decide +kernel))
      (join (m := 112)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree87 : All (children 4 (branch (branch (branch (branch state 0) 3) 45) 46)) 0 144 :=
  (join (m := 111)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree88 : All (children 4 (branch (branch (branch (branch state 0) 3) 45) 86)) 0 144 :=
  (join (m := 86)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree89 : All (children 4 (branch (branch (branch (branch state 0) 3) 45) 109)) 0 144 :=
  (join (m := 110)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree90 : All (children 5 (branch (branch (branch state 0) 3) 45)) 0 144 :=
  (join (m := 73)
    (join (m := 30)
      (join (m := 9)
        (join (m := 8)
          (from_batch (by decide +kernel))
          (single _ 8 (further 5 (branch (branch (branch state 0) 3) 45) 8 (expand 4 (branch (branch (branch (branch state 0) 3) 45) 8) (by decide +kernel) checkTree83))))
        (join (m := 10)
          (single _ 9 (further 5 (branch (branch (branch state 0) 3) 45) 9 (expand 4 (branch (branch (branch (branch state 0) 3) 45) 9) (by decide +kernel) checkTree85)))
          (from_batch (by decide +kernel))))
      (join (m := 46)
        (join (m := 45)
          (from_batch (by decide +kernel))
          (single _ 45 (further 5 (branch (branch (branch state 0) 3) 45) 45 (expand 4 (branch (branch (branch (branch state 0) 3) 45) 45) (by decide +kernel) checkTree86))))
        (join (m := 47)
          (single _ 46 (further 5 (branch (branch (branch state 0) 3) 45) 46 (expand 4 (branch (branch (branch (branch state 0) 3) 45) 46) (by decide +kernel) checkTree87)))
          (from_batch (by decide +kernel)))))
    (join (m := 87)
      (join (m := 82)
        (join (m := 79)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 86)
          (from_batch (by decide +kernel))
          (single _ 86 (further 5 (branch (branch (branch state 0) 3) 45) 86 (expand 4 (branch (branch (branch (branch state 0) 3) 45) 86) (by decide +kernel) checkTree88)))))
      (join (m := 110)
        (join (m := 109)
          (from_batch (by decide +kernel))
          (single _ 109 (further 5 (branch (branch (branch state 0) 3) 45) 109 (expand 4 (branch (branch (branch (branch state 0) 3) 45) 109) (by decide +kernel) checkTree89))))
        (join (m := 120)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree91 : All (children 5 (branch (branch (branch state 0) 3) 46)) 0 144 :=
  (join (m := 87)
    (join (m := 45)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 121)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree92 : All (children 5 (branch (branch (branch state 0) 3) 106)) 0 144 :=
  (join (m := 6)
    (from_batch (by decide +kernel))
    (join (m := 74)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree93 : All (children 5 (branch (branch (branch state 0) 3) 110)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (join (m := 111)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree94 : All (children 5 (branch (branch (branch state 0) 3) 111)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree95 : All (children 5 (branch (branch (branch state 0) 3) 114)) 0 144 :=
  (join (m := 115)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree96 : All (children 5 (branch (branch (branch state 0) 3) 118)) 0 144 :=
  (join (m := 119)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree97 : All (children 6 (branch (branch state 0) 3)) 0 38 :=
  (join (m := 9)
    (join (m := 4)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 0) 3) 0 (expand 5 (branch (branch (branch state 0) 3) 0) (by decide +kernel) checkTree60)))
        (join (m := 3)
          (from_batch (by decide +kernel))
          (single _ 3 (further 6 (branch (branch state 0) 3) 3 (expand 5 (branch (branch (branch state 0) 3) 3) (by decide +kernel) checkTree63)))))
      (join (m := 6)
        (join (m := 5)
          (from_batch (by decide +kernel))
          (single _ 5 (further 6 (branch (branch state 0) 3) 5 (expand 5 (branch (branch (branch state 0) 3) 5) (by decide +kernel) checkTree66))))
        (join (m := 7)
          (single _ 6 (further 6 (branch (branch state 0) 3) 6 (expand 5 (branch (branch (branch state 0) 3) 6) (by decide +kernel) checkTree81)))
          (from_batch (by decide +kernel)))))
    (join (m := 32)
      (join (m := 16)
        (from_batch (by decide +kernel))
        (join (m := 28)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 36)
        (join (m := 34)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 37)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree98 : All (children 6 (branch (branch state 0) 3)) 38 77 :=
  (join (m := 46)
    (join (m := 41)
      (join (m := 39)
        (from_batch (by decide +kernel))
        (join (m := 40)
          (from_batch (by decide +kernel))
          (single _ 40 (further 6 (branch (branch state 0) 3) 40 (expand 5 (branch (branch (branch state 0) 3) 40) (by decide +kernel) checkTree82)))))
      (join (m := 44)
        (join (m := 43)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 45)
          (from_batch (by decide +kernel))
          (single _ 45 (further 6 (branch (branch state 0) 3) 45 (expand 5 (branch (branch (branch state 0) 3) 45) (by decide +kernel) checkTree90))))))
    (join (m := 71)
      (join (m := 47)
        (single _ 46 (further 6 (branch (branch state 0) 3) 46 (expand 5 (branch (branch (branch state 0) 3) 46) (by decide +kernel) checkTree91)))
        (join (m := 69)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 73)
        (join (m := 72)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 75)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree99 : All (children 6 (branch (branch state 0) 3)) 77 113 :=
  (join (m := 85)
    (join (m := 80)
      (join (m := 78)
        (from_batch (by decide +kernel))
        (join (m := 79)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 82)
        (join (m := 81)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 83)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 107)
      (join (m := 103)
        (from_batch (by decide +kernel))
        (join (m := 106)
          (from_batch (by decide +kernel))
          (single _ 106 (further 6 (branch (branch state 0) 3) 106 (expand 5 (branch (branch (branch state 0) 3) 106) (by decide +kernel) checkTree92)))))
      (join (m := 111)
        (join (m := 110)
          (from_batch (by decide +kernel))
          (single _ 110 (further 6 (branch (branch state 0) 3) 110 (expand 5 (branch (branch (branch state 0) 3) 110) (by decide +kernel) checkTree93))))
        (join (m := 112)
          (single _ 111 (further 6 (branch (branch state 0) 3) 111 (expand 5 (branch (branch (branch state 0) 3) 111) (by decide +kernel) checkTree94)))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree100 : All (children 6 (branch (branch state 0) 3)) 113 144 :=
  (join (m := 119)
    (join (m := 116)
      (join (m := 114)
        (from_batch (by decide +kernel))
        (join (m := 115)
          (single _ 114 (further 6 (branch (branch state 0) 3) 114 (expand 5 (branch (branch (branch state 0) 3) 114) (by decide +kernel) checkTree95)))
          (from_batch (by decide +kernel))))
      (join (m := 117)
        (from_batch (by decide +kernel))
        (join (m := 118)
          (from_batch (by decide +kernel))
          (single _ 118 (further 6 (branch (branch state 0) 3) 118 (expand 5 (branch (branch (branch state 0) 3) 118) (by decide +kernel) checkTree96))))))
    (join (m := 122)
      (join (m := 120)
        (from_batch (by decide +kernel))
        (join (m := 121)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 129)
        (from_batch (by decide +kernel))
        (join (m := 136)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree101 : All (children 6 (branch (branch state 0) 3)) 0 144 :=
  (join (m := 77)
    (join (m := 38)
      checkTree97
      checkTree98)
    (join (m := 113)
      checkTree99
      checkTree100))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree102 : All (children 5 (branch (branch (branch state 0) 4) 8)) 0 144 :=
  (join (m := 45)
    (join (m := 12)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 123)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree103 : All (children 5 (branch (branch (branch state 0) 4) 45)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree104 : All (children 6 (branch (branch state 0) 4)) 0 144 :=
  (join (m := 9)
    (join (m := 8)
      (from_batch (by decide +kernel))
      (single _ 8 (further 6 (branch (branch state 0) 4) 8 (expand 5 (branch (branch (branch state 0) 4) 8) (by decide +kernel) checkTree102))))
    (join (m := 45)
      (from_batch (by decide +kernel))
      (join (m := 46)
        (single _ 45 (further 6 (branch (branch state 0) 4) 45 (expand 5 (branch (branch (branch state 0) 4) 45) (by decide +kernel) checkTree103)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree105 : All (children 6 (branch (branch state 0) 5)) 0 144 :=
  (join (m := 5)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree106 : All (children 6 (branch (branch state 0) 7)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree107 : All (children 6 (branch (branch state 0) 37)) 0 144 :=
  (join (m := 38)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree108 : All (children 6 (branch (branch state 0) 38)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree109 : All (children 6 (branch (branch state 0) 39)) 0 144 :=
  (join (m := 4)
    (from_batch (by decide +kernel))
    (join (m := 32)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree110 : All (children 5 (branch (branch (branch state 0) 40) 4)) 0 144 :=
  (join (m := 12)
    (from_batch (by decide +kernel))
    (join (m := 45)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree111 : All (children 6 (branch (branch state 0) 40)) 0 144 :=
  (join (m := 4)
    (from_batch (by decide +kernel))
    (join (m := 5)
      (single _ 4 (further 6 (branch (branch state 0) 40) 4 (expand 5 (branch (branch (branch state 0) 40) 4) (by decide +kernel) checkTree110)))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree112 : All (children 5 (branch (branch (branch state 0) 41) 0)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree113 : All (children 5 (branch (branch (branch state 0) 41) 42)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (join (m := 107)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree114 : All (children 6 (branch (branch state 0) 41)) 0 144 :=
  (join (m := 42)
    (join (m := 1)
      (single _ 0 (further 6 (branch (branch state 0) 41) 0 (expand 5 (branch (branch (branch state 0) 41) 0) (by decide +kernel) checkTree112)))
      (from_batch (by decide +kernel)))
    (join (m := 43)
      (single _ 42 (further 6 (branch (branch state 0) 41) 42 (expand 5 (branch (branch (branch state 0) 41) 42) (by decide +kernel) checkTree113)))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree115 : All (children 6 (branch (branch state 0) 42)) 0 144 :=
  (join (m := 78)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree116 : All (children 5 (branch (branch (branch state 0) 43) 8)) 0 144 :=
  (join (m := 43)
    (from_batch (by decide +kernel))
    (join (m := 51)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree117 : All (children 5 (branch (branch (branch state 0) 43) 43)) 0 144 :=
  (join (m := 82)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree118 : All (children 6 (branch (branch state 0) 43)) 0 144 :=
  (join (m := 44)
    (join (m := 8)
      (join (m := 7)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 9)
        (single _ 8 (further 6 (branch (branch state 0) 43) 8 (expand 5 (branch (branch (branch state 0) 43) 8) (by decide +kernel) checkTree116)))
        (join (m := 43)
          (from_batch (by decide +kernel))
          (single _ 43 (further 6 (branch (branch state 0) 43) 43 (expand 5 (branch (branch (branch state 0) 43) 43) (by decide +kernel) checkTree117))))))
    (join (m := 87)
      (join (m := 48)
        (from_batch (by decide +kernel))
        (join (m := 77)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 114)
        (from_batch (by decide +kernel))
        (join (m := 118)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree119 : All (children 5 (branch (branch (branch state 0) 44) 7)) 0 144 :=
  (join (m := 115)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree120 : All (children 5 (branch (branch (branch state 0) 44) 44)) 0 144 :=
  (join (m := 84)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree121 : All (children 6 (branch (branch state 0) 44)) 0 144 :=
  (join (m := 8)
    (join (m := 7)
      (from_batch (by decide +kernel))
      (single _ 7 (further 6 (branch (branch state 0) 44) 7 (expand 5 (branch (branch (branch state 0) 44) 7) (by decide +kernel) checkTree119))))
    (join (m := 44)
      (from_batch (by decide +kernel))
      (join (m := 45)
        (single _ 44 (further 6 (branch (branch state 0) 44) 44 (expand 5 (branch (branch (branch state 0) 44) 44) (by decide +kernel) checkTree120)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree122 : All (children 5 (branch (branch (branch state 0) 45) 0)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (join (m := 116)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree123 : All (children 5 (branch (branch (branch state 0) 45) 5)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (join (m := 114)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree124 : All (children 3 (branch (branch (branch (branch (branch state 0) 45) 6) 9) 12)) 0 144 :=
  (join (m := 124)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree125 : All (children 4 (branch (branch (branch (branch state 0) 45) 6) 9)) 0 144 :=
  (join (m := 46)
    (join (m := 12)
      (from_batch (by decide +kernel))
      (join (m := 13)
        (single _ 12 (further 4 (branch (branch (branch (branch state 0) 45) 6) 9) 12 (expand 3 (branch (branch (branch (branch (branch state 0) 45) 6) 9) 12) (by decide +kernel) checkTree124)))
        (from_batch (by decide +kernel))))
    (join (m := 89)
      (from_batch (by decide +kernel))
      (join (m := 118)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree126 : All (children 4 (branch (branch (branch (branch state 0) 45) 6) 45)) 0 144 :=
  (join (m := 46)
    (join (m := 12)
      (from_batch (by decide +kernel))
      (join (m := 45)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 83)
      (from_batch (by decide +kernel))
      (join (m := 115)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree127 : All (children 4 (branch (branch (branch (branch state 0) 45) 6) 89)) 0 144 :=
  (join (m := 113)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree128 : All (children 4 (branch (branch (branch (branch state 0) 45) 6) 112)) 0 144 :=
  (join (m := 89)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree129 : All (children 5 (branch (branch (branch state 0) 45) 6)) 0 144 :=
  (join (m := 75)
    (join (m := 10)
      (join (m := 8)
        (join (m := 6)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 9)
          (from_batch (by decide +kernel))
          (single _ 9 (further 5 (branch (branch (branch state 0) 45) 6) 9 (expand 4 (branch (branch (branch (branch state 0) 45) 6) 9) (by decide +kernel) checkTree125)))))
      (join (m := 45)
        (join (m := 35)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 46)
          (single _ 45 (further 5 (branch (branch (branch state 0) 45) 6) 45 (expand 4 (branch (branch (branch (branch state 0) 45) 6) 45) (by decide +kernel) checkTree126)))
          (from_batch (by decide +kernel)))))
    (join (m := 112)
      (join (m := 89)
        (join (m := 82)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 90)
          (single _ 89 (further 5 (branch (branch (branch state 0) 45) 6) 89 (expand 4 (branch (branch (branch (branch state 0) 45) 6) 89) (by decide +kernel) checkTree127)))
          (from_batch (by decide +kernel))))
      (join (m := 117)
        (join (m := 113)
          (single _ 112 (further 5 (branch (branch (branch state 0) 45) 6) 112 (expand 4 (branch (branch (branch (branch state 0) 45) 6) 112) (by decide +kernel) checkTree128)))
          (from_batch (by decide +kernel)))
        (join (m := 121)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree130 : All (children 4 (branch (branch (branch (branch state 0) 45) 45) 9)) 0 144 :=
  (join (m := 45)
    (join (m := 12)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 46)
      (from_batch (by decide +kernel))
      (join (m := 100)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree131 : All (children 4 (branch (branch (branch (branch state 0) 45) 45) 45)) 0 144 :=
  (join (m := 46)
    (join (m := 12)
      (from_batch (by decide +kernel))
      (join (m := 45)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 76)
      (from_batch (by decide +kernel))
      (join (m := 109)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree132 : All (children 4 (branch (branch (branch (branch state 0) 45) 45) 86)) 0 144 :=
  (join (m := 108)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree133 : All (children 5 (branch (branch (branch state 0) 45) 45)) 0 144 :=
  (join (m := 48)
    (join (m := 22)
      (join (m := 9)
        (from_batch (by decide +kernel))
        (join (m := 10)
          (single _ 9 (further 5 (branch (branch (branch state 0) 45) 45) 9 (expand 4 (branch (branch (branch (branch state 0) 45) 45) 9) (by decide +kernel) checkTree130)))
          (from_batch (by decide +kernel))))
      (join (m := 45)
        (from_batch (by decide +kernel))
        (join (m := 46)
          (single _ 45 (further 5 (branch (branch (branch state 0) 45) 45) 45 (expand 4 (branch (branch (branch (branch state 0) 45) 45) 45) (by decide +kernel) checkTree131)))
          (from_batch (by decide +kernel)))))
    (join (m := 82)
      (join (m := 69)
        (from_batch (by decide +kernel))
        (join (m := 78)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 87)
        (join (m := 86)
          (from_batch (by decide +kernel))
          (single _ 86 (further 5 (branch (branch (branch state 0) 45) 45) 86 (expand 4 (branch (branch (branch (branch state 0) 45) 45) 86) (by decide +kernel) checkTree132))))
        (join (m := 118)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree134 : All (children 5 (branch (branch (branch state 0) 45) 46)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree135 : All (children 4 (branch (branch (branch (branch state 0) 45) 48) 8)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (join (m := 116)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree136 : All (children 4 (branch (branch (branch (branch state 0) 45) 48) 45)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (join (m := 85)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree137 : All (children 5 (branch (branch (branch state 0) 45) 48)) 0 144 :=
  (join (m := 45)
    (join (m := 8)
      (from_batch (by decide +kernel))
      (join (m := 9)
        (single _ 8 (further 5 (branch (branch (branch state 0) 45) 48) 8 (expand 4 (branch (branch (branch (branch state 0) 45) 48) 8) (by decide +kernel) checkTree135)))
        (from_batch (by decide +kernel))))
    (join (m := 46)
      (single _ 45 (further 5 (branch (branch (branch state 0) 45) 48) 45 (expand 4 (branch (branch (branch (branch state 0) 45) 48) 45) (by decide +kernel) checkTree136)))
      (join (m := 113)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree138 : All (children 5 (branch (branch (branch state 0) 45) 89)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree139 : All (children 5 (branch (branch (branch state 0) 45) 110)) 0 144 :=
  (join (m := 114)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree140 : All (children 6 (branch (branch state 0) 45)) 0 46 :=
  (join (m := 12)
    (join (m := 6)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 0) 45) 0 (expand 5 (branch (branch (branch state 0) 45) 0) (by decide +kernel) checkTree122)))
        (join (m := 5)
          (from_batch (by decide +kernel))
          (single _ 5 (further 6 (branch (branch state 0) 45) 5 (expand 5 (branch (branch (branch state 0) 45) 5) (by decide +kernel) checkTree123)))))
      (join (m := 8)
        (join (m := 7)
          (single _ 6 (further 6 (branch (branch state 0) 45) 6 (expand 5 (branch (branch (branch state 0) 45) 6) (by decide +kernel) checkTree129)))
          (from_batch (by decide +kernel)))
        (join (m := 9)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 30)
      (join (m := 14)
        (from_batch (by decide +kernel))
        (join (m := 17)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 39)
        (join (m := 35)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 45)
          (from_batch (by decide +kernel))
          (single _ 45 (further 6 (branch (branch state 0) 45) 45 (expand 5 (branch (branch (branch state 0) 45) 45) (by decide +kernel) checkTree133)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree141 : All (children 6 (branch (branch state 0) 45)) 46 90 :=
  (join (m := 77)
    (join (m := 49)
      (join (m := 47)
        (single _ 46 (further 6 (branch (branch state 0) 45) 46 (expand 5 (branch (branch (branch state 0) 45) 46) (by decide +kernel) checkTree134)))
        (join (m := 48)
          (from_batch (by decide +kernel))
          (single _ 48 (further 6 (branch (branch state 0) 45) 48 (expand 5 (branch (branch (branch state 0) 45) 48) (by decide +kernel) checkTree137)))))
      (join (m := 73)
        (join (m := 71)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 76)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 82)
      (join (m := 78)
        (from_batch (by decide +kernel))
        (join (m := 81)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 86)
        (join (m := 85)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 89)
          (from_batch (by decide +kernel))
          (single _ 89 (further 6 (branch (branch state 0) 45) 89 (expand 5 (branch (branch (branch state 0) 45) 89) (by decide +kernel) checkTree138)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree142 : All (children 6 (branch (branch state 0) 45)) 90 144 :=
  (join (m := 117)
    (join (m := 111)
      (join (m := 110)
        (from_batch (by decide +kernel))
        (single _ 110 (further 6 (branch (branch state 0) 45) 110 (expand 5 (branch (branch (branch state 0) 45) 110) (by decide +kernel) checkTree139))))
      (join (m := 113)
        (from_batch (by decide +kernel))
        (join (m := 115)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 121)
      (join (m := 118)
        (from_batch (by decide +kernel))
        (join (m := 119)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 123)
        (from_batch (by decide +kernel))
        (join (m := 129)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree143 : All (children 6 (branch (branch state 0) 45)) 0 144 :=
  (join (m := 46)
    checkTree140
    (join (m := 90)
      checkTree141
      checkTree142))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree144 : All (children 5 (branch (branch (branch state 0) 46) 5)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree145 : All (children 5 (branch (branch (branch state 0) 46) 45)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree146 : All (children 6 (branch (branch state 0) 46)) 0 144 :=
  (join (m := 45)
    (join (m := 5)
      (from_batch (by decide +kernel))
      (join (m := 6)
        (single _ 5 (further 6 (branch (branch state 0) 46) 5 (expand 5 (branch (branch (branch state 0) 46) 5) (by decide +kernel) checkTree144)))
        (from_batch (by decide +kernel))))
    (join (m := 46)
      (single _ 45 (further 6 (branch (branch state 0) 46) 45 (expand 5 (branch (branch (branch state 0) 46) 45) (by decide +kernel) checkTree145)))
      (join (m := 114)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree147 : All (children 6 (branch (branch state 0) 104)) 0 144 :=
  (join (m := 45)
    (join (m := 33)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 63)
      (from_batch (by decide +kernel))
      (join (m := 109)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree148 : All (children 6 (branch (branch state 0) 105)) 0 144 :=
  (join (m := 120)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree149 : All (children 6 (branch (branch state 0) 107)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree150 : All (children 5 (branch (branch (branch state 0) 108) 4)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (join (m := 73)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree151 : All (children 6 (branch (branch state 0) 108)) 0 144 :=
  (join (m := 4)
    (from_batch (by decide +kernel))
    (join (m := 5)
      (single _ 4 (further 6 (branch (branch state 0) 108) 4 (expand 5 (branch (branch (branch state 0) 108) 4) (by decide +kernel) checkTree150)))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree152 : All (children 6 (branch (branch state 0) 109)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree153 : All (children 6 (branch (branch state 0) 110)) 0 144 :=
  (join (m := 45)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree154 : All (children 6 (branch (branch state 0) 111)) 0 144 :=
  (join (m := 54)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree155 : All (children 6 (branch (branch state 0) 112)) 0 144 :=
  (join (m := 4)
    (from_batch (by decide +kernel))
    (join (m := 14)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree156 : All (children 6 (branch (branch state 0) 113)) 0 144 :=
  (from_batch (by decide +kernel))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree157 : All (children 7 (branch state 0)) 0 20 :=
  (join (m := 7)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 7 (branch state 0) 0 (expand 6 (branch (branch state 0) 0) (by decide +kernel) checkTree48)))
        (join (m := 2)
          (single _ 1 (further 7 (branch state 0) 1 (expand 6 (branch (branch state 0) 1) (by decide +kernel) checkTree49)))
          (single _ 2 (further 7 (branch state 0) 2 (expand 6 (branch (branch state 0) 2) (by decide +kernel) checkTree56)))))
      (join (m := 5)
        (join (m := 4)
          (single _ 3 (further 7 (branch state 0) 3 (expand 6 (branch (branch state 0) 3) (by decide +kernel) checkTree101)))
          (single _ 4 (further 7 (branch state 0) 4 (expand 6 (branch (branch state 0) 4) (by decide +kernel) checkTree104))))
        (join (m := 6)
          (single _ 5 (further 7 (branch state 0) 5 (expand 6 (branch (branch state 0) 5) (by decide +kernel) checkTree105)))
          (from_batch (by decide +kernel)))))
    (join (m := 10)
      (join (m := 8)
        (single _ 7 (further 7 (branch state 0) 7 (expand 6 (branch (branch state 0) 7) (by decide +kernel) checkTree106)))
        (join (m := 9)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 13)
        (join (m := 11)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 15)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree158 : All (children 7 (branch state 0)) 20 46 :=
  (join (m := 39)
    (join (m := 35)
      (join (m := 31)
        (from_batch (by decide +kernel))
        (join (m := 34)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 37)
        (join (m := 36)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 38)
          (single _ 37 (further 7 (branch state 0) 37 (expand 6 (branch (branch state 0) 37) (by decide +kernel) checkTree107)))
          (single _ 38 (further 7 (branch state 0) 38 (expand 6 (branch (branch state 0) 38) (by decide +kernel) checkTree108))))))
    (join (m := 42)
      (join (m := 40)
        (single _ 39 (further 7 (branch state 0) 39 (expand 6 (branch (branch state 0) 39) (by decide +kernel) checkTree109)))
        (join (m := 41)
          (single _ 40 (further 7 (branch state 0) 40 (expand 6 (branch (branch state 0) 40) (by decide +kernel) checkTree111)))
          (single _ 41 (further 7 (branch state 0) 41 (expand 6 (branch (branch state 0) 41) (by decide +kernel) checkTree114)))))
      (join (m := 44)
        (join (m := 43)
          (single _ 42 (further 7 (branch state 0) 42 (expand 6 (branch (branch state 0) 42) (by decide +kernel) checkTree115)))
          (single _ 43 (further 7 (branch state 0) 43 (expand 6 (branch (branch state 0) 43) (by decide +kernel) checkTree118))))
        (join (m := 45)
          (single _ 44 (further 7 (branch state 0) 44 (expand 6 (branch (branch state 0) 44) (by decide +kernel) checkTree121)))
          (single _ 45 (further 7 (branch state 0) 45 (expand 6 (branch (branch state 0) 45) (by decide +kernel) checkTree143)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree159 : All (children 7 (branch state 0)) 46 81 :=
  (join (m := 73)
    (join (m := 66)
      (join (m := 47)
        (single _ 46 (further 7 (branch state 0) 46 (expand 6 (branch (branch state 0) 46) (by decide +kernel) checkTree146)))
        (join (m := 62)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 70)
        (join (m := 68)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 71)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 77)
      (join (m := 75)
        (from_batch (by decide +kernel))
        (join (m := 76)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 79)
        (join (m := 78)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 80)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree160 : All (children 7 (branch state 0)) 81 111 :=
  (join (m := 104)
    (join (m := 84)
      (join (m := 82)
        (from_batch (by decide +kernel))
        (join (m := 83)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 88)
        (join (m := 85)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 100)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 107)
      (join (m := 105)
        (single _ 104 (further 7 (branch state 0) 104 (expand 6 (branch (branch state 0) 104) (by decide +kernel) checkTree147)))
        (join (m := 106)
          (single _ 105 (further 7 (branch state 0) 105 (expand 6 (branch (branch state 0) 105) (by decide +kernel) checkTree148)))
          (from_batch (by decide +kernel))))
      (join (m := 109)
        (join (m := 108)
          (single _ 107 (further 7 (branch state 0) 107 (expand 6 (branch (branch state 0) 107) (by decide +kernel) checkTree149)))
          (single _ 108 (further 7 (branch state 0) 108 (expand 6 (branch (branch state 0) 108) (by decide +kernel) checkTree151))))
        (join (m := 110)
          (single _ 109 (further 7 (branch state 0) 109 (expand 6 (branch (branch state 0) 109) (by decide +kernel) checkTree152)))
          (single _ 110 (further 7 (branch state 0) 110 (expand 6 (branch (branch state 0) 110) (by decide +kernel) checkTree153)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree161 : All (children 7 (branch state 0)) 111 144 :=
  (join (m := 116)
    (join (m := 113)
      (join (m := 112)
        (single _ 111 (further 7 (branch state 0) 111 (expand 6 (branch (branch state 0) 111) (by decide +kernel) checkTree154)))
        (single _ 112 (further 7 (branch state 0) 112 (expand 6 (branch (branch state 0) 112) (by decide +kernel) checkTree155))))
      (join (m := 114)
        (single _ 113 (further 7 (branch state 0) 113 (expand 6 (branch (branch state 0) 113) (by decide +kernel) checkTree156)))
        (join (m := 115)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 125)
      (join (m := 119)
        (from_batch (by decide +kernel))
        (join (m := 121)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 131)
        (from_batch (by decide +kernel))
        (join (m := 138)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree162 : All (children 7 (branch state 0)) 0 144 :=
  (join (m := 46)
    (join (m := 20)
      checkTree157
      checkTree158)
    (join (m := 81)
      checkTree159
      (join (m := 111)
        checkTree160
        checkTree161)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree163 : All (children 4 (branch (branch (branch (branch state 1) 0) 0) 0)) 0 144 :=
  (join (m := 124)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree164 : All (children 5 (branch (branch (branch state 1) 0) 0)) 0 144 :=
  (join (m := 7)
    (join (m := 1)
      (single _ 0 (further 5 (branch (branch (branch state 1) 0) 0) 0 (expand 4 (branch (branch (branch (branch state 1) 0) 0) 0) (by decide +kernel) checkTree163)))
      (from_batch (by decide +kernel)))
    (join (m := 38)
      (from_batch (by decide +kernel))
      (join (m := 116)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree165 : All (children 5 (branch (branch (branch state 1) 0) 5)) 0 144 :=
  (join (m := 74)
    (join (m := 44)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 113)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree166 : All (children 6 (branch (branch state 1) 0)) 0 144 :=
  (join (m := 44)
    (join (m := 5)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 1) 0) 0 (expand 5 (branch (branch (branch state 1) 0) 0) (by decide +kernel) checkTree164)))
        (from_batch (by decide +kernel)))
      (join (m := 6)
        (single _ 5 (further 6 (branch (branch state 1) 0) 5 (expand 5 (branch (branch (branch state 1) 0) 5) (by decide +kernel) checkTree165)))
        (join (m := 38)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 80)
      (join (m := 71)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 108)
        (from_batch (by decide +kernel))
        (join (m := 113)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree167 : All (children 6 (branch (branch state 1) 1)) 0 144 :=
  (join (m := 4)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree168 : All (children 6 (branch (branch state 1) 2)) 0 144 :=
  (join (m := 4)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree169 : All (children 5 (branch (branch (branch state 1) 3) 0)) 0 144 :=
  (join (m := 70)
    (join (m := 38)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 107)
      (from_batch (by decide +kernel))
      (join (m := 117)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree170 : All (children 4 (branch (branch (branch (branch state 1) 3) 5) 7)) 0 144 :=
  (join (m := 124)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree171 : All (children 5 (branch (branch (branch state 1) 3) 5)) 0 144 :=
  (join (m := 7)
    (join (m := 2)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 8)
      (single _ 7 (further 5 (branch (branch (branch state 1) 3) 5) 7 (expand 4 (branch (branch (branch (branch state 1) 3) 5) 7) (by decide +kernel) checkTree170)))
      (join (m := 112)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree172 : All (children 6 (branch (branch state 1) 3)) 0 144 :=
  (join (m := 46)
    (join (m := 5)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 1) 3) 0 (expand 5 (branch (branch (branch state 1) 3) 0) (by decide +kernel) checkTree169)))
        (from_batch (by decide +kernel)))
      (join (m := 6)
        (single _ 5 (further 6 (branch (branch state 1) 3) 5 (expand 5 (branch (branch (branch state 1) 3) 5) (by decide +kernel) checkTree171)))
        (join (m := 38)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 79)
      (join (m := 70)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 108)
        (from_batch (by decide +kernel))
        (join (m := 112)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree173 : All (children 7 (branch state 1)) 0 70 :=
  (join (m := 37)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 7 (branch state 1) 0 (expand 6 (branch (branch state 1) 0) (by decide +kernel) checkTree166)))
        (join (m := 2)
          (single _ 1 (further 7 (branch state 1) 1 (expand 6 (branch (branch state 1) 1) (by decide +kernel) checkTree167)))
          (single _ 2 (further 7 (branch state 1) 2 (expand 6 (branch (branch state 1) 2) (by decide +kernel) checkTree168)))))
      (join (m := 33)
        (join (m := 4)
          (single _ 3 (further 7 (branch state 1) 3 (expand 6 (branch (branch state 1) 3) (by decide +kernel) checkTree172)))
          (from_batch (by decide +kernel)))
        (join (m := 35)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 41)
      (join (m := 39)
        (from_batch (by decide +kernel))
        (join (m := 40)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 46)
        (join (m := 43)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 66)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree174 : All (children 7 (branch state 1)) 70 144 :=
  (join (m := 107)
    (join (m := 101)
      (join (m := 77)
        (from_batch (by decide +kernel))
        (join (m := 81)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 104)
        (from_batch (by decide +kernel))
        (join (m := 106)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 112)
      (join (m := 108)
        (from_batch (by decide +kernel))
        (join (m := 110)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 114)
        (from_batch (by decide +kernel))
        (join (m := 135)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree175 : All (children 7 (branch state 1)) 0 144 :=
  (join (m := 70)
    checkTree173
    checkTree174)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree176 : All (children 4 (branch (branch (branch (branch state 2) 0) 0) 0)) 0 144 :=
  (join (m := 39)
    (join (m := 9)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 108)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree177 : All (children 4 (branch (branch (branch (branch state 2) 0) 0) 2)) 0 144 :=
  (join (m := 117)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree178 : All (children 4 (branch (branch (branch (branch state 2) 0) 0) 7)) 0 144 :=
  (join (m := 42)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree179 : All (children 3 (branch (branch (branch (branch (branch state 2) 0) 0) 8) 10)) 0 144 :=
  (join (m := 43)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree180 : All (children 3 (branch (branch (branch (branch (branch state 2) 0) 0) 8) 42)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree181 : All (children 4 (branch (branch (branch (branch state 2) 0) 0) 8)) 0 144 :=
  (join (m := 11)
    (join (m := 10)
      (from_batch (by decide +kernel))
      (single _ 10 (further 4 (branch (branch (branch (branch state 2) 0) 0) 8) 10 (expand 3 (branch (branch (branch (branch (branch state 2) 0) 0) 8) 10) (by decide +kernel) checkTree179))))
    (join (m := 42)
      (from_batch (by decide +kernel))
      (join (m := 43)
        (single _ 42 (further 4 (branch (branch (branch (branch state 2) 0) 0) 8) 42 (expand 3 (branch (branch (branch (branch (branch state 2) 0) 0) 8) 42) (by decide +kernel) checkTree180)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree182 : All (children 3 (branch (branch (branch (branch (branch state 2) 0) 0) 42) 10)) 0 144 :=
  (join (m := 50)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree183 : All (children 3 (branch (branch (branch (branch (branch state 2) 0) 0) 42) 42)) 0 144 :=
  (join (m := 50)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree184 : All (children 4 (branch (branch (branch (branch state 2) 0) 0) 42)) 0 144 :=
  (join (m := 11)
    (join (m := 10)
      (from_batch (by decide +kernel))
      (single _ 10 (further 4 (branch (branch (branch (branch state 2) 0) 0) 42) 10 (expand 3 (branch (branch (branch (branch (branch state 2) 0) 0) 42) 10) (by decide +kernel) checkTree182))))
    (join (m := 42)
      (from_batch (by decide +kernel))
      (join (m := 43)
        (single _ 42 (further 4 (branch (branch (branch (branch state 2) 0) 0) 42) 42 (expand 3 (branch (branch (branch (branch (branch state 2) 0) 0) 42) 42) (by decide +kernel) checkTree183)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree185 : All (children 4 (branch (branch (branch (branch state 2) 0) 0) 43)) 0 144 :=
  (join (m := 82)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree186 : All (children 5 (branch (branch (branch state 2) 0) 0)) 0 73 :=
  (join (m := 16)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 5 (branch (branch (branch state 2) 0) 0) 0 (expand 4 (branch (branch (branch (branch state 2) 0) 0) 0) (by decide +kernel) checkTree176)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (single _ 2 (further 5 (branch (branch (branch state 2) 0) 0) 2 (expand 4 (branch (branch (branch (branch state 2) 0) 0) 2) (by decide +kernel) checkTree177)))))
      (join (m := 8)
        (join (m := 7)
          (from_batch (by decide +kernel))
          (single _ 7 (further 5 (branch (branch (branch state 2) 0) 0) 7 (expand 4 (branch (branch (branch (branch state 2) 0) 0) 7) (by decide +kernel) checkTree178))))
        (join (m := 9)
          (single _ 8 (further 5 (branch (branch (branch state 2) 0) 0) 8 (expand 4 (branch (branch (branch (branch state 2) 0) 0) 8) (by decide +kernel) checkTree181)))
          (from_batch (by decide +kernel)))))
    (join (m := 40)
      (join (m := 33)
        (from_batch (by decide +kernel))
        (join (m := 37)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 43)
        (join (m := 42)
          (from_batch (by decide +kernel))
          (single _ 42 (further 5 (branch (branch (branch state 2) 0) 0) 42 (expand 4 (branch (branch (branch (branch state 2) 0) 0) 42) (by decide +kernel) checkTree184))))
        (join (m := 44)
          (single _ 43 (further 5 (branch (branch (branch state 2) 0) 0) 43 (expand 4 (branch (branch (branch (branch state 2) 0) 0) 43) (by decide +kernel) checkTree185)))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree187 : All (children 5 (branch (branch (branch state 2) 0) 0)) 73 144 :=
  (join (m := 107)
    (join (m := 78)
      (from_batch (by decide +kernel))
      (join (m := 80)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 117)
      (join (m := 110)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 121)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree188 : All (children 5 (branch (branch (branch state 2) 0) 0)) 0 144 :=
  (join (m := 73)
    checkTree186
    checkTree187)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree189 : All (children 5 (branch (branch (branch state 2) 0) 1)) 0 144 :=
  (join (m := 106)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree190 : All (children 5 (branch (branch (branch state 2) 0) 2)) 0 144 :=
  (join (m := 39)
    (join (m := 7)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 106)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree191 : All (children 4 (branch (branch (branch (branch state 2) 0) 4) 0)) 0 144 :=
  (join (m := 111)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree192 : All (children 4 (branch (branch (branch (branch state 2) 0) 4) 108)) 0 144 :=
  (join (m := 111)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree193 : All (children 5 (branch (branch (branch state 2) 0) 4)) 0 144 :=
  (join (m := 72)
    (join (m := 1)
      (single _ 0 (further 5 (branch (branch (branch state 2) 0) 4) 0 (expand 4 (branch (branch (branch (branch state 2) 0) 4) 0) (by decide +kernel) checkTree191)))
      (join (m := 37)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 108)
      (from_batch (by decide +kernel))
      (join (m := 109)
        (single _ 108 (further 5 (branch (branch (branch state 2) 0) 4) 108 (expand 4 (branch (branch (branch (branch state 2) 0) 4) 108) (by decide +kernel) checkTree192)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree194 : All (children 5 (branch (branch (branch state 2) 0) 5)) 0 144 :=
  (join (m := 32)
    (join (m := 7)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 73)
      (from_batch (by decide +kernel))
      (join (m := 120)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree195 : All (children 5 (branch (branch (branch state 2) 0) 37)) 0 144 :=
  (join (m := 106)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree196 : All (children 5 (branch (branch (branch state 2) 0) 39)) 0 144 :=
  (join (m := 81)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree197 : All (children 5 (branch (branch (branch state 2) 0) 40)) 0 144 :=
  (join (m := 40)
    (from_batch (by decide +kernel))
    (join (m := 104)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree198 : All (children 4 (branch (branch (branch (branch state 2) 0) 43) 43)) 0 144 :=
  (join (m := 83)
    (join (m := 46)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 111)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree199 : All (children 5 (branch (branch (branch state 2) 0) 43)) 0 144 :=
  (join (m := 44)
    (join (m := 7)
      (join (m := 6)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 17)
        (from_batch (by decide +kernel))
        (join (m := 43)
          (from_batch (by decide +kernel))
          (single _ 43 (further 5 (branch (branch (branch state 2) 0) 43) 43 (expand 4 (branch (branch (branch (branch state 2) 0) 43) 43) (by decide +kernel) checkTree198))))))
    (join (m := 104)
      (join (m := 74)
        (from_batch (by decide +kernel))
        (join (m := 85)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 116)
        (from_batch (by decide +kernel))
        (join (m := 121)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree200 : All (children 5 (branch (branch (branch state 2) 0) 104)) 0 144 :=
  (join (m := 65)
    (join (m := 8)
      (from_batch (by decide +kernel))
      (join (m := 37)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 107)
      (join (m := 73)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 116)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree201 : All (children 5 (branch (branch (branch state 2) 0) 109)) 0 144 :=
  (join (m := 113)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree202 : All (children 5 (branch (branch (branch state 2) 0) 112)) 0 144 :=
  (join (m := 126)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree203 : All (children 6 (branch (branch state 2) 0)) 0 40 :=
  (join (m := 13)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 2) 0) 0 (expand 5 (branch (branch (branch state 2) 0) 0) (by decide +kernel) checkTree188)))
        (join (m := 2)
          (single _ 1 (further 6 (branch (branch state 2) 0) 1 (expand 5 (branch (branch (branch state 2) 0) 1) (by decide +kernel) checkTree189)))
          (single _ 2 (further 6 (branch (branch state 2) 0) 2 (expand 5 (branch (branch (branch state 2) 0) 2) (by decide +kernel) checkTree190)))))
      (join (m := 5)
        (join (m := 4)
          (from_batch (by decide +kernel))
          (single _ 4 (further 6 (branch (branch state 2) 0) 4 (expand 5 (branch (branch (branch state 2) 0) 4) (by decide +kernel) checkTree193))))
        (join (m := 6)
          (single _ 5 (further 6 (branch (branch state 2) 0) 5 (expand 5 (branch (branch (branch state 2) 0) 5) (by decide +kernel) checkTree194)))
          (from_batch (by decide +kernel)))))
    (join (m := 35)
      (join (m := 22)
        (from_batch (by decide +kernel))
        (join (m := 32)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 38)
        (join (m := 37)
          (from_batch (by decide +kernel))
          (single _ 37 (further 6 (branch (branch state 2) 0) 37 (expand 5 (branch (branch (branch state 2) 0) 37) (by decide +kernel) checkTree195))))
        (join (m := 39)
          (from_batch (by decide +kernel))
          (single _ 39 (further 6 (branch (branch state 2) 0) 39 (expand 5 (branch (branch (branch state 2) 0) 39) (by decide +kernel) checkTree196)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree204 : All (children 6 (branch (branch state 2) 0)) 40 110 :=
  (join (m := 75)
    (join (m := 44)
      (join (m := 41)
        (single _ 40 (further 6 (branch (branch state 2) 0) 40 (expand 5 (branch (branch (branch state 2) 0) 40) (by decide +kernel) checkTree197)))
        (join (m := 43)
          (from_batch (by decide +kernel))
          (single _ 43 (further 6 (branch (branch state 2) 0) 43 (expand 5 (branch (branch (branch state 2) 0) 43) (by decide +kernel) checkTree199)))))
      (join (m := 70)
        (join (m := 67)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 72)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 83)
      (join (m := 78)
        (from_batch (by decide +kernel))
        (join (m := 80)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 105)
        (join (m := 104)
          (from_batch (by decide +kernel))
          (single _ 104 (further 6 (branch (branch state 2) 0) 104 (expand 5 (branch (branch (branch state 2) 0) 104) (by decide +kernel) checkTree200))))
        (join (m := 109)
          (from_batch (by decide +kernel))
          (single _ 109 (further 6 (branch (branch state 2) 0) 109 (expand 5 (branch (branch (branch state 2) 0) 109) (by decide +kernel) checkTree201)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree205 : All (children 6 (branch (branch state 2) 0)) 110 144 :=
  (join (m := 115)
    (join (m := 112)
      (join (m := 111)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 113)
        (single _ 112 (further 6 (branch (branch state 2) 0) 112 (expand 5 (branch (branch (branch state 2) 0) 112) (by decide +kernel) checkTree202)))
        (from_batch (by decide +kernel))))
    (join (m := 122)
      (join (m := 118)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 135)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree206 : All (children 6 (branch (branch state 2) 0)) 0 144 :=
  (join (m := 40)
    checkTree203
    (join (m := 110)
      checkTree204
      checkTree205))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree207 : All (children 4 (branch (branch (branch (branch state 2) 2) 0) 0)) 0 144 :=
  (join (m := 122)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree208 : All (children 5 (branch (branch (branch state 2) 2) 0)) 0 144 :=
  (join (m := 1)
    (single _ 0 (further 5 (branch (branch (branch state 2) 2) 0) 0 (expand 4 (branch (branch (branch (branch state 2) 2) 0) 0) (by decide +kernel) checkTree207)))
    (join (m := 68)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree209 : All (children 4 (branch (branch (branch (branch state 2) 2) 5) 8)) 0 144 :=
  (join (m := 45)
    (join (m := 11)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 122)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree210 : All (children 4 (branch (branch (branch (branch state 2) 2) 5) 45)) 0 144 :=
  (join (m := 62)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree211 : All (children 5 (branch (branch (branch state 2) 2) 5)) 0 144 :=
  (join (m := 45)
    (join (m := 8)
      (join (m := 7)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 9)
        (single _ 8 (further 5 (branch (branch (branch state 2) 2) 5) 8 (expand 4 (branch (branch (branch (branch state 2) 2) 5) 8) (by decide +kernel) checkTree209)))
        (join (m := 38)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 80)
      (join (m := 46)
        (single _ 45 (further 5 (branch (branch (branch state 2) 2) 5) 45 (expand 4 (branch (branch (branch (branch state 2) 2) 5) 45) (by decide +kernel) checkTree210)))
        (from_batch (by decide +kernel)))
      (join (m := 110)
        (from_batch (by decide +kernel))
        (join (m := 118)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree212 : All (children 5 (branch (branch (branch state 2) 2) 45)) 0 144 :=
  (join (m := 45)
    (join (m := 8)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 79)
      (from_batch (by decide +kernel))
      (join (m := 118)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree213 : All (children 6 (branch (branch state 2) 2)) 0 144 :=
  (join (m := 45)
    (join (m := 5)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 2) 2) 0 (expand 5 (branch (branch (branch state 2) 2) 0) (by decide +kernel) checkTree208)))
        (join (m := 4)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 38)
        (join (m := 6)
          (single _ 5 (further 6 (branch (branch state 2) 2) 5 (expand 5 (branch (branch (branch state 2) 2) 5) (by decide +kernel) checkTree211)))
          (from_batch (by decide +kernel)))
        (join (m := 41)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 80)
      (join (m := 46)
        (single _ 45 (further 6 (branch (branch state 2) 2) 45 (expand 5 (branch (branch (branch state 2) 2) 45) (by decide +kernel) checkTree212)))
        (join (m := 73)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 110)
        (join (m := 104)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 114)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree214 : All (children 5 (branch (branch (branch state 2) 3) 0)) 0 144 :=
  (join (m := 42)
    (from_batch (by decide +kernel))
    (join (m := 117)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree215 : All (children 5 (branch (branch (branch state 2) 3) 5)) 0 144 :=
  (join (m := 39)
    (join (m := 7)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 112)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree216 : All (children 5 (branch (branch (branch state 2) 3) 105)) 0 144 :=
  (join (m := 65)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree217 : All (children 6 (branch (branch state 2) 3)) 0 144 :=
  (join (m := 71)
    (join (m := 6)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 2) 3) 0 (expand 5 (branch (branch (branch state 2) 3) 0) (by decide +kernel) checkTree214)))
        (join (m := 5)
          (from_batch (by decide +kernel))
          (single _ 5 (further 6 (branch (branch state 2) 3) 5 (expand 5 (branch (branch (branch state 2) 3) 5) (by decide +kernel) checkTree215)))))
      (join (m := 38)
        (from_batch (by decide +kernel))
        (join (m := 46)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 106)
      (join (m := 80)
        (from_batch (by decide +kernel))
        (join (m := 105)
          (from_batch (by decide +kernel))
          (single _ 105 (further 6 (branch (branch state 2) 3) 105 (expand 5 (branch (branch (branch state 2) 3) 105) (by decide +kernel) checkTree216)))))
      (join (m := 111)
        (from_batch (by decide +kernel))
        (join (m := 116)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree218 : All (children 3 (branch (branch (branch (branch (branch state 2) 4) 0) 0) 0)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree219 : All (children 4 (branch (branch (branch (branch state 2) 4) 0) 0)) 0 144 :=
  (join (m := 36)
    (join (m := 11)
      (join (m := 1)
        (single _ 0 (further 4 (branch (branch (branch (branch state 2) 4) 0) 0) 0 (expand 3 (branch (branch (branch (branch (branch state 2) 4) 0) 0) 0) (by decide +kernel) checkTree218)))
        (from_batch (by decide +kernel)))
      (join (m := 12)
        (from_batch (by decide +kernel))
        (join (m := 28)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 111)
      (join (m := 41)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 113)
        (from_batch (by decide +kernel))
        (join (m := 121)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree220 : All (children 4 (branch (branch (branch (branch state 2) 4) 0) 2)) 0 144 :=
  (join (m := 11)
    (from_batch (by decide +kernel))
    (join (m := 42)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree221 : All (children 4 (branch (branch (branch (branch state 2) 4) 0) 6)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree222 : All (children 4 (branch (branch (branch (branch state 2) 4) 0) 41)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (join (m := 108)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree223 : All (children 4 (branch (branch (branch (branch state 2) 4) 0) 108)) 0 144 :=
  (join (m := 73)
    (join (m := 2)
      (from_batch (by decide +kernel))
      (join (m := 34)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 113)
      (from_batch (by decide +kernel))
      (join (m := 124)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree224 : All (children 5 (branch (branch (branch state 2) 4) 0)) 0 144 :=
  (join (m := 35)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 5 (branch (branch (branch state 2) 4) 0) 0 (expand 4 (branch (branch (branch (branch state 2) 4) 0) 0) (by decide +kernel) checkTree219)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (single _ 2 (further 5 (branch (branch (branch state 2) 4) 0) 2 (expand 4 (branch (branch (branch (branch state 2) 4) 0) 2) (by decide +kernel) checkTree220)))))
      (join (m := 7)
        (join (m := 6)
          (from_batch (by decide +kernel))
          (single _ 6 (further 5 (branch (branch (branch state 2) 4) 0) 6 (expand 4 (branch (branch (branch (branch state 2) 4) 0) 6) (by decide +kernel) checkTree221))))
        (join (m := 30)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 82)
      (join (m := 42)
        (join (m := 41)
          (from_batch (by decide +kernel))
          (single _ 41 (further 5 (branch (branch (branch state 2) 4) 0) 41 (expand 4 (branch (branch (branch (branch state 2) 4) 0) 41) (by decide +kernel) checkTree222))))
        (join (m := 74)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 109)
        (join (m := 108)
          (from_batch (by decide +kernel))
          (single _ 108 (further 5 (branch (branch (branch state 2) 4) 0) 108 (expand 4 (branch (branch (branch (branch state 2) 4) 0) 108) (by decide +kernel) checkTree223))))
        (join (m := 118)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree225 : All (children 4 (branch (branch (branch (branch state 2) 4) 2) 0)) 0 144 :=
  (join (m := 66)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree226 : All (children 4 (branch (branch (branch (branch state 2) 4) 2) 108)) 0 144 :=
  (join (m := 111)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree227 : All (children 5 (branch (branch (branch state 2) 4) 2)) 0 144 :=
  (join (m := 73)
    (join (m := 32)
      (join (m := 1)
        (single _ 0 (further 5 (branch (branch (branch state 2) 4) 2) 0 (expand 4 (branch (branch (branch (branch state 2) 4) 2) 0) (by decide +kernel) checkTree225)))
        (from_batch (by decide +kernel)))
      (join (m := 38)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 109)
      (join (m := 108)
        (from_batch (by decide +kernel))
        (single _ 108 (further 5 (branch (branch (branch state 2) 4) 2) 108 (expand 4 (branch (branch (branch (branch state 2) 4) 2) 108) (by decide +kernel) checkTree226))))
      (join (m := 120)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree228 : All (children 5 (branch (branch (branch state 2) 4) 4)) 0 144 :=
  (join (m := 108)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree229 : All (children 5 (branch (branch (branch state 2) 4) 5)) 0 144 :=
  (join (m := 32)
    (join (m := 7)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 109)
      (from_batch (by decide +kernel))
      (join (m := 115)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree230 : All (children 3 (branch (branch (branch (branch (branch state 2) 4) 6) 0) 0)) 0 144 :=
  (join (m := 38)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree231 : All (children 3 (branch (branch (branch (branch (branch state 2) 4) 6) 0) 112)) 0 144 :=
  (join (m := 117)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree232 : All (children 4 (branch (branch (branch (branch state 2) 4) 6) 0)) 0 144 :=
  (join (m := 76)
    (join (m := 1)
      (single _ 0 (further 4 (branch (branch (branch (branch state 2) 4) 6) 0) 0 (expand 3 (branch (branch (branch (branch (branch state 2) 4) 6) 0) 0) (by decide +kernel) checkTree230)))
      (join (m := 8)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 112)
      (from_batch (by decide +kernel))
      (join (m := 113)
        (single _ 112 (further 4 (branch (branch (branch (branch state 2) 4) 6) 0) 112 (expand 3 (branch (branch (branch (branch (branch state 2) 4) 6) 0) 112) (by decide +kernel) checkTree231)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree233 : All (children 4 (branch (branch (branch (branch state 2) 4) 6) 2)) 0 144 :=
  (join (m := 36)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree234 : All (children 3 (branch (branch (branch (branch (branch state 2) 4) 6) 8) 0)) 0 144 :=
  (join (m := 124)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree235 : All (children 4 (branch (branch (branch (branch state 2) 4) 6) 8)) 0 144 :=
  (join (m := 46)
    (join (m := 1)
      (single _ 0 (further 4 (branch (branch (branch (branch state 2) 4) 6) 8) 0 (expand 3 (branch (branch (branch (branch (branch state 2) 4) 6) 8) 0) (by decide +kernel) checkTree234)))
      (join (m := 10)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 115)
      (join (m := 111)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 118)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree236 : All (children 4 (branch (branch (branch (branch state 2) 4) 6) 46)) 0 144 :=
  (join (m := 35)
    (from_batch (by decide +kernel))
    (join (m := 113)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree237 : All (children 4 (branch (branch (branch (branch state 2) 4) 6) 109)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree238 : All (children 3 (branch (branch (branch (branch (branch state 2) 4) 6) 111) 0)) 0 144 :=
  (join (m := 117)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree239 : All (children 3 (branch (branch (branch (branch (branch state 2) 4) 6) 111) 112)) 0 144 :=
  (join (m := 117)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree240 : All (children 4 (branch (branch (branch (branch state 2) 4) 6) 111)) 0 144 :=
  (join (m := 73)
    (join (m := 1)
      (single _ 0 (further 4 (branch (branch (branch (branch state 2) 4) 6) 111) 0 (expand 3 (branch (branch (branch (branch (branch state 2) 4) 6) 111) 0) (by decide +kernel) checkTree238)))
      (from_batch (by decide +kernel)))
    (join (m := 112)
      (from_batch (by decide +kernel))
      (join (m := 113)
        (single _ 112 (further 4 (branch (branch (branch (branch state 2) 4) 6) 111) 112 (expand 3 (branch (branch (branch (branch (branch state 2) 4) 6) 111) 112) (by decide +kernel) checkTree239)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree241 : All (children 5 (branch (branch (branch state 2) 4) 6)) 0 107 :=
  (join (m := 34)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 5 (branch (branch (branch state 2) 4) 6) 0 (expand 4 (branch (branch (branch (branch state 2) 4) 6) 0) (by decide +kernel) checkTree232)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (single _ 2 (further 5 (branch (branch (branch state 2) 4) 6) 2 (expand 4 (branch (branch (branch (branch state 2) 4) 6) 2) (by decide +kernel) checkTree233)))))
      (join (m := 8)
        (join (m := 7)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 9)
          (single _ 8 (further 5 (branch (branch (branch state 2) 4) 6) 8 (expand 4 (branch (branch (branch (branch state 2) 4) 6) 8) (by decide +kernel) checkTree235)))
          (from_batch (by decide +kernel)))))
    (join (m := 47)
      (join (m := 37)
        (from_batch (by decide +kernel))
        (join (m := 46)
          (from_batch (by decide +kernel))
          (single _ 46 (further 5 (branch (branch (branch state 2) 4) 6) 46 (expand 4 (branch (branch (branch (branch state 2) 4) 6) 46) (by decide +kernel) checkTree236)))))
      (join (m := 75)
        (join (m := 74)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 80)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree242 : All (children 5 (branch (branch (branch state 2) 4) 6)) 107 144 :=
  (join (m := 114)
    (join (m := 110)
      (join (m := 109)
        (from_batch (by decide +kernel))
        (single _ 109 (further 5 (branch (branch (branch state 2) 4) 6) 109 (expand 4 (branch (branch (branch (branch state 2) 4) 6) 109) (by decide +kernel) checkTree237))))
      (join (m := 111)
        (from_batch (by decide +kernel))
        (join (m := 112)
          (single _ 111 (further 5 (branch (branch (branch state 2) 4) 6) 111 (expand 4 (branch (branch (branch (branch state 2) 4) 6) 111) (by decide +kernel) checkTree240)))
          (from_batch (by decide +kernel)))))
    (join (m := 118)
      (join (m := 115)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 123)
        (from_batch (by decide +kernel))
        (join (m := 139)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree243 : All (children 5 (branch (branch (branch state 2) 4) 6)) 0 144 :=
  (join (m := 107)
    checkTree241
    checkTree242)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree244 : All (children 5 (branch (branch (branch state 2) 4) 38)) 0 144 :=
  (join (m := 39)
    (from_batch (by decide +kernel))
    (join (m := 79)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree245 : All (children 5 (branch (branch (branch state 2) 4) 39)) 0 144 :=
  (join (m := 80)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree246 : All (children 5 (branch (branch (branch state 2) 4) 40)) 0 144 :=
  (join (m := 107)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree247 : All (children 4 (branch (branch (branch (branch state 2) 4) 46) 8)) 0 144 :=
  (join (m := 47)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree248 : All (children 4 (branch (branch (branch (branch state 2) 4) 46) 46)) 0 144 :=
  (join (m := 111)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree249 : All (children 4 (branch (branch (branch (branch state 2) 4) 46) 109)) 0 144 :=
  (join (m := 110)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree250 : All (children 5 (branch (branch (branch state 2) 4) 46)) 0 144 :=
  (join (m := 80)
    (join (m := 9)
      (join (m := 8)
        (from_batch (by decide +kernel))
        (single _ 8 (further 5 (branch (branch (branch state 2) 4) 46) 8 (expand 4 (branch (branch (branch (branch state 2) 4) 46) 8) (by decide +kernel) checkTree247))))
      (join (m := 46)
        (from_batch (by decide +kernel))
        (join (m := 47)
          (single _ 46 (further 5 (branch (branch (branch state 2) 4) 46) 46 (expand 4 (branch (branch (branch (branch state 2) 4) 46) 46) (by decide +kernel) checkTree248)))
          (from_batch (by decide +kernel)))))
    (join (m := 109)
      (join (m := 87)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 110)
        (single _ 109 (further 5 (branch (branch (branch state 2) 4) 46) 109 (expand 4 (branch (branch (branch (branch state 2) 4) 46) 109) (by decide +kernel) checkTree249)))
        (join (m := 122)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree251 : All (children 5 (branch (branch (branch state 2) 4) 105)) 0 144 :=
  (join (m := 34)
    (from_batch (by decide +kernel))
    (join (m := 108)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree252 : All (children 4 (branch (branch (branch (branch state 2) 4) 107) 0)) 0 144 :=
  (join (m := 72)
    (join (m := 5)
      (from_batch (by decide +kernel))
      (join (m := 40)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 113)
      (from_batch (by decide +kernel))
      (join (m := 124)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree253 : All (children 4 (branch (branch (branch (branch state 2) 4) 107) 108)) 0 144 :=
  (join (m := 72)
    (join (m := 46)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 107)
      (from_batch (by decide +kernel))
      (join (m := 113)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree254 : All (children 5 (branch (branch (branch state 2) 4) 107)) 0 144 :=
  (join (m := 73)
    (join (m := 29)
      (join (m := 1)
        (single _ 0 (further 5 (branch (branch (branch state 2) 4) 107) 0 (expand 4 (branch (branch (branch (branch state 2) 4) 107) 0) (by decide +kernel) checkTree252)))
        (from_batch (by decide +kernel)))
      (join (m := 36)
        (from_batch (by decide +kernel))
        (join (m := 67)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 107)
      (join (m := 81)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 108)
        (from_batch (by decide +kernel))
        (join (m := 109)
          (single _ 108 (further 5 (branch (branch (branch state 2) 4) 107) 108 (expand 4 (branch (branch (branch (branch state 2) 4) 107) 108) (by decide +kernel) checkTree253)))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree255 : All (children 5 (branch (branch (branch state 2) 4) 109)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree256 : All (children 5 (branch (branch (branch state 2) 4) 110)) 0 144 :=
  (join (m := 79)
    (join (m := 2)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 140)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree257 : All (children 5 (branch (branch (branch state 2) 4) 111)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree258 : All (children 5 (branch (branch (branch state 2) 4) 113)) 0 144 :=
  (join (m := 114)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree259 : All (children 6 (branch (branch state 2) 4)) 0 35 :=
  (join (m := 7)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 2) 4) 0 (expand 5 (branch (branch (branch state 2) 4) 0) (by decide +kernel) checkTree224)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (single _ 2 (further 6 (branch (branch state 2) 4) 2 (expand 5 (branch (branch (branch state 2) 4) 2) (by decide +kernel) checkTree227)))))
      (join (m := 5)
        (join (m := 4)
          (from_batch (by decide +kernel))
          (single _ 4 (further 6 (branch (branch state 2) 4) 4 (expand 5 (branch (branch (branch state 2) 4) 4) (by decide +kernel) checkTree228))))
        (join (m := 6)
          (single _ 5 (further 6 (branch (branch state 2) 4) 5 (expand 5 (branch (branch (branch state 2) 4) 5) (by decide +kernel) checkTree229)))
          (single _ 6 (further 6 (branch (branch state 2) 4) 6 (expand 5 (branch (branch (branch state 2) 4) 6) (by decide +kernel) checkTree243))))))
    (join (m := 31)
      (join (m := 21)
        (from_batch (by decide +kernel))
        (join (m := 28)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 33)
        (join (m := 32)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 34)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree260 : All (children 6 (branch (branch state 2) 4)) 35 72 :=
  (join (m := 46)
    (join (m := 38)
      (join (m := 36)
        (from_batch (by decide +kernel))
        (join (m := 37)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 40)
        (join (m := 39)
          (single _ 38 (further 6 (branch (branch state 2) 4) 38 (expand 5 (branch (branch (branch state 2) 4) 38) (by decide +kernel) checkTree244)))
          (single _ 39 (further 6 (branch (branch state 2) 4) 39 (expand 5 (branch (branch (branch state 2) 4) 39) (by decide +kernel) checkTree245))))
        (join (m := 41)
          (single _ 40 (further 6 (branch (branch state 2) 4) 40 (expand 5 (branch (branch (branch state 2) 4) 40) (by decide +kernel) checkTree246)))
          (from_batch (by decide +kernel)))))
    (join (m := 68)
      (join (m := 47)
        (single _ 46 (further 6 (branch (branch state 2) 4) 46 (expand 5 (branch (branch (branch state 2) 4) 46) (by decide +kernel) checkTree250)))
        (join (m := 67)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 70)
        (join (m := 69)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 71)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree261 : All (children 6 (branch (branch state 2) 4)) 72 109 :=
  (join (m := 81)
    (join (m := 75)
      (join (m := 73)
        (from_batch (by decide +kernel))
        (join (m := 74)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 79)
        (join (m := 78)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 80)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 105)
      (join (m := 82)
        (from_batch (by decide +kernel))
        (join (m := 84)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 107)
        (join (m := 106)
          (single _ 105 (further 6 (branch (branch state 2) 4) 105 (expand 5 (branch (branch (branch state 2) 4) 105) (by decide +kernel) checkTree251)))
          (from_batch (by decide +kernel)))
        (join (m := 108)
          (single _ 107 (further 6 (branch (branch state 2) 4) 107 (expand 5 (branch (branch (branch state 2) 4) 107) (by decide +kernel) checkTree254)))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree262 : All (children 6 (branch (branch state 2) 4)) 109 144 :=
  (join (m := 116)
    (join (m := 112)
      (join (m := 110)
        (single _ 109 (further 6 (branch (branch state 2) 4) 109 (expand 5 (branch (branch (branch state 2) 4) 109) (by decide +kernel) checkTree255)))
        (join (m := 111)
          (single _ 110 (further 6 (branch (branch state 2) 4) 110 (expand 5 (branch (branch (branch state 2) 4) 110) (by decide +kernel) checkTree256)))
          (single _ 111 (further 6 (branch (branch state 2) 4) 111 (expand 5 (branch (branch (branch state 2) 4) 111) (by decide +kernel) checkTree257)))))
      (join (m := 114)
        (join (m := 113)
          (from_batch (by decide +kernel))
          (single _ 113 (further 6 (branch (branch state 2) 4) 113 (expand 5 (branch (branch (branch state 2) 4) 113) (by decide +kernel) checkTree258))))
        (join (m := 115)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 123)
      (join (m := 118)
        (from_batch (by decide +kernel))
        (join (m := 120)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 140)
        (join (m := 134)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 143)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree263 : All (children 6 (branch (branch state 2) 4)) 0 144 :=
  (join (m := 72)
    (join (m := 35)
      checkTree259
      checkTree260)
    (join (m := 109)
      checkTree261
      checkTree262))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree264 : All (children 6 (branch (branch state 2) 5)) 0 144 :=
  (join (m := 110)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree265 : All (children 6 (branch (branch state 2) 33)) 0 144 :=
  (join (m := 104)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree266 : All (children 6 (branch (branch state 2) 34)) 0 144 :=
  (join (m := 34)
    (from_batch (by decide +kernel))
    (join (m := 104)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree267 : All (children 6 (branch (branch state 2) 35)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree268 : All (children 6 (branch (branch state 2) 36)) 0 144 :=
  (join (m := 36)
    (from_batch (by decide +kernel))
    (join (m := 46)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree269 : All (children 6 (branch (branch state 2) 37)) 0 144 :=
  (join (m := 38)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree270 : All (children 5 (branch (branch (branch state 2) 38) 39)) 0 144 :=
  (join (m := 38)
    (join (m := 6)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 104)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree271 : All (children 6 (branch (branch state 2) 38)) 0 144 :=
  (join (m := 5)
    (join (m := 2)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 39)
      (from_batch (by decide +kernel))
      (join (m := 40)
        (single _ 39 (further 6 (branch (branch state 2) 38) 39 (expand 5 (branch (branch (branch state 2) 38) 39) (by decide +kernel) checkTree270)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree272 : All (children 6 (branch (branch state 2) 39)) 0 144 :=
  (join (m := 40)
    (from_batch (by decide +kernel))
    (join (m := 82)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree273 : All (children 5 (branch (branch (branch state 2) 40) 41)) 0 144 :=
  (join (m := 40)
    (join (m := 12)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 83)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree274 : All (children 6 (branch (branch state 2) 40)) 0 144 :=
  (join (m := 41)
    (join (m := 5)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 42)
      (single _ 41 (further 6 (branch (branch state 2) 40) 41 (expand 5 (branch (branch (branch state 2) 40) 41) (by decide +kernel) checkTree273)))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree275 : All (children 6 (branch (branch state 2) 41)) 0 144 :=
  (join (m := 5)
    (join (m := 2)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 42)
      (from_batch (by decide +kernel))
      (join (m := 84)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree276 : All (children 5 (branch (branch (branch state 2) 42) 42)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (join (m := 111)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree277 : All (children 6 (branch (branch state 2) 42)) 0 144 :=
  (join (m := 43)
    (join (m := 35)
      (from_batch (by decide +kernel))
      (join (m := 42)
        (from_batch (by decide +kernel))
        (single _ 42 (further 6 (branch (branch state 2) 42) 42 (expand 5 (branch (branch (branch state 2) 42) 42) (by decide +kernel) checkTree276)))))
    (join (m := 85)
      (from_batch (by decide +kernel))
      (join (m := 114)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree278 : All (children 6 (branch (branch state 2) 44)) 0 144 :=
  (join (m := 87)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree279 : All (children 5 (branch (branch (branch state 2) 46) 6)) 0 144 :=
  (join (m := 75)
    (join (m := 16)
      (join (m := 8)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 46)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 111)
      (join (m := 89)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 115)
        (from_batch (by decide +kernel))
        (join (m := 123)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree280 : All (children 5 (branch (branch (branch state 2) 46) 46)) 0 144 :=
  (join (m := 75)
    (from_batch (by decide +kernel))
    (join (m := 117)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree281 : All (children 6 (branch (branch state 2) 46)) 0 110 :=
  (join (m := 47)
    (join (m := 7)
      (join (m := 2)
        (from_batch (by decide +kernel))
        (join (m := 6)
          (from_batch (by decide +kernel))
          (single _ 6 (further 6 (branch (branch state 2) 46) 6 (expand 5 (branch (branch (branch state 2) 46) 6) (by decide +kernel) checkTree279)))))
      (join (m := 37)
        (join (m := 29)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 46)
          (from_batch (by decide +kernel))
          (single _ 46 (further 6 (branch (branch state 2) 46) 46 (expand 5 (branch (branch (branch state 2) 46) 46) (by decide +kernel) checkTree280))))))
    (join (m := 80)
      (join (m := 71)
        (from_batch (by decide +kernel))
        (join (m := 74)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 89)
        (join (m := 84)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 105)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree282 : All (children 6 (branch (branch state 2) 46)) 110 144 :=
  (join (m := 116)
    (join (m := 113)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 123)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree283 : All (children 6 (branch (branch state 2) 46)) 0 144 :=
  (join (m := 110)
    checkTree281
    checkTree282)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree284 : All (children 6 (branch (branch state 2) 66)) 0 144 :=
  (join (m := 109)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree285 : All (children 6 (branch (branch state 2) 67)) 0 144 :=
  (join (m := 110)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree286 : All (children 6 (branch (branch state 2) 68)) 0 144 :=
  (join (m := 68)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree287 : All (children 6 (branch (branch state 2) 69)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (join (m := 143)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree288 : All (children 6 (branch (branch state 2) 70)) 0 144 :=
  (join (m := 40)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree289 : All (children 6 (branch (branch state 2) 71)) 0 144 :=
  (join (m := 68)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree290 : All (children 6 (branch (branch state 2) 72)) 0 144 :=
  (join (m := 72)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree291 : All (children 6 (branch (branch state 2) 73)) 0 144 :=
  (join (m := 73)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree292 : All (children 6 (branch (branch state 2) 76)) 0 144 :=
  (join (m := 76)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree293 : All (children 6 (branch (branch state 2) 77)) 0 144 :=
  (join (m := 43)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree294 : All (children 6 (branch (branch state 2) 78)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree295 : All (children 6 (branch (branch state 2) 79)) 0 144 :=
  (join (m := 5)
    (from_batch (by decide +kernel))
    (join (m := 79)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree296 : All (children 6 (branch (branch state 2) 80)) 0 144 :=
  (join (m := 38)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree297 : All (children 6 (branch (branch state 2) 81)) 0 144 :=
  (join (m := 81)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree298 : All (children 6 (branch (branch state 2) 83)) 0 144 :=
  (join (m := 83)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree299 : All (children 5 (branch (branch (branch state 2) 103) 0)) 0 144 :=
  (join (m := 64)
    (join (m := 2)
      (from_batch (by decide +kernel))
      (join (m := 38)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 107)
      (join (m := 73)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 120)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree300 : All (children 5 (branch (branch (branch state 2) 103) 104)) 0 144 :=
  (join (m := 65)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree301 : All (children 6 (branch (branch state 2) 103)) 0 144 :=
  (join (m := 70)
    (join (m := 37)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 2) 103) 0 (expand 5 (branch (branch (branch state 2) 103) 0) (by decide +kernel) checkTree299)))
        (join (m := 30)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 46)
        (from_batch (by decide +kernel))
        (join (m := 64)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 104)
      (join (m := 78)
        (from_batch (by decide +kernel))
        (join (m := 102)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 117)
        (join (m := 105)
          (single _ 104 (further 6 (branch (branch state 2) 103) 104 (expand 5 (branch (branch (branch state 2) 103) 104) (by decide +kernel) checkTree300)))
          (from_batch (by decide +kernel)))
        (join (m := 134)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree302 : All (children 6 (branch (branch state 2) 105)) 0 144 :=
  (join (m := 108)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree303 : All (children 5 (branch (branch (branch state 2) 106) 0)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree304 : All (children 5 (branch (branch (branch state 2) 106) 110)) 0 144 :=
  (join (m := 109)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree305 : All (children 6 (branch (branch state 2) 106)) 0 144 :=
  (join (m := 74)
    (join (m := 32)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 2) 106) 0 (expand 5 (branch (branch (branch state 2) 106) 0) (by decide +kernel) checkTree303)))
        (from_batch (by decide +kernel)))
      (join (m := 38)
        (from_batch (by decide +kernel))
        (join (m := 67)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 110)
      (join (m := 82)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 111)
        (single _ 110 (further 6 (branch (branch state 2) 106) 110 (expand 5 (branch (branch (branch state 2) 106) 110) (by decide +kernel) checkTree304)))
        (join (m := 135)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree306 : All (children 5 (branch (branch (branch state 2) 107) 108)) 0 144 :=
  (join (m := 72)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree307 : All (children 6 (branch (branch state 2) 107)) 0 144 :=
  (join (m := 108)
    (join (m := 38)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 109)
      (single _ 108 (further 6 (branch (branch state 2) 107) 108 (expand 5 (branch (branch (branch state 2) 107) 108) (by decide +kernel) checkTree306)))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree308 : All (children 6 (branch (branch state 2) 108)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (join (m := 108)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree309 : All (children 5 (branch (branch (branch state 2) 109) 5)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (join (m := 113)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree310 : All (children 6 (branch (branch state 2) 109)) 0 144 :=
  (join (m := 6)
    (join (m := 5)
      (from_batch (by decide +kernel))
      (single _ 5 (further 6 (branch (branch state 2) 109) 5 (expand 5 (branch (branch (branch state 2) 109) 5) (by decide +kernel) checkTree309))))
    (join (m := 110)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree311 : All (children 6 (branch (branch state 2) 110)) 0 144 :=
  (join (m := 5)
    (from_batch (by decide +kernel))
    (join (m := 68)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree312 : All (children 5 (branch (branch (branch state 2) 111) 112)) 0 144 :=
  (join (m := 111)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree313 : All (children 6 (branch (branch state 2) 111)) 0 144 :=
  (join (m := 69)
    (join (m := 2)
      (from_batch (by decide +kernel))
      (join (m := 5)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 112)
      (from_batch (by decide +kernel))
      (join (m := 113)
        (single _ 112 (further 6 (branch (branch state 2) 111) 112 (expand 5 (branch (branch (branch state 2) 111) 112) (by decide +kernel) checkTree312)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree314 : All (children 6 (branch (branch state 2) 112)) 0 144 :=
  (join (m := 11)
    (from_batch (by decide +kernel))
    (join (m := 113)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree315 : All (children 6 (branch (branch state 2) 113)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (join (m := 114)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree316 : All (children 6 (branch (branch state 2) 114)) 0 144 :=
  (join (m := 72)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree317 : All (children 6 (branch (branch state 2) 115)) 0 144 :=
  (join (m := 73)
    (from_batch (by decide +kernel))
    (join (m := 116)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree318 : All (children 7 (branch state 2)) 0 26 :=
  (join (m := 9)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 7 (branch state 2) 0 (expand 6 (branch (branch state 2) 0) (by decide +kernel) checkTree206)))
        (join (m := 2)
          (from_batch (by decide +kernel))
          (single _ 2 (further 7 (branch state 2) 2 (expand 6 (branch (branch state 2) 2) (by decide +kernel) checkTree213)))))
      (join (m := 5)
        (join (m := 4)
          (single _ 3 (further 7 (branch state 2) 3 (expand 6 (branch (branch state 2) 3) (by decide +kernel) checkTree217)))
          (single _ 4 (further 7 (branch state 2) 4 (expand 6 (branch (branch state 2) 4) (by decide +kernel) checkTree263))))
        (join (m := 6)
          (single _ 5 (further 7 (branch state 2) 5 (expand 6 (branch (branch state 2) 5) (by decide +kernel) checkTree264)))
          (from_batch (by decide +kernel)))))
    (join (m := 14)
      (join (m := 11)
        (from_batch (by decide +kernel))
        (join (m := 13)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 17)
        (join (m := 15)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 20)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree319 : All (children 7 (branch state 2)) 26 43 :=
  (join (m := 36)
    (join (m := 32)
      (join (m := 29)
        (from_batch (by decide +kernel))
        (join (m := 31)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 34)
        (join (m := 33)
          (from_batch (by decide +kernel))
          (single _ 33 (further 7 (branch state 2) 33 (expand 6 (branch (branch state 2) 33) (by decide +kernel) checkTree265))))
        (join (m := 35)
          (single _ 34 (further 7 (branch state 2) 34 (expand 6 (branch (branch state 2) 34) (by decide +kernel) checkTree266)))
          (single _ 35 (further 7 (branch state 2) 35 (expand 6 (branch (branch state 2) 35) (by decide +kernel) checkTree267))))))
    (join (m := 39)
      (join (m := 37)
        (single _ 36 (further 7 (branch state 2) 36 (expand 6 (branch (branch state 2) 36) (by decide +kernel) checkTree268)))
        (join (m := 38)
          (single _ 37 (further 7 (branch state 2) 37 (expand 6 (branch (branch state 2) 37) (by decide +kernel) checkTree269)))
          (single _ 38 (further 7 (branch state 2) 38 (expand 6 (branch (branch state 2) 38) (by decide +kernel) checkTree271)))))
      (join (m := 41)
        (join (m := 40)
          (single _ 39 (further 7 (branch state 2) 39 (expand 6 (branch (branch state 2) 39) (by decide +kernel) checkTree272)))
          (single _ 40 (further 7 (branch state 2) 40 (expand 6 (branch (branch state 2) 40) (by decide +kernel) checkTree274))))
        (join (m := 42)
          (single _ 41 (further 7 (branch state 2) 41 (expand 6 (branch (branch state 2) 41) (by decide +kernel) checkTree275)))
          (single _ 42 (further 7 (branch state 2) 42 (expand 6 (branch (branch state 2) 42) (by decide +kernel) checkTree277)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree320 : All (children 7 (branch state 2)) 43 72 :=
  (join (m := 65)
    (join (m := 46)
      (join (m := 44)
        (from_batch (by decide +kernel))
        (join (m := 45)
          (single _ 44 (further 7 (branch state 2) 44 (expand 6 (branch (branch state 2) 44) (by decide +kernel) checkTree278)))
          (from_batch (by decide +kernel))))
      (join (m := 62)
        (join (m := 47)
          (single _ 46 (further 7 (branch state 2) 46 (expand 6 (branch (branch state 2) 46) (by decide +kernel) checkTree283)))
          (from_batch (by decide +kernel)))
        (join (m := 64)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 68)
      (join (m := 66)
        (from_batch (by decide +kernel))
        (join (m := 67)
          (single _ 66 (further 7 (branch state 2) 66 (expand 6 (branch (branch state 2) 66) (by decide +kernel) checkTree284)))
          (single _ 67 (further 7 (branch state 2) 67 (expand 6 (branch (branch state 2) 67) (by decide +kernel) checkTree285)))))
      (join (m := 70)
        (join (m := 69)
          (single _ 68 (further 7 (branch state 2) 68 (expand 6 (branch (branch state 2) 68) (by decide +kernel) checkTree286)))
          (single _ 69 (further 7 (branch state 2) 69 (expand 6 (branch (branch state 2) 69) (by decide +kernel) checkTree287))))
        (join (m := 71)
          (single _ 70 (further 7 (branch state 2) 70 (expand 6 (branch (branch state 2) 70) (by decide +kernel) checkTree288)))
          (single _ 71 (further 7 (branch state 2) 71 (expand 6 (branch (branch state 2) 71) (by decide +kernel) checkTree289)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree321 : All (children 7 (branch state 2)) 72 86 :=
  (join (m := 79)
    (join (m := 75)
      (join (m := 73)
        (single _ 72 (further 7 (branch state 2) 72 (expand 6 (branch (branch state 2) 72) (by decide +kernel) checkTree290)))
        (join (m := 74)
          (single _ 73 (further 7 (branch state 2) 73 (expand 6 (branch (branch state 2) 73) (by decide +kernel) checkTree291)))
          (from_batch (by decide +kernel))))
      (join (m := 77)
        (join (m := 76)
          (from_batch (by decide +kernel))
          (single _ 76 (further 7 (branch state 2) 76 (expand 6 (branch (branch state 2) 76) (by decide +kernel) checkTree292))))
        (join (m := 78)
          (single _ 77 (further 7 (branch state 2) 77 (expand 6 (branch (branch state 2) 77) (by decide +kernel) checkTree293)))
          (single _ 78 (further 7 (branch state 2) 78 (expand 6 (branch (branch state 2) 78) (by decide +kernel) checkTree294))))))
    (join (m := 82)
      (join (m := 80)
        (single _ 79 (further 7 (branch state 2) 79 (expand 6 (branch (branch state 2) 79) (by decide +kernel) checkTree295)))
        (join (m := 81)
          (single _ 80 (further 7 (branch state 2) 80 (expand 6 (branch (branch state 2) 80) (by decide +kernel) checkTree296)))
          (single _ 81 (further 7 (branch state 2) 81 (expand 6 (branch (branch state 2) 81) (by decide +kernel) checkTree297)))))
      (join (m := 84)
        (join (m := 83)
          (from_batch (by decide +kernel))
          (single _ 83 (further 7 (branch state 2) 83 (expand 6 (branch (branch state 2) 83) (by decide +kernel) checkTree298))))
        (join (m := 85)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree322 : All (children 7 (branch state 2)) 86 114 :=
  (join (m := 107)
    (join (m := 103)
      (join (m := 88)
        (from_batch (by decide +kernel))
        (join (m := 101)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 105)
        (join (m := 104)
          (single _ 103 (further 7 (branch state 2) 103 (expand 6 (branch (branch state 2) 103) (by decide +kernel) checkTree301)))
          (from_batch (by decide +kernel)))
        (join (m := 106)
          (single _ 105 (further 7 (branch state 2) 105 (expand 6 (branch (branch state 2) 105) (by decide +kernel) checkTree302)))
          (single _ 106 (further 7 (branch state 2) 106 (expand 6 (branch (branch state 2) 106) (by decide +kernel) checkTree305))))))
    (join (m := 110)
      (join (m := 108)
        (single _ 107 (further 7 (branch state 2) 107 (expand 6 (branch (branch state 2) 107) (by decide +kernel) checkTree307)))
        (join (m := 109)
          (single _ 108 (further 7 (branch state 2) 108 (expand 6 (branch (branch state 2) 108) (by decide +kernel) checkTree308)))
          (single _ 109 (further 7 (branch state 2) 109 (expand 6 (branch (branch state 2) 109) (by decide +kernel) checkTree310)))))
      (join (m := 112)
        (join (m := 111)
          (single _ 110 (further 7 (branch state 2) 110 (expand 6 (branch (branch state 2) 110) (by decide +kernel) checkTree311)))
          (single _ 111 (further 7 (branch state 2) 111 (expand 6 (branch (branch state 2) 111) (by decide +kernel) checkTree313))))
        (join (m := 113)
          (single _ 112 (further 7 (branch state 2) 112 (expand 6 (branch (branch state 2) 112) (by decide +kernel) checkTree314)))
          (single _ 113 (further 7 (branch state 2) 113 (expand 6 (branch (branch state 2) 113) (by decide +kernel) checkTree315)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree323 : All (children 7 (branch state 2)) 114 137 :=
  (join (m := 121)
    (join (m := 117)
      (join (m := 115)
        (single _ 114 (further 7 (branch state 2) 114 (expand 6 (branch (branch state 2) 114) (by decide +kernel) checkTree316)))
        (join (m := 116)
          (single _ 115 (further 7 (branch state 2) 115 (expand 6 (branch (branch state 2) 115) (by decide +kernel) checkTree317)))
          (from_batch (by decide +kernel))))
      (join (m := 119)
        (join (m := 118)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 120)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 133)
      (join (m := 123)
        (from_batch (by decide +kernel))
        (join (m := 129)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 135)
        (join (m := 134)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 136)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree324 : All (children 7 (branch state 2)) 137 144 :=
  (join (m := 140)
    (join (m := 138)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 142)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree325 : All (children 7 (branch state 2)) 0 144 :=
  (join (m := 72)
    (join (m := 26)
      checkTree318
      (join (m := 43)
        checkTree319
        checkTree320))
    (join (m := 114)
      (join (m := 86)
        checkTree321
        checkTree322)
      (join (m := 137)
        checkTree323
        checkTree324)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree326 : All (children 6 (branch (branch state 3) 0)) 0 144 :=
  (join (m := 114)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree327 : All (children 6 (branch (branch state 3) 3)) 0 144 :=
  (join (m := 76)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree328 : All (children 5 (branch (branch (branch state 3) 6) 9)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree329 : All (children 5 (branch (branch (branch state 3) 6) 46)) 0 144 :=
  (join (m := 114)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree330 : All (children 6 (branch (branch state 3) 6)) 0 144 :=
  (join (m := 46)
    (join (m := 9)
      (join (m := 3)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 10)
        (single _ 9 (further 6 (branch (branch state 3) 6) 9 (expand 5 (branch (branch (branch state 3) 6) 9) (by decide +kernel) checkTree328)))
        (from_batch (by decide +kernel))))
    (join (m := 83)
      (join (m := 47)
        (single _ 46 (further 6 (branch (branch state 3) 6) 46 (expand 5 (branch (branch (branch state 3) 6) 46) (by decide +kernel) checkTree329)))
        (from_batch (by decide +kernel)))
      (join (m := 111)
        (from_batch (by decide +kernel))
        (join (m := 115)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree331 : All (children 6 (branch (branch state 3) 46)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (join (m := 118)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree332 : All (children 7 (branch state 3)) 0 144 :=
  (join (m := 40)
    (join (m := 4)
      (join (m := 1)
        (single _ 0 (further 7 (branch state 3) 0 (expand 6 (branch (branch state 3) 0) (by decide +kernel) checkTree326)))
        (join (m := 3)
          (from_batch (by decide +kernel))
          (single _ 3 (further 7 (branch state 3) 3 (expand 6 (branch (branch state 3) 3) (by decide +kernel) checkTree327)))))
      (join (m := 6)
        (from_batch (by decide +kernel))
        (join (m := 7)
          (single _ 6 (further 7 (branch state 3) 6 (expand 6 (branch (branch state 3) 6) (by decide +kernel) checkTree330)))
          (from_batch (by decide +kernel)))))
    (join (m := 79)
      (join (m := 46)
        (from_batch (by decide +kernel))
        (join (m := 47)
          (single _ 46 (further 7 (branch state 3) 46 (expand 6 (branch (branch state 3) 46) (by decide +kernel) checkTree331)))
          (from_batch (by decide +kernel))))
      (join (m := 112)
        (join (m := 109)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 117)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree333 : All (children 5 (branch (branch (branch state 4) 0) 8)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree334 : All (children 5 (branch (branch (branch state 4) 0) 44)) 0 144 :=
  (join (m := 111)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree335 : All (children 6 (branch (branch state 4) 0)) 0 144 :=
  (join (m := 9)
    (join (m := 8)
      (from_batch (by decide +kernel))
      (single _ 8 (further 6 (branch (branch state 4) 0) 8 (expand 5 (branch (branch (branch state 4) 0) 8) (by decide +kernel) checkTree333))))
    (join (m := 44)
      (from_batch (by decide +kernel))
      (join (m := 45)
        (single _ 44 (further 6 (branch (branch state 4) 0) 44 (expand 5 (branch (branch (branch state 4) 0) 44) (by decide +kernel) checkTree334)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree336 : All (children 6 (branch (branch state 4) 4)) 0 144 :=
  (join (m := 117)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree337 : All (children 7 (branch state 4)) 0 144 :=
  (join (m := 4)
    (join (m := 1)
      (single _ 0 (further 7 (branch state 4) 0 (expand 6 (branch (branch state 4) 0) (by decide +kernel) checkTree335)))
      (from_batch (by decide +kernel)))
    (join (m := 5)
      (single _ 4 (further 7 (branch state 4) 4 (expand 6 (branch (branch state 4) 4) (by decide +kernel) checkTree336)))
      (join (m := 104)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree338 : All (children 7 (branch state 5)) 0 144 :=
  (join (m := 5)
    (from_batch (by decide +kernel))
    (join (m := 46)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree339 : All (children 7 (branch state 6)) 0 144 :=
  (join (m := 6)
    (from_batch (by decide +kernel))
    (join (m := 46)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree340 : All (children 7 (branch state 7)) 0 144 :=
  (join (m := 107)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree341 : All (children 7 (branch state 8)) 0 144 :=
  (join (m := 87)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree342 : All (children 7 (branch state 9)) 0 144 :=
  (join (m := 109)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree343 : All (children 7 (branch state 10)) 0 144 :=
  (join (m := 80)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree344 : All (children 7 (branch state 11)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree345 : All (children 7 (branch state 12)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree346 : All (children 7 (branch state 13)) 0 144 :=
  (join (m := 58)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree347 : All (children 7 (branch state 14)) 0 144 :=
  (join (m := 100)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree348 : All (children 7 (branch state 15)) 0 144 :=
  (join (m := 115)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree349 : All (children 7 (branch state 31)) 0 144 :=
  (join (m := 131)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree350 : All (children 7 (branch state 32)) 0 144 :=
  (join (m := 32)
    (from_batch (by decide +kernel))
    (join (m := 100)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree351 : All (children 6 (branch (branch state 33) 3)) 0 144 :=
  (join (m := 108)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree352 : All (children 7 (branch state 33)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (single _ 3 (further 7 (branch state 33) 3 (expand 6 (branch (branch state 33) 3) (by decide +kernel) checkTree351))))
    (join (m := 78)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree353 : All (children 6 (branch (branch state 34) 3)) 0 144 :=
  (join (m := 105)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree354 : All (children 7 (branch state 34)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (single _ 3 (further 7 (branch state 34) 3 (expand 6 (branch (branch state 34) 3) (by decide +kernel) checkTree353))))
    (join (m := 79)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree355 : All (children 6 (branch (branch state 35) 3)) 0 144 :=
  (join (m := 80)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree356 : All (children 7 (branch state 35)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (single _ 3 (further 7 (branch state 35) 3 (expand 6 (branch (branch state 35) 3) (by decide +kernel) checkTree355))))
    (join (m := 46)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree357 : All (children 6 (branch (branch state 36) 3)) 0 144 :=
  (join (m := 98)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree358 : All (children 7 (branch state 36)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (single _ 3 (further 7 (branch state 36) 3 (expand 6 (branch (branch state 36) 3) (by decide +kernel) checkTree357))))
    (join (m := 46)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree359 : All (children 6 (branch (branch state 37) 3)) 0 144 :=
  (join (m := 5)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree360 : All (children 7 (branch state 37)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (single _ 3 (further 7 (branch state 37) 3 (expand 6 (branch (branch state 37) 3) (by decide +kernel) checkTree359))))
    (join (m := 38)
      (from_batch (by decide +kernel))
      (join (m := 82)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree361 : All (children 6 (branch (branch state 38) 3)) 0 144 :=
  (join (m := 38)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree362 : All (children 5 (branch (branch (branch state 38) 39) 38)) 0 144 :=
  (join (m := 40)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree363 : All (children 6 (branch (branch state 38) 39)) 0 144 :=
  (join (m := 38)
    (from_batch (by decide +kernel))
    (join (m := 39)
      (single _ 38 (further 6 (branch (branch state 38) 39) 38 (expand 5 (branch (branch (branch state 38) 39) 38) (by decide +kernel) checkTree362)))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree364 : All (children 7 (branch state 38)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (single _ 3 (further 7 (branch state 38) 3 (expand 6 (branch (branch state 38) 3) (by decide +kernel) checkTree361))))
    (join (m := 39)
      (from_batch (by decide +kernel))
      (join (m := 40)
        (single _ 39 (further 7 (branch state 38) 39 (expand 6 (branch (branch state 38) 39) (by decide +kernel) checkTree363)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree365 : All (children 6 (branch (branch state 39) 40)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree366 : All (children 7 (branch state 39)) 0 144 :=
  (join (m := 31)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 40)
      (from_batch (by decide +kernel))
      (join (m := 41)
        (single _ 40 (further 7 (branch state 39) 40 (expand 6 (branch (branch state 39) 40) (by decide +kernel) checkTree365)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree367 : All (children 5 (branch (branch (branch state 40) 0) 0)) 0 144 :=
  (join (m := 48)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree368 : All (children 5 (branch (branch (branch state 40) 0) 42)) 0 144 :=
  (join (m := 48)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree369 : All (children 6 (branch (branch state 40) 0)) 0 144 :=
  (join (m := 42)
    (join (m := 1)
      (single _ 0 (further 6 (branch (branch state 40) 0) 0 (expand 5 (branch (branch (branch state 40) 0) 0) (by decide +kernel) checkTree367)))
      (from_batch (by decide +kernel)))
    (join (m := 43)
      (single _ 42 (further 6 (branch (branch state 40) 0) 42 (expand 5 (branch (branch (branch state 40) 0) 42) (by decide +kernel) checkTree368)))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree370 : All (children 5 (branch (branch (branch state 40) 3) 5)) 0 144 :=
  (join (m := 113)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree371 : All (children 6 (branch (branch state 40) 3)) 0 144 :=
  (join (m := 5)
    (from_batch (by decide +kernel))
    (join (m := 6)
      (single _ 5 (further 6 (branch (branch state 40) 3) 5 (expand 5 (branch (branch (branch state 40) 3) 5) (by decide +kernel) checkTree370)))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree372 : All (children 5 (branch (branch (branch state 40) 41) 0)) 0 144 :=
  (join (m := 85)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree373 : All (children 5 (branch (branch (branch state 40) 41) 4)) 0 144 :=
  (join (m := 40)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree374 : All (children 5 (branch (branch (branch state 40) 41) 40)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree375 : All (children 5 (branch (branch (branch state 40) 41) 42)) 0 144 :=
  (join (m := 48)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree376 : All (children 6 (branch (branch state 40) 41)) 0 144 :=
  (join (m := 40)
    (join (m := 4)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 40) 41) 0 (expand 5 (branch (branch (branch state 40) 41) 0) (by decide +kernel) checkTree372)))
        (from_batch (by decide +kernel)))
      (join (m := 5)
        (single _ 4 (further 6 (branch (branch state 40) 41) 4 (expand 5 (branch (branch (branch state 40) 41) 4) (by decide +kernel) checkTree373)))
        (from_batch (by decide +kernel))))
    (join (m := 42)
      (join (m := 41)
        (single _ 40 (further 6 (branch (branch state 40) 41) 40 (expand 5 (branch (branch (branch state 40) 41) 40) (by decide +kernel) checkTree374)))
        (from_batch (by decide +kernel)))
      (join (m := 43)
        (single _ 42 (further 6 (branch (branch state 40) 41) 42 (expand 5 (branch (branch (branch state 40) 41) 42) (by decide +kernel) checkTree375)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree377 : All (children 7 (branch state 40)) 0 144 :=
  (join (m := 4)
    (join (m := 1)
      (single _ 0 (further 7 (branch state 40) 0 (expand 6 (branch (branch state 40) 0) (by decide +kernel) checkTree369)))
      (join (m := 3)
        (from_batch (by decide +kernel))
        (single _ 3 (further 7 (branch state 40) 3 (expand 6 (branch (branch state 40) 3) (by decide +kernel) checkTree371)))))
    (join (m := 41)
      (from_batch (by decide +kernel))
      (join (m := 42)
        (single _ 41 (further 7 (branch state 40) 41 (expand 6 (branch (branch state 40) 41) (by decide +kernel) checkTree376)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree378 : All (children 6 (branch (branch state 41) 0)) 0 144 :=
  (join (m := 122)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree379 : All (children 6 (branch (branch state 41) 3)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (join (m := 86)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree380 : All (children 6 (branch (branch state 41) 42)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (join (m := 139)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree381 : All (children 7 (branch state 41)) 0 144 :=
  (join (m := 4)
    (join (m := 1)
      (single _ 0 (further 7 (branch state 41) 0 (expand 6 (branch (branch state 41) 0) (by decide +kernel) checkTree378)))
      (join (m := 3)
        (from_batch (by decide +kernel))
        (single _ 3 (further 7 (branch state 41) 3 (expand 6 (branch (branch state 41) 3) (by decide +kernel) checkTree379)))))
    (join (m := 43)
      (join (m := 42)
        (from_batch (by decide +kernel))
        (single _ 42 (further 7 (branch state 41) 42 (expand 6 (branch (branch state 41) 42) (by decide +kernel) checkTree380))))
      (join (m := 112)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree382 : All (children 5 (branch (branch (branch state 42) 0) 8)) 0 144 :=
  (join (m := 87)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree383 : All (children 6 (branch (branch state 42) 0)) 0 144 :=
  (join (m := 42)
    (join (m := 8)
      (from_batch (by decide +kernel))
      (join (m := 9)
        (single _ 8 (further 6 (branch (branch state 42) 0) 8 (expand 5 (branch (branch (branch state 42) 0) 8) (by decide +kernel) checkTree382)))
        (from_batch (by decide +kernel))))
    (join (m := 80)
      (join (m := 48)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 116)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree384 : All (children 5 (branch (branch (branch state 42) 3) 9)) 0 144 :=
  (join (m := 140)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree385 : All (children 6 (branch (branch state 42) 3)) 0 144 :=
  (join (m := 75)
    (join (m := 10)
      (join (m := 9)
        (from_batch (by decide +kernel))
        (single _ 9 (further 6 (branch (branch state 42) 3) 9 (expand 5 (branch (branch (branch state 42) 3) 9) (by decide +kernel) checkTree384))))
      (join (m := 42)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 109)
      (join (m := 87)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 118)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree386 : All (children 5 (branch (branch (branch state 42) 43) 8)) 0 144 :=
  (join (m := 42)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree387 : All (children 5 (branch (branch (branch state 42) 43) 42)) 0 144 :=
  (join (m := 42)
    (from_batch (by decide +kernel))
    (join (m := 71)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree388 : All (children 6 (branch (branch state 42) 43)) 0 144 :=
  (join (m := 42)
    (join (m := 8)
      (join (m := 7)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 9)
        (single _ 8 (further 6 (branch (branch state 42) 43) 8 (expand 5 (branch (branch (branch state 42) 43) 8) (by decide +kernel) checkTree386)))
        (from_batch (by decide +kernel))))
    (join (m := 74)
      (join (m := 43)
        (single _ 42 (further 6 (branch (branch state 42) 43) 42 (expand 5 (branch (branch (branch state 42) 43) 42) (by decide +kernel) checkTree387)))
        (from_batch (by decide +kernel)))
      (join (m := 105)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree389 : All (children 7 (branch state 42)) 0 144 :=
  (join (m := 4)
    (join (m := 1)
      (single _ 0 (further 7 (branch state 42) 0 (expand 6 (branch (branch state 42) 0) (by decide +kernel) checkTree383)))
      (join (m := 3)
        (from_batch (by decide +kernel))
        (single _ 3 (further 7 (branch state 42) 3 (expand 6 (branch (branch state 42) 3) (by decide +kernel) checkTree385)))))
    (join (m := 43)
      (from_batch (by decide +kernel))
      (join (m := 44)
        (single _ 43 (further 7 (branch state 42) 43 (expand 6 (branch (branch state 42) 43) (by decide +kernel) checkTree388)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree390 : All (children 7 (branch state 43)) 0 144 :=
  (join (m := 53)
    (join (m := 10)
      (join (m := 3)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 43)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 107)
      (join (m := 81)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 128)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree391 : All (children 6 (branch (branch state 44) 0)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree392 : All (children 5 (branch (branch (branch state 44) 6) 44)) 0 144 :=
  (join (m := 83)
    (from_batch (by decide +kernel))
    (join (m := 115)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree393 : All (children 6 (branch (branch state 44) 6)) 0 144 :=
  (join (m := 45)
    (join (m := 31)
      (join (m := 7)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 44)
        (from_batch (by decide +kernel))
        (single _ 44 (further 6 (branch (branch state 44) 6) 44 (expand 5 (branch (branch (branch state 44) 6) 44) (by decide +kernel) checkTree392)))))
    (join (m := 111)
      (join (m := 81)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 115)
        (from_batch (by decide +kernel))
        (join (m := 121)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree394 : All (children 6 (branch (branch state 44) 8)) 0 144 :=
  (join (m := 138)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree395 : All (children 6 (branch (branch state 44) 44)) 0 144 :=
  (join (m := 73)
    (join (m := 20)
      (from_batch (by decide +kernel))
      (join (m := 49)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 85)
      (join (m := 81)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 114)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree396 : All (children 6 (branch (branch state 44) 48)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree397 : All (children 7 (branch state 44)) 0 75 :=
  (join (m := 31)
    (join (m := 7)
      (join (m := 1)
        (single _ 0 (further 7 (branch state 44) 0 (expand 6 (branch (branch state 44) 0) (by decide +kernel) checkTree391)))
        (join (m := 6)
          (from_batch (by decide +kernel))
          (single _ 6 (further 7 (branch state 44) 6 (expand 6 (branch (branch state 44) 6) (by decide +kernel) checkTree393)))))
      (join (m := 9)
        (join (m := 8)
          (from_batch (by decide +kernel))
          (single _ 8 (further 7 (branch state 44) 8 (expand 6 (branch (branch state 44) 8) (by decide +kernel) checkTree394))))
        (join (m := 15)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 45)
      (join (m := 38)
        (from_batch (by decide +kernel))
        (join (m := 44)
          (from_batch (by decide +kernel))
          (single _ 44 (further 7 (branch state 44) 44 (expand 6 (branch (branch state 44) 44) (by decide +kernel) checkTree395)))))
      (join (m := 49)
        (join (m := 48)
          (from_batch (by decide +kernel))
          (single _ 48 (further 7 (branch state 44) 48 (expand 6 (branch (branch state 44) 48) (by decide +kernel) checkTree396))))
        (join (m := 71)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree398 : All (children 7 (branch state 44)) 75 144 :=
  (join (m := 111)
    (join (m := 84)
      (join (m := 80)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 89)
        (from_batch (by decide +kernel))
        (join (m := 110)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 118)
      (join (m := 114)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 123)
        (from_batch (by decide +kernel))
        (join (m := 129)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree399 : All (children 7 (branch state 44)) 0 144 :=
  (join (m := 75)
    checkTree397
    checkTree398)

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree400 : All (children 6 (branch (branch state 45) 5)) 0 144 :=
  (join (m := 68)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree401 : All (children 7 (branch state 45)) 0 144 :=
  (join (m := 45)
    (join (m := 5)
      (from_batch (by decide +kernel))
      (join (m := 6)
        (single _ 5 (further 7 (branch state 45) 5 (expand 6 (branch (branch state 45) 5) (by decide +kernel) checkTree400)))
        (from_batch (by decide +kernel))))
    (join (m := 46)
      (from_batch (by decide +kernel))
      (join (m := 132)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree402 : All (children 6 (branch (branch state 46) 0)) 0 144 :=
  (join (m := 80)
    (join (m := 43)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 134)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree403 : All (children 5 (branch (branch (branch state 46) 4) 6)) 0 144 :=
  (join (m := 91)
    (join (m := 31)
      (from_batch (by decide +kernel))
      (join (m := 74)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 115)
      (from_batch (by decide +kernel))
      (join (m := 123)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree404 : All (children 5 (branch (branch (branch state 46) 4) 46)) 0 144 :=
  (join (m := 84)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree405 : All (children 6 (branch (branch state 46) 4)) 0 144 :=
  (join (m := 78)
    (join (m := 33)
      (join (m := 6)
        (from_batch (by decide +kernel))
        (join (m := 7)
          (single _ 6 (further 6 (branch (branch state 46) 4) 6 (expand 5 (branch (branch (branch state 46) 4) 6) (by decide +kernel) checkTree403)))
          (from_batch (by decide +kernel))))
      (join (m := 47)
        (join (m := 46)
          (from_batch (by decide +kernel))
          (single _ 46 (further 6 (branch (branch state 46) 4) 46 (expand 5 (branch (branch (branch state 46) 4) 46) (by decide +kernel) checkTree404))))
        (join (m := 72)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 111)
      (join (m := 83)
        (from_batch (by decide +kernel))
        (join (m := 107)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 120)
        (join (m := 114)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 131)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree406 : All (children 6 (branch (branch state 46) 6)) 0 144 :=
  (join (m := 118)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree407 : All (children 5 (branch (branch (branch state 46) 46) 6)) 0 144 :=
  (join (m := 84)
    (from_batch (by decide +kernel))
    (join (m := 124)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree408 : All (children 5 (branch (branch (branch state 46) 46) 46)) 0 144 :=
  (join (m := 81)
    (join (m := 46)
      (from_batch (by decide +kernel))
      (join (m := 52)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 87)
      (from_batch (by decide +kernel))
      (join (m := 118)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree409 : All (children 6 (branch (branch state 46) 46)) 0 144 :=
  (join (m := 66)
    (join (m := 17)
      (join (m := 6)
        (from_batch (by decide +kernel))
        (join (m := 7)
          (single _ 6 (further 6 (branch (branch state 46) 46) 6 (expand 5 (branch (branch (branch state 46) 46) 6) (by decide +kernel) checkTree407)))
          (from_batch (by decide +kernel))))
      (join (m := 47)
        (join (m := 46)
          (from_batch (by decide +kernel))
          (single _ 46 (further 6 (branch (branch state 46) 46) 46 (expand 5 (branch (branch (branch state 46) 46) 46) (by decide +kernel) checkTree408))))
        (join (m := 50)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 89)
      (join (m := 81)
        (join (m := 76)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 85)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 117)
        (join (m := 110)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 124)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree410 : All (children 5 (branch (branch (branch state 46) 48) 6)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (join (m := 116)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree411 : All (children 5 (branch (branch (branch state 46) 48) 46)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree412 : All (children 6 (branch (branch state 46) 48)) 0 144 :=
  (join (m := 46)
    (join (m := 6)
      (from_batch (by decide +kernel))
      (join (m := 7)
        (single _ 6 (further 6 (branch (branch state 46) 48) 6 (expand 5 (branch (branch (branch state 46) 48) 6) (by decide +kernel) checkTree410)))
        (from_batch (by decide +kernel))))
    (join (m := 81)
      (join (m := 47)
        (single _ 46 (further 6 (branch (branch state 46) 48) 46 (expand 5 (branch (branch (branch state 46) 48) 46) (by decide +kernel) checkTree411)))
        (from_batch (by decide +kernel)))
      (join (m := 117)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree413 : All (children 6 (branch (branch state 46) 111)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree414 : All (children 7 (branch state 46)) 0 38 :=
  (join (m := 13)
    (join (m := 5)
      (join (m := 1)
        (single _ 0 (further 7 (branch state 46) 0 (expand 6 (branch (branch state 46) 0) (by decide +kernel) checkTree402)))
        (join (m := 4)
          (from_batch (by decide +kernel))
          (single _ 4 (further 7 (branch state 46) 4 (expand 6 (branch (branch state 46) 4) (by decide +kernel) checkTree405)))))
      (join (m := 7)
        (join (m := 6)
          (from_batch (by decide +kernel))
          (single _ 6 (further 7 (branch state 46) 6 (expand 6 (branch (branch state 46) 6) (by decide +kernel) checkTree406))))
        (join (m := 11)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 19)
      (join (m := 15)
        (from_batch (by decide +kernel))
        (join (m := 16)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 33)
        (join (m := 27)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 36)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree415 : All (children 7 (branch state 46)) 38 82 :=
  (join (m := 71)
    (join (m := 47)
      (join (m := 42)
        (from_batch (by decide +kernel))
        (join (m := 46)
          (from_batch (by decide +kernel))
          (single _ 46 (further 7 (branch state 46) 46 (expand 6 (branch (branch state 46) 46) (by decide +kernel) checkTree409)))))
      (join (m := 49)
        (join (m := 48)
          (from_batch (by decide +kernel))
          (single _ 48 (further 7 (branch state 46) 48 (expand 6 (branch (branch state 46) 48) (by decide +kernel) checkTree412))))
        (join (m := 66)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 78)
      (join (m := 73)
        (from_batch (by decide +kernel))
        (join (m := 76)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 80)
        (join (m := 79)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 81)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree416 : All (children 7 (branch state 46)) 82 113 :=
  (join (m := 101)
    (join (m := 85)
      (join (m := 83)
        (from_batch (by decide +kernel))
        (join (m := 84)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 88)
        (join (m := 86)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 91)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 109)
      (join (m := 106)
        (from_batch (by decide +kernel))
        (join (m := 108)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 111)
        (join (m := 110)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 112)
          (single _ 111 (further 7 (branch state 46) 111 (expand 6 (branch (branch state 46) 111) (by decide +kernel) checkTree413)))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree417 : All (children 7 (branch state 46)) 113 144 :=
  (join (m := 117)
    (join (m := 115)
      (join (m := 114)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 116)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 122)
      (join (m := 120)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 126)
        (from_batch (by decide +kernel))
        (join (m := 130)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree418 : All (children 7 (branch state 46)) 0 144 :=
  (join (m := 82)
    (join (m := 38)
      checkTree414
      checkTree415)
    (join (m := 113)
      checkTree416
      checkTree417))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree419 : All (children 7 (branch state 47)) 0 144 :=
  (join (m := 78)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree420 : All (children 7 (branch state 60)) 0 144 :=
  (join (m := 105)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree421 : All (children 7 (branch state 61)) 0 144 :=
  (join (m := 120)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree422 : All (children 7 (branch state 62)) 0 144 :=
  (join (m := 100)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree423 : All (children 7 (branch state 63)) 0 144 :=
  (join (m := 63)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree424 : All (children 7 (branch state 64)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree425 : All (children 7 (branch state 65)) 0 144 :=
  (join (m := 65)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree426 : All (children 7 (branch state 66)) 0 144 :=
  (join (m := 66)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree427 : All (children 7 (branch state 67)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (join (m := 112)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree428 : All (children 7 (branch state 68)) 0 144 :=
  (join (m := 46)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 109)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree429 : All (children 6 (branch (branch state 69) 3)) 0 144 :=
  (join (m := 114)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree430 : All (children 7 (branch state 69)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (single _ 3 (further 7 (branch state 69) 3 (expand 6 (branch (branch state 69) 3) (by decide +kernel) checkTree429))))
    (join (m := 70)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree431 : All (children 7 (branch state 70)) 0 144 :=
  (join (m := 39)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 115)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree432 : All (children 7 (branch state 71)) 0 144 :=
  (join (m := 3)
    (from_batch (by decide +kernel))
    (join (m := 46)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree433 : All (children 7 (branch state 72)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree434 : All (children 7 (branch state 74)) 0 144 :=
  (join (m := 74)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree435 : All (children 7 (branch state 75)) 0 144 :=
  (join (m := 3)
    (from_batch (by decide +kernel))
    (join (m := 46)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree436 : All (children 7 (branch state 76)) 0 144 :=
  (join (m := 43)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 77)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree437 : All (children 6 (branch (branch state 77) 3)) 0 144 :=
  (join (m := 80)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree438 : All (children 7 (branch state 77)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (single _ 3 (further 7 (branch state 77) 3 (expand 6 (branch (branch state 77) 3) (by decide +kernel) checkTree437))))
    (join (m := 46)
      (from_batch (by decide +kernel))
      (join (m := 77)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree439 : All (children 6 (branch (branch state 78) 3)) 0 144 :=
  (join (m := 105)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree440 : All (children 7 (branch state 78)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (single _ 3 (further 7 (branch state 78) 3 (expand 6 (branch (branch state 78) 3) (by decide +kernel) checkTree439))))
    (join (m := 78)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree441 : All (children 7 (branch state 79)) 0 144 :=
  (join (m := 35)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 79)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree442 : All (children 7 (branch state 80)) 0 144 :=
  (join (m := 39)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 125)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree443 : All (children 7 (branch state 81)) 0 144 :=
  (join (m := 37)
    (from_batch (by decide +kernel))
    (join (m := 81)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree444 : All (children 7 (branch state 82)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (join (m := 124)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree445 : All (children 7 (branch state 83)) 0 144 :=
  (join (m := 3)
    (from_batch (by decide +kernel))
    (join (m := 46)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree446 : All (children 7 (branch state 84)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree447 : All (children 7 (branch state 85)) 0 144 :=
  (join (m := 41)
    (from_batch (by decide +kernel))
    (join (m := 85)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree448 : All (children 7 (branch state 86)) 0 144 :=
  (join (m := 131)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree449 : All (children 7 (branch state 87)) 0 144 :=
  (join (m := 132)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree450 : All (children 7 (branch state 99)) 0 144 :=
  (join (m := 68)
    (join (m := 33)
      (from_batch (by decide +kernel))
      (join (m := 46)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 82)
      (from_batch (by decide +kernel))
      (join (m := 124)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree451 : All (children 6 (branch (branch state 102) 0)) 0 144 :=
  (join (m := 76)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree452 : All (children 7 (branch state 102)) 0 144 :=
  (join (m := 61)
    (join (m := 28)
      (join (m := 1)
        (single _ 0 (further 7 (branch state 102) 0 (expand 6 (branch (branch state 102) 0) (by decide +kernel) checkTree451)))
        (from_batch (by decide +kernel)))
      (join (m := 37)
        (from_batch (by decide +kernel))
        (join (m := 46)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 106)
      (join (m := 71)
        (from_batch (by decide +kernel))
        (join (m := 80)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 113)
        (from_batch (by decide +kernel))
        (join (m := 123)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree453 : All (children 6 (branch (branch state 103) 0)) 0 144 :=
  (join (m := 44)
    (from_batch (by decide +kernel))
    (join (m := 109)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree454 : All (children 7 (branch state 103)) 0 144 :=
  (join (m := 59)
    (join (m := 1)
      (single _ 0 (further 7 (branch state 103) 0 (expand 6 (branch (branch state 103) 0) (by decide +kernel) checkTree453)))
      (from_batch (by decide +kernel)))
    (join (m := 104)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree455 : All (children 7 (branch state 104)) 0 144 :=
  (join (m := 60)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 128)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree456 : All (children 5 (branch (branch (branch state 105) 3) 0)) 0 144 :=
  (join (m := 110)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree457 : All (children 5 (branch (branch (branch state 105) 3) 112)) 0 144 :=
  (join (m := 113)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree458 : All (children 6 (branch (branch state 105) 3)) 0 144 :=
  (join (m := 67)
    (join (m := 33)
      (join (m := 1)
        (single _ 0 (further 6 (branch (branch state 105) 3) 0 (expand 5 (branch (branch (branch state 105) 3) 0) (by decide +kernel) checkTree456)))
        (from_batch (by decide +kernel)))
      (join (m := 46)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 112)
      (join (m := 81)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 113)
        (single _ 112 (further 6 (branch (branch state 105) 3) 112 (expand 5 (branch (branch (branch state 105) 3) 112) (by decide +kernel) checkTree457)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree459 : All (children 7 (branch state 105)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (single _ 3 (further 7 (branch state 105) 3 (expand 6 (branch (branch state 105) 3) (by decide +kernel) checkTree458))))
    (join (m := 106)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree460 : All (children 7 (branch state 106)) 0 144 :=
  (join (m := 22)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree461 : All (children 5 (branch (branch (branch state 107) 0) 4)) 0 144 :=
  (join (m := 117)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree462 : All (children 6 (branch (branch state 107) 0)) 0 144 :=
  (join (m := 4)
    (from_batch (by decide +kernel))
    (join (m := 5)
      (single _ 4 (further 6 (branch (branch state 107) 0) 4 (expand 5 (branch (branch (branch state 107) 0) 4) (by decide +kernel) checkTree461)))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree463 : All (children 6 (branch (branch state 107) 3)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree464 : All (children 5 (branch (branch (branch state 107) 108) 4)) 0 144 :=
  (join (m := 117)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree465 : All (children 5 (branch (branch (branch state 107) 108) 107)) 0 144 :=
  (join (m := 117)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree466 : All (children 6 (branch (branch state 107) 108)) 0 144 :=
  (join (m := 5)
    (join (m := 4)
      (from_batch (by decide +kernel))
      (single _ 4 (further 6 (branch (branch state 107) 108) 4 (expand 5 (branch (branch (branch state 107) 108) 4) (by decide +kernel) checkTree464))))
    (join (m := 107)
      (from_batch (by decide +kernel))
      (join (m := 108)
        (single _ 107 (further 6 (branch (branch state 107) 108) 107 (expand 5 (branch (branch (branch state 107) 108) 107) (by decide +kernel) checkTree465)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree467 : All (children 7 (branch state 107)) 0 144 :=
  (join (m := 4)
    (join (m := 1)
      (single _ 0 (further 7 (branch state 107) 0 (expand 6 (branch (branch state 107) 0) (by decide +kernel) checkTree462)))
      (join (m := 3)
        (from_batch (by decide +kernel))
        (single _ 3 (further 7 (branch state 107) 3 (expand 6 (branch (branch state 107) 3) (by decide +kernel) checkTree463)))))
    (join (m := 108)
      (join (m := 46)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))
      (join (m := 109)
        (single _ 108 (further 7 (branch state 107) 108 (expand 6 (branch (branch state 107) 108) (by decide +kernel) checkTree466)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree468 : All (children 5 (branch (branch (branch state 108) 3) 108)) 0 144 :=
  (join (m := 46)
    (from_batch (by decide +kernel))
    (join (m := 118)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree469 : All (children 6 (branch (branch state 108) 3)) 0 144 :=
  (join (m := 108)
    (from_batch (by decide +kernel))
    (join (m := 109)
      (single _ 108 (further 6 (branch (branch state 108) 3) 108 (expand 5 (branch (branch (branch state 108) 3) 108) (by decide +kernel) checkTree468)))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree470 : All (children 7 (branch state 108)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (single _ 3 (further 7 (branch state 108) 3 (expand 6 (branch (branch state 108) 3) (by decide +kernel) checkTree469))))
    (join (m := 109)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree471 : All (children 6 (branch (branch state 109) 3)) 0 144 :=
  (join (m := 60)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree472 : All (children 6 (branch (branch state 109) 110)) 0 144 :=
  (join (m := 109)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree473 : All (children 7 (branch state 109)) 0 144 :=
  (join (m := 109)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (join (m := 4)
        (single _ 3 (further 7 (branch state 109) 3 (expand 6 (branch (branch state 109) 3) (by decide +kernel) checkTree471)))
        (from_batch (by decide +kernel))))
    (join (m := 110)
      (from_batch (by decide +kernel))
      (join (m := 111)
        (single _ 110 (further 7 (branch state 109) 110 (expand 6 (branch (branch state 109) 110) (by decide +kernel) checkTree472)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree474 : All (children 6 (branch (branch state 110) 3)) 0 144 :=
  (join (m := 110)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree475 : All (children 6 (branch (branch state 110) 111)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree476 : All (children 7 (branch state 110)) 0 144 :=
  (join (m := 110)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (join (m := 4)
        (single _ 3 (further 7 (branch state 110) 3 (expand 6 (branch (branch state 110) 3) (by decide +kernel) checkTree474)))
        (from_batch (by decide +kernel))))
    (join (m := 111)
      (from_batch (by decide +kernel))
      (join (m := 112)
        (single _ 111 (further 7 (branch state 110) 111 (expand 6 (branch (branch state 110) 111) (by decide +kernel) checkTree475)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree477 : All (children 6 (branch (branch state 111) 3)) 0 144 :=
  (join (m := 111)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree478 : All (children 6 (branch (branch state 111) 112)) 0 144 :=
  (join (m := 111)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree479 : All (children 7 (branch state 111)) 0 144 :=
  (join (m := 67)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (join (m := 4)
        (single _ 3 (further 7 (branch state 111) 3 (expand 6 (branch (branch state 111) 3) (by decide +kernel) checkTree477)))
        (from_batch (by decide +kernel))))
    (join (m := 112)
      (from_batch (by decide +kernel))
      (join (m := 113)
        (single _ 112 (further 7 (branch state 111) 112 (expand 6 (branch (branch state 111) 112) (by decide +kernel) checkTree478)))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree480 : All (children 6 (branch (branch state 112) 3)) 0 144 :=
  (join (m := 112)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree481 : All (children 7 (branch state 112)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (single _ 3 (further 7 (branch state 112) 3 (expand 6 (branch (branch state 112) 3) (by decide +kernel) checkTree480))))
    (join (m := 71)
      (from_batch (by decide +kernel))
      (join (m := 113)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree482 : All (children 7 (branch state 113)) 0 144 :=
  (join (m := 4)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 69)
      (from_batch (by decide +kernel))
      (join (m := 114)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree483 : All (children 7 (branch state 114)) 0 144 :=
  (join (m := 15)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 91)
      (from_batch (by decide +kernel))
      (join (m := 115)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree484 : All (children 7 (branch state 115)) 0 144 :=
  (join (m := 46)
    (join (m := 3)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel)))
    (join (m := 116)
      (from_batch (by decide +kernel))
      (from_batch (by decide +kernel))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree485 : All (children 7 (branch state 121)) 0 144 :=
  (join (m := 122)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree486 : All (children 7 (branch state 130)) 0 144 :=
  (join (m := 131)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree487 : All (children 7 (branch state 131)) 0 144 :=
  (join (m := 132)
    (from_batch (by decide +kernel))
    (from_batch (by decide +kernel)))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree488 : All (children 8 state) 0 14 :=
  (join (m := 7)
    (join (m := 3)
      (join (m := 1)
        (single _ 0 (further 8 state 0 (expand 7 (branch state 0) (by decide +kernel) checkTree162)))
        (join (m := 2)
          (single _ 1 (further 8 state 1 (expand 7 (branch state 1) (by decide +kernel) checkTree175)))
          (single _ 2 (further 8 state 2 (expand 7 (branch state 2) (by decide +kernel) checkTree325)))))
      (join (m := 5)
        (join (m := 4)
          (single _ 3 (further 8 state 3 (expand 7 (branch state 3) (by decide +kernel) checkTree332)))
          (single _ 4 (further 8 state 4 (expand 7 (branch state 4) (by decide +kernel) checkTree337))))
        (join (m := 6)
          (single _ 5 (further 8 state 5 (expand 7 (branch state 5) (by decide +kernel) checkTree338)))
          (single _ 6 (further 8 state 6 (expand 7 (branch state 6) (by decide +kernel) checkTree339))))))
    (join (m := 10)
      (join (m := 8)
        (single _ 7 (further 8 state 7 (expand 7 (branch state 7) (by decide +kernel) checkTree340)))
        (join (m := 9)
          (single _ 8 (further 8 state 8 (expand 7 (branch state 8) (by decide +kernel) checkTree341)))
          (single _ 9 (further 8 state 9 (expand 7 (branch state 9) (by decide +kernel) checkTree342)))))
      (join (m := 12)
        (join (m := 11)
          (single _ 10 (further 8 state 10 (expand 7 (branch state 10) (by decide +kernel) checkTree343)))
          (single _ 11 (further 8 state 11 (expand 7 (branch state 11) (by decide +kernel) checkTree344))))
        (join (m := 13)
          (single _ 12 (further 8 state 12 (expand 7 (branch state 12) (by decide +kernel) checkTree345)))
          (single _ 13 (further 8 state 13 (expand 7 (branch state 13) (by decide +kernel) checkTree346)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree489 : All (children 8 state) 14 35 :=
  (join (m := 26)
    (join (m := 17)
      (join (m := 15)
        (single _ 14 (further 8 state 14 (expand 7 (branch state 14) (by decide +kernel) checkTree347)))
        (join (m := 16)
          (single _ 15 (further 8 state 15 (expand 7 (branch state 15) (by decide +kernel) checkTree348)))
          (from_batch (by decide +kernel))))
      (join (m := 20)
        (join (m := 18)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 22)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))))
    (join (m := 31)
      (join (m := 28)
        (from_batch (by decide +kernel))
        (join (m := 30)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 33)
        (join (m := 32)
          (single _ 31 (further 8 state 31 (expand 7 (branch state 31) (by decide +kernel) checkTree349)))
          (single _ 32 (further 8 state 32 (expand 7 (branch state 32) (by decide +kernel) checkTree350))))
        (join (m := 34)
          (single _ 33 (further 8 state 33 (expand 7 (branch state 33) (by decide +kernel) checkTree352)))
          (single _ 34 (further 8 state 34 (expand 7 (branch state 34) (by decide +kernel) checkTree354)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree490 : All (children 8 state) 35 58 :=
  (join (m := 42)
    (join (m := 38)
      (join (m := 36)
        (single _ 35 (further 8 state 35 (expand 7 (branch state 35) (by decide +kernel) checkTree356)))
        (join (m := 37)
          (single _ 36 (further 8 state 36 (expand 7 (branch state 36) (by decide +kernel) checkTree358)))
          (single _ 37 (further 8 state 37 (expand 7 (branch state 37) (by decide +kernel) checkTree360)))))
      (join (m := 40)
        (join (m := 39)
          (single _ 38 (further 8 state 38 (expand 7 (branch state 38) (by decide +kernel) checkTree364)))
          (single _ 39 (further 8 state 39 (expand 7 (branch state 39) (by decide +kernel) checkTree366))))
        (join (m := 41)
          (single _ 40 (further 8 state 40 (expand 7 (branch state 40) (by decide +kernel) checkTree377)))
          (single _ 41 (further 8 state 41 (expand 7 (branch state 41) (by decide +kernel) checkTree381))))))
    (join (m := 45)
      (join (m := 43)
        (single _ 42 (further 8 state 42 (expand 7 (branch state 42) (by decide +kernel) checkTree389)))
        (join (m := 44)
          (single _ 43 (further 8 state 43 (expand 7 (branch state 43) (by decide +kernel) checkTree390)))
          (single _ 44 (further 8 state 44 (expand 7 (branch state 44) (by decide +kernel) checkTree399)))))
      (join (m := 47)
        (join (m := 46)
          (single _ 45 (further 8 state 45 (expand 7 (branch state 45) (by decide +kernel) checkTree401)))
          (single _ 46 (further 8 state 46 (expand 7 (branch state 46) (by decide +kernel) checkTree418))))
        (join (m := 48)
          (single _ 47 (further 8 state 47 (expand 7 (branch state 47) (by decide +kernel) checkTree419)))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree491 : All (children 8 state) 58 72 :=
  (join (m := 65)
    (join (m := 61)
      (join (m := 59)
        (from_batch (by decide +kernel))
        (join (m := 60)
          (from_batch (by decide +kernel))
          (single _ 60 (further 8 state 60 (expand 7 (branch state 60) (by decide +kernel) checkTree420)))))
      (join (m := 63)
        (join (m := 62)
          (single _ 61 (further 8 state 61 (expand 7 (branch state 61) (by decide +kernel) checkTree421)))
          (single _ 62 (further 8 state 62 (expand 7 (branch state 62) (by decide +kernel) checkTree422))))
        (join (m := 64)
          (single _ 63 (further 8 state 63 (expand 7 (branch state 63) (by decide +kernel) checkTree423)))
          (single _ 64 (further 8 state 64 (expand 7 (branch state 64) (by decide +kernel) checkTree424))))))
    (join (m := 68)
      (join (m := 66)
        (single _ 65 (further 8 state 65 (expand 7 (branch state 65) (by decide +kernel) checkTree425)))
        (join (m := 67)
          (single _ 66 (further 8 state 66 (expand 7 (branch state 66) (by decide +kernel) checkTree426)))
          (single _ 67 (further 8 state 67 (expand 7 (branch state 67) (by decide +kernel) checkTree427)))))
      (join (m := 70)
        (join (m := 69)
          (single _ 68 (further 8 state 68 (expand 7 (branch state 68) (by decide +kernel) checkTree428)))
          (single _ 69 (further 8 state 69 (expand 7 (branch state 69) (by decide +kernel) checkTree430))))
        (join (m := 71)
          (single _ 70 (further 8 state 70 (expand 7 (branch state 70) (by decide +kernel) checkTree431)))
          (single _ 71 (further 8 state 71 (expand 7 (branch state 71) (by decide +kernel) checkTree432)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree492 : All (children 8 state) 72 86 :=
  (join (m := 79)
    (join (m := 75)
      (join (m := 73)
        (single _ 72 (further 8 state 72 (expand 7 (branch state 72) (by decide +kernel) checkTree433)))
        (join (m := 74)
          (from_batch (by decide +kernel))
          (single _ 74 (further 8 state 74 (expand 7 (branch state 74) (by decide +kernel) checkTree434)))))
      (join (m := 77)
        (join (m := 76)
          (single _ 75 (further 8 state 75 (expand 7 (branch state 75) (by decide +kernel) checkTree435)))
          (single _ 76 (further 8 state 76 (expand 7 (branch state 76) (by decide +kernel) checkTree436))))
        (join (m := 78)
          (single _ 77 (further 8 state 77 (expand 7 (branch state 77) (by decide +kernel) checkTree438)))
          (single _ 78 (further 8 state 78 (expand 7 (branch state 78) (by decide +kernel) checkTree440))))))
    (join (m := 82)
      (join (m := 80)
        (single _ 79 (further 8 state 79 (expand 7 (branch state 79) (by decide +kernel) checkTree441)))
        (join (m := 81)
          (single _ 80 (further 8 state 80 (expand 7 (branch state 80) (by decide +kernel) checkTree442)))
          (single _ 81 (further 8 state 81 (expand 7 (branch state 81) (by decide +kernel) checkTree443)))))
      (join (m := 84)
        (join (m := 83)
          (single _ 82 (further 8 state 82 (expand 7 (branch state 82) (by decide +kernel) checkTree444)))
          (single _ 83 (further 8 state 83 (expand 7 (branch state 83) (by decide +kernel) checkTree445))))
        (join (m := 85)
          (single _ 84 (further 8 state 84 (expand 7 (branch state 84) (by decide +kernel) checkTree446)))
          (single _ 85 (further 8 state 85 (expand 7 (branch state 85) (by decide +kernel) checkTree447)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree493 : All (children 8 state) 86 110 :=
  (join (m := 103)
    (join (m := 90)
      (join (m := 87)
        (single _ 86 (further 8 state 86 (expand 7 (branch state 86) (by decide +kernel) checkTree448)))
        (join (m := 88)
          (single _ 87 (further 8 state 87 (expand 7 (branch state 87) (by decide +kernel) checkTree449)))
          (from_batch (by decide +kernel))))
      (join (m := 100)
        (join (m := 99)
          (from_batch (by decide +kernel))
          (single _ 99 (further 8 state 99 (expand 7 (branch state 99) (by decide +kernel) checkTree450))))
        (join (m := 102)
          (from_batch (by decide +kernel))
          (single _ 102 (further 8 state 102 (expand 7 (branch state 102) (by decide +kernel) checkTree452))))))
    (join (m := 106)
      (join (m := 104)
        (single _ 103 (further 8 state 103 (expand 7 (branch state 103) (by decide +kernel) checkTree454)))
        (join (m := 105)
          (single _ 104 (further 8 state 104 (expand 7 (branch state 104) (by decide +kernel) checkTree455)))
          (single _ 105 (further 8 state 105 (expand 7 (branch state 105) (by decide +kernel) checkTree459)))))
      (join (m := 108)
        (join (m := 107)
          (single _ 106 (further 8 state 106 (expand 7 (branch state 106) (by decide +kernel) checkTree460)))
          (single _ 107 (further 8 state 107 (expand 7 (branch state 107) (by decide +kernel) checkTree467))))
        (join (m := 109)
          (single _ 108 (further 8 state 108 (expand 7 (branch state 108) (by decide +kernel) checkTree470)))
          (single _ 109 (further 8 state 109 (expand 7 (branch state 109) (by decide +kernel) checkTree473)))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree494 : All (children 8 state) 110 124 :=
  (join (m := 117)
    (join (m := 113)
      (join (m := 111)
        (single _ 110 (further 8 state 110 (expand 7 (branch state 110) (by decide +kernel) checkTree476)))
        (join (m := 112)
          (single _ 111 (further 8 state 111 (expand 7 (branch state 111) (by decide +kernel) checkTree479)))
          (single _ 112 (further 8 state 112 (expand 7 (branch state 112) (by decide +kernel) checkTree481)))))
      (join (m := 115)
        (join (m := 114)
          (single _ 113 (further 8 state 113 (expand 7 (branch state 113) (by decide +kernel) checkTree482)))
          (single _ 114 (further 8 state 114 (expand 7 (branch state 114) (by decide +kernel) checkTree483))))
        (join (m := 116)
          (single _ 115 (further 8 state 115 (expand 7 (branch state 115) (by decide +kernel) checkTree484)))
          (from_batch (by decide +kernel)))))
    (join (m := 120)
      (join (m := 118)
        (from_batch (by decide +kernel))
        (join (m := 119)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 122)
        (join (m := 121)
          (from_batch (by decide +kernel))
          (single _ 121 (further 8 state 121 (expand 7 (branch state 121) (by decide +kernel) checkTree485))))
        (join (m := 123)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree495 : All (children 8 state) 124 138 :=
  (join (m := 131)
    (join (m := 127)
      (join (m := 125)
        (from_batch (by decide +kernel))
        (join (m := 126)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 129)
        (join (m := 128)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 130)
          (from_batch (by decide +kernel))
          (single _ 130 (further 8 state 130 (expand 7 (branch state 130) (by decide +kernel) checkTree486))))))
    (join (m := 134)
      (join (m := 132)
        (single _ 131 (further 8 state 131 (expand 7 (branch state 131) (by decide +kernel) checkTree487)))
        (join (m := 133)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))
      (join (m := 136)
        (join (m := 135)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel)))
        (join (m := 137)
          (from_batch (by decide +kernel))
          (from_batch (by decide +kernel))))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree496 : All (children 8 state) 138 144 :=
  (join (m := 141)
    (join (m := 139)
      (from_batch (by decide +kernel))
      (join (m := 140)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel))))
    (join (m := 142)
      (from_batch (by decide +kernel))
      (join (m := 143)
        (from_batch (by decide +kernel))
        (from_batch (by decide +kernel)))))

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
private theorem checkTree497 : All (children 8 state) 0 144 :=
  (join (m := 72)
    (join (m := 35)
      (join (m := 14)
        checkTree488
        checkTree489)
      (join (m := 58)
        checkTree490
        checkTree491))
    (join (m := 110)
      (join (m := 86)
        checkTree492
        checkTree493)
      (join (m := 124)
        checkTree494
        (join (m := 138)
          checkTree495
          checkTree496))))

theorem all_ok : search 9 start 308 = true :=
  expand 8 state (by decide +kernel) checkTree497

end StickCert

theorem OMA.solution : OMA.R_minimum_matchsticks_for_consecutive_squares_R2_H1_R1_H3_R1.H1 :=
  StickBound.certified (StickCert.search_ok 9 _ StickCert.initial_ok StickCert.all_ok)
